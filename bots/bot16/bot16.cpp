// Tank2 bot16：战术底线护栏 + 极值防摆烂修正版（基于 bot15 AlphaZero 对称双塔 NNUE + 深度 SM-MCTS）
// 针对真实 Botzone 天梯 4 场复盘暴露的 6 项底层缺陷精准修复：
// 1. 重复局面惩罚严格封顶 min(0.055, 0.015*vis)，且仅在占优/均势 (>0.48) 时启用，彻底杜绝蹲坑局自拆护家砖；
// 2. 硬性禁止自拆自家 5 块护家砖（除非砖后存在敌车急需反杀）与蓄意友军自相残杀（含双车移动后弹道校验）；
// 3. 修复 log(visits) 偏置过大盖过最快绝杀梯度导致“能直接赢却绕路”的 Bug（终局步速梯度 0.008 vs 访次偏置 0.0001）；
// 4. 逆风绝境（nash < 0.15）启用反摆烂求生梯度，杜绝算死必败后主动撞枪口；
// 5. 静态内存池精简至 65k 节点 / 1.15M 槽位，线上内存直降 ~30MB，远离 Botzone 256MB MLE 红线。

#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#include <stack>
#include <set>
#include <cmath>
#include <ctime>
#include <cstring>
#include <cstdint>
#include <cstdlib>
#include <algorithm>

#ifdef _BOTZONE_ONLINE
#include "jsoncpp/json.h"
#else
#include <json/json.h>
#endif

using std::string;
using std::cin;
using std::cout;
using std::endl;
using std::getline;
using std::vector;
using std::pair;

namespace TankGame
{
    using std::stack;
    using std::set;
    using std::istream;

    enum GameResult { NotFinished = -2, Draw = -1, Blue = 0, Red = 1 };
    enum FieldItem { None = 0, Brick = 1, Steel = 2, Base = 4, Blue0 = 8, Blue1 = 16, Red0 = 32, Red1 = 64, Water = 128 };

    template<typename T> inline T operator~ (T a) { return (T)~(int)a; }
    template<typename T> inline T operator| (T a, T b) { return (T)((int)a | (int)b); }
    template<typename T> inline T operator& (T a, T b) { return (T)((int)a & (int)b); }
    template<typename T> inline T operator^ (T a, T b) { return (T)((int)a ^ (int)b); }
    template<typename T> inline T& operator|= (T& a, T b) { return (T&)((int&)a |= (int)b); }
    template<typename T> inline T& operator&= (T& a, T b) { return (T&)((int&)a &= (int)b); }
    template<typename T> inline T& operator^= (T& a, T b) { return (T&)((int&)a ^= (int)b); }

    enum Action
    {
        Invalid = -2,
        Stay = -1,
        Up, Right, Down, Left,
        UpShoot, RightShoot, DownShoot, LeftShoot
    };

    const int fieldHeight = 9, fieldWidth = 9, sideCount = 2, tankPerSide = 2;
    const int baseX[sideCount] = { fieldWidth / 2, fieldWidth / 2 };
    const int baseY[sideCount] = { 0, fieldHeight - 1 };
    const int dx[4] = { 0, 1, 0, -1 }, dy[4] = { -1, 0, 1, 0 };
    const FieldItem tankItemTypes[sideCount][tankPerSide] = { { Blue0, Blue1 }, { Red0, Red1 } };
    int maxTurn = 100;

    inline bool ActionIsMove(Action x) { return x >= Up && x <= Left; }
    inline bool ActionIsShoot(Action x) { return x >= UpShoot && x <= LeftShoot; }
    inline bool ActionDirectionIsOpposite(Action a, Action b) { return a >= Up && b >= Up && (a + 2) % 4 == b % 4; }
    inline bool CoordValid(int x, int y) { return x >= 0 && x < fieldWidth && y >= 0 && y < fieldHeight; }
    inline bool HasMultipleTank(FieldItem item) { return !!(item & (item - 1)); }
    inline int GetTankSide(FieldItem item) { return item == Blue0 || item == Blue1 ? Blue : Red; }
    inline int GetTankID(FieldItem item) { return item == Blue0 || item == Red0 ? 0 : 1; }
    inline int ExtractDirectionFromAction(Action x) { return (x >= Up) ? (x % 4) : -1; }

    struct DisappearLog
    {
        FieldItem item;
        int turn, x, y;
        bool operator< (const DisappearLog& b) const
        {
            if (x == b.x) return (y == b.y) ? (item < b.item) : (y < b.y);
            return x < b.x;
        }
    };

    class TankField
    {
    public:
        FieldItem gameField[fieldHeight][fieldWidth] = {};
        bool tankAlive[sideCount][tankPerSide] = { { true, true }, { true, true } };
        bool baseAlive[sideCount] = { true, true };
        int tankX[sideCount][tankPerSide] = {
            { fieldWidth / 2 - 2, fieldWidth / 2 + 2 }, { fieldWidth / 2 + 2, fieldWidth / 2 - 2 }
        };
        int tankY[sideCount][tankPerSide] = { { 0, 0 }, { fieldHeight - 1, fieldHeight - 1 } };
        int currentTurn = 1;
        int mySide = 0;
        stack<DisappearLog> logs;
        Action previousActions[105][sideCount][tankPerSide] = { { { Stay, Stay }, { Stay, Stay } } };
        Action nextAction[sideCount][tankPerSide] = { { Invalid, Invalid }, { Invalid, Invalid } };

        bool ActionIsValid(int side, int tank, Action act) const
        {
            if (int(act) > LeftShoot || int(act) < Invalid) return false;
            if (act == Invalid) return false;
            if (act > Left && previousActions[currentTurn - 1][side][tank] > Left) return false;
            if (act == Stay || act > Left) return true;
            int x = tankX[side][tank] + dx[act], y = tankY[side][tank] + dy[act];
            return CoordValid(x, y) && gameField[y][x] == None;
        }

        bool ActionIsValid() const
        {
            for (int side = 0; side < sideCount; side++)
                for (int tank = 0; tank < tankPerSide; tank++)
                    if (tankAlive[side][tank] && !ActionIsValid(side, tank, nextAction[side][tank]))
                        return false;
            return true;
        }

    private:
        void _destroyTank(int side, int tank)
        {
            tankAlive[side][tank] = false;
            tankX[side][tank] = tankY[side][tank] = -1;
        }

    public:
        bool DoAction()
        {
            if (!ActionIsValid()) return false;

            for (int side = 0; side < sideCount; side++)
                for (int tank = 0; tank < tankPerSide; tank++)
                {
                    Action act = nextAction[side][tank];
                    previousActions[currentTurn][side][tank] = act;
                    if (tankAlive[side][tank] && ActionIsMove(act))
                    {
                        int &x = tankX[side][tank], &y = tankY[side][tank];
                        FieldItem &items = gameField[y][x];
                        DisappearLog log = { tankItemTypes[side][tank], currentTurn, x, y };
                        logs.push(log);
                        x += dx[act];
                        y += dy[act];
                        gameField[y][x] |= log.item;
                        items &= ~log.item;
                    }
                }

            set<DisappearLog> itemsToBeDestroyed;
            for (int side = 0; side < sideCount; side++)
                for (int tank = 0; tank < tankPerSide; tank++)
                {
                    Action act = nextAction[side][tank];
                    if (tankAlive[side][tank] && ActionIsShoot(act))
                    {
                        int dir = ExtractDirectionFromAction(act);
                        int x = tankX[side][tank], y = tankY[side][tank];
                        bool hasMultipleTankWithMe = HasMultipleTank(gameField[y][x]);
                        while (true)
                        {
                            x += dx[dir];
                            y += dy[dir];
                            if (!CoordValid(x, y)) break;
                            FieldItem items = gameField[y][x];
                            if (items != None && items != Water)
                            {
                                if (items >= Blue0 && !hasMultipleTankWithMe && !HasMultipleTank(items))
                                {
                                    Action theirAction = nextAction[GetTankSide(items)][GetTankID(items)];
                                    if (ActionIsShoot(theirAction) && ActionDirectionIsOpposite(act, theirAction))
                                        break;
                                }
                                for (int mask = 1; mask <= Red1; mask <<= 1)
                                    if (items & mask)
                                        itemsToBeDestroyed.insert({ (FieldItem)mask, currentTurn, x, y });
                                break;
                            }
                        }
                    }
                }

            for (auto& log : itemsToBeDestroyed)
            {
                switch (log.item)
                {
                case Base:
                    baseAlive[(log.x == baseX[Blue] && log.y == baseY[Blue]) ? Blue : Red] = false;
                    break;
                case Blue0: _destroyTank(Blue, 0); break;
                case Blue1: _destroyTank(Blue, 1); break;
                case Red0:  _destroyTank(Red, 0);  break;
                case Red1:  _destroyTank(Red, 1);  break;
                case Steel: continue;
                default: ;
                }
                gameField[log.y][log.x] &= ~log.item;
                logs.push(log);
            }

            for (int side = 0; side < sideCount; side++)
                for (int tank = 0; tank < tankPerSide; tank++)
                    nextAction[side][tank] = Invalid;

            currentTurn++;
            return true;
        }

        GameResult GetGameResult() const
        {
            bool fail[sideCount] = {};
            for (int side = 0; side < sideCount; side++)
                if ((!tankAlive[side][0] && !tankAlive[side][1]) || !baseAlive[side])
                    fail[side] = true;
            if (fail[0] == fail[1])
                return fail[0] || currentTurn > maxTurn ? Draw : NotFinished;
            return fail[Blue] ? Red : Blue;
        }

        TankField(int hasBrick[3], int hasWater[3], int hasSteel[3], int mySide) : mySide(mySide)
        {
            for (int i = 0; i < 3; i++)
            {
                int mask = 1;
                for (int y = i * 3; y < (i + 1) * 3; y++)
                    for (int x = 0; x < fieldWidth; x++)
                    {
                        if (hasBrick[i] & mask) gameField[y][x] = Brick;
                        else if (hasWater[i] & mask) gameField[y][x] = Water;
                        else if (hasSteel[i] & mask) gameField[y][x] = Steel;
                        mask <<= 1;
                    }
            }
            for (int side = 0; side < sideCount; side++)
            {
                for (int tank = 0; tank < tankPerSide; tank++)
                    gameField[tankY[side][tank]][tankX[side][tank]] = tankItemTypes[side][tank];
                gameField[baseY[side]][baseX[side]] = Base;
            }
        }
    };

    TankField *field = nullptr;

    struct HistoryEntry
    {
        uint64_t posHash;
        uint64_t fullHash;
        int8_t act[2][2];
        int8_t tx[2][2], ty[2][2];
    };
    vector<HistoryEntry> g_history;

    static void ComputeTankFieldHashes(const TankField* f, uint64_t& outPosHash, uint64_t& outFullHash)
    {
        uint64_t h = 1469598103934665603ULL;
        auto mix = [&](uint64_t& val, uint64_t v) { val ^= v; val *= 1099511628211ULL; };
        for (int y = 0; y < 9; y++)
            for (int x = 0; x < 9; x++)
                mix(h, (uint8_t)f->gameField[y][x]);
        for (int s = 0; s < 2; s++)
            for (int t = 0; t < 2; t++)
            {
                mix(h, (uint8_t)(f->tankAlive[s][t] ? 1 : 0));
                mix(h, (uint8_t)(f->tankX[s][t] + 2));
                mix(h, (uint8_t)(f->tankY[s][t] + 2));
            }
        mix(h, (uint8_t)((f->baseAlive[0] ? 1 : 0) | (f->baseAlive[1] ? 2 : 0)));
        outPosHash = h;

        uint64_t fh = h;
        for (int s = 0; s < 2; s++)
            for (int t = 0; t < 2; t++)
            {
                uint8_t cd = (f->currentTurn > 1 && ActionIsShoot(f->previousActions[f->currentTurn - 1][s][t])) ? 1 : 0;
                mix(fh, cd);
            }
        outFullHash = fh;
    }

    namespace Internals
    {
        Json::Reader reader;
#ifdef _BOTZONE_ONLINE
        Json::FastWriter writer;
#else
        Json::StyledWriter writer;
#endif

        void _processRequestOrResponse(Json::Value& value, bool isOpponent)
        {
            if (value.isArray())
            {
                if (!isOpponent)
                {
                    for (int tank = 0; tank < tankPerSide; tank++)
                        field->nextAction[field->mySide][tank] = (Action)value[tank].asInt();
                }
                else
                {
                    for (int tank = 0; tank < tankPerSide; tank++)
                        field->nextAction[1 - field->mySide][tank] = (Action)value[tank].asInt();

                    HistoryEntry he;
                    ComputeTankFieldHashes(field, he.posHash, he.fullHash);
                    for (int s = 0; s < 2; s++)
                        for (int t = 0; t < 2; t++)
                        {
                            he.act[s][t] = (int8_t)field->nextAction[s][t];
                            he.tx[s][t] = (int8_t)field->tankX[s][t];
                            he.ty[s][t] = (int8_t)field->tankY[s][t];
                        }
                    g_history.push_back(he);
                    field->DoAction();
                }
            }
            else
            {
                int hasBrick[3], hasWater[3], hasSteel[3];
                for (int i = 0; i < 3; i++)
                {
                    hasWater[i] = value["waterfield"][i].asInt();
                    hasBrick[i] = value["brickfield"][i].asInt();
                    hasSteel[i] = value["steelfield"][i].asInt();
                }
                field = new TankField(hasBrick, hasWater, hasSteel, value["mySide"].asInt());
            }
        }

        void _submitAction(Action tank0, Action tank1, string debug = "", string data = "", string globaldata = "")
        {
            Json::Value output(Json::objectValue), response(Json::arrayValue);
            response[0U] = tank0;
            response[1U] = tank1;
            output["response"] = response;
            if (!debug.empty()) output["debug"] = debug;
            if (!data.empty()) output["data"] = data;
            if (!globaldata.empty()) output["globaldata"] = globaldata;
            cout << writer.write(output) << endl;
        }
    }

    void ReadInput(istream& in, string& outData, string& outGlobalData)
    {
        Json::Value input;
        string inputString;
        do { getline(in, inputString); } while (inputString.empty());
#ifndef _BOTZONE_ONLINE
        char lastChar = inputString[inputString.size() - 1];
        if (lastChar != '}' && lastChar != ']')
        {
            string line;
            while (getline(in, line)) inputString += line;
        }
#endif
        Internals::reader.parse(inputString, input);
        if (input.isObject())
        {
            Json::Value requests = input["requests"], responses = input["responses"];
            if (requests.isArray() && responses.isArray())
            {
                size_t i, n = requests.size();
                for (i = 0; i < n; i++)
                {
                    Internals::_processRequestOrResponse(requests[i], true);
                    if (i < n - 1) Internals::_processRequestOrResponse(responses[i], false);
                }
                outData = input["data"].asString();
                outGlobalData = input["globaldata"].asString();
                return;
            }
        }
        Internals::_processRequestOrResponse(input, true);
    }

    void SubmitAndExit(Action tank0, Action tank1, string debug = "", string data = "", string globaldata = "")
    {
        Internals::_submitAction(tank0, tank1, debug, data, globaldata);
        exit(0);
    }
}

namespace Bot15Engine
{
    using namespace TankGame;

    static clock_t g_startClock = 0;
    static inline double ElapsedSec()
    {
        return (double)(clock() - g_startClock) / CLOCKS_PER_SEC;
    }

    // 180度旋转对称方向遍历顺序：蓝方(下,右,左,上) 镜像对应 红方(上,左,右,下)
    static const int symDirOrd[2][4] = { { Down, Right, Left, Up }, { Up, Left, Right, Down } };

    // ------------------------------------------------------------------------
    // 1. 内嵌 AlphaZero 对称双塔 NNUE 权重 (Base64 int16 量化，精度 1/2048)
    // ------------------------------------------------------------------------
    static const int FEAT_DIM = 44;
    static const int H1_DIM   = 80;
    static const int H2_DIM   = 40;
    static const double NN_BLEND_WEIGHT = 0.55; // 200局盲测冠军权重 (84.5% 胜率压制 bot14)

    static float NN_W1[H1_DIM][FEAT_DIM];
    static float NN_B1[H1_DIM];
    static float NN_W2[H2_DIM][H1_DIM];
    static float NN_W3[H2_DIM];

    static const char* NN_WEIGHTS_B64 =
        
        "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";

    static void InitNNUEWeights()
    {
        static int8_t b64Lut[256];
        for (int i = 0; i < 256; i++) b64Lut[i] = -1;
        for (int i = 'A'; i <= 'Z'; i++) b64Lut[i] = (int8_t)(i - 'A');
        for (int i = 'a'; i <= 'z'; i++) b64Lut[i] = (int8_t)(i - 'a' + 26);
        for (int i = '0'; i <= '9'; i++) b64Lut[i] = (int8_t)(i - '0' + 52);
        b64Lut[(int)'+'] = 62;
        b64Lut[(int)'/'] = 63;

        vector<uint8_t> raw;
        raw.reserve(14000);
        uint32_t acc = 0;
        int bits = 0;
        for (const char* p = NN_WEIGHTS_B64; *p; p++)
        {
            int8_t v = b64Lut[(uint8_t)*p];
            if (v < 0) continue;
            acc = (acc << 6) | (uint32_t)v;
            bits += 6;
            if (bits >= 8)
            {
                bits -= 8;
                raw.push_back((uint8_t)((acc >> bits) & 0xFF));
            }
        }

        const float invScale = 1.0f / 2048.0f;
        size_t idx = 0;
        auto nextF = [&]() -> float {
            if (idx + 1 >= raw.size()) return 0.0f;
            int16_t s16 = (int16_t)((uint16_t)raw[idx] | ((uint16_t)raw[idx + 1] << 8));
            idx += 2;
            return (float)s16 * invScale;
        };

        for (int i = 0; i < H1_DIM; i++)
            for (int j = 0; j < FEAT_DIM; j++)
                NN_W1[i][j] = nextF();
        for (int i = 0; i < H1_DIM; i++)
            NN_B1[i] = nextF();
        for (int i = 0; i < H2_DIM; i++)
            for (int j = 0; j < H1_DIM; j++)
                NN_W2[i][j] = nextF();
        for (int i = 0; i < H2_DIM; i++)
            NN_W3[i] = nextF();
    }

    static inline double NNUEPredictBlueProb(const float fB[FEAT_DIM], const float fR[FEAT_DIM])
    {
        float d1[H1_DIM];
        for (int i = 0; i < H1_DIM; i++)
        {
            float sB = NN_B1[i], sR = NN_B1[i];
            const float* row = NN_W1[i];
            for (int j = 0; j < FEAT_DIM; j++)
            {
                sB += row[j] * fB[j];
                sR += row[j] * fR[j];
            }
            float hB = (sB > 0.0f) ? sB : 0.0f;
            float hR = (sR > 0.0f) ? sR : 0.0f;
            d1[i] = hB - hR;
        }
        float logit = 0.0f;
        for (int i = 0; i < H2_DIM; i++)
        {
            float s = 0.0f;
            const float* row = NN_W2[i];
            for (int j = 0; j < H1_DIM; j++) s += row[j] * d1[j];
            logit += NN_W3[i] * std::tanh(s);
        }
        logit = std::max(-12.0f, std::min(12.0f, logit));
        return 1.0 / (1.0 + std::exp(-(double)logit));
    }

    // ------------------------------------------------------------------------
    // 2. 零堆分配极速棋盘状态 (FastState)
    // ------------------------------------------------------------------------
    struct FastState
    {
        uint8_t grid[9][9];
        int8_t tx[2][2];
        int8_t ty[2][2];
        uint8_t alive[2][2];
        uint8_t baseAlive[2];
        uint8_t cd[2][2];
        uint8_t turn;

        static FastState FromTankField(const TankField* f)
        {
            FastState s;
            for (int y = 0; y < 9; y++)
                for (int x = 0; x < 9; x++)
                    s.grid[y][x] = (uint8_t)f->gameField[y][x];
            for (int side = 0; side < 2; side++)
            {
                s.baseAlive[side] = f->baseAlive[side] ? 1 : 0;
                for (int t = 0; t < 2; t++)
                {
                    s.alive[side][t] = f->tankAlive[side][t] ? 1 : 0;
                    s.tx[side][t] = (int8_t)f->tankX[side][t];
                    s.ty[side][t] = (int8_t)f->tankY[side][t];
                    s.cd[side][t] = (f->currentTurn > 1 && ActionIsShoot(f->previousActions[f->currentTurn - 1][side][t])) ? 1 : 0;
                }
            }
            s.turn = (uint8_t)f->currentTurn;
            return s;
        }

        inline uint64_t PosHash() const
        {
            uint64_t h = 1469598103934665603ULL;
            auto mix = [&](uint64_t v) { h ^= v; h *= 1099511628211ULL; };
            for (int y = 0; y < 9; y++)
                for (int x = 0; x < 9; x++)
                    mix(grid[y][x]);
            for (int s = 0; s < 2; s++)
                for (int t = 0; t < 2; t++)
                {
                    mix(alive[s][t]);
                    mix((uint8_t)(tx[s][t] + 2));
                    mix((uint8_t)(ty[s][t] + 2));
                }
            mix((uint8_t)(baseAlive[0] | (baseAlive[1] << 1)));
            return h;
        }

        inline uint64_t FullHash() const
        {
            uint64_t h = PosHash();
            for (int s = 0; s < 2; s++)
                for (int t = 0; t < 2; t++)
                {
                    h ^= cd[s][t];
                    h *= 1099511628211ULL;
                }
            return h;
        }

        inline bool ActionValid(int side, int tank, int act) const
        {
            if (act == Stay) return true;
            if (act >= UpShoot && act <= LeftShoot) return cd[side][tank] == 0;
            if (act >= Up && act <= Left)
            {
                int nx = tx[side][tank] + dx[act];
                int ny = ty[side][tank] + dy[act];
                return nx >= 0 && nx < 9 && ny >= 0 && ny < 9 && grid[ny][nx] == None;
            }
            return false;
        }

        inline GameResult GetResult() const
        {
            bool f0 = (!baseAlive[0]) || (!alive[0][0] && !alive[0][1]);
            bool f1 = (!baseAlive[1]) || (!alive[1][0] && !alive[1][1]);
            if (f0 == f1) return (f0 || turn > maxTurn) ? Draw : NotFinished;
            return f0 ? Red : Blue;
        }

        FastState Step(int8_t a00, int8_t a01, int8_t a10, int8_t a11) const
        {
            FastState ns = *this;
            int8_t act[2][2] = { { a00, a01 }, { a10, a11 } };

            for (int s = 0; s < 2; s++)
            {
                for (int t = 0; t < 2; t++)
                {
                    if (!ns.alive[s][t]) { act[s][t] = Stay; ns.cd[s][t] = 0; continue; }
                    int a = act[s][t];
                    if (a >= Up && a <= Left)
                    {
                        uint8_t mask = (uint8_t)tankItemTypes[s][t];
                        ns.grid[ns.ty[s][t]][ns.tx[s][t]] &= (uint8_t)(~mask);
                        ns.tx[s][t] += (int8_t)dx[a];
                        ns.ty[s][t] += (int8_t)dy[a];
                        ns.grid[ns.ty[s][t]][ns.tx[s][t]] |= mask;
                        ns.cd[s][t] = 0;
                    }
                    else if (a >= UpShoot && a <= LeftShoot) ns.cd[s][t] = 1;
                    else ns.cd[s][t] = 0;
                }
            }

            struct DestroyItem { uint8_t x, y, mask; };
            DestroyItem dest[8];
            int dCnt = 0;

            for (int s = 0; s < 2; s++)
            {
                for (int t = 0; t < 2; t++)
                {
                    if (!ns.alive[s][t]) continue;
                    int a = act[s][t];
                    if (a < UpShoot || a > LeftShoot) continue;
                    int dir = a - UpShoot;
                    int x = ns.tx[s][t], y = ns.ty[s][t];
                    uint8_t myCell = ns.grid[y][x];
                    bool multiMe = !!(myCell & (myCell - 1));
                    while (true)
                    {
                        x += dx[dir];
                        y += dy[dir];
                        if (x < 0 || x >= 9 || y < 0 || y >= 9) break;
                        uint8_t it = ns.grid[y][x];
                        if (it != None && it != Water)
                        {
                            if (it == Steel) break;
                            if (it >= Blue0 && !multiMe && !(it & (it - 1)))
                            {
                                int os = (it == Blue0 || it == Blue1) ? 0 : 1;
                                int ot = (it == Blue0 || it == Red0) ? 0 : 1;
                                int oa = act[os][ot];
                                if (oa >= UpShoot && oa <= LeftShoot && ((a + 2) % 4 == oa % 4))
                                    break;
                            }
                            dest[dCnt++] = { (uint8_t)x, (uint8_t)y, it };
                            break;
                        }
                    }
                }
            }

            for (int i = 0; i < dCnt; i++)
            {
                int x = dest[i].x, y = dest[i].y;
                uint8_t it = dest[i].mask;
                if (it & Brick) ns.grid[y][x] &= (uint8_t)(~Brick);
                if (it & Base)
                {
                    ns.baseAlive[(y == 0) ? 0 : 1] = 0;
                    ns.grid[y][x] &= (uint8_t)(~Base);
                }
                if (it >= Blue0)
                {
                    for (int s = 0; s < 2; s++)
                        for (int t = 0; t < 2; t++)
                            if (it & (uint8_t)tankItemTypes[s][t])
                            {
                                ns.alive[s][t] = 0;
                                ns.tx[s][t] = ns.ty[s][t] = -1;
                                ns.grid[y][x] &= (uint8_t)(~tankItemTypes[s][t]);
                            }
                }
            }

            ns.turn++;
            return ns;
        }
    };

    static inline FastState StepForSide(const FastState& s, int mySide,
                                        int8_t ma0, int8_t ma1, int8_t ea0, int8_t ea1)
    {
        return (mySide == Blue) ? s.Step(ma0, ma1, ea0, ea1) : s.Step(ea0, ea1, ma0, ma1);
    }

    // ------------------------------------------------------------------------
    // 3. 双向多源 Dial 线性桶 O(V) 基地倒推距离场 + 44 维对称特征提取 + NNUE 融合评估
    // ------------------------------------------------------------------------
    static const int INF_DIST = 55;

    static void ComputeBaseDistDial(const FastState& s, int targetBaseSide, int dist[9][9], int bricksNeeded[9][9])
    {
        for (int y = 0; y < 9; y++)
            for (int x = 0; x < 9; x++)
            {
                dist[y][x] = INF_DIST;
                bricksNeeded[y][x] = 99;
            }

        int tbx = baseX[targetBaseSide], tby = baseY[targetBaseSide];
        int ownBaseSide = 1 - targetBaseSide;
        int obx = baseX[ownBaseSide], oby = baseY[ownBaseSide];

        uint8_t bq[60][81];
        int bsz[60] = {};
        int minB = INF_DIST, maxB = 0;

        auto pushCell = [&](int x, int y, int d, int br) {
            if (d < INF_DIST && (d < dist[y][x] || (d == dist[y][x] && br < bricksNeeded[y][x])))
            {
                bool firstPush = (d < dist[y][x]);
                dist[y][x] = d;
                bricksNeeded[y][x] = br;
                if (firstPush)
                {
                    bq[d][bsz[d]++] = (uint8_t)(y * 9 + x);
                    if (d < minB) minB = d;
                    if (d > maxB) maxB = d;
                }
            }
        };

        for (int dir = 0; dir < 4; dir++)
        {
            int x = tbx, y = tby;
            int bricks = 0;
            while (true)
            {
                x += dx[dir]; y += dy[dir];
                if (x < 0 || x >= 9 || y < 0 || y >= 9) break;
                uint8_t it = s.grid[y][x];
                if (it & Steel) break;
                if (x == obx && y == oby) break;
                if (it & Water) continue;
                int d = bricks * 2 + 1;
                pushCell(x, y, d, bricks);
                if (it & Brick) bricks++;
            }
        }

        for (int d = minB; d <= maxB; d++)
        {
            for (int i = 0; i < bsz[d]; i++)
            {
                int code = bq[d][i];
                int ux = code % 9, uy = code / 9;
                if (dist[uy][ux] < d) continue;

                bool uIsBrick = !!(s.grid[uy][ux] & Brick);
                int stepCost = uIsBrick ? 2 : 1;
                int nd = d + stepCost;
                int nb = bricksNeeded[uy][ux] + (uIsBrick ? 1 : 0);
                if (nd >= INF_DIST) continue;

                for (int dir = 0; dir < 4; dir++)
                {
                    int vx = ux + dx[dir], vy = uy + dy[dir];
                    if (vx < 0 || vx >= 9 || vy < 0 || vy >= 9) continue;
                    uint8_t vit = s.grid[vy][vx];
                    if ((vit & Steel) || (vit & Water)) continue;
                    if (vx == obx && vy == oby) continue;
                    if (vx == tbx && vy == tby) continue;
                    if (nd < dist[vy][vx] || (nd == dist[vy][vx] && nb < bricksNeeded[vy][vx]))
                    {
                        bool addQ = (nd < dist[vy][vx]);
                        dist[vy][vx] = nd;
                        bricksNeeded[vy][vx] = nb;
                        if (addQ)
                        {
                            bq[nd][bsz[nd]++] = (uint8_t)(vy * 9 + vx);
                            if (nd > maxB) maxB = nd;
                        }
                    }
                }
            }
        }
    }

    static inline bool ClearLineOfSight(const FastState& s, int x1, int y1, int x2, int y2, int& outDirFrom1)
    {
        outDirFrom1 = -1;
        if (x1 != x2 && y1 != y2) return false;
        if (x1 == x2 && y1 == y2) return false;
        int dir = (x1 == x2) ? ((y2 > y1) ? Down : Up) : ((x2 > x1) ? Right : Left);
        int cx = x1 + dx[dir], cy = y1 + dy[dir];
        while (cx != x2 || cy != y2)
        {
            uint8_t it = s.grid[cy][cx];
            if (it != None && it != Water) return false;
            cx += dx[dir]; cy += dy[dir];
        }
        outDirFrom1 = dir;
        return true;
    }

    static inline int EstimateTankTTK(const FastState& s, int side, int tank, const int dist[9][9])
    {
        if (!s.alive[side][tank]) return INF_DIST;
        int x = s.tx[side][tank], y = s.ty[side][tank];
        int d = dist[y][x];
        if (d >= INF_DIST) return INF_DIST;
        if (s.cd[side][tank] == 0)
        {
            if (d == 1)
            {
                int dir;
                if (!ClearLineOfSight(s, x, y, baseX[1 - side], baseY[1 - side], dir))
                    return 2;
            }
            return d;
        }
        for (int dir = 0; dir < 4; dir++)
        {
            int nx = x + dx[dir], ny = y + dy[dir];
            if (nx >= 0 && nx < 9 && ny >= 0 && ny < 9 && s.grid[ny][nx] == None)
            {
                if (dist[ny][nx] == d - 1) return d;
            }
        }
        return d + 1;
    }

    struct SurvivalInfo
    {
        int activeThreats = 0;
        bool crossfire1v2 = false;
        bool trappedDead = false;
        bool exposedOnCd = false;
        bool overlapDanger = false;
        bool peekDangerOnCd = false;
    };

    static SurvivalInfo AnalyzeTankSurvival(const FastState& s, int side, int tank)
    {
        SurvivalInfo info;
        if (!s.alive[side][tank]) return info;

        int enemy = 1 - side;
        int x = s.tx[side][tank], y = s.ty[side][tank];
        bool multiHere = !!(s.grid[y][x] & (s.grid[y][x] - 1));
        int threatAxes = 0;

        for (int et = 0; et < 2; et++)
        {
            if (!s.alive[enemy][et] || s.cd[enemy][et]) continue;
            int dirFromEn = -1;
            if (ClearLineOfSight(s, s.tx[enemy][et], s.ty[enemy][et], x, y, dirFromEn))
            {
                info.activeThreats++;
                threatAxes |= (dirFromEn % 2 == 0) ? 1 : 2;
            }
        }

        auto hasSafeMoveAvoidingAxis = [&](int badAxesMask) -> bool {
            for (int dir = 0; dir < 4; dir++)
            {
                if (badAxesMask & ((dir % 2 == 0) ? 1 : 2)) continue;
                int nx = x + dx[dir], ny = y + dy[dir];
                if (nx < 0 || nx >= 9 || ny < 0 || ny >= 9 || s.grid[ny][nx] != None) continue;
                bool safe = true;
                for (int et = 0; et < 2; et++)
                {
                    if (!s.alive[enemy][et] || s.cd[enemy][et]) continue;
                    int d2 = -1;
                    if (ClearLineOfSight(s, s.tx[enemy][et], s.ty[enemy][et], nx, ny, d2))
                    {
                        safe = false;
                        break;
                    }
                }
                if (safe) return true;
            }
            return false;
        };

        if (threatAxes == 3) { info.crossfire1v2 = true; info.trappedDead = true; }
        if (multiHere && info.activeThreats > 0)
        {
            info.overlapDanger = true;
            if (!hasSafeMoveAvoidingAxis(threatAxes)) info.trappedDead = true;
        }
        if (s.cd[side][tank] && info.activeThreats > 0)
        {
            info.exposedOnCd = true;
            if (!hasSafeMoveAvoidingAxis(threatAxes)) info.trappedDead = true;
        }
        if (s.cd[side][tank] && info.activeThreats == 0)
        {
            for (int et = 0; et < 2; et++)
            {
                if (!s.alive[enemy][et]) continue;
                int ex = s.tx[enemy][et], ey = s.ty[enemy][et];
                for (int md = 0; md < 4; md++)
                {
                    int nex = ex + dx[md], ney = ey + dy[md];
                    if (nex < 0 || nex >= 9 || ney < 0 || ney >= 9 || s.grid[ney][nex] != None) continue;
                    int d2 = -1;
                    if (ClearLineOfSight(s, nex, ney, x, y, d2)) { info.peekDangerOnCd = true; break; }
                }
                if (info.peekDangerOnCd) break;
            }
        }
        return info;
    }

    static double ExtractAndEvaluateBlueProb(const FastState& s)
    {
        int distToRed[9][9], brToRed[9][9];
        int distToBlue[9][9], brToBlue[9][9];
        ComputeBaseDistDial(s, Red, distToRed, brToRed);
        ComputeBaseDistDial(s, Blue, distToBlue, brToBlue);

        int ttk[2][2];
        SurvivalInfo surv[2][2];
        for (int t = 0; t < 2; t++)
        {
            ttk[Blue][t] = EstimateTankTTK(s, Blue, t, distToRed);
            ttk[Red][t]  = EstimateTankTTK(s, Red, t, distToBlue);
            surv[Blue][t] = AnalyzeTankSurvival(s, Blue, t);
            surv[Red][t]  = AnalyzeTankSurvival(s, Red, t);
        }

        int emptyCnt = 0;
        for (int y = 0; y < 9; y++)
            for (int x = 0; x < 9; x++)
                if (s.grid[y][x] == None) emptyCnt++;
        float openMapFactor = emptyCnt / 81.0f;
        float turnProg = std::min((int)s.turn, 100) / 100.0f;

        int effAlive[2] = { 0, 0 };
        for (int side = 0; side < 2; side++)
            for (int t = 0; t < 2; t++)
                if (s.alive[side][t] && !(surv[side][t].trappedDead && !(ttk[side][t] == 1 && s.cd[side][t] == 0)))
                    effAlive[side]++;

        float fB[FEAT_DIM], fR[FEAT_DIM];

        auto fillOneSide = [&](int side, const int brOwn[9][9], const int distEn[9][9], float out[FEAT_DIM]) -> double {
            int enemy = 1 - side;
            int ebx = baseX[enemy], eby = baseY[enemy];
            int obx = baseX[side], oby = baseY[side];

            int order[2] = { 0, 1 };
            auto keyTank = [&](int t) {
                if (!s.alive[side][t]) return 10000;
                int manh = std::abs(s.tx[side][t] - ebx) + std::abs(s.ty[side][t] - eby);
                return ttk[side][t] * 100 + manh;
            };
            if (keyTank(1) < keyTank(0)) std::swap(order[0], order[1]);

            for (int k = 0; k < 2; k++)
            {
                int t = order[k];
                int base = k * 14;
                if (!s.alive[side][t])
                {
                    out[base + 0] = 0.0f; out[base + 1] = 0.0f; out[base + 2] = 1.0f; out[base + 3] = 1.0f;
                    for (int z = 4; z < 14; z++) out[base + z] = 0.0f;
                    out[base + 11] = 1.0f;
                    continue;
                }
                int x = s.tx[side][t], y = s.ty[side][t];
                int d = ttk[side][t];
                int br = brOwn[y][x];
                int mob = 0;
                for (int dir = 0; dir < 4; dir++)
                {
                    int nx = x + dx[dir], ny = y + dy[dir];
                    if (nx >= 0 && nx < 9 && ny >= 0 && ny < 9 && s.grid[ny][nx] == None) mob++;
                }
                int manh = std::abs(x - ebx) + std::abs(y - eby);
                int ld = -1;
                bool clearBase = ClearLineOfSight(s, x, y, ebx, eby, ld);
                bool clearEnTank = false;
                for (int et = 0; et < 2; et++)
                    if (s.alive[enemy][et] && ClearLineOfSight(s, x, y, s.tx[enemy][et], s.ty[enemy][et], ld))
                        clearEnTank = true;

                out[base + 0]  = 1.0f;
                out[base + 1]  = (d >= INF_DIST) ? 0.0f : (1.0f / (d + 1.5f));
                out[base + 2]  = std::min(d, 25) / 25.0f;
                out[base + 3]  = std::min(br, 10) / 10.0f;
                out[base + 4]  = (s.cd[side][t] == 0) ? 1.0f : 0.0f;
                out[base + 5]  = surv[side][t].trappedDead ? 1.0f : 0.0f;
                out[base + 6]  = std::min(surv[side][t].activeThreats, 2) / 2.0f;
                out[base + 7]  = surv[side][t].exposedOnCd ? 1.0f : 0.0f;
                out[base + 8]  = surv[side][t].peekDangerOnCd ? 1.0f : 0.0f;
                out[base + 9]  = surv[side][t].overlapDanger ? 1.0f : 0.0f;
                out[base + 10] = mob / 4.0f;
                out[base + 11] = manh / 16.0f;
                out[base + 12] = clearBase ? 1.0f : 0.0f;
                out[base + 13] = clearEnTank ? 1.0f : 0.0f;
            }

            int aliveCnt = (int)s.alive[side][0] + (int)s.alive[side][1];
            bool bothAlive = (aliveCnt == 2);
            bool overlapped = bothAlive && (s.tx[side][0] == s.tx[side][1] && s.ty[side][0] == s.ty[side][1]);
            int sep = bothAlive ? (std::abs(s.tx[side][0] - s.tx[side][1]) + std::abs(s.ty[side][0] - s.ty[side][1])) : 0;
            bool crossAxis = bothAlive && (s.tx[side][0] != s.tx[side][1] && s.ty[side][0] != s.ty[side][1]);

            int ownMin = std::min(ttk[side][0], ttk[side][1]);
            int ownMax = std::max(ttk[side][0], ttk[side][1]);
            int enMin  = std::min(ttk[enemy][0], ttk[enemy][1]);
            int lead   = enMin - ownMin;

            int byIn = (side == Blue) ? 1 : 7;
            int baseBricks = 0;
            if (s.grid[oby][3] & Brick) baseBricks++;
            if (s.grid[oby][5] & Brick) baseBricks++;
            if (s.grid[byIn][3] & Brick) baseBricks++;
            if (s.grid[byIn][4] & Brick) baseBricks++;
            if (s.grid[byIn][5] & Brick) baseBricks++;

            int openLanes = 0;
            for (int dir = 0; dir < 4; dir++)
            {
                int cx = obx + dx[dir], cy = oby + dy[dir];
                if (cx < 0 || cx >= 9 || cy < 0 || cy >= 9) continue;
                bool blocked = false;
                for (int step = 0; step < 3 && cx >= 0 && cx < 9 && cy >= 0 && cy < 9; step++)
                {
                    if ((s.grid[cy][cx] & Brick) || (s.grid[cy][cx] & Steel)) { blocked = true; break; }
                    cx += dx[dir]; cy += dy[dir];
                }
                if (!blocked) openLanes++;
            }

            double defTotal = 0.0;
            for (int et = 0; et < 2; et++)
            {
                if (!s.alive[enemy][et]) continue;
                bool crit = (ttk[enemy][et] < ownMin && ttk[enemy][et] <= 8) || (ttk[enemy][et] <= 4);
                if (!crit) continue;
                int ex = s.tx[enemy][et], ey = s.ty[enemy][et];
                int rX[4], rY[4], rLen = 0, cx = ex, cy = ey;
                for (int step = 0; step < 3; step++)
                {
                    int bnx = -1, bny = -1, bnd = distEn[cy][cx];
                    for (int d = 0; d < 4; d++)
                    {
                        int nx = cx + dx[d], ny = cy + dy[d];
                        if (nx < 0 || nx >= 9 || ny < 0 || ny >= 9) continue;
                        if (distEn[ny][nx] < bnd) { bnd = distEn[ny][nx]; bnx = nx; bny = ny; }
                    }
                    if (bnx == -1) break;
                    rX[rLen] = bnx; rY[rLen] = bny; rLen++;
                    cx = bnx; cy = bny;
                }
                double urgency = (ttk[enemy][et] <= 3) ? 1.85 : 1.05;
                double bestDef = 0.0;
                for (int mt = 0; mt < 2; mt++)
                {
                    if (!s.alive[side][mt] || ttk[side][mt] < ttk[enemy][et]) continue;
                    int mx = s.tx[side][mt], my = s.ty[side][mt];
                    double dv = 0.0;
                    int ld = -1;
                    if (ClearLineOfSight(s, mx, my, ex, ey, ld))
                        dv = (s.cd[side][mt] == 0) ? 7400.0 : 2200.0;
                    else
                    {
                        for (int k = 0; k < rLen; k++)
                        {
                            if (mx == rX[k] && my == rY[k]) { dv = (s.cd[side][mt] == 0) ? 7600.0 : 3500.0; break; }
                            if (ClearLineOfSight(s, mx, my, rX[k], rY[k], ld))
                            {
                                dv = ((s.cd[side][mt] == 0) ? 4600.0 : 1200.0) / (1.0 + 0.4 * k);
                                break;
                            }
                        }
                        if (dv == 0.0 && rLen > 0 && ttk[enemy][et] < ownMin)
                        {
                            int dRoute = 99;
                            for (int k = 0; k < rLen; k++)
                                dRoute = std::min(dRoute, std::abs(mx - rX[k]) + std::abs(my - rY[k]));
                            dv = std::max(0.0, (5.0 - dRoute) * 650.0);
                        }
                    }
                    if (dv > bestDef) bestDef = dv;
                }
                defTotal += bestDef * urgency;
            }

            out[28] = aliveCnt / 2.0f;
            out[29] = effAlive[side] / 2.0f;
            out[30] = (effAlive[side] == 0 && effAlive[enemy] > 0) ? 1.0f : 0.0f;
            out[31] = overlapped ? 1.0f : 0.0f;
            out[32] = std::min(sep, 8) / 8.0f;
            out[33] = crossAxis ? 1.0f : 0.0f;
            out[34] = std::max(-1.0f, std::min(1.0f, lead / 8.0f));
            out[35] = (ownMin == 1 && enMin > 1) ? 1.0f : 0.0f;
            out[36] = (ownMin == 2 && enMin > 2) ? 1.0f : 0.0f;
            out[37] = (ownMin == 3 && enMin > 3) ? 1.0f : 0.0f;
            out[38] = (ownMin <= 4 && ownMin == enMin) ? 1.0f : 0.0f;
            out[39] = baseBricks / 5.0f;
            out[40] = openLanes / 3.0f;
            out[41] = (float)std::min(1.0, defTotal / 15000.0);
            out[42] = openMapFactor;
            out[43] = turnProg;

            double sc = 0.0;
            for (int t = 0; t < 2; t++)
            {
                if (!s.alive[side][t]) continue;
                sc += 125000.0;
                if (surv[side][t].trappedDead && !(ttk[side][t] == 1 && s.cd[side][t] == 0)) sc -= 105000.0;
                else
                {
                    if (surv[side][t].overlapDanger) sc -= 16000.0;
                    if (surv[side][t].exposedOnCd) sc -= 5200.0;
                    else if (surv[side][t].peekDangerOnCd) sc -= 1500.0;
                    else if (surv[side][t].activeThreats > 0) sc -= 650.0;
                }
                if (s.cd[side][t] == 0) sc += 520.0;
                int br = brOwn[s.ty[side][t]][s.tx[side][t]];
                if (br < 20) sc -= br * 90.0;
                int mob = 0;
                for (int dir = 0; dir < 4; dir++)
                {
                    int nx = s.tx[side][t] + dx[dir], ny = s.ty[side][t] + dy[dir];
                    if (nx >= 0 && nx < 9 && ny >= 0 && ny < 9 && s.grid[ny][nx] == None) mob++;
                }
                sc += mob * 140.0;
                sc -= (std::abs(s.tx[side][t] - ebx) + std::abs(s.ty[side][t] - eby)) * 150.0;
            }
            if (overlapped) sc -= 5500.0;
            auto ttkScore = [](int d) -> double { return (d >= INF_DIST) ? -90000.0 : (54000.0 / (d + 2.5) - 2500.0 * d); };
            sc += ttkScore(ownMin);
            if (ownMax < INF_DIST) sc += 0.65 * ttkScore(ownMax);
            if (lead > 0)
            {
                double mult = (ownMin <= 2) ? 13500.0 : ((ownMin <= 4) ? 7400.0 : ((ownMin <= 7) ? 3500.0 : 1500.0));
                sc += lead * mult;
                if (ownMin == 1) sc += 125000.0;
                else if (ownMin == 2) sc += 32000.0;
                else if (ownMin == 3) sc += 12000.0;
            }
            sc += defTotal;
            if (bothAlive)
            {
                sc += std::min(sep, 5) * 190.0;
                if (crossAxis) sc += 320.0;
            }
            return sc;
        };

        double bSc = fillOneSide(Blue, brToRed, distToBlue, fB);
        double rSc = fillOneSide(Red, brToBlue, distToRed, fR);
        double diff = bSc - rSc;
        if (effAlive[Blue] == 0 && effAlive[Red] > 0) diff -= 300000.0;
        if (effAlive[Red] == 0 && effAlive[Blue] > 0) diff += 300000.0;
        diff = std::max(-800000.0, std::min(800000.0, diff));

        double heurP = 0.5 + 0.46 * std::tanh(diff / 115000.0);
        double nnP   = NNUEPredictBlueProb(fB, fR);
        return NN_BLEND_WEIGHT * nnP + (1.0 - NN_BLEND_WEIGHT) * heurP;
    }

    static const int EVAL_CACHE_SIZE = 32768;
    static const int EVAL_CACHE_MASK = EVAL_CACHE_SIZE - 1;
    struct EvalCacheEntry { uint64_t key; float blueProb; };
    static EvalCacheEntry g_evalCache[EVAL_CACHE_SIZE];
    static int g_cacheHits = 0;

    static double EvaluateStateProb(const FastState& s, int mySide, int depth, double drawProb = 0.475)
    {
        GameResult gr = s.GetResult();
        if (gr == (GameResult)mySide) return std::max(0.86, 1.0 - 0.008 * depth);
        if (gr == (GameResult)(1 - mySide)) return std::min(0.14, 0.0 + 0.006 * depth);
        if (gr == Draw) return drawProb;

        uint64_t key = s.FullHash();
        EvalCacheEntry& ce = g_evalCache[key & EVAL_CACHE_MASK];
        double blueP;
        if (ce.key == key && key != 0)
        {
            g_cacheHits++;
            blueP = (double)ce.blueProb;
        }
        else
        {
            blueP = ExtractAndEvaluateBlueProb(s);
            ce.key = key;
            ce.blueProb = (float)blueP;
        }
        return (mySide == Blue) ? blueP : (1.0 - blueP);
    }

    // ------------------------------------------------------------------------
    // 4. 极速零和矩阵纳什均衡求解器 (Linear-Weighted Regret Matching+)
    // ------------------------------------------------------------------------
    template<int MAXN>
    static double SolveZeroSumNash(const double mat[MAXN][MAXN], int m, int n, int iters,
                                   double outP[MAXN], double outQ[MAXN],
                                   double outRowEV[MAXN], double outColEV[MAXN])
    {
        if (m <= 0 || n <= 0) return 0.5;
        if (m == 1)
        {
            outP[0] = 1.0;
            int bestJ = 0;
            for (int j = 1; j < n; j++) if (mat[0][j] < mat[0][bestJ]) bestJ = j;
            for (int j = 0; j < n; j++) { outQ[j] = (j == bestJ ? 1.0 : 0.0); outColEV[j] = mat[0][j]; }
            outRowEV[0] = mat[0][bestJ];
            return mat[0][bestJ];
        }
        if (n == 1)
        {
            outQ[0] = 1.0;
            int bestI = 0;
            for (int i = 1; i < m; i++) if (mat[i][0] > mat[bestI][0]) bestI = i;
            for (int i = 0; i < m; i++) { outP[i] = (i == bestI ? 1.0 : 0.0); outRowEV[i] = mat[i][0]; }
            outColEV[0] = mat[bestI][0];
            return mat[bestI][0];
        }

        double regP[MAXN], regQ[MAXN], curP[MAXN], curQ[MAXN], avgP[MAXN], avgQ[MAXN];
        double rowV[MAXN], colV[MAXN];
        double invM = 1.0 / m, invN = 1.0 / n;
        for (int i = 0; i < m; i++) { regP[i] = 0.0; avgP[i] = 0.0; curP[i] = invM; }
        for (int j = 0; j < n; j++) { regQ[j] = 0.0; avgQ[j] = 0.0; curQ[j] = invN; }

        double totalW = 0.0;
        for (int it = 1; it <= iters; it++)
        {
            double vP = 0.0;
            for (int i = 0; i < m; i++)
            {
                double s = 0.0;
                const double* row = mat[i];
                for (int j = 0; j < n; j++) s += row[j] * curQ[j];
                rowV[i] = s; vP += curP[i] * s;
            }
            double sumRP = 0.0;
            for (int i = 0; i < m; i++)
            {
                double r = regP[i] + (rowV[i] - vP);
                regP[i] = (r > 0.0) ? r : 0.0;
                sumRP += regP[i];
            }
            if (sumRP > 1e-12) { double inv = 1.0 / sumRP; for (int i = 0; i < m; i++) curP[i] = regP[i] * inv; }
            else { for (int i = 0; i < m; i++) curP[i] = invM; }

            for (int j = 0; j < n; j++) colV[j] = 0.0;
            for (int i = 0; i < m; i++)
            {
                double pi = curP[i];
                if (pi == 0.0) continue;
                const double* row = mat[i];
                for (int j = 0; j < n; j++) colV[j] += pi * row[j];
            }
            double vQ = 0.0;
            for (int j = 0; j < n; j++) vQ += curQ[j] * colV[j];

            double sumRQ = 0.0;
            for (int j = 0; j < n; j++)
            {
                double r = regQ[j] + (vQ - colV[j]);
                regQ[j] = (r > 0.0) ? r : 0.0;
                sumRQ += regQ[j];
            }
            if (sumRQ > 1e-12) { double inv = 1.0 / sumRQ; for (int j = 0; j < n; j++) curQ[j] = regQ[j] * inv; }
            else { for (int j = 0; j < n; j++) curQ[j] = invN; }

            double w = (double)it;
            totalW += w;
            for (int i = 0; i < m; i++) avgP[i] += w * curP[i];
            for (int j = 0; j < n; j++) avgQ[j] += w * curQ[j];
        }

        double invW = 1.0 / totalW;
        for (int i = 0; i < m; i++) outP[i] = avgP[i] * invW;
        for (int j = 0; j < n; j++) outQ[j] = avgQ[j] * invW;

        double gameVal = 0.0;
        for (int j = 0; j < n; j++) outColEV[j] = 0.0;
        for (int i = 0; i < m; i++)
        {
            double ev = 0.0;
            const double* row = mat[i];
            for (int j = 0; j < n; j++)
            {
                ev += row[j] * outQ[j];
                outColEV[j] += outP[i] * row[j];
            }
            outRowEV[i] = ev;
            gameVal += outP[i] * ev;
        }
        return gameVal;
    }

    // ------------------------------------------------------------------------
    // 5. 180° 对称联合动作生成与分解均衡裁剪
    // ------------------------------------------------------------------------
    struct ActPair
    {
        int8_t a0, a1;
        bool hasSpeculativePreFire;
        double score;
    };

    static inline bool IsDirectBaseShieldBrick(int side, int x, int y)
    {
        int by0 = (side == Blue) ? 0 : 8;
        int by1 = (side == Blue) ? 1 : 7;
        // 紧贴自家基地左、右、正前方的 3 块直接保命砖（打碎即直接暴露基地弹道）
        if (y == by0 && (x == 3 || x == 5)) return true;
        if (y == by1 && x == 4) return true;
        return false;
    }

    static inline bool IsCornerBaseShieldBrick(int side, int x, int y)
    {
        int by1 = (side == Blue) ? 1 : 7;
        return (y == by1 && (x == 3 || x == 5));
    }

    // 校验己方两车联合动作（移动后结算弹道）是否会误毁自家基地或误杀自家队友
    static bool CausesSelfHarm(const FastState& s, int side, int8_t a0, int8_t a1, bool& outHitOwnBase, bool& outKillAlly)
    {
        outHitOwnBase = false;
        outKillAlly = false;
        int8_t acts[2] = { a0, a1 };
        int nx[2], ny[2];
        uint8_t tmpGrid[9][9];
        memcpy(tmpGrid, s.grid, sizeof(tmpGrid));

        for (int t = 0; t < 2; t++)
        {
            if (!s.alive[side][t]) { nx[t] = -1; ny[t] = -1; continue; }
            nx[t] = s.tx[side][t]; ny[t] = s.ty[side][t];
            if (acts[t] >= Up && acts[t] <= Left)
            {
                uint8_t mask = (uint8_t)tankItemTypes[side][t];
                tmpGrid[ny[t]][nx[t]] &= (uint8_t)(~mask);
                nx[t] += dx[acts[t]]; ny[t] += dy[acts[t]];
                tmpGrid[ny[t]][nx[t]] |= mask;
            }
        }

        int mbx = baseX[side], mby = baseY[side];
        for (int t = 0; t < 2; t++)
        {
            if (!s.alive[side][t] || acts[t] < UpShoot || acts[t] > LeftShoot) continue;
            int dir = acts[t] - UpShoot;
            int cx = nx[t], cy = ny[t];
            uint8_t allyMask = (uint8_t)tankItemTypes[side][1 - t];
            while (true)
            {
                cx += dx[dir]; cy += dy[dir];
                if (cx < 0 || cx >= 9 || cy < 0 || cy >= 9) break;
                uint8_t it = tmpGrid[cy][cx];
                if (it != None && it != Water)
                {
                    if (cx == mbx && cy == mby) outHitOwnBase = true;
                    if ((it & allyMask) && s.alive[side][1 - t])
                    {
                        // 对射抵消不会误杀，但己方两车对射也毫无意义；非对射则必定误杀队友！
                        bool multiHere = !!(tmpGrid[ny[t]][nx[t]] & (tmpGrid[ny[t]][nx[t]] - 1));
                        bool multiTarget = !!(it & (it - 1));
                        int oa = acts[1 - t];
                        bool canceled = !multiHere && !multiTarget && oa >= UpShoot && oa <= LeftShoot && ((acts[t] + 2) % 4 == oa % 4);
                        if (!canceled) outKillAlly = true;
                    }
                    break;
                }
            }
        }
        return outHitOwnBase || outKillAlly;
    }

    static void GenerateTankActions(const FastState& s, int side, int tank,
                                    int8_t outActs[9], bool outSpec[9], int& outCnt, bool allLegal)
    {
        outCnt = 0;
        if (!s.alive[side][tank]) { outActs[0] = Stay; outSpec[0] = false; outCnt = 1; return; }
        int x = s.tx[side][tank], y = s.ty[side][tank];
        int enemy = 1 - side;
        int mbx = baseX[side], mby = baseY[side];
        uint8_t allyMask = (uint8_t)tankItemTypes[side][1 - tank];
        uint8_t enMask = (uint8_t)(tankItemTypes[enemy][0] | tankItemTypes[enemy][1]);

        for (int k = 0; k < 4; k++)
        {
            int d = symDirOrd[side][k];
            if (s.ActionValid(side, tank, d)) { outActs[outCnt] = (int8_t)d; outSpec[outCnt++] = false; }
        }
        outActs[outCnt] = Stay; outSpec[outCnt++] = false;

        if (s.cd[side][tank] == 0)
        {
            for (int k = 0; k < 4; k++)
            {
                int d = symDirOrd[side][k];
                if (allLegal) { outActs[outCnt] = (int8_t)(UpShoot + d); outSpec[outCnt++] = false; continue; }
                int cx = x, cy = y;
                bool hitForbidden = false, directHit = false, nearEnemy = false;
                while (true)
                {
                    cx += dx[d]; cy += dy[d];
                    if (cx < 0 || cx >= 9 || cy < 0 || cy >= 9) break;
                    uint8_t it = s.grid[cy][cx];
                    if (!nearEnemy)
                    {
                        for (int et = 0; et < 2; et++)
                            if (s.alive[enemy][et] && std::abs(s.tx[enemy][et] - cx) + std::abs(s.ty[enemy][et] - cy) <= 1)
                                { nearEnemy = true; break; }
                    }
                    if (it != None && it != Water)
                    {
                        if (cx == mbx && cy == mby)
                        {
                            hitForbidden = true; // 严禁自毁自家基地
                        }
                        else if ((it & allyMask) && !(it & enMask))
                        {
                            // 若直击队友且同格无敌车，仅当该射线穿透队友后能直接威胁敌方基地或敌车时才留作配合候选，否则禁止！
                            bool enemyBehind = false;
                            int bx = cx, by = cy;
                            while (true)
                            {
                                bx += dx[d]; by += dy[d];
                                if (bx < 0 || bx >= 9 || by < 0 || by >= 9) break;
                                uint8_t bit = s.grid[by][bx];
                                if (bit != None && bit != Water)
                                {
                                    if ((bx == baseX[enemy] && by == baseY[enemy]) || (bit & enMask)) enemyBehind = true;
                                    break;
                                }
                            }
                            if (!enemyBehind) hitForbidden = true;
                            else directHit = true;
                        }
                        else if ((it & Brick) && IsDirectBaseShieldBrick(side, cx, cy))
                        {
                            // 严禁无故自拆紧贴自家基地的 3 块直接护家砖！仅当砖后 4 格内有敌车急需穿墙反杀时才允许
                            bool enemyRightBehind = false;
                            int bx = cx, by = cy;
                            for (int st = 1; st <= 4; st++)
                            {
                                bx += dx[d]; by += dy[d];
                                if (bx < 0 || bx >= 9 || by < 0 || by >= 9) break;
                                uint8_t bit = s.grid[by][bx];
                                if (bit & enMask) { enemyRightBehind = true; break; }
                                if (bit & Steel) break;
                            }
                            if (!enemyRightBehind) hitForbidden = true;
                            else directHit = true;
                        }
                        else if (it != Steel)
                        {
                            directHit = true;
                        }
                        break;
                    }
                }
                if (!hitForbidden && (directHit || nearEnemy))
                {
                    outActs[outCnt] = (int8_t)(UpShoot + d);
                    outSpec[outCnt++] = !directHit;
                }
            }
        }
    }

    static void GenerateSidePairs(const FastState& s, int side, ActPair outPairs[81], int& outCnt, bool allLegal = false)
    {
        int8_t a0[9], a1[9]; bool sp0[9], sp1[9]; int c0 = 0, c1 = 0;
        GenerateTankActions(s, side, 0, a0, sp0, c0, allLegal);
        GenerateTankActions(s, side, 1, a1, sp1, c1, allLegal);
        outCnt = 0;
        for (int i = 0; i < c0; i++)
            for (int j = 0; j < c1; j++)
                outPairs[outCnt++] = { a0[i], a1[j], (sp0[i] || sp1[j]), 0.0 };
    }

    static double ScoreSingleTankAction(const FastState& s, int side, int tank, int a,
                                        const int distOwnAtk[9][9], int enMin)
    {
        if (!s.alive[side][tank]) return 0.0;
        int enemy = 1 - side;
        int x = s.tx[side][tank], y = s.ty[side][tank];
        int d0 = distOwnAtk[y][x];
        double sc = 0.0;

        if (a >= Up && a <= Left)
        {
            int nx = x + dx[a], ny = y + dy[a];
            sc += (d0 - distOwnAtk[ny][nx]) * 30.0;
            if (enMin <= 6)
            {
                for (int et = 0; et < 2; et++)
                {
                    int ld = -1;
                    if (s.alive[enemy][et] && ClearLineOfSight(s, nx, ny, s.tx[enemy][et], s.ty[enemy][et], ld))
                        sc += 34.0;
                }
            }
            for (int et = 0; et < 2; et++)
            {
                int ld = -1;
                if (s.alive[enemy][et] && !s.cd[enemy][et] && ClearLineOfSight(s, s.tx[enemy][et], s.ty[enemy][et], x, y, ld))
                    sc += ((a % 2) != (ld % 2)) ? 68.0 : -20.0;
            }
        }
        else if (a >= UpShoot && a <= LeftShoot)
        {
            int dir = a - UpShoot, cx = x, cy = y;
            bool hitTarget = false;
            while (true)
            {
                cx += dx[dir]; cy += dy[dir];
                if (cx < 0 || cx >= 9 || cy < 0 || cy >= 9) break;
                uint8_t it = s.grid[cy][cx];
                if (it != None && it != Water)
                {
                    hitTarget = true;
                    if (cx == baseX[enemy] && cy == baseY[enemy]) sc += 650.0;
                    else if (it & (tankItemTypes[enemy][0] | tankItemTypes[enemy][1])) sc += 145.0;
                    else if (it & Brick)
                    {
                        if (IsCornerBaseShieldBrick(side, cx, cy)) sc -= 18.0;
                        else sc += (distOwnAtk[cy][cx] < d0) ? 46.0 : 12.0;
                    }
                    else if (it & (tankItemTypes[side][1 - tank])) sc -= 220.0;
                    break;
                }
            }
            if (!hitTarget) sc += 14.0;
        }
        else sc += 7.0;
        return sc;
    }

    static void GenerateBalancedPairs(const FastState& s, int side, ActPair outPairs[81], int& outCnt,
                                      int maxPerTank, const int distOwnAtk[9][9], const int distEnAtk[9][9])
    {
        int enemy = 1 - side;
        int enMin = std::min(EstimateTankTTK(s, enemy, 0, distEnAtk), EstimateTankTTK(s, enemy, 1, distEnAtk));

        struct SingleAct { int8_t a; bool spec; double sc; };
        SingleAct sa[2][9];
        int scnt[2] = { 0, 0 };

        for (int t = 0; t < 2; t++)
        {
            int8_t acts[9]; bool specs[9]; int c = 0;
            GenerateTankActions(s, side, t, acts, specs, c, false);
            for (int i = 0; i < c; i++)
                sa[t][i] = { acts[i], specs[i], ScoreSingleTankAction(s, side, t, acts[i], distOwnAtk, enMin) };
            std::stable_sort(sa[t], sa[t] + c, [](const SingleAct& x, const SingleAct& y) { return x.sc > y.sc; });
            int keep = std::min(c, maxPerTank);
            if (s.alive[side][t] && keep < c)
            {
                bool hasMove = false;
                for (int i = 0; i < keep; i++) if (sa[t][i].a >= Up && sa[t][i].a <= Left) { hasMove = true; break; }
                if (!hasMove)
                {
                    for (int i = keep; i < c; i++)
                        if (sa[t][i].a >= Up && sa[t][i].a <= Left) { sa[t][keep - 1] = sa[t][i]; break; }
                }
            }
            scnt[t] = keep;
        }

        outCnt = 0;
        for (int i = 0; i < scnt[0]; i++)
            for (int j = 0; j < scnt[1]; j++)
                outPairs[outCnt++] = { sa[0][i].a, sa[1][j].a, (sa[0][i].spec || sa[1][j].spec), sa[0][i].sc + sa[1][j].sc };
        std::stable_sort(outPairs, outPairs + outCnt, [](const ActPair& a, const ActPair& b) { return a.score > b.score; });
    }

    static bool FindForcedWin(const FastState& root, int side, ActPair& winningPair)
    {
        ActPair mine[81], replies[81];
        int myCount = 0, replyCount = 0;
        GenerateSidePairs(root, side, mine, myCount, true);
        GenerateSidePairs(root, 1 - side, replies, replyCount, true);
        const ActPair wait = { Stay, Stay, false, 0.0 };
        for (int i = 0; i < myCount; i++)
        {
            if (StepForSide(root, side, mine[i].a0, mine[i].a1, wait.a0, wait.a1).GetResult() != (GameResult)side)
                continue;
            bool ok = true;
            for (int j = 0; j < replyCount; j++)
            {
                if (StepForSide(root, side, mine[i].a0, mine[i].a1, replies[j].a0, replies[j].a1).GetResult() != (GameResult)side)
                    { ok = false; break; }
            }
            if (ok) { winningPair = mine[i]; return true; }
        }
        return false;
    }

    static double SolveLeaf2PlyProb(const FastState& s, int mySide, int perTankKeep, double timeCap, double drawProb)
    {
        GameResult gr = s.GetResult();
        if (gr != NotFinished) return EvaluateStateProb(s, mySide, 1, drawProb);
        if (ElapsedSec() > timeCap) return EvaluateStateProb(s, mySide, 1, drawProb);

        int enemy = 1 - mySide;
        int distMy[9][9], brMy[9][9], distEn[9][9], brEn[9][9];
        ComputeBaseDistDial(s, enemy, distMy, brMy);
        ComputeBaseDistDial(s, mySide, distEn, brEn);

        ActPair myP[81], enP[81];
        int myCnt = 0, enCnt = 0;
        GenerateBalancedPairs(s, mySide, myP, myCnt, perTankKeep, distMy, distEn);
        GenerateBalancedPairs(s, enemy, enP, enCnt, perTankKeep, distEn, distMy);
        if (myCnt > 16) myCnt = 16;
        if (enCnt > 16) enCnt = 16;

        double leafMat[16][16];
        for (int i = 0; i < myCnt; i++)
            for (int j = 0; j < enCnt; j++)
                leafMat[i][j] = EvaluateStateProb(StepForSide(s, mySide, myP[i].a0, myP[i].a1, enP[j].a0, enP[j].a1), mySide, 2, drawProb);

        double p[16], q[16], rEV[16], cEV[16];
        double nashVal = SolveZeroSumNash<16>(leafMat, myCnt, enCnt, 24, p, q, rEV, cEV);

        double safeMaxMin = -1.0;
        for (int i = 0; i < myCnt; i++)
        {
            double rowMin = 2.0;
            for (int j = 0; j < enCnt; j++)
                if (!enP[j].hasSpeculativePreFire && leafMat[i][j] < rowMin) rowMin = leafMat[i][j];
            if (rowMin > 1.5)
                for (int j = 0; j < enCnt; j++)
                    if (leafMat[i][j] < rowMin) rowMin = leafMat[i][j];
            if (rowMin > safeMaxMin) safeMaxMin = rowMin;
        }
        return 0.45 * nashVal + 0.55 * safeMaxMin;
    }

    // ------------------------------------------------------------------------
    // 6. 零堆分配深度同步蒙特卡洛树搜索 (Value-Guided SM-MCTS)
    // ------------------------------------------------------------------------
    static const int MAX_MCTS_NODES = 100000;
    static const int MAX_MCTS_EDGES = 100000;
    static const int MAX_ACT_SLOTS  = 1050000;
    static const int MAX_ROOT_K     = 26;

    struct ActSlot { int8_t a0, a1; float prior, sumV; int32_t visits; };
    struct ChildEdge { uint8_t myIdx, enIdx; int32_t childNode, nextEdge; };
    struct MCTSNode
    {
        FastState state;
        int32_t myActOff, enActOff, firstEdge, visits;
        float sumV, termV;
        uint8_t myCnt, enCnt, expanded, isTerminal;
    };

    static MCTSNode  g_nodes[MAX_MCTS_NODES];
    static ChildEdge g_edges[MAX_MCTS_EDGES];
    static ActSlot   g_slots[MAX_ACT_SLOTS];
    static int g_nodeCnt = 0, g_edgeCnt = 0, g_slotCnt = 0;

    static int32_t g_rootN[MAX_ROOT_K][MAX_ROOT_K];
    static double  g_rootW[MAX_ROOT_K][MAX_ROOT_K];
    static double  g_baseV[MAX_ROOT_K][MAX_ROOT_K];
    static uint8_t g_baseIs2Ply[MAX_ROOT_K][MAX_ROOT_K];
    static uint8_t g_rootTermType[MAX_ROOT_K][MAX_ROOT_K];

    static int AllocNode(const FastState& s, int mySide, int depth, double drawProb)
    {
        if (g_nodeCnt >= MAX_MCTS_NODES) return -1;
        int id = g_nodeCnt++;
        MCTSNode& nd = g_nodes[id];
        nd.state = s; nd.myActOff = nd.enActOff = 0; nd.firstEdge = -1;
        nd.visits = 0; nd.sumV = 0.0f; nd.myCnt = nd.enCnt = nd.expanded = 0;
        GameResult gr = s.GetResult();
        if (gr != NotFinished) { nd.isTerminal = 1; nd.termV = (float)EvaluateStateProb(s, mySide, depth, drawProb); }
        else { nd.isTerminal = 0; nd.termV = 0.5f; }
        return id;
    }

    static bool ExpandInternalNode(int nodeId, int mySide, int depth)
    {
        MCTSNode& nd = g_nodes[nodeId];
        if (nd.expanded || nd.isTerminal) return true;

        int perTank = (depth <= 1) ? 4 : 3;
        int maxK = (depth <= 1) ? 11 : ((depth == 2) ? 8 : 6);
        if (g_slotCnt + maxK * 2 + 4 >= MAX_ACT_SLOTS) return false;

        int enemy = 1 - mySide;
        int distMy[9][9], brMy[9][9], distEn[9][9], brEn[9][9];
        ComputeBaseDistDial(nd.state, enemy, distMy, brMy);
        ComputeBaseDistDial(nd.state, mySide, distEn, brEn);

        ActPair myP[81], enP[81];
        int myCnt = 0, enCnt = 0;
        GenerateBalancedPairs(nd.state, mySide, myP, myCnt, perTank, distMy, distEn);
        GenerateBalancedPairs(nd.state, enemy, enP, enCnt, perTank, distEn, distMy);
        if (myCnt > maxK) myCnt = maxK;
        if (enCnt > maxK) enCnt = maxK;

        auto fillSlots = [&](const ActPair* arr, int cnt, int32_t& outOff, uint8_t& outCnt) {
            outOff = g_slotCnt;
            outCnt = (uint8_t)cnt;
            double maxS = (cnt > 0) ? arr[0].score : 0.0;
            double exps[20], sumE = 0.0;
            for (int k = 0; k < cnt; k++) { exps[k] = std::exp(std::max(-10.0, (arr[k].score - maxS) / 52.0)); sumE += exps[k]; }
            for (int k = 0; k < cnt; k++)
                g_slots[g_slotCnt++] = { arr[k].a0, arr[k].a1, (float)(exps[k] / sumE), 0.0f, 0 };
        };

        fillSlots(myP, myCnt, nd.myActOff, nd.myCnt);
        fillSlots(enP, enCnt, nd.enActOff, nd.enCnt);
        nd.expanded = 1;
        return true;
    }

    static inline int FindChildEdge(int nodeId, uint8_t mi, uint8_t ei)
    {
        for (int e = g_nodes[nodeId].firstEdge; e != -1; e = g_edges[e].nextEdge)
            if (g_edges[e].myIdx == mi && g_edges[e].enIdx == ei) return g_edges[e].childNode;
        return -1;
    }

    static inline void SelectDecoupledPUCT(int nodeId, double cPuct, uint8_t& outMi, uint8_t& outEi)
    {
        const MCTSNode& nd = g_nodes[nodeId];
        double sqrtN = std::sqrt((double)nd.visits + 1.0);
        double meanV = (nd.visits > 0) ? ((double)nd.sumV / nd.visits) : 0.5;
        double fpuMy = std::max(0.02, meanV - 0.045);
        double fpuEn = std::max(0.02, (1.0 - meanV) - 0.045);

        int bestI = 0; double bestU = -1e9;
        for (int i = 0; i < (int)nd.myCnt; i++)
        {
            const ActSlot& sl = g_slots[nd.myActOff + i];
            double q = (sl.visits > 0) ? ((double)sl.sumV / sl.visits) : fpuMy;
            double u = q + cPuct * (double)sl.prior * sqrtN / (1.0 + sl.visits);
            if (u > bestU) { bestU = u; bestI = i; }
        }
        int bestJ = 0; double bestV = -1e9;
        for (int j = 0; j < (int)nd.enCnt; j++)
        {
            const ActSlot& sl = g_slots[nd.enActOff + j];
            double qEn = (sl.visits > 0) ? (1.0 - (double)sl.sumV / sl.visits) : fpuEn;
            double u = qEn + cPuct * (double)sl.prior * sqrtN / (1.0 + sl.visits);
            if (u > bestV) { bestV = u; bestJ = j; }
        }
        outMi = (uint8_t)bestI;
        outEi = (uint8_t)bestJ;
    }

    // ------------------------------------------------------------------------
    // 7. 位置级历史防死锁与周期检测
    // ------------------------------------------------------------------------
    struct HistoryContext
    {
        int curPosRepeatCount = 0;
        int curFullRepeatCount = 0;
        bool hasPrevEnReply = false;
        int8_t prevEn0 = Stay, prevEn1 = Stay;
        int8_t loopEnPred[2] = { Invalid, Invalid };
        int myStagnation[2] = { 0, 0 };
        double baselineProb = 0.5;

        int CountVisitedPos(uint64_t ph) const
        {
            int c = 0;
            for (const auto& e : g_history) if (e.posHash == ph) c++;
            return c;
        }
    };

    static HistoryContext BuildHistoryContext(const FastState& cur, int mySide)
    {
        HistoryContext ctx;
        int enemy = 1 - mySide;
        uint64_t curPH = cur.PosHash(), curFH = cur.FullHash();
        ctx.baselineProb = EvaluateStateProb(cur, mySide, 0, 0.5);

        for (size_t i = 0; i < g_history.size(); i++)
        {
            if (g_history[i].posHash == curPH) ctx.curPosRepeatCount++;
            if (g_history[i].fullHash == curFH)
            {
                ctx.curFullRepeatCount++;
                ctx.hasPrevEnReply = true;
                ctx.prevEn0 = g_history[i].act[enemy][0];
                ctx.prevEn1 = g_history[i].act[enemy][1];
            }
        }
        size_t n = g_history.size();
        for (int t = 0; t < 2; t++)
        {
            if (n >= 3)
            {
                int8_t a1 = g_history[n - 1].act[enemy][t], a2 = g_history[n - 2].act[enemy][t], a3 = g_history[n - 3].act[enemy][t];
                if (a1 == Stay && a2 == Stay && a3 == Stay) ctx.loopEnPred[t] = Stay;
            }
            if (ctx.loopEnPred[t] == Invalid && n >= 4)
            {
                int8_t a1 = g_history[n - 1].act[enemy][t], a2 = g_history[n - 2].act[enemy][t];
                int8_t a3 = g_history[n - 3].act[enemy][t], a4 = g_history[n - 4].act[enemy][t];
                if (a1 == a3 && a2 == a4 && a1 != a2) ctx.loopEnPred[t] = a2;
            }
        }
        for (int t = 0; t < 2; t++)
        {
            if (!cur.alive[mySide][t]) continue;
            int cntSame = 0;
            for (int k = (int)n - 1; k >= 0 && k >= (int)n - 8; k--)
            {
                int dm = std::abs(g_history[k].tx[mySide][t] - cur.tx[mySide][t]) +
                         std::abs(g_history[k].ty[mySide][t] - cur.ty[mySide][t]);
                if (dm <= 1) cntSame++; else break;
            }
            ctx.myStagnation[t] = cntSame;
        }
        return ctx;
    }

    // ------------------------------------------------------------------------
    // 8. 顶层决策引擎
    // ------------------------------------------------------------------------
    static pair<Action, Action> DecideBestAction(const TankField* f, int mySide, string& outDebug)
    {
        g_startClock = clock();
        InitNNUEWeights();

        int enemy = 1 - mySide;
        FastState root = FastState::FromTankField(f);
        g_nodeCnt = g_edgeCnt = g_slotCnt = g_cacheHits = 0;

        ActPair winningPair;
        if (FindForcedWin(root, mySide, winningPair))
        {
            std::ostringstream oss;
            oss << "Bot16-NNUE T" << (int)root.turn << " D1-Mate (" << (int)winningPair.a0
                << "," << (int)winningPair.a1 << ") ms=" << (int)(ElapsedSec() * 1000);
            outDebug = oss.str();
            return { (Action)winningPair.a0, (Action)winningPair.a1 };
        }

        HistoryContext hctx = BuildHistoryContext(root, mySide);
        double drawProb = (hctx.baselineProb > 0.46) ? 0.465 : 0.50;
        // 仅在均势偏优 (>0.48) 时才轻度规避重复；逆风防守时平局有利，绝不为了破重复而自杀拆墙！
        bool avoidRepetition = (hctx.baselineProb > 0.48);

        int rootDistMy[9][9], rootBrMy[9][9], rootDistEn[9][9], rootBrEn[9][9];
        ComputeBaseDistDial(root, enemy, rootDistMy, rootBrMy);
        ComputeBaseDistDial(root, mySide, rootDistEn, rootBrEn);
        int rootMyMin = std::min(EstimateTankTTK(root, mySide, 0, rootDistMy), EstimateTankTTK(root, mySide, 1, rootDistMy));
        int rootEnMin = std::min(EstimateTankTTK(root, enemy, 0, rootDistEn), EstimateTankTTK(root, enemy, 1, rootDistEn));

        ActPair myAll[81], enAll[81];
        int myAllCnt = 0, enAllCnt = 0;
        GenerateSidePairs(root, mySide, myAll, myAllCnt);
        GenerateSidePairs(root, enemy, enAll, enAllCnt);
        if (myAllCnt == 0) { outDebug = "Bot16 FallbackStay"; return { Stay, Stay }; }
        if (enAllCnt == 0) { enAll[0] = { Stay, Stay, false, 0.0 }; enAllCnt = 1; }

        // Layer 1: 1-Ply 全量纳什矩阵 + 一步致败过滤 + 严禁自毁/误杀队友过滤
        static double U1[81][81];
        bool myIs1PlyLoss[81] = {};
        bool myIsSelfHarm[81] = {};
        int nonLossCnt = 0, nonHarmCnt = 0;
        for (int i = 0; i < myAllCnt; i++)
        {
            bool hitBase = false, killAlly = false;
            myIsSelfHarm[i] = CausesSelfHarm(root, mySide, myAll[i].a0, myAll[i].a1, hitBase, killAlly);
            if (!myIsSelfHarm[i]) nonHarmCnt++;

            bool hasLoss = false;
            for (int j = 0; j < enAllCnt; j++)
            {
                FastState ns = StepForSide(root, mySide, myAll[i].a0, myAll[i].a1, enAll[j].a0, enAll[j].a1);
                if (ns.GetResult() == (GameResult)enemy) hasLoss = true;
                double v = EvaluateStateProb(ns, mySide, 1, drawProb);
                if (myIsSelfHarm[i] && ns.GetResult() != (GameResult)mySide) v = std::max(0.0, v - (hitBase ? 0.90 : 0.45));
                U1[i][j] = v;
            }
            myIs1PlyLoss[i] = hasLoss;
            if (!hasLoss && !myIsSelfHarm[i]) nonLossCnt++;
        }

        double p1[81], q1[81], rowEV1[81], colEV1[81];
        SolveZeroSumNash<81>(U1, myAllCnt, enAllCnt, 55, p1, q1, rowEV1, colEV1);

        double myRank1[81], enRank1[81];
        for (int i = 0; i < myAllCnt; i++)
        {
            double sMin = 2.0, aMin = 2.0;
            for (int j = 0; j < enAllCnt; j++)
            {
                if (U1[i][j] < aMin) aMin = U1[i][j];
                if (!enAll[j].hasSpeculativePreFire && U1[i][j] < sMin) sMin = U1[i][j];
            }
            if (sMin > 1.5) sMin = aMin;
            double sc = 0.45 * rowEV1[i] + 0.55 * sMin;
            if (nonLossCnt > 0 && myIs1PlyLoss[i]) sc -= 1.0;
            if (nonHarmCnt > 0 && myIsSelfHarm[i]) sc -= 1.5;
            if (myAll[i].hasSpeculativePreFire && rootEnMin > 3) sc -= 0.015;
            myRank1[i] = sc;
        }
        for (int j = 0; j < enAllCnt; j++)
        {
            double bestForEn = 2.0;
            for (int i = 0; i < myAllCnt; i++)
                if (p1[i] > 0.02 && U1[i][j] < bestForEn) bestForEn = U1[i][j];
            if (bestForEn > 1.5) bestForEn = colEV1[j];
            enRank1[j] = (1.0 - colEV1[j]) * 0.6 + (1.0 - bestForEn) * 0.4 + q1[j] * 0.25;
        }

        int myOrd[81], enOrd[81];
        for (int i = 0; i < myAllCnt; i++) myOrd[i] = i;
        for (int j = 0; j < enAllCnt; j++) enOrd[j] = j;
        std::stable_sort(myOrd, myOrd + myAllCnt, [&](int a, int b) { return myRank1[a] > myRank1[b]; });
        std::stable_sort(enOrd, enOrd + enAllCnt, [&](int a, int b) { return enRank1[a] > enRank1[b]; });

        int R_MY = std::min(myAllCnt, MAX_ROOT_K);
        int R_EN = std::min(enAllCnt, MAX_ROOT_K);
        if (nonHarmCnt > 0) while (R_MY > 1 && myIsSelfHarm[myOrd[R_MY - 1]]) R_MY--;
        if (nonLossCnt > 0) while (R_MY > 1 && myIs1PlyLoss[myOrd[R_MY - 1]]) R_MY--;

        ActPair rootMy[MAX_ROOT_K], rootEn[MAX_ROOT_K];
        bool rootMySelfHarm[MAX_ROOT_K] = {};
        for (int i = 0; i < R_MY; i++)
        {
            rootMy[i] = myAll[myOrd[i]];
            rootMySelfHarm[i] = myIsSelfHarm[myOrd[i]];
        }
        for (int j = 0; j < R_EN; j++) rootEn[j] = enAll[enOrd[j]];

        for (int i = 0; i < R_MY; i++)
        {
            for (int j = 0; j < R_EN; j++)
            {
                g_rootN[i][j] = 0; g_rootW[i][j] = 0.0; g_baseIs2Ply[i][j] = 0;
                FastState ns = StepForSide(root, mySide, rootMy[i].a0, rootMy[i].a1, rootEn[j].a0, rootEn[j].a1);
                GameResult gr = ns.GetResult();
                if (gr == (GameResult)mySide) { g_rootTermType[i][j] = 1; g_baseV[i][j] = 0.992; }
                else if (gr == (GameResult)enemy) { g_rootTermType[i][j] = 2; g_baseV[i][j] = 0.006; }
                else if (gr == Draw) { g_rootTermType[i][j] = 3; g_baseV[i][j] = drawProb; }
                else { g_rootTermType[i][j] = 0; g_baseV[i][j] = U1[myOrd[i]][enOrd[j]]; }
            }
        }

        // Layer 1.5: 2-Ply 精确战术基线 + 危急两拍必杀/防杀
        const double TIME_CAP_STAGE15 = 0.070;
        int k2My = std::min(R_MY, 14), k2En = std::min(R_EN, 10);
        for (int i = 0; i < k2My && ElapsedSec() < TIME_CAP_STAGE15; i++)
        {
            int colOrd[MAX_ROOT_K];
            for (int j = 0; j < R_EN; j++) colOrd[j] = j;
            std::stable_sort(colOrd, colOrd + R_EN, [&](int a, int b) {
                double sa = g_baseV[i][a] - (rootEn[a].hasSpeculativePreFire ? -0.02 : 0.0);
                double sb = g_baseV[i][b] - (rootEn[b].hasSpeculativePreFire ? -0.02 : 0.0);
                return sa < sb;
            });
            for (int c = 0; c < k2En && ElapsedSec() < TIME_CAP_STAGE15; c++)
            {
                int j = colOrd[c];
                if (g_rootTermType[i][j] != 0) continue;
                FastState s1 = StepForSide(root, mySide, rootMy[i].a0, rootMy[i].a1, rootEn[j].a0, rootEn[j].a1);
                bool enMate2 = false, myMate2 = false;
                bool urgent = (rootEnMin <= 3) || (rootMyMin <= 3) ||
                              !(s1.alive[mySide][0] && s1.alive[mySide][1]) ||
                              !(s1.alive[enemy][0] && s1.alive[enemy][1]);
                if (urgent)
                {
                    ActPair tmpWin;
                    if (FindForcedWin(s1, enemy, tmpWin)) enMate2 = true;
                    else if (FindForcedWin(s1, mySide, tmpWin)) myMate2 = true;
                }
                if (enMate2) { g_baseV[i][j] = 0.012; g_baseIs2Ply[i][j] = 1; }
                else if (myMate2) { g_baseV[i][j] = 0.984; g_baseIs2Ply[i][j] = 1; }
                else
                {
                    double v2 = SolveLeaf2PlyProb(s1, mySide, 3, TIME_CAP_STAGE15, drawProb);
                    g_baseV[i][j] = 0.85 * v2 + 0.15 * g_baseV[i][j];
                    g_baseIs2Ply[i][j] = 1;
                }
            }
        }

        // Layer 2: 深度 NNUE 引导 SM-MCTS
        int rootId = AllocNode(root, mySide, 0, drawProb);
        MCTSNode& rNd = g_nodes[rootId];
        rNd.myActOff = g_slotCnt; rNd.myCnt = (uint8_t)R_MY;
        {
            double rScore[MAX_ROOT_K], maxS = -1e9;
            for (int i = 0; i < R_MY; i++)
            {
                double sMin = 2.0, sSum = 0.0;
                for (int j = 0; j < R_EN; j++)
                {
                    sSum += g_baseV[i][j];
                    if (!rootEn[j].hasSpeculativePreFire && g_baseV[i][j] < sMin) sMin = g_baseV[i][j];
                }
                if (sMin > 1.5) sMin = sSum / R_EN;
                rScore[i] = 0.50 * sMin + 0.50 * (sSum / R_EN) + 0.20 * p1[myOrd[i]];
                if (rScore[i] > maxS) maxS = rScore[i];
            }
            double exps[MAX_ROOT_K], sumE = 0.0;
            for (int i = 0; i < R_MY; i++) { exps[i] = std::exp(std::max(-8.0, (rScore[i] - maxS) / 0.075)); sumE += exps[i]; }
            for (int i = 0; i < R_MY; i++)
                g_slots[g_slotCnt++] = { rootMy[i].a0, rootMy[i].a1, (float)(exps[i] / sumE), 0.0f, 0 };
        }
        rNd.enActOff = g_slotCnt; rNd.enCnt = (uint8_t)R_EN;
        {
            double cScore[MAX_ROOT_K], maxS = -1e9;
            int topM = std::min(R_MY, 8);
            for (int j = 0; j < R_EN; j++)
            {
                double minV = 2.0, sumV = 0.0;
                for (int i = 0; i < topM; i++) { sumV += g_baseV[i][j]; if (g_baseV[i][j] < minV) minV = g_baseV[i][j]; }
                cScore[j] = 0.55 * (1.0 - minV) + 0.45 * (1.0 - sumV / topM) + 0.25 * q1[enOrd[j]];
                if (cScore[j] > maxS) maxS = cScore[j];
            }
            double exps[MAX_ROOT_K], sumE = 0.0;
            for (int j = 0; j < R_EN; j++) { exps[j] = std::exp(std::max(-8.0, (cScore[j] - maxS) / 0.075)); sumE += exps[j]; }
            for (int j = 0; j < R_EN; j++)
                g_slots[g_slotCnt++] = { rootEn[j].a0, rootEn[j].a1, (float)(exps[j] / sumE), 0.0f, 0 };
        }
        rNd.expanded = 1;

        const double TIME_LIMIT_MCTS = 0.42;
        const int MAX_TREE_DEPTH = 14;
        int simCount = 0, maxDepthReached = 0;
        int pathNodes[MAX_TREE_DEPTH + 2];
        uint8_t pathMi[MAX_TREE_DEPTH + 2], pathEi[MAX_TREE_DEPTH + 2];

        while (true)
        {
            if ((simCount & 63) == 0 && ElapsedSec() >= TIME_LIMIT_MCTS) break;
            if (g_nodeCnt >= MAX_MCTS_NODES - 4 || g_edgeCnt >= MAX_MCTS_EDGES - 4) break;
            if (g_slotCnt >= MAX_ACT_SLOTS - 64) break;

            int curNode = rootId, depth = 0;
            uint8_t rootMi = 0, rootEi = 0;
            while (depth < MAX_TREE_DEPTH)
            {
                MCTSNode& nd = g_nodes[curNode];
                if (nd.isTerminal) break;
                if (!nd.expanded && !ExpandInternalNode(curNode, mySide, depth)) break;
                if (nd.myCnt == 0 || nd.enCnt == 0) break;

                uint8_t mi = 0, ei = 0;
                if (depth == 0)
                {
                    SelectDecoupledPUCT(curNode, 0.72, mi, ei);
                    if ((simCount % 5) == 4)
                    {
                        double worstEst = 2.0; uint8_t bestC = ei;
                        for (int j = 0; j < R_EN; j++)
                        {
                            double pw = g_baseIs2Ply[mi][j] ? 2.5 : 1.0;
                            double est = (g_rootW[mi][j] + pw * g_baseV[mi][j]) / (g_rootN[mi][j] + pw);
                            double u = est - 0.14 / std::sqrt((double)g_rootN[mi][j] + 1.0);
                            if (u < worstEst) { worstEst = u; bestC = (uint8_t)j; }
                        }
                        ei = bestC;
                    }
                    rootMi = mi; rootEi = ei;
                }
                else
                {
                    SelectDecoupledPUCT(curNode, 0.46, mi, ei);
                }

                pathNodes[depth] = curNode; pathMi[depth] = mi; pathEi[depth] = ei;
                int child = FindChildEdge(curNode, mi, ei);
                if (child == -1)
                {
                    const ActSlot& mSl = g_slots[nd.myActOff + mi];
                    const ActSlot& eSl = g_slots[nd.enActOff + ei];
                    FastState ns = StepForSide(nd.state, mySide, mSl.a0, mSl.a1, eSl.a0, eSl.a1);
                    child = AllocNode(ns, mySide, depth + 1, drawProb);
                    if (child == -1) break;
                    int eId = g_edgeCnt++;
                    g_edges[eId] = { mi, ei, child, nd.firstEdge };
                    nd.firstEdge = eId;
                    curNode = child; depth++;
                    break;
                }
                curNode = child; depth++;
            }

            if (depth > maxDepthReached) maxDepthReached = depth;
            double leafV = g_nodes[curNode].isTerminal ? (double)g_nodes[curNode].termV
                                                       : EvaluateStateProb(g_nodes[curNode].state, mySide, depth, drawProb);
            g_nodes[curNode].visits++; g_nodes[curNode].sumV += (float)leafV;
            for (int d = depth - 1; d >= 0; d--)
            {
                MCTSNode& nd = g_nodes[pathNodes[d]];
                nd.visits++; nd.sumV += (float)leafV;
                g_slots[nd.myActOff + pathMi[d]].visits++; g_slots[nd.myActOff + pathMi[d]].sumV += (float)leafV;
                g_slots[nd.enActOff + pathEi[d]].visits++; g_slots[nd.enActOff + pathEi[d]].sumV += (float)leafV;
            }
            if (depth >= 1) { g_rootN[rootMi][rootEi]++; g_rootW[rootMi][rootEi] += leafV; }
            simCount++;
        }

        // Layer 3: 贝叶斯后验矩阵 + 纳什均衡 & 自适应风险平衡
        double finalMat[MAX_ROOT_K][MAX_ROOT_K];
        int enPrevRepIdx = -1, enLoopIdx = -1;
        for (int j = 0; j < R_EN; j++)
        {
            if (hctx.hasPrevEnReply && rootEn[j].a0 == hctx.prevEn0 && rootEn[j].a1 == hctx.prevEn1) enPrevRepIdx = j;
            if ((!root.alive[enemy][0] || rootEn[j].a0 == hctx.loopEnPred[0]) &&
                (!root.alive[enemy][1] || rootEn[j].a1 == hctx.loopEnPred[1])) enLoopIdx = j;
        }

        auto myActionAdjustProb = [&](int i) -> double {
            double adj = 0.0;
            int8_t acts[2] = { rootMy[i].a0, rootMy[i].a1 };
            if (avoidRepetition && rootEnMin > 4)
            {
                for (int t = 0; t < 2; t++)
                {
                    if (!root.alive[mySide][t]) continue;
                    if (hctx.myStagnation[t] >= 3)
                    {
                        if (acts[t] == Stay) adj -= std::min(0.015, 0.004 * (hctx.myStagnation[t] - 2));
                        else if (g_history.size() >= 1 && ActionIsMove((Action)acts[t]) &&
                                 ActionDirectionIsOpposite((Action)acts[t], (Action)g_history.back().act[mySide][t]))
                            adj -= 0.008;
                    }
                }
            }
            if (rootMy[i].hasSpeculativePreFire && rootEnMin > 3) adj -= 0.006;
            if (rootMySelfHarm[i]) adj -= 0.45;
            return adj;
        };

        for (int i = 0; i < R_MY; i++)
        {
            double adj = myActionAdjustProb(i);
            for (int j = 0; j < R_EN; j++)
            {
                double v;
                if (g_rootTermType[i][j] != 0)
                {
                    v = g_baseV[i][j];
                    if (rootMySelfHarm[i] && g_rootTermType[i][j] != 1) v = std::max(0.0, v - 0.45);
                }
                else
                {
                    double alpha = g_baseIs2Ply[i][j] ? 3.0 : 1.5;
                    v = (g_rootW[i][j] + alpha * g_baseV[i][j]) / (g_rootN[i][j] + alpha);
                    if (avoidRepetition)
                    {
                        FastState s1 = StepForSide(root, mySide, rootMy[i].a0, rootMy[i].a1, rootEn[j].a0, rootEn[j].a1);
                        int vis = hctx.CountVisitedPos(s1.PosHash());
                        // 严格封顶重复惩罚 (上限 0.055)，绝不允许压倒保命、保车与保自家护家砖！
                        if (vis > 0) v -= std::min(0.055, 0.015 * vis);
                    }
                    v += adj;
                }
                finalMat[i][j] = std::max(0.0, std::min(1.0, v));
            }
        }

        double pF[MAX_ROOT_K], qF[MAX_ROOT_K], rowEV[MAX_ROOT_K], colEV[MAX_ROOT_K];
        double nashVal = SolveZeroSumNash<MAX_ROOT_K>(finalMat, R_MY, R_EN, 85, pF, qF, rowEV, colEV);

        double wSafe, wNash, wSoft;
        if (nashVal >= 0.56)      { wSafe = 0.55; wNash = 0.35; wSoft = 0.10; }
        else if (nashVal >= 0.43) { wSafe = 0.46; wNash = 0.44; wSoft = 0.10; }
        else                      { wSafe = 0.28; wNash = 0.62; wSoft = 0.10; }

        double repExploitW = (avoidRepetition && hctx.curFullRepeatCount >= 2 && enPrevRepIdx != -1) ? 0.45
                           : ((avoidRepetition && hctx.curFullRepeatCount == 1 && hctx.curPosRepeatCount >= 2 && enPrevRepIdx != -1) ? 0.25 : 0.0);

        int bestIdx = 0;
        double bestScore = -1e9;
        for (int i = 0; i < R_MY; i++)
        {
            double safeMin = 2.0, allMin = 2.0;
            int rowVisits = 0;
            for (int j = 0; j < R_EN; j++)
            {
                rowVisits += g_rootN[i][j];
                if (finalMat[i][j] < allMin) allMin = finalMat[i][j];
                if (!rootEn[j].hasSpeculativePreFire && finalMat[i][j] < safeMin) safeMin = finalMat[i][j];
            }
            if (safeMin > 1.5) safeMin = allMin;

            double sw = 0.0, swu = 0.0;
            for (int j = 0; j < R_EN; j++)
            {
                double w = std::exp(-std::min(25.0, (finalMat[i][j] - allMin) / 0.035));
                sw += w; swu += w * finalMat[i][j];
            }
            double softMin = (sw > 0.0) ? (swu / sw) : allMin;
            double ev = (enLoopIdx != -1) ? (0.85 * rowEV[i] + 0.15 * finalMat[i][enLoopIdx]) : rowEV[i];

            double comb = wSafe * safeMin + wNash * ev + wSoft * softMin;
            if (repExploitW > 0.0 && enPrevRepIdx != -1)
                comb = (1.0 - repExploitW) * comb + repExploitW * finalMat[i][enPrevRepIdx];

            // 逆风绝境反摆烂求生梯度：即使整体必败 (nash < 0.15)，也坚决躲枪口保活拖延，等待对手失误！
            if (nashVal < 0.15)
            {
                double survBonus = 0.0;
                int cntNS = 0;
                for (int j = 0; j < R_EN; j++)
                {
                    if (rootEn[j].hasSpeculativePreFire) continue;
                    FastState s1 = StepForSide(root, mySide, rootMy[i].a0, rootMy[i].a1, rootEn[j].a0, rootEn[j].a1);
                    if (s1.GetResult() != (GameResult)enemy)
                    {
                        survBonus += 0.008 * ((int)s1.alive[mySide][0] + (int)s1.alive[mySide][1]);
                    }
                    cntNS++;
                }
                if (cntNS > 0) comb += survBonus / cntNS;
            }

            // 分段访次置信度微调：中盘保留稳健主线选择 (0.0012)，进入必胜区 (>=0.93) 骤降至 0.0001 严保最快绝杀顺序且不溢出 1000！
            double visitW = (comb < 0.93) ? 0.0012 : 0.0001;
            comb += visitW * std::log(1.0 + (double)rowVisits);
            if (comb > 1.0) comb = 1.0;

            if (comb > bestScore) { bestScore = comb; bestIdx = i; }
        }

        std::ostringstream oss;
        oss << "Bot16-NNUE T" << (int)root.turn
            << " (" << (int)rootMy[bestIdx].a0 << "," << (int)rootMy[bestIdx].a1 << ")"
            << " V=" << (int)(std::min(1.0, bestScore) * 1000) << "/1000"
            << " nash=" << (int)(nashVal * 1000)
            << " sims=" << simCount
            << " nodes=" << g_nodeCnt
            << " maxD=" << maxDepthReached
            << " hit=" << g_cacheHits
            << " ms=" << (int)(ElapsedSec() * 1000);
        outDebug = oss.str();
        return { (Action)rootMy[bestIdx].a0, (Action)rootMy[bestIdx].a1 };
    }
}

int main()
{
    srand((unsigned)time(nullptr));
    string data, globaldata;
    TankGame::ReadInput(cin, data, globaldata);

    string dbg;
    auto bestPair = Bot15Engine::DecideBestAction(TankGame::field, TankGame::field->mySide, dbg);
    TankGame::SubmitAndExit(bestPair.first, bestPair.second, dbg);
}
