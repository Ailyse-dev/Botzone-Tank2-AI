// Tank2 bot23：V4 空间雷达双头 NNUE + 3-Ply 同步零和纳什 + 完备双层战术证明 + 确定性联合矩阵树引擎
// 终极融合架构 (Bot23-V4Dual-Pro)：
// - 估值与树内核：完整继承 bot21 冠军级 EgoSpatialDualNetV4 (5×5×6 预判枪线雷达 + 价值/策略双头)
//   + 树内 Joint-Tree-Matrix RM+ + 树内防僵局动态轻蔑判和 + 512 槽静态地形缓存 + 131k 评估缓存 + 致死预判防线；
// - 吸收 Atlas (submission(1)) 全部纯增益模块：
//   1. 几何预剪枝 (LethalGeometry) + 65536 槽 ProofCache + 全量对手合法应手 2-Ply 必胜/防必败证明；
//   2. 基地安全护栏版双车协同无损强吃证明器 (ProveTeamTactic / FinishTeamTactic)；
//   3. Layer 1.75 精确 3-Ply 同步零和纳什精算 (前 5×5=25 关键子博弈展开至 3 拍 + 2-Ply 必杀检验)；
//   4. 在线对手风格倾向模型 (g_tendency) 融入终局期望加权；
//   5. 彻底移除 bot21 的 usedMix 随机抽样隐患（100% 确定性最优解）+ steady_clock + try/catch 兜底。

#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#include <stack>
#include <set>
#include <cmath>
#include <ctime>
#include <chrono>
#include <cstring>
#include <cstdint>
#include <cstdlib>
#include <algorithm>
#include <stdexcept>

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
        uint64_t terrainHash;
        uint8_t aliveSum;
        int8_t act[2][2];
        int8_t tx[2][2], ty[2][2];
    };
    vector<HistoryEntry> g_history;
    int g_tendency[2][3] = {};
    inline int ActionCategory(int a) { return a == Stay ? 0 : ((a >= Up && a <= Left) ? 1 : 2); }

    static void ComputeTankFieldHashes(const TankField* f, uint64_t& outPosHash, uint64_t& outFullHash,
                                       uint64_t& outTerrainHash, uint8_t& outAliveSum)
    {
        uint64_t h = 1469598103934665603ULL, th = 1469598103934665603ULL;
        auto mix = [&](uint64_t& val, uint64_t v) { val ^= v; val *= 1099511628211ULL; };
        for (int y = 0; y < 9; y++)
            for (int x = 0; x < 9; x++)
            {
                uint8_t cell = (uint8_t)f->gameField[y][x];
                mix(h, cell);
                mix(th, (uint8_t)(cell & (Brick | Steel | Water)));
            }
        int alSum = 0;
        for (int s = 0; s < 2; s++)
            for (int t = 0; t < 2; t++)
            {
                if (f->tankAlive[s][t]) alSum++;
                mix(h, (uint8_t)(f->tankAlive[s][t] ? 1 : 0));
                mix(h, (uint8_t)(f->tankX[s][t] + 2));
                mix(h, (uint8_t)(f->tankY[s][t] + 2));
            }
        mix(h, (uint8_t)((f->baseAlive[0] ? 1 : 0) | (f->baseAlive[1] ? 2 : 0)));
        outPosHash = h ? h : 1ULL;
        outTerrainHash = th ? th : 1ULL;
        outAliveSum = (uint8_t)alSum;

        uint64_t fh = outPosHash;
        for (int s = 0; s < 2; s++)
            for (int t = 0; t < 2; t++)
            {
                uint8_t cd = (f->currentTurn > 1 && ActionIsShoot(f->previousActions[f->currentTurn - 1][s][t])) ? 1 : 0;
                mix(fh, cd);
            }
        outFullHash = fh ? fh : 1ULL;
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
                    ComputeTankFieldHashes(field, he.posHash, he.fullHash, he.terrainHash, he.aliveSum);
                    for (int s = 0; s < 2; s++)
                        for (int t = 0; t < 2; t++)
                        {
                            he.act[s][t] = (int8_t)field->nextAction[s][t];
                            he.tx[s][t] = (int8_t)field->tankX[s][t];
                            he.ty[s][t] = (int8_t)field->tankY[s][t];
                            if (field->tankAlive[s][t])
                                g_tendency[s][ActionCategory(he.act[s][t])]++;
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

namespace Bot23Engine
{
    using namespace TankGame;
    using SteadyClock = std::chrono::steady_clock;

    static SteadyClock::time_point g_startTime;
    static inline double ElapsedSec() { return std::chrono::duration<double>(SteadyClock::now() - g_startTime).count(); }

    static inline uint64_t SplitMix64(uint64_t x)
    {
        x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
        x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
        return x ^ (x >> 31);
    }

    static const int INF_DIST = 55;
    static const double NN_BLEND_WEIGHT     = 0.85;
    static const double POLICY_BLEND_WEIGHT = 0.55;

    static const int canonToWorldDir[2][4] = { { Down, Right, Up, Left }, { Up, Left, Down, Right } };
    static const int worldToCanonDir[2][4] = { { 2, 1, 0, 3 }, { 0, 3, 2, 1 } };
    static const int symDirOrd[2][4]       = { { Down, Right, Left, Up }, { Up, Left, Right, Down } };

    static inline int ActionToCanonIdx(int side, int8_t act)
    {
        if (act == Stay) return 0;
        if (act >= Up && act <= Left) return 1 + worldToCanonDir[side][act];
        if (act >= UpShoot && act <= LeftShoot) return 5 + worldToCanonDir[side][act - UpShoot];
        return 0;
    }

    // ------------------------------------------------------------------------
    // 1. 压缩棋盘 FastState（极速同步推演 + 静态地形哈希）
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

        inline uint64_t TerrainHash() const
        {
            uint64_t h = 1469598103934665603ULL;
            for (int y = 0; y < 9; y++)
                for (int x = 0; x < 9; x++)
                {
                    h ^= (uint64_t)(grid[y][x] & (Brick | Steel | Water));
                    h *= 1099511628211ULL;
                }
            return h ? h : 1ULL;
        }

        inline uint64_t PosHash() const
        {
            uint64_t h = 1469598103934665603ULL;
            auto mix = [&](uint64_t v) { h ^= v; h *= 1099511628211ULL; };
            for (int y = 0; y < 9; y++)
                for (int x = 0; x < 9; x++) mix(grid[y][x]);
            for (int s = 0; s < 2; s++)
                for (int t = 0; t < 2; t++)
                {
                    mix(alive[s][t]);
                    mix((uint8_t)(tx[s][t] + 2));
                    mix((uint8_t)(ty[s][t] + 2));
                }
            mix((uint8_t)(baseAlive[0] | (baseAlive[1] << 1)));
            return h ? h : 1ULL;
        }

        inline uint64_t FullHash() const
        {
            uint64_t h = PosHash();
            for (int s = 0; s < 2; s++)
                for (int t = 0; t < 2; t++) { h ^= cd[s][t]; h *= 1099511628211ULL; }
            return h ? h : 1ULL;
        }

        inline bool ActionValid(int side, int tank, int act) const
        {
            if (act == Stay) return true;
            if (act >= UpShoot && act <= LeftShoot) return cd[side][tank] == 0;
            if (act >= Up && act <= Left)
            {
                int nx = tx[side][tank] + dx[act], ny = ty[side][tank] + dy[act];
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
                        x += dx[dir]; y += dy[dir];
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
                            if (it & tankItemTypes[s][t])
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
    // 2. Dial 桶队列最短破墙路径 + 无损静态地形缓存 (TerrainDistCache) + 生存分析
    // ------------------------------------------------------------------------
    static inline bool IsDirectBaseShieldBrick(int side, int x, int y)
    {
        int by0 = (side == Blue) ? 0 : 8;
        int by1 = (side == Blue) ? 1 : 7;
        return (y == by0 && (x == 3 || x == 5)) || (y == by1 && x == 4);
    }

    static inline bool IsCornerBaseShieldBrick(int side, int x, int y)
    {
        int by1 = (side == Blue) ? 1 : 7;
        return (y == by1 && (x == 3 || x == 5));
    }

    static void ComputeBaseDistDial(const FastState& s, int targetBaseSide, int dist[9][9], int bricksNeeded[9][9])
    {
        for (int y = 0; y < 9; y++)
            for (int x = 0; x < 9; x++) { dist[y][x] = INF_DIST; bricksNeeded[y][x] = 99; }

        int tbx = baseX[targetBaseSide], tby = baseY[targetBaseSide];
        int ownBaseSide = 1 - targetBaseSide;
        int obx = baseX[ownBaseSide], oby = baseY[ownBaseSide];

        uint8_t bq[60][81];
        int bsz[60] = {};
        int minB = INF_DIST, maxB = 0;

        auto pushCell = [&](int x, int y, int d, int br) {
            if (d < INF_DIST && (d < dist[y][x] || (d == dist[y][x] && br < bricksNeeded[y][x])))
            {
                bool first = (d < dist[y][x]);
                dist[y][x] = d;
                bricksNeeded[y][x] = br;
                if (first)
                {
                    bq[d][bsz[d]++] = (uint8_t)(y * 9 + x);
                    if (d < minB) minB = d;
                    if (d > maxB) maxB = d;
                }
            }
        };

        for (int dir = 0; dir < 4; dir++)
        {
            int x = tbx, y = tby, bricks = 0;
            while (true)
            {
                x += dx[dir]; y += dy[dir];
                if (x < 0 || x >= 9 || y < 0 || y >= 9) break;
                uint8_t it = s.grid[y][x];
                if (it & Steel) break;
                if (x == obx && y == oby) break;
                if (it & Water) continue;
                pushCell(x, y, bricks * 2 + 1, bricks);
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
                int nd = d + (uIsBrick ? 2 : 1);
                int nb = bricksNeeded[uy][ux] + (uIsBrick ? 1 : 0);
                if (nd >= INF_DIST) continue;
                for (int dir = 0; dir < 4; dir++)
                {
                    int vx = ux + dx[dir], vy = uy + dy[dir];
                    if (vx < 0 || vx >= 9 || vy < 0 || vy >= 9) continue;
                    uint8_t vit = s.grid[vy][vx];
                    if ((vit & Steel) || (vit & Water)) continue;
                    if ((vx == obx && vy == oby) || (vx == tbx && vy == tby)) continue;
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

    static const int TD_CACHE_SZ = 512, TD_CACHE_MASK = 511;
    struct TerrainDistEntry
    {
        uint64_t key;
        int distToRed[9][9];
        int brToRed[9][9];
        int distToBlue[9][9];
        int brToBlue[9][9];
    };
    static TerrainDistEntry g_tdCache[TD_CACHE_SZ];

    static inline const TerrainDistEntry& GetTerrainDistCached(const FastState& s)
    {
        uint64_t key = s.TerrainHash();
        TerrainDistEntry& e = g_tdCache[key & TD_CACHE_MASK];
        if (e.key != key)
        {
            ComputeBaseDistDial(s, Red,  e.distToRed,  e.brToRed);
            ComputeBaseDistDial(s, Blue, e.distToBlue, e.brToBlue);
            e.key = key;
        }
        return e;
    }

    static bool NeedsOwnDirectShieldExit(const FastState& s, int side, int sx, int sy, int detourThresh = 4)
    {
        const TerrainDistEntry& td = GetTerrainDistCached(s);
        const int (*distWith)[9] = (side == Blue) ? td.distToRed : td.distToBlue;
        int dWith = distWith[sy][sx];
        if (dWith >= INF_DIST) return true;
        FastState tmp = s;
        int by0 = (side == Blue) ? 0 : 8, by1 = (side == Blue) ? 1 : 7;
        const int sbx[3] = { 3, 5, 4 }, sby[3] = { by0, by0, by1 };
        for (int k = 0; k < 3; k++)
            if (tmp.grid[sby[k]][sbx[k]] & Brick) tmp.grid[sby[k]][sbx[k]] = Steel;
        int distNo[9][9], brNo[9][9];
        ComputeBaseDistDial(tmp, 1 - side, distNo, brNo);
        int dNo = distNo[sy][sx];
        return (dNo >= INF_DIST || dNo >= dWith + detourThresh);
    }

    static inline bool ClearLineOfSight(const FastState& s, int x1, int y1, int x2, int y2, int& outDirFrom1)
    {
        outDirFrom1 = -1;
        if ((x1 != x2 && y1 != y2) || (x1 == x2 && y1 == y2)) return false;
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

    static inline void ComputeEnemyLoadedRayMap(const FastState& s, int side, uint8_t outRay[9][9])
    {
        memset(outRay, 0, 81);
        int enemy = 1 - side;
        for (int et = 0; et < 2; et++)
        {
            if (!s.alive[enemy][et] || s.cd[enemy][et] != 0) continue;
            int ex = s.tx[enemy][et], ey = s.ty[enemy][et];
            for (int dir = 0; dir < 4; dir++)
            {
                int cx = ex, cy = ey;
                while (true)
                {
                    cx += dx[dir]; cy += dy[dir];
                    if (cx < 0 || cx >= 9 || cy < 0 || cy >= 9) break;
                    uint8_t it = s.grid[cy][cx];
                    if (it == None) { outRay[cy][cx] = 1; continue; }
                    if (it == Water) continue;
                    outRay[cy][cx] = 1;
                    break;
                }
            }
        }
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
                if (!ClearLineOfSight(s, x, y, baseX[1 - side], baseY[1 - side], dir)) return 2;
            }
            return d;
        }
        for (int dir = 0; dir < 4; dir++)
        {
            int nx = x + dx[dir], ny = y + dy[dir];
            if (nx >= 0 && nx < 9 && ny >= 0 && ny < 9 && s.grid[ny][nx] == None)
                if (dist[ny][nx] == d - 1) return d;
        }
        return d + 1;
    }

    struct SurvivalInfo
    {
        int activeThreats = 0;
        int safeEscapes = 0;
        bool crossfire1v2 = false;
        bool trappedDead = false;
        bool exposedOnCd = false;
        bool overlapDanger = false;
        bool peekDangerOnCd = false;
        bool safeEnemyOverlap = false;
    };

    static SurvivalInfo AnalyzeTankSurvival(const FastState& s, int side, int tank)
    {
        SurvivalInfo info;
        if (!s.alive[side][tank]) return info;
        int enemy = 1 - side;
        int x = s.tx[side][tank], y = s.ty[side][tank];
        bool multiHere = !!(s.grid[y][x] & (s.grid[y][x] - 1));
        bool ovWithEnemy = false;
        int threatAxes = 0;

        for (int et = 0; et < 2; et++)
        {
            if (!s.alive[enemy][et]) continue;
            if (s.tx[enemy][et] == x && s.ty[enemy][et] == y) { ovWithEnemy = true; continue; }
            if (s.cd[enemy][et]) continue;
            int dirFromEn = -1;
            if (ClearLineOfSight(s, s.tx[enemy][et], s.ty[enemy][et], x, y, dirFromEn))
            {
                info.activeThreats++;
                threatAxes |= (dirFromEn % 2 == 0) ? 1 : 2;
            }
        }

        auto countSafeMoves = [&](int badAxesMask) -> int {
            int cnt = 0;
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
                    if (ClearLineOfSight(s, s.tx[enemy][et], s.ty[enemy][et], nx, ny, d2)) { safe = false; break; }
                }
                if (safe) cnt++;
            }
            return cnt;
        };

        info.safeEscapes = (threatAxes > 0) ? countSafeMoves(threatAxes) : 2;
        if (threatAxes == 3) { info.crossfire1v2 = true; info.trappedDead = true; }
        if (multiHere && info.activeThreats > 0)
        {
            info.overlapDanger = true;
            if (info.safeEscapes == 0) info.trappedDead = true;
        }
        if (ovWithEnemy && info.activeThreats == 0) info.safeEnemyOverlap = true;
        if (s.cd[side][tank] && info.activeThreats > 0)
        {
            info.exposedOnCd = true;
            if (info.safeEscapes == 0) info.trappedDead = true;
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

    static bool HasValidFrontlineBreach(const FastState& s, int side, int tank, const int distOwn[9][9])
    {
        if (!s.alive[side][tank] || s.cd[side][tank] != 0) return false;
        int x = s.tx[side][tank], y = s.ty[side][tank], d0 = distOwn[y][x];
        int enemy = 1 - side;
        for (int dir = 0; dir < 4; dir++)
        {
            int cx = x + dx[dir], cy = y + dy[dir];
            if (cx < 0 || cx >= 9 || cy < 0 || cy >= 9) continue;
            if (!(s.grid[cy][cx] & Brick)) continue;
            if (distOwn[cy][cx] >= d0) continue;
            int fx = cx + dx[dir], fy = cy + dy[dir];
            if (fx < 0 || fx >= 9 || fy < 0 || fy >= 9) continue;
            uint8_t fit = s.grid[fy][fx];
            if ((fit & Steel) || (fit & Water)) continue;

            int fdx = dx[dir], fdy = dy[dir];
            int pdx = (fdx == 0) ? 1 : 0, pdy = (fdy == 0) ? 1 : 0;
            int minPerp = 99;
            bool enOnFar = false, hasCd1Near = false, hasLoadedNear = false;
            for (int et = 0; et < 2; et++)
            {
                if (!s.alive[enemy][et]) continue;
                int fwd = (s.tx[enemy][et] - cx) * fdx + (s.ty[enemy][et] - cy) * fdy;
                int perp = std::abs((s.tx[enemy][et] - cx) * pdx + (s.ty[enemy][et] - cy) * pdy);
                if (fwd >= 1 && fwd <= 3)
                {
                    enOnFar = true;
                    if (perp < minPerp) minPerp = perp;
                    if (perp <= 1) { if (s.cd[enemy][et]) hasCd1Near = true; else hasLoadedNear = true; }
                }
            }
            if (enOnFar && (minPerp >= 2 || (hasCd1Near && !hasLoadedNear))) return true;
        }
        return false;
    }

    // ------------------------------------------------------------------------
    // 3. EgoSpatialDualNetV4 (15,873 参数，~43KB Base64 内嵌)
    // ------------------------------------------------------------------------
    static const int TP_DIM    = 150;
    static const int TV_DIM    = 16;
    static const int BP_DIM    = 60;
    static const int BV_DIM    = 8;
    static const int DENSE_DIM = 60;
    static const int TRUNK_IN  = DENSE_DIM + TV_DIM * 2 + BV_DIM * 2; // 108
    static const int H1_DIM    = 64;
    static const int H2_DIM    = 32;
    static const int LOCAL_DIM = 32;
    static const int PH_DIM    = 32;
    static const int ACT_DIM   = 9;

    struct SmallSparse { uint8_t idx[60]; uint8_t cnt; };
    struct SideInputV4
    {
        float dense[DENSE_DIM];
        SmallSparse tp[2];
        uint8_t tankAliveOrd[2];
        SmallSparse bpOwn;
        SmallSparse bpEn;
    };

    struct EgoSpatialDualNetV4
    {
        float Wtv[TP_DIM][TV_DIM];
        float btv[TV_DIM];
        float Wbv[BP_DIM][BV_DIM];
        float bbv[BV_DIM];
        float W1[H1_DIM][TRUNK_IN];
        float b1[H1_DIM];
        float W2[H2_DIM][H1_DIM];
        float W3[H2_DIM];
        float Wpg[PH_DIM][H1_DIM];
        float Wpt[PH_DIM][TV_DIM];
        float Wpl[PH_DIM][LOCAL_DIM];
        float bp[PH_DIM];
        float Wpo[ACT_DIM][PH_DIM];
        float bpo[ACT_DIM];

        static inline float ClippedReLU(float x) { return (x <= 0.0f) ? 0.0f : ((x >= 2.0f) ? 2.0f : x); }

        inline void EncodeTankPatch(const SmallSparse& sp, bool alive, float out[TV_DIM]) const
        {
            if (!alive) { memset(out, 0, sizeof(float) * TV_DIM); return; }
            for (int i = 0; i < TV_DIM; i++) out[i] = btv[i];
            for (int k = 0; k < (int)sp.cnt; k++)
            {
                const float* row = Wtv[sp.idx[k]];
                for (int i = 0; i < TV_DIM; i++) out[i] += row[i];
            }
            for (int i = 0; i < TV_DIM; i++) out[i] = ClippedReLU(out[i]);
        }

        inline void EncodeBasePatch(const SmallSparse& sp, float out[BV_DIM]) const
        {
            for (int i = 0; i < BV_DIM; i++) out[i] = bbv[i];
            for (int k = 0; k < (int)sp.cnt; k++)
            {
                const float* row = Wbv[sp.idx[k]];
                for (int i = 0; i < BV_DIM; i++) out[i] += row[i];
            }
            for (int i = 0; i < BV_DIM; i++) out[i] = ClippedReLU(out[i]);
        }

        inline void ComputeBothPerspectives(const SideInputV4& inB, const SideInputV4& inR,
                                            float outHB[H1_DIM], float outHR[H1_DIM],
                                            float outTvB[2][TV_DIM] = nullptr, float outTvR[2][TV_DIM] = nullptr) const
        {
            float xB[TRUNK_IN], xR[TRUNK_IN];
            memcpy(xB, inB.dense, sizeof(float) * DENSE_DIM);
            memcpy(xR, inR.dense, sizeof(float) * DENSE_DIM);

            float tvB0[TV_DIM], tvB1[TV_DIM], tvR0[TV_DIM], tvR1[TV_DIM];
            float bvBlue[BV_DIM], bvRed[BV_DIM];
            EncodeTankPatch(inB.tp[0], inB.tankAliveOrd[0] != 0, tvB0);
            EncodeTankPatch(inB.tp[1], inB.tankAliveOrd[1] != 0, tvB1);
            EncodeTankPatch(inR.tp[0], inR.tankAliveOrd[0] != 0, tvR0);
            EncodeTankPatch(inR.tp[1], inR.tankAliveOrd[1] != 0, tvR1);
            EncodeBasePatch(inB.bpOwn, bvBlue);
            EncodeBasePatch(inB.bpEn,  bvRed);

            memcpy(xB + DENSE_DIM, tvB0, sizeof(tvB0));
            memcpy(xB + DENSE_DIM + TV_DIM, tvB1, sizeof(tvB1));
            memcpy(xB + DENSE_DIM + TV_DIM * 2, bvBlue, sizeof(bvBlue));
            memcpy(xB + DENSE_DIM + TV_DIM * 2 + BV_DIM, bvRed, sizeof(bvRed));

            memcpy(xR + DENSE_DIM, tvR0, sizeof(tvR0));
            memcpy(xR + DENSE_DIM + TV_DIM, tvR1, sizeof(tvR1));
            memcpy(xR + DENSE_DIM + TV_DIM * 2, bvRed, sizeof(bvRed));
            memcpy(xR + DENSE_DIM + TV_DIM * 2 + BV_DIM, bvBlue, sizeof(bvBlue));

            if (outTvB) { memcpy(outTvB[0], tvB0, sizeof(tvB0)); memcpy(outTvB[1], tvB1, sizeof(tvB1)); }
            if (outTvR) { memcpy(outTvR[0], tvR0, sizeof(tvR0)); memcpy(outTvR[1], tvR1, sizeof(tvR1)); }

            for (int i = 0; i < H1_DIM; i++)
            {
                float sB = b1[i], sR = b1[i];
                const float* row = W1[i];
                for (int j = 0; j < TRUNK_IN; j++)
                {
                    float w = row[j];
                    sB += w * xB[j];
                    sR += w * xR[j];
                }
                outHB[i] = ClippedReLU(sB);
                outHR[i] = ClippedReLU(sR);
            }
        }

        inline double PredictBlueProb(const SideInputV4& inB, const SideInputV4& inR) const
        {
            float hB[H1_DIM], hR[H1_DIM];
            ComputeBothPerspectives(inB, inR, hB, hR);
            float d1[H1_DIM];
            for (int i = 0; i < H1_DIM; i++) d1[i] = hB[i] - hR[i];
            float logit = 0.0f;
            for (int i = 0; i < H2_DIM; i++)
            {
                float s = 0.0f;
                const float* row = W2[i];
                for (int j = 0; j < H1_DIM; j++) s += row[j] * d1[j];
                logit += W3[i] * std::tanh(s);
            }
            logit = std::max(-12.0f, std::min(12.0f, logit));
            return 1.0 / (1.0 + std::exp(-(double)logit));
        }

        inline void PredictPolicyLogits(const float hSide[H1_DIM], const float tvTank[TV_DIM],
                                        const float loc[LOCAL_DIM], float outLogits[ACT_DIM]) const
        {
            float ph[PH_DIM];
            for (int i = 0; i < PH_DIM; i++)
            {
                float s = bp[i];
                const float* rg = Wpg[i];
                const float* rt = Wpt[i];
                const float* rl = Wpl[i];
                for (int j = 0; j < H1_DIM; j++) s += rg[j] * hSide[j];
                for (int j = 0; j < TV_DIM; j++) s += rt[j] * tvTank[j];
                for (int j = 0; j < LOCAL_DIM; j++) s += rl[j] * loc[j];
                ph[i] = (s > 0.0f) ? s : 0.0f;
            }
            for (int a = 0; a < ACT_DIM; a++)
            {
                float s = bpo[a];
                const float* ro = Wpo[a];
                for (int j = 0; j < PH_DIM; j++) s += ro[j] * ph[j];
                outLogits[a] = s;
            }
        }
    };

    static_assert(sizeof(EgoSpatialDualNetV4) == 15873 * sizeof(float), "EgoSpatialDualNetV4 layout mismatch!");

    // Auto-generated Bot21 V4 Joint-Tree-Matrix Anti-Stalemate Dual-Head NNUE (15873 params, int16x2048)
// Unseen-Game ValBCE=0.62156 ValAcc=0.6867 PolTop1=0.5982 VsBot20=0.7200 VsBot16=0.8792 Rec(nnW=0.85, polW=0.55) Samples=165000


static const char BOT21_WEIGHTS_INT16_B64[] =
  "GgA+AHEADABjAHUASQBZAIUAbgCpABwABABFAP3/ff9eAMAATAA1AH3/LACTAQcA7v8iALIA8ABLAHUAkf+u/wcASQE8/mEARAG3AxH90gD1ABQANQBDABIA"
  "ZABAAlj+bgA8APz/PACy/zEAgQGl/0wACQBxAWYAXwD3AJ3/hABLAE4AfQAFAJgARwBiAEwAcwA7ANsASQDS/1IA7v8QAF8A9P9uAML/1P9JAJEAwgCn/ysA"
  "sf8tAO3/U/90ANv/WwAHAWIACQCBAOD/5ABTAKv/xv9GAPMAy//jAKf/+/8OAI8B/v2l/wwBEwLg+8UBFQDc/A//NgAYAdj+hQFw/2sAHwF7AAwAdADh/9gA"
  "QACFAM7/bQDQABYACwHm/78AXQBMAEAA4v9VADgAVwCPALf/VADh/6f/5/+n/6EALgCt/0wAxgDP/2//DgF9AZ8Avv/K/tr/6v/Q/nEA0QDP+eYAxv+NABQA"
  "dgA3AHsCbgHN/yUAFQEhAMr+JwJc/6T46QAiBwb+iwO0/of9bgBo/nMBKvsI/4f+gwHKA2L/HP3KAC4AiADy/+f+bACuAVP/OwI0/30Am/6S/iMCAgNQAJj/"
  "DwAwAOj/EAAxATsBVf/A/zn+ZABC/qL+2gBtAvr/ZQC8/18A5v9iAJkAggCp/xoAjP9fAE4AQ/8IAQsAtQA4AZP/3v/K/y0CEgBrAcD/TP+zAFkBmgJA/2YB"
  "rgFIAAT1Hf8K/gr2mQDt/BH/xv/7/l0BWgVOATUDAvqNAkQA6wDM//r/xv//AEwAUAFs//YBkwBcAGQCH/8VAWIC7P97AI3/IwDQ/3QAZgBkAAQAiADC/7AA"
  "RABv/0IBt/8fALkA9QBCABAAu/+X/24AGAA5ADUADAD2/2f/RgCF/zgAPf+n/woA9/80AHkAlQCnAAYAfgBsADQAYv9AAPUA6f8N+GsAZwDQ/JD/k/9uAHMA"
  "4gDxAEgDsAHIAK/+kgHn/zb/9f/i//z/OQBaAIsAfQCXAJEAdQD5/xn/PgAWAZT/xQCDAAgAHwDW/6z/UgDy/yEARAC1ANH/of93AB7/0v9fACcAUgA8AH//"
  "AgCCACwA9/8EAMwA2v8bADwAq//9AFYApgDvAPL/mv8UAKkA4AD0/9UABwA5AF8Am/91AJgAvP+UAE/+SgCb/9j/tgDHAAkAOABmACsAFgDD/yQAwAAtAKgA"
  "zQD+/wAA5f+7ACABhP/9AIAAewAxAPP/q//p/5wATwBqACoAif/E/30ATAB3AFYAEQEpACoANQBg/9H/OQDY/7//CgAOAM8A+v99AM3/0v/Q/8//AwDw/94A"
  "GAE9AEUBOgEWAH7/7f9PACMBAACQAJT//f99AO//5v9EAJYB7QFr/Cv/mwA+/af/WQXo/0n9Af/F/u8AWP8AAZUCVwD+AZAAHgACAMr/7v/jAF7/3gACAJH/"
  "5gAvAM//cP87AD8Agf8UAC8AkAD6/+cAxv///+7/6v83ACAAdQCs/3sAFf9s/6//ygAFAFL/v/4TAK3/4P/t/z7/RgBkAWMBvwDf/pP9VQDBAmEBUv8V/139"
  "CwUoAFb+DP5iBNcArf+gAW4BaP+G/2v/XAAw/uwA8P7+/xb/1P47AeD+QQEk/44A1PyG/wIAbP5WAO//bQI7BM4CZfxAA3v+QwGCAKX/lQAW//X/qv+2ALr/"
  "wf+vAP7/pf9T/+IBnP+O/wkAa/8vAFn/cgCu/zoBvf+uADYA9/+K/9f/IgAvAOz/kAB3/w4BR/62AO//3gFKAV4BoQDq/+H/FQJ0Arj/zAC9AWIAzPkeA04C"
  "iAHyBLIACgNA/5X/VQEyATX+kQLg9of/qQCxAB7/NgHu/9MAyQFwAR0AHgHR//MANAK+/3IArwKFAAYAnv+JAJr/7ADQ/6sAm/+lAH7/jf+z/xcAGwBVAXAA"
  "KwBLADEASgANAUf/y/+XAPAA3ACF/3P/iP/z/3oAsP8w/s7+xADy/zkA1QBgAP3/WQDi/z4Awv+g/yYAjABXACH6SwEYAoQAfAATAcoBfQAm/13/v/+LAEIB"
  "C/42AD0APP7J/ucA5/+NAOgAqQByANr/z/9jAF0Aaf/9/4oANQA7AOf/LQBTAA4Bj/+7/3QAUQD+AKr/H/9P/87/cADN/4YA3P+AAokAgADv/9sA4QCpALz/"
  "kgB1AR4AcQDQ/wECIwMoASgDXAEc/2cAz/7z/7r/GP0QAFIBNwIz/Uj/fgECAM762f66/W7/9AHm/YT9GgCq+xECcgM9/d76rACf/moCfv/kAJUC7AIBADf+"
  "3v6w/Tv/hgJC/8oB2v/D/1QApQDIAf8BqQDmAMD/zP+mAFgAjQFyAp//LQAAAcT/9v/hAUj+xv/IAdD+Rv/s/Zv+VALCALkC/f8pAMwAiP/wAPkAygK/+30C"
  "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"
;

    static EgoSpatialDualNetV4 g_net;
    static bool g_netLoaded = false;

    static void InitNNUEWeights()
    {
        if (g_netLoaded) return;
        static int8_t dec[256];
        memset(dec, -1, sizeof(dec));
        const char* tbl = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
        for (int i = 0; i < 64; i++) dec[(unsigned char)tbl[i]] = (int8_t)i;

        const size_t nParams = sizeof(EgoSpatialDualNetV4) / sizeof(float);
        vector<uint8_t> bytes;
        bytes.reserve(nParams * 2 + 8);
        uint32_t acc = 0;
        int bits = 0;
        for (const char* p = BOT21_WEIGHTS_INT16_B64; *p; ++p)
        {
            int8_t v = dec[(unsigned char)*p];
            if (v < 0) continue;
            acc = (acc << 6) | (uint32_t)v;
            bits += 6;
            if (bits >= 8) { bits -= 8; bytes.push_back((uint8_t)((acc >> bits) & 0xFF)); }
        }
        float* dst = (float*)&g_net;
        for (size_t i = 0; i < nParams && (i * 2 + 1) < bytes.size(); i++)
        {
            int16_t q = (int16_t)((uint16_t)bytes[i * 2] | ((uint16_t)bytes[i * 2 + 1] << 8));
            dst[i] = (float)q * (1.0f / 2048.0f);
        }
        g_netLoaded = true;
    }

    static void ExtractTankPatchV4(const FastState& s, int side, int tank, const uint8_t enRay[9][9], SmallSparse& sp)
    {
        sp.cnt = 0;
        if (!s.alive[side][tank]) return;
        int cx = s.tx[side][tank], cy = s.ty[side][tank], enemy = 1 - side;
        int sx = (side == Blue) ? 1 : -1, sy = (side == Blue) ? 1 : -1;
        uint8_t allyMask = (uint8_t)tankItemTypes[side][1 - tank];
        for (int dr = -2; dr <= 2; dr++)
            for (int dc = -2; dc <= 2; dc++)
            {
                int wx = cx + dc * sx, wy = cy + dr * sy;
                int cell = (dr + 2) * 5 + (dc + 2);
                if (wx < 0 || wx >= 9 || wy < 0 || wy >= 9) { sp.idx[sp.cnt++] = (uint8_t)(25 + cell); continue; }
                uint8_t it = s.grid[wy][wx];
                if (it & Brick) sp.idx[sp.cnt++] = (uint8_t)(cell);
                else if ((it & Steel) || (it & Water)) sp.idx[sp.cnt++] = (uint8_t)(25 + cell);
                for (int et = 0; et < 2; et++)
                    if (s.alive[enemy][et] && s.tx[enemy][et] == wx && s.ty[enemy][et] == wy)
                    {
                        sp.idx[sp.cnt++] = (uint8_t)((s.cd[enemy][et] == 0 ? 50 : 75) + cell);
                        break;
                    }
                if (it & allyMask) sp.idx[sp.cnt++] = (uint8_t)(100 + cell);
                if (enRay[wy][wx]) sp.idx[sp.cnt++] = (uint8_t)(125 + cell);
            }
    }

    static void ExtractBasePatch(const FastState& s, int baseSide, SmallSparse& sp)
    {
        sp.cnt = 0;
        int enemy = 1 - baseSide;
        int sx = (baseSide == Blue) ? 1 : -1, sy = (baseSide == Blue) ? 1 : -1;
        int bx = baseX[baseSide], by = baseY[baseSide];
        uint8_t ownMask = (uint8_t)(tankItemTypes[baseSide][0] | tankItemTypes[baseSide][1]);
        uint8_t enMask  = (uint8_t)(tankItemTypes[enemy][0] | tankItemTypes[enemy][1]);
        for (int dr = 0; dr < 3; dr++)
            for (int dc = -2; dc <= 2; dc++)
            {
                int wx = bx + dc * sx, wy = by + dr * sy;
                if (wx < 0 || wx >= 9 || wy < 0 || wy >= 9) continue;
                int cell = dr * 5 + (dc + 2);
                uint8_t it = s.grid[wy][wx];
                if (it & Brick) sp.idx[sp.cnt++] = (uint8_t)(cell);
                else if ((it & Steel) || (it & Water)) sp.idx[sp.cnt++] = (uint8_t)(15 + cell);
                if (it & ownMask) sp.idx[sp.cnt++] = (uint8_t)(30 + cell);
                if (it & enMask)  sp.idx[sp.cnt++] = (uint8_t)(45 + cell);
            }
    }

    static void ExtractLocalTankFeaturesV4(const FastState& s, int side, int tank,
                                           const int distOwn[9][9], int enMin,
                                           const SurvivalInfo& sv, const uint8_t enRay[9][9],
                                           float out[LOCAL_DIM])
    {
        memset(out, 0, sizeof(float) * LOCAL_DIM);
        if (!s.alive[side][tank]) return;
        int enemy = 1 - side, x = s.tx[side][tank], y = s.ty[side][tank], d0 = distOwn[y][x];
        uint8_t allyMask = (uint8_t)tankItemTypes[side][1 - tank];
        uint8_t enMask = (uint8_t)(tankItemTypes[enemy][0] | tankItemTypes[enemy][1]);

        out[0] = (s.cd[side][tank] == 0) ? 1.0f : 0.0f;
        out[1] = std::min(d0, 25) / 25.0f;
        out[2] = std::min(enMin, 25) / 25.0f;
        out[3] = sv.exposedOnCd ? 1.0f : 0.0f;
        out[4] = (sv.activeThreats > 0) ? 1.0f : 0.0f;
        out[5] = sv.peekDangerOnCd ? 1.0f : 0.0f;
        out[6] = std::min(sv.safeEscapes, 2) / 2.0f;
        out[7] = (d0 <= enMin) ? 1.0f : 0.0f;

        for (int cd = 0; cd < 4; cd++)
        {
            int wd = canonToWorldDir[side][cd];
            int nx = x + dx[wd], ny = y + dy[wd];
            bool canM = (nx >= 0 && nx < 9 && ny >= 0 && ny < 9 && s.grid[ny][nx] == None);
            out[8 + cd] = canM ? 1.0f : 0.0f;
            out[12 + cd] = canM ? std::max(-1.0f, std::min(1.0f, (float)(d0 - distOwn[ny][nx]) / 2.0f)) : -1.0f;
            out[28 + cd] = (canM && enRay[ny][nx]) ? 1.0f : 0.0f;

            bool hBase = false, hEn = false, hBrPath = false, hForb = false, nearEn = false;
            int cx = x, cy = y;
            while (true)
            {
                cx += dx[wd]; cy += dy[wd];
                if (cx < 0 || cx >= 9 || cy < 0 || cy >= 9) break;
                uint8_t it = s.grid[cy][cx];
                if (!nearEn)
                    for (int et = 0; et < 2; et++)
                        if (s.alive[enemy][et] && std::abs(s.tx[enemy][et] - cx) + std::abs(s.ty[enemy][et] - cy) <= 1)
                            { nearEn = true; break; }
                if (it != None && it != Water)
                {
                    if (cx == baseX[enemy] && cy == baseY[enemy]) hBase = true;
                    else if (it & enMask) hEn = true;
                    else if (it & Brick) { if (distOwn[cy][cx] < d0) hBrPath = true; if (IsDirectBaseShieldBrick(side, cx, cy)) hForb = true; }
                    else if ((cx == baseX[side] && cy == baseY[side]) || (it & allyMask)) hForb = true;
                    break;
                }
            }
            out[16 + cd] = hBase ? 1.0f : (hEn ? 0.85f : (nearEn ? 0.50f : 0.0f));
            out[20 + cd] = hBrPath ? 1.0f : 0.0f;
            out[24 + cd] = hForb ? 1.0f : 0.0f;
        }
    }

    static void ExtractFullInputV4(const FastState& s, SideInputV4& inB, SideInputV4& inR,
                                   double* outHeurV4Blue = nullptr,
                                   int outOrderB[2] = nullptr, int outOrderR[2] = nullptr,
                                   const TerrainDistEntry* tdOpt = nullptr,
                                   const uint8_t (*preRayB)[9] = nullptr, const uint8_t (*preRayR)[9] = nullptr)
    {
        const TerrainDistEntry& td = tdOpt ? *tdOpt : GetTerrainDistCached(s);
        const int (*distToRed)[9]  = td.distToRed;
        const int (*brToRed)[9]    = td.brToRed;
        const int (*distToBlue)[9] = td.distToBlue;
        const int (*brToBlue)[9]   = td.brToBlue;

        uint8_t rayBBuf[9][9], rayRBuf[9][9];
        const uint8_t (*enRayB)[9] = preRayB ? preRayB : (ComputeEnemyLoadedRayMap(s, Blue, rayBBuf), rayBBuf);
        const uint8_t (*enRayR)[9] = preRayR ? preRayR : (ComputeEnemyLoadedRayMap(s, Red,  rayRBuf), rayRBuf);

        SmallSparse bpBlue, bpRed;
        ExtractBasePatch(s, Blue, bpBlue);
        ExtractBasePatch(s, Red,  bpRed);
        inB.bpOwn = bpBlue; inB.bpEn = bpRed;
        inR.bpOwn = bpRed;  inR.bpEn = bpBlue;

        int ttk[2][2];
        SurvivalInfo surv[2][2];
        for (int t = 0; t < 2; t++)
        {
            ttk[Blue][t]  = EstimateTankTTK(s, Blue, t, distToRed);
            ttk[Red][t]   = EstimateTankTTK(s, Red,  t, distToBlue);
            surv[Blue][t] = AnalyzeTankSurvival(s, Blue, t);
            surv[Red][t]  = AnalyzeTankSurvival(s, Red,  t);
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

        auto fillSide = [&](int side, const int distOwn[9][9], const int brOwn[9][9],
                            const int distEn[9][9], const uint8_t enRay[9][9],
                            SideInputV4& dst, int* outOrd) -> double {
            int enemy = 1 - side;
            int ebx = baseX[enemy], eby = baseY[enemy];
            int obx = baseX[side],  oby = baseY[side];
            float* out = dst.dense;

            int order[2] = { 0, 1 };
            auto keyTank = [&](int t) {
                return !s.alive[side][t] ? 10000
                     : (ttk[side][t] * 100 + std::abs(s.tx[side][t] - ebx) + std::abs(s.ty[side][t] - eby));
            };
            if (keyTank(1) < keyTank(0)) std::swap(order[0], order[1]);
            if (outOrd) { outOrd[0] = order[0]; outOrd[1] = order[1]; }

            for (int k = 0; k < 2; k++)
            {
                int t = order[k], base = k * 14;
                dst.tankAliveOrd[k] = s.alive[side][t];
                ExtractTankPatchV4(s, side, t, enRay, dst.tp[k]);
                if (!s.alive[side][t])
                {
                    out[base + 0] = 0.0f; out[base + 1] = 0.0f; out[base + 2] = 1.0f; out[base + 3] = 1.0f;
                    for (int z = 4; z < 14; z++) out[base + z] = 0.0f;
                    out[base + 11] = 1.0f;
                    out[44 + k] = out[46 + k] = out[48 + k] = 0.0f;
                    continue;
                }
                int x = s.tx[side][t], y = s.ty[side][t];
                int d = ttk[side][t], br = brOwn[y][x], mob = 0;
                for (int dir = 0; dir < 4; dir++)
                {
                    int nx = x + dx[dir], ny = y + dy[dir];
                    if (nx >= 0 && nx < 9 && ny >= 0 && ny < 9 && s.grid[ny][nx] == None) mob++;
                }
                int manh = std::abs(x - ebx) + std::abs(y - eby), ld = -1;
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
                out[44 + k] = (surv[side][t].exposedOnCd && !surv[side][t].trappedDead) ? 1.0f : 0.0f;
                out[46 + k] = HasValidFrontlineBreach(s, side, t, distOwn) ? 1.0f : 0.0f;
                out[48 + k] = std::min(surv[side][t].safeEscapes, 2) / 2.0f;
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

            int byIn = (side == Blue) ? 1 : 7, directShield = 0, baseBricks = 0;
            if (s.grid[oby][3] & Brick) { baseBricks++; directShield++; }
            if (s.grid[oby][5] & Brick) { baseBricks++; directShield++; }
            if (s.grid[byIn][4] & Brick) { baseBricks++; directShield++; }
            if (s.grid[byIn][3] & Brick) baseBricks++;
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

            double defTotalV4 = 0.0, cancelCreepRisk = 0.0;
            for (int et = 0; et < 2; et++)
            {
                if (!s.alive[enemy][et]) continue;
                bool crit = (ttk[enemy][et] < ownMin && ttk[enemy][et] <= 8) || (ttk[enemy][et] <= 5);
                if (!crit) continue;
                int ex = s.tx[enemy][et], ey = s.ty[enemy][et], rX[4], rY[4], rLen = 0, cx = ex, cy = ey;
                for (int step = 0; step < 3; step++)
                {
                    int bnx = -1, bny = -1, bnd = distEn[cy][cx];
                    for (int d = 0; d < 4; d++)
                    {
                        int nx = cx + dx[d], ny = cy + dy[d];
                        if (nx >= 0 && nx < 9 && ny >= 0 && ny < 9 && distEn[ny][nx] < bnd) { bnd = distEn[ny][nx]; bnx = nx; bny = ny; }
                    }
                    if (bnx == -1) break;
                    rX[rLen] = bnx; rY[rLen] = bny; rLen++; cx = bnx; cy = bny;
                }
                double urgency = (ttk[enemy][et] <= 3) ? 1.85 : 1.05, bestDef = 0.0;
                int defendersWithRealThreat = 0;
                bool hasOnlyFrontalStandoff = false;
                for (int mt = 0; mt < 2; mt++)
                {
                    if (!s.alive[side][mt] || ttk[side][mt] < ttk[enemy][et]) continue;
                    int mx = s.tx[side][mt], my = s.ty[side][mt], ld = -1;
                    double dv = 0.0;
                    if (ClearLineOfSight(s, mx, my, ex, ey, ld))
                    {
                        bool sameAxisAdvance = (rLen > 0) && (((rX[0] - ex) * dx[ld] + (rY[0] - ey) * dy[ld]) != 0);
                        if (s.cd[side][mt] == 0 && s.cd[enemy][et] == 1) { dv = 8200.0; defendersWithRealThreat++; }
                        else if (s.cd[side][mt] == 0 && s.cd[enemy][et] == 0)
                        {
                            if (sameAxisAdvance) { dv = 950.0; hasOnlyFrontalStandoff = true; }
                            else { dv = 5200.0; defendersWithRealThreat++; }
                        }
                        else dv = 900.0;
                    }
                    else
                    {
                        for (int k = 0; k < rLen; k++)
                        {
                            if (mx == rX[k] && my == rY[k]) { dv = (s.cd[side][mt] == 0) ? 3800.0 : 1600.0; break; }
                            if (ClearLineOfSight(s, mx, my, rX[k], rY[k], ld))
                            {
                                dv = ((s.cd[side][mt] == 0) ? 5400.0 : 1400.0) / (1.0 + 0.35 * k);
                                if (s.cd[side][mt] == 0 && k <= 1) defendersWithRealThreat++;
                                break;
                            }
                        }
                        if (dv == 0.0 && rLen > 0 && ttk[enemy][et] < ownMin)
                        {
                            int dRoute = 99;
                            for (int k = 0; k < rLen; k++) dRoute = std::min(dRoute, std::abs(mx - rX[k]) + std::abs(my - rY[k]));
                            dv = std::max(0.0, (5.0 - dRoute) * 520.0);
                        }
                    }
                    if (dv > bestDef) bestDef = dv;
                }
                if (defendersWithRealThreat >= 2) bestDef += 3200.0;
                if (defendersWithRealThreat == 0 && hasOnlyFrontalStandoff && ttk[enemy][et] <= 6)
                    cancelCreepRisk = std::max(cancelCreepRisk, (7.0 - ttk[enemy][et]) / 6.0);
                defTotalV4 += bestDef * urgency;
            }

            out[28] = aliveCnt / 2.0f; out[29] = effAlive[side] / 2.0f;
            out[30] = (effAlive[side] == 0 && effAlive[enemy] > 0) ? 1.0f : 0.0f;
            out[31] = overlapped ? 1.0f : 0.0f; out[32] = std::min(sep, 8) / 8.0f; out[33] = crossAxis ? 1.0f : 0.0f;
            out[34] = std::max(-1.0f, std::min(1.0f, lead / 8.0f));
            out[35] = (ownMin == 1 && enMin > 1) ? 1.0f : 0.0f; out[36] = (ownMin == 2 && enMin > 2) ? 1.0f : 0.0f;
            out[37] = (ownMin == 3 && enMin > 3) ? 1.0f : 0.0f; out[38] = (ownMin <= 4 && ownMin == enMin) ? 1.0f : 0.0f;
            out[39] = baseBricks / 5.0f; out[40] = openLanes / 3.0f;
            out[41] = (float)std::min(1.0, defTotalV4 / 15000.0);
            out[42] = openMapFactor; out[43] = turnProg;
            out[50] = directShield / 3.0f;
            bool mySameWing = bothAlive && ((s.tx[side][0] <= 4 && s.tx[side][1] <= 4) || (s.tx[side][0] >= 4 && s.tx[side][1] >= 4));
            bool enSplit = s.alive[enemy][0] && s.alive[enemy][1] && ((s.tx[enemy][0] < 4) != (s.tx[enemy][1] < 4));
            out[51] = (mySameWing && enSplit) ? 1.0f : 0.0f;

            bool mutOv = false, safeOv = false;
            int myReady = 0, enReady = 0, frontCnt = 0, deepCnt = 0;
            for (int t = 0; t < 2; t++)
            {
                if (s.alive[side][t])
                {
                    if (s.cd[side][t] == 0) myReady++;
                    int cy = (side == Blue) ? s.ty[side][t] : (8 - s.ty[side][t]);
                    if (cy >= 3 && cy <= 5) frontCnt++;
                    if (cy >= 5) deepCnt++;
                    if (surv[side][t].safeEnemyOverlap) safeOv = true;
                    for (int et = 0; et < 2; et++)
                        if (s.alive[enemy][et] && s.tx[side][t] == s.tx[enemy][et] && s.ty[side][t] == s.ty[enemy][et]) mutOv = true;
                }
                if (s.alive[enemy][t] && s.cd[enemy][t] == 0) enReady++;
            }
            out[52] = mutOv ? 1.0f : 0.0f; out[53] = ((myReady - enReady) + 2) / 4.0f;
            out[54] = frontCnt / 2.0f; out[55] = deepCnt / 2.0f;

            bool breachCover = false;
            if (bothAlive)
            {
                for (int t = 0; t < 2; t++)
                {
                    int ally = 1 - t;
                    if (s.cd[side][ally] != 0) continue;
                    int x = s.tx[side][t], y = s.ty[side][t], d0 = distOwn[y][x];
                    for (int dir = 0; dir < 4; dir++)
                    {
                        int bx = x + dx[dir], by = y + dy[dir];
                        if (bx >= 0 && bx < 9 && by >= 0 && by < 9 && (s.grid[by][bx] & Brick) && distOwn[by][bx] < d0)
                        {
                            int ad = std::abs(s.tx[side][ally] - bx) + std::abs(s.ty[side][ally] - by);
                            if (ad <= 3) { breachCover = true; break; }
                        }
                    }
                    if (breachCover) break;
                }
            }
            bool dualLane = bothAlive && ((s.tx[side][0] < 4) != (s.tx[side][1] < 4)) && (ttk[side][0] <= 9 && ttk[side][1] <= 9);

            out[56] = safeOv ? 1.0f : 0.0f;
            out[57] = (float)cancelCreepRisk;
            out[58] = breachCover ? 1.0f : 0.0f;
            out[59] = dualLane ? 1.0f : 0.0f;

            if (!outHeurV4Blue) return 0.0;

            double scV4 = 0.0;
            for (int t = 0; t < 2; t++)
            {
                if (!s.alive[side][t]) continue;
                scV4 += 125000.0;
                if (surv[side][t].trappedDead && !(ttk[side][t] == 1 && s.cd[side][t] == 0)) scV4 -= 105000.0;
                else
                {
                    if (surv[side][t].overlapDanger) scV4 -= 18000.0;
                    if (surv[side][t].exposedOnCd) scV4 -= 3200.0;
                    else if (surv[side][t].peekDangerOnCd) scV4 -= 800.0;
                    else if (surv[side][t].activeThreats > 0) scV4 -= 600.0;
                }
                if (s.cd[side][t] == 0) scV4 += 520.0;
                int br = brOwn[s.ty[side][t]][s.tx[side][t]];
                if (br < 20) scV4 -= br * 90.0;
                int mob = 0;
                for (int dir = 0; dir < 4; dir++)
                {
                    int nx = s.tx[side][t] + dx[dir], ny = s.ty[side][t] + dy[dir];
                    if (nx >= 0 && nx < 9 && ny >= 0 && ny < 9 && s.grid[ny][nx] == None) mob++;
                }
                scV4 += mob * 140.0;
                scV4 -= (std::abs(s.tx[side][t] - ebx) + std::abs(s.ty[side][t] - eby)) * 150.0;
            }
            if (overlapped) scV4 -= 5500.0;
            auto ttkScore = [](int d) -> double { return (d >= INF_DIST) ? -90000.0 : (54000.0 / (d + 2.5) - 2500.0 * d); };
            scV4 += ttkScore(ownMin);
            if (ownMax < INF_DIST) scV4 += 0.65 * ttkScore(ownMax);
            if (lead > 0)
            {
                double mult = (ownMin <= 2) ? 13500.0 : ((ownMin <= 4) ? 7400.0 : ((ownMin <= 7) ? 3500.0 : 1500.0));
                scV4 += lead * mult + ((ownMin == 1) ? 125000.0 : ((ownMin == 2) ? 32000.0 : ((ownMin == 3) ? 12000.0 : 0.0)));
            }
            scV4 += defTotalV4 - cancelCreepRisk * 4800.0;
            if (bothAlive) scV4 += std::min(sep, 3) * 90.0 + (crossAxis ? 180.0 : 0.0);
            return scV4;
        };

        double bSc = fillSide(Blue, distToRed, brToRed, distToBlue, enRayB, inB, outOrderB);
        double rSc = fillSide(Red,  distToBlue, brToBlue, distToRed, enRayR, inR, outOrderR);
        if (outHeurV4Blue)
        {
            double diff = bSc - rSc;
            if (effAlive[Blue] == 0 && effAlive[Red] > 0) diff -= 300000.0;
            if (effAlive[Red] == 0 && effAlive[Blue] > 0) diff += 300000.0;
            *outHeurV4Blue = std::max(-800000.0, std::min(800000.0, diff));
        }
    }

    static const int EVAL_CACHE_SIZE = 131072;
    static const int EVAL_CACHE_MASK = EVAL_CACHE_SIZE - 1;
    struct EvalCacheEntry { uint64_t key; float blueProb; };
    static EvalCacheEntry g_evalCache[EVAL_CACHE_SIZE];
    static int g_cacheHits = 0;

    static double EvaluateStateProb(const FastState& s, int mySide, int depth, double drawProb)
    {
        GameResult gr = s.GetResult();
        if (gr == (GameResult)mySide) return std::max(0.86, 1.0 - 0.008 * depth);
        if (gr == (GameResult)(1 - mySide)) return std::min(0.14, 0.006 * depth);
        if (gr == Draw) return drawProb;

        uint64_t key = s.FullHash();
        EvalCacheEntry& ce = g_evalCache[key & EVAL_CACHE_MASK];
        double blueP;
        if (ce.key == key && key != 0) { blueP = (double)ce.blueProb; g_cacheHits++; }
        else
        {
            SideInputV4 inB, inR;
            double heurBlue = 0.0;
            ExtractFullInputV4(s, inB, inR, &heurBlue);
            double hP = 0.5 + 0.46 * std::tanh(heurBlue / 115000.0);
            double nP = g_net.PredictBlueProb(inB, inR);
            blueP = NN_BLEND_WEIGHT * nP + (1.0 - NN_BLEND_WEIGHT) * hP;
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
            if (sumRP > 1e-12) for (int i = 0; i < m; i++) curP[i] = regP[i] / sumRP;
            else               for (int i = 0; i < m; i++) curP[i] = invM;

            for (int j = 0; j < n; j++) colV[j] = 0.0;
            for (int i = 0; i < m; i++)
            {
                double pi = curP[i];
                if (pi <= 0.0) continue;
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
            if (sumRQ > 1e-12) for (int j = 0; j < n; j++) curQ[j] = regQ[j] / sumRQ;
            else               for (int j = 0; j < n; j++) curQ[j] = invN;

            double w = (double)it;
            totalW += w;
            for (int i = 0; i < m; i++) avgP[i] += w * curP[i];
            for (int j = 0; j < n; j++) avgQ[j] += w * curQ[j];
        }

        for (int i = 0; i < m; i++) outP[i] = avgP[i] / totalW;
        for (int j = 0; j < n; j++) outQ[j] = avgQ[j] / totalW;

        double gameVal = 0.0;
        for (int j = 0; j < n; j++) outColEV[j] = 0.0;
        for (int i = 0; i < m; i++)
        {
            double ev = 0.0;
            for (int j = 0; j < n; j++) { ev += mat[i][j] * outQ[j]; outColEV[j] += outP[i] * mat[i][j]; }
            outRowEV[i] = ev;
            gameVal += outP[i] * ev;
        }
        return gameVal;
    }

    // ------------------------------------------------------------------------
    // 5. 全合法预判动作生成器 V4 + 物理修正动作打分 + 两拍必杀
    // ------------------------------------------------------------------------
    struct ActPair
    {
        int8_t a0, a1;
        bool hasSpeculativePreFire;
        double score;
        double polProb;
    };

    static bool CausesSelfHarm(const FastState& s, int side, int8_t a0, int8_t a1, bool& hitOwnBase, bool& killAlly)
    {
        hitOwnBase = false; killAlly = false;
        int8_t acts[2] = { a0, a1 };
        int nx[2], ny[2];
        uint8_t tmpGrid[9][9];
        memcpy(tmpGrid, s.grid, sizeof(tmpGrid));
        for (int t = 0; t < 2; t++)
        {
            if (!s.alive[side][t]) { nx[t] = ny[t] = -1; continue; }
            nx[t] = s.tx[side][t]; ny[t] = s.ty[side][t];
            if (acts[t] >= Up && acts[t] <= Left)
            {
                uint8_t m = (uint8_t)tankItemTypes[side][t];
                tmpGrid[ny[t]][nx[t]] &= (uint8_t)(~m);
                nx[t] += dx[acts[t]]; ny[t] += dy[acts[t]];
                tmpGrid[ny[t]][nx[t]] |= m;
            }
        }
        int mbx = baseX[side], mby = baseY[side];
        for (int t = 0; t < 2; t++)
        {
            if (!s.alive[side][t] || acts[t] < UpShoot || acts[t] > LeftShoot) continue;
            int dir = acts[t] - UpShoot;
            int cx = nx[t], cy = ny[t];
            uint8_t allyM = (uint8_t)tankItemTypes[side][1 - t];
            while (true)
            {
                cx += dx[dir]; cy += dy[dir];
                if (cx < 0 || cx >= 9 || cy < 0 || cy >= 9) break;
                uint8_t it = tmpGrid[cy][cx];
                if (it != None && it != Water)
                {
                    if (cx == mbx && cy == mby) hitOwnBase = true;
                    if ((it & allyM) && s.alive[side][1 - t])
                    {
                        bool multiHere = !!(tmpGrid[ny[t]][nx[t]] & (tmpGrid[ny[t]][nx[t]] - 1));
                        bool multiThere = !!(it & (it - 1));
                        int otherAct = acts[1 - t];
                        bool cancelled = (!multiHere && !multiThere && otherAct >= UpShoot && otherAct <= LeftShoot &&
                                          ((acts[t] + 2) % 4 == otherAct % 4));
                        if (!cancelled) killAlly = true;
                    }
                    break;
                }
            }
        }
        return hitOwnBase || killAlly;
    }

    static void GenerateTankActionsV4(const FastState& s, int side, int tank,
                                      int8_t outActs[9], bool outSpec[9], int& outCnt,
                                      bool allLegal, bool allowDirectShield)
    {
        outCnt = 0;
        if (!s.alive[side][tank]) { outActs[0] = Stay; outSpec[0] = false; outCnt = 1; return; }
        int x = s.tx[side][tank], y = s.ty[side][tank], enemy = 1 - side;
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
                bool hitForb = false, directHit = false, nearEnemy = false;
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
                        if (cx == mbx && cy == mby) hitForb = true;
                        else if ((it & allyMask) && !(it & enMask))
                        {
                            bool enBeh = false; int bx = cx, by = cy;
                            while (true)
                            {
                                bx += dx[d]; by += dy[d];
                                if (bx < 0 || bx >= 9 || by < 0 || by >= 9) break;
                                uint8_t bit = s.grid[by][bx];
                                if (bit != None && bit != Water)
                                {
                                    if ((bx == baseX[enemy] && by == baseY[enemy]) || (bit & enMask)) enBeh = true;
                                    break;
                                }
                            }
                            if (!enBeh) hitForb = true; else directHit = true;
                        }
                        else if ((it & Brick) && IsDirectBaseShieldBrick(side, cx, cy))
                        {
                            if (nearEnemy || allowDirectShield) directHit = true;
                            else
                            {
                                bool enBeh = false; int bx = cx, by = cy;
                                for (int st = 1; st <= 4; st++)
                                {
                                    bx += dx[d]; by += dy[d];
                                    if (bx < 0 || bx >= 9 || by < 0 || by >= 9) break;
                                    uint8_t bit = s.grid[by][bx];
                                    if (bit & enMask) { enBeh = true; break; }
                                    if (bit & Steel) break;
                                }
                                if (!enBeh) hitForb = true; else directHit = true;
                            }
                        }
                        else if (it != Steel) directHit = true;
                        break;
                    }
                }
                if (!hitForb && (directHit || nearEnemy))
                {
                    outActs[outCnt] = (int8_t)(UpShoot + d);
                    outSpec[outCnt++] = !directHit;
                }
            }
        }
    }

    static double ScoreSingleTankActionV4(const FastState& s, int side, int tank, int a,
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
            if (s.cd[side][tank] == 1 && distOwnAtk[ny][nx] < d0) sc += 14.0;
            if (enMin <= 6 && s.cd[side][tank] == 0)
            {
                for (int et = 0; et < 2; et++)
                {
                    int ld = -1;
                    if (s.alive[enemy][et] && ClearLineOfSight(s, nx, ny, s.tx[enemy][et], s.ty[enemy][et], ld))
                        sc += (s.cd[enemy][et] == 1) ? 42.0 : 12.0;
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
                        int fx = cx + dx[dir], fy = cy + dy[dir];
                        bool passBehind = (fx >= 0 && fx < 9 && fy >= 0 && fy < 9 &&
                                           !(s.grid[fy][fx] & Steel) && !(s.grid[fy][fx] & Water));
                        if (distOwnAtk[cy][cx] < d0) sc += passBehind ? 48.0 : 18.0;
                        else sc += (IsCornerBaseShieldBrick(side, cx, cy) ? -18.0 : 8.0);
                    }
                    else if (it & (tankItemTypes[side][1 - tank])) sc -= 220.0;
                    break;
                }
            }
            if (!hitTarget) sc += (enMin <= 6 || d0 <= 7) ? -8.0 : 14.0;
        }
        else sc += (s.cd[side][tank] == 1) ? 0.0 : 7.0;
        return sc;
    }

    static void GenerateBalancedPairs(const FastState& s, int side, ActPair outPairs[81], int& outCnt,
                                      int maxPerTank, const int distOwnAtk[9][9], const int distEnAtk[9][9],
                                      const uint8_t (*enRayOpt)[9] = nullptr,
                                      const float* hSideOpt = nullptr, const float tvByTank[2][TV_DIM] = nullptr)
    {
        int enemy = 1 - side;
        int enMin = std::min(EstimateTankTTK(s, enemy, 0, distEnAtk), EstimateTankTTK(s, enemy, 1, distEnAtk));

        struct SingleAct { int8_t a; bool spec; double sc; double polP; };
        SingleAct sa[2][9];
        int scnt[2] = { 0, 0 };
        bool usePol = (enRayOpt != nullptr && hSideOpt != nullptr && tvByTank != nullptr && POLICY_BLEND_WEIGHT > 0.01);

        for (int t = 0; t < 2; t++)
        {
            int8_t acts[9]; bool specs[9]; int c = 0;
            GenerateTankActionsV4(s, side, t, acts, specs, c, false, false);

            double polProbs[ACT_DIM];
            float polLogits[ACT_DIM];
            double meanL = 0.0;
            if (usePol && s.alive[side][t])
            {
                SurvivalInfo sv = AnalyzeTankSurvival(s, side, t);
                float loc[LOCAL_DIM];
                ExtractLocalTankFeaturesV4(s, side, t, distOwnAtk, enMin, sv, enRayOpt, loc);
                g_net.PredictPolicyLogits(hSideOpt, tvByTank[t], loc, polLogits);
                double maxL = -1e9, sumE = 0.0;
                for (int i = 0; i < c; i++)
                {
                    int ci = ActionToCanonIdx(side, acts[i]);
                    if (polLogits[ci] > maxL) maxL = polLogits[ci];
                    meanL += polLogits[ci];
                }
                meanL /= std::max(1, c);
                for (int i = 0; i < c; i++)
                {
                    int ci = ActionToCanonIdx(side, acts[i]);
                    polProbs[ci] = std::exp(std::max(-12.0, (double)polLogits[ci] - maxL));
                    sumE += polProbs[ci];
                }
                for (int i = 0; i < c; i++) polProbs[ActionToCanonIdx(side, acts[i])] /= sumE;
            }

            for (int i = 0; i < c; i++)
            {
                double hSc = ScoreSingleTankActionV4(s, side, t, acts[i], distOwnAtk, enMin);
                double pp = 1.0 / std::max(1, c);
                if (usePol && s.alive[side][t])
                {
                    int ci = ActionToCanonIdx(side, acts[i]);
                    pp = polProbs[ci];
                    hSc += POLICY_BLEND_WEIGHT * 28.0 * ((double)polLogits[ci] - meanL);
                }
                sa[t][i] = { acts[i], specs[i], hSc, pp };
            }
            std::stable_sort(sa[t], sa[t] + c, [](const SingleAct& x, const SingleAct& y) { return x.sc > y.sc; });
            int keep = std::min(c, maxPerTank);
            if (s.alive[side][t] && keep < c)
            {
                bool hasMove = false;
                for (int i = 0; i < keep; i++) if (sa[t][i].a >= Up && sa[t][i].a <= Left) { hasMove = true; break; }
                if (!hasMove)
                    for (int i = keep; i < c; i++)
                        if (sa[t][i].a >= Up && sa[t][i].a <= Left) { sa[t][keep - 1] = sa[t][i]; break; }
            }
            scnt[t] = keep;
        }

        outCnt = 0;
        for (int i = 0; i < scnt[0]; i++)
            for (int j = 0; j < scnt[1]; j++)
                outPairs[outCnt++] = { sa[0][i].a, sa[1][j].a, (sa[0][i].spec || sa[1][j].spec),
                                       sa[0][i].sc + sa[1][j].sc, sa[0][i].polP * sa[1][j].polP };
        std::stable_sort(outPairs, outPairs + outCnt, [](const ActPair& a, const ActPair& b) { return a.score > b.score; });
    }

    // ------------------------------------------------------------------------
    // 5.5 几何预剪枝 + 证明置换表 + 完备 1/2-Ply 必胜/防必败证明 + 双车强吃证明器 + 3-Ply 纳什
    // ------------------------------------------------------------------------
    static inline bool LethalGeometry(const FastState& s, int attacker)
    {
        int target = 1 - attacker;
        uint8_t required = 0, reached = 0;
        for (int t = 0; t < 2; t++)
            if (s.alive[target][t]) required |= (uint8_t)tankItemTypes[target][t];

        for (int t = 0; t < 2; t++)
        {
            if (!s.alive[attacker][t] || s.cd[attacker][t]) continue;
            int x = s.tx[attacker][t], y = s.ty[attacker][t];
            for (int d = 0; d < 4; d++)
            {
                int cx = x, cy = y;
                while (true)
                {
                    cx += dx[d]; cy += dy[d];
                    if (cx < 0 || cx >= 9 || cy < 0 || cy >= 9) break;
                    uint8_t it = s.grid[cy][cx];
                    if (cx == baseX[target] && cy == baseY[target] && (it & Base)) return true;
                    if ((it & Base) || (it & Brick) || (it & Steel)) break;
                    reached |= (uint8_t)(it & required);
                }
            }
        }
        return required != 0 && reached == required;
    }

    static const int PROOF_CACHE_SIZE = 65536;
    static const int PROOF_CACHE_MASK = PROOF_CACHE_SIZE - 1;
    struct ProofCacheEntry { uint64_t key; uint8_t valid, result; };
    static ProofCacheEntry g_proofCache[PROOF_CACHE_SIZE];
    static int g_proofHits = 0;

    static void GenerateAllLegalPairs(const FastState& s, int side, ActPair outPairs[81], int& outCnt)
    {
        int8_t a0[9], a1[9]; bool sp[9]; int c0 = 0, c1 = 0;
        GenerateTankActionsV4(s, side, 0, a0, sp, c0, true, true);
        GenerateTankActionsV4(s, side, 1, a1, sp, c1, true, true);
        outCnt = 0;
        for (int i = 0; i < c0; i++)
            for (int j = 0; j < c1; j++)
                outPairs[outCnt++] = { a0[i], a1[j], false, 0.0, 1.0 };
    }

    static bool ForceWin1Ply(const FastState& s, int side, ActPair* outWinningPair = nullptr, double timeCap = 1e9)
    {
        if (!LethalGeometry(s, side)) return false;

        uint64_t key = 0;
        if (outWinningPair == nullptr)
        {
            key = s.FullHash() ^ SplitMix64(((uint64_t)s.turn << 2) | (uint64_t)side);
            if (key == 0) key = 1;
            ProofCacheEntry& pe = g_proofCache[key & PROOF_CACHE_MASK];
            if (pe.valid && pe.key == key)
            {
                g_proofHits++;
                return pe.result != 0;
            }
        }

        ActPair mine[81], replies[81];
        int myCount = 0, replyCount = 0;
        GenerateAllLegalPairs(s, side, mine, myCount);
        GenerateAllLegalPairs(s, 1 - side, replies, replyCount);

        for (int i = 0; i < myCount; i++)
        {
            if (!ActionIsShoot((Action)mine[i].a0) && !ActionIsShoot((Action)mine[i].a1)) continue;
            if ((i & 7) == 0 && ElapsedSec() > timeCap) return false;
            if (StepForSide(s, side, mine[i].a0, mine[i].a1, Stay, Stay).GetResult() != (GameResult)side)
                continue;
            bool ok = true;
            for (int j = 0; j < replyCount; j++)
            {
                if (StepForSide(s, side, mine[i].a0, mine[i].a1, replies[j].a0, replies[j].a1).GetResult() != (GameResult)side)
                {
                    ok = false;
                    break;
                }
            }
            if (ok)
            {
                if (outWinningPair) *outWinningPair = mine[i];
                if (key != 0)
                {
                    ProofCacheEntry& pe = g_proofCache[key & PROOF_CACHE_MASK];
                    pe.key = key; pe.valid = 1; pe.result = 1;
                }
                return true;
            }
        }

        if (key != 0)
        {
            ProofCacheEntry& pe = g_proofCache[key & PROOF_CACHE_MASK];
            pe.key = key; pe.valid = 1; pe.result = 0;
        }
        return false;
    }

    static bool Verify2PlyTactics(const FastState& root, int mySide, const ActPair& myAct,
                                  const ActPair enLegal[81], int enLegalCnt,
                                  bool alreadyHas1PlyLoss, double timeCap,
                                  bool& outForcedLoss, bool& outInterrupted)
    {
        int enemy = 1 - mySide;
        bool wins = true;
        bool loses = alreadyHas1PlyLoss;
        outInterrupted = false;

        for (int j = 0; j < enLegalCnt; j++)
        {
            if ((j & 7) == 0 && ElapsedSec() > timeCap)
            {
                outInterrupted = true;
                outForcedLoss = loses;
                return false;
            }
            FastState s1 = StepForSide(root, mySide, myAct.a0, myAct.a1, enLegal[j].a0, enLegal[j].a1);
            GameResult gr = s1.GetResult();
            if (gr == NotFinished)
            {
                if (!loses) loses = ForceWin1Ply(s1, enemy, nullptr, timeCap);
                if (wins && !loses && ElapsedSec() <= timeCap) wins = ForceWin1Ply(s1, mySide, nullptr, timeCap);
                if (loses) wins = false;
            }
            else
            {
                if (gr == (GameResult)enemy) loses = true;
                wins = wins && (gr == (GameResult)mySide);
            }
            if (ElapsedSec() > timeCap)
            {
                outInterrupted = true;
                outForcedLoss = loses;
                return false;
            }
            if (loses && !wins) break;
        }
        outForcedLoss = loses;
        return wins && !loses;
    }

    static inline int AliveTankCount(const FastState& s, int side)
    {
        return (int)s.alive[side][0] + (int)s.alive[side][1];
    }

    static inline bool TeamTargetInSight(const FastState& s, int side)
    {
        int other = 1 - side;
        uint8_t targets = (uint8_t)(tankItemTypes[other][0] | tankItemTypes[other][1]);
        for (int t = 0; t < 2; t++)
        {
            if (!s.alive[side][t] || s.cd[side][t]) continue;
            int x = s.tx[side][t], y = s.ty[side][t];
            for (int d = 0; d < 4; d++)
            {
                int cx = x, cy = y;
                while (true)
                {
                    cx += dx[d]; cy += dy[d];
                    if (cx < 0 || cx >= 9 || cy < 0 || cy >= 9) break;
                    uint8_t it = s.grid[cy][cx];
                    if (cx == baseX[other] && cy == baseY[other] && (it & Base)) return true;
                    if ((it & Brick) || (it & Steel) || (it & Base)) break;
                    if (it & targets) return true;
                }
            }
        }
        return false;
    }

    static inline bool SecuredTeamGain(const FastState& s, int side, int enemyBefore, double timeCap)
    {
        GameResult gr = s.GetResult();
        if (gr == (GameResult)side) return true;
        if (gr != NotFinished) return false;
        if (!(s.alive[side][0] && s.alive[side][1])) return false;
        if (AliveTankCount(s, 1 - side) >= enemyBefore) return false;
        if (ElapsedSec() > timeCap) return false;
        return !ForceWin1Ply(s, 1 - side, nullptr, timeCap);
    }

    static bool FinishTeamTactic(const FastState& s, int side, int enemyBefore, double timeCap, int& budgetLeft)
    {
        if (!(s.alive[side][0] && s.alive[side][1]) || !TeamTargetInSight(s, side)) return false;
        ActPair attacks[81], defenses[81];
        int atkCnt = 0, defCnt = 0;
        GenerateAllLegalPairs(s, side, attacks, atkCnt);
        GenerateAllLegalPairs(s, 1 - side, defenses, defCnt);

        for (int i = 0; i < atkCnt; i++)
        {
            if (!ActionIsShoot((Action)attacks[i].a0) && !ActionIsShoot((Action)attacks[i].a1)) continue;
            if (budgetLeft <= 0 || ElapsedSec() > timeCap) return false;
            budgetLeft--;
            if (!SecuredTeamGain(StepForSide(s, side, attacks[i].a0, attacks[i].a1, Stay, Stay), side, enemyBefore, timeCap))
                continue;

            bool secured = true;
            for (int j = 0; j < defCnt; j++)
            {
                if (budgetLeft <= 0 || ElapsedSec() > timeCap) return false;
                budgetLeft--;
                FastState s2 = StepForSide(s, side, attacks[i].a0, attacks[i].a1, defenses[j].a0, defenses[j].a1);
                if (!SecuredTeamGain(s2, side, enemyBefore, timeCap)) { secured = false; break; }
            }
            if (secured) return true;
        }
        return false;
    }

    static bool ProveTeamTactic(const FastState& root, int side, const ActPair& myAct,
                                const ActPair enLegal[81], int enLegalCnt,
                                int enemyBefore, double timeCap, int& budgetLeft)
    {
        for (int j = 0; j < enLegalCnt; j++)
        {
            if (budgetLeft <= 0 || ElapsedSec() > timeCap) return false;
            budgetLeft--;
            FastState s1 = StepForSide(root, side, myAct.a0, myAct.a1, enLegal[j].a0, enLegal[j].a1);
            bool secured = SecuredTeamGain(s1, side, enemyBefore, timeCap);
            if (!secured && budgetLeft > 0 && ElapsedSec() <= timeCap &&
                s1.GetResult() == NotFinished && AliveTankCount(s1, 1 - side) == enemyBefore)
            {
                secured = FinishTeamTactic(s1, side, enemyBefore, timeCap, budgetLeft);
            }
            if (!secured) return false;
        }
        return true;
    }

    static double SolveLeaf1PlyFast(const FastState& s, int mySide, double drawProb)
    {
        GameResult gr = s.GetResult();
        if (gr != NotFinished) return EvaluateStateProb(s, mySide, 3, drawProb);

        int enemy = 1 - mySide;
        const TerrainDistEntry& td = GetTerrainDistCached(s);
        const int (*distMy)[9] = (mySide == Blue) ? td.distToRed  : td.distToBlue;
        const int (*distEn)[9] = (mySide == Blue) ? td.distToBlue : td.distToRed;

        ActPair myP[81], enP[81];
        int myCnt = 0, enCnt = 0;
        GenerateBalancedPairs(s, mySide, myP, myCnt, 2, distMy, distEn);
        GenerateBalancedPairs(s, enemy,  enP, enCnt, 2, distEn, distMy);
        if (myCnt > 4) myCnt = 4;
        if (enCnt > 4) enCnt = 4;
        if (myCnt == 0 || enCnt == 0) return EvaluateStateProb(s, mySide, 3, drawProb);

        int myAl0 = (int)s.alive[mySide][0] + (int)s.alive[mySide][1];
        double leafMat[4][4];
        uint8_t leafLethal[4][4];
        for (int i = 0; i < myCnt; i++)
            for (int j = 0; j < enCnt; j++)
            {
                FastState ns = StepForSide(s, mySide, myP[i].a0, myP[i].a1, enP[j].a0, enP[j].a1);
                int myAl1 = (int)ns.alive[mySide][0] + (int)ns.alive[mySide][1];
                leafLethal[i][j] = (myAl1 < myAl0 || !ns.baseAlive[mySide]) ? 1 : 0;
                leafMat[i][j] = EvaluateStateProb(ns, mySide, 3, drawProb);
            }

        double p[4], q[4], rEV[4], cEV[4];
        double nashVal = SolveZeroSumNash<4>(leafMat, myCnt, enCnt, 16, p, q, rEV, cEV);

        double safeMaxMin = -1.0;
        for (int i = 0; i < myCnt; i++)
        {
            double rowMin = 2.0;
            for (int j = 0; j < enCnt; j++)
                if ((!enP[j].hasSpeculativePreFire || leafLethal[i][j]) && leafMat[i][j] < rowMin) rowMin = leafMat[i][j];
            if (rowMin > 1.5)
                for (int j = 0; j < enCnt; j++)
                    if (leafMat[i][j] < rowMin) rowMin = leafMat[i][j];
            if (rowMin > safeMaxMin) safeMaxMin = rowMin;
        }
        return 0.50 * nashVal + 0.50 * safeMaxMin;
    }

    static double SolveLeaf3PlyProb(const FastState& s1, int mySide, double timeCap, double drawProb, bool& outCompleted)
    {
        outCompleted = true;
        GameResult gr = s1.GetResult();
        if (gr != NotFinished) return EvaluateStateProb(s1, mySide, 1, drawProb);
        if (ElapsedSec() > timeCap) { outCompleted = false; return EvaluateStateProb(s1, mySide, 1, drawProb); }

        int enemy = 1 - mySide;
        const TerrainDistEntry& td = GetTerrainDistCached(s1);
        const int (*distMy)[9] = (mySide == Blue) ? td.distToRed  : td.distToBlue;
        const int (*distEn)[9] = (mySide == Blue) ? td.distToBlue : td.distToRed;

        ActPair myP[81], enP[81];
        int myCnt = 0, enCnt = 0;
        GenerateBalancedPairs(s1, mySide, myP, myCnt, 3, distMy, distEn);
        GenerateBalancedPairs(s1, enemy,  enP, enCnt, 3, distEn, distMy);
        if (myCnt > 5) myCnt = 5;
        if (enCnt > 5) enCnt = 5;
        if (myCnt == 0 || enCnt == 0) return EvaluateStateProb(s1, mySide, 1, drawProb);

        int myAl0 = (int)s1.alive[mySide][0] + (int)s1.alive[mySide][1];
        double mat2[5][5];
        uint8_t leth2[5][5];
        for (int i = 0; i < myCnt; i++)
        {
            if (ElapsedSec() > timeCap) { outCompleted = false; return 0.5; }
            for (int j = 0; j < enCnt; j++)
            {
                FastState s2 = StepForSide(s1, mySide, myP[i].a0, myP[i].a1, enP[j].a0, enP[j].a1);
                int myAl1 = (int)s2.alive[mySide][0] + (int)s2.alive[mySide][1];
                leth2[i][j] = (myAl1 < myAl0 || !s2.baseAlive[mySide]) ? 1 : 0;
                GameResult gr2 = s2.GetResult();
                if (gr2 != NotFinished)
                {
                    mat2[i][j] = EvaluateStateProb(s2, mySide, 2, drawProb);
                }
                else
                {
                    if (ForceWin1Ply(s2, enemy, nullptr, timeCap)) { mat2[i][j] = 0.018; leth2[i][j] = 1; }
                    else if (ForceWin1Ply(s2, mySide, nullptr, timeCap)) mat2[i][j] = 0.976;
                    else mat2[i][j] = SolveLeaf1PlyFast(s2, mySide, drawProb);
                }
            }
        }

        double p[5], q[5], rEV[5], cEV[5];
        double nashVal = SolveZeroSumNash<5>(mat2, myCnt, enCnt, 24, p, q, rEV, cEV);

        double safeMaxMin = -1.0;
        for (int i = 0; i < myCnt; i++)
        {
            double rowMin = 2.0;
            for (int j = 0; j < enCnt; j++)
                if ((!enP[j].hasSpeculativePreFire || leth2[i][j]) && mat2[i][j] < rowMin) rowMin = mat2[i][j];
            if (rowMin > 1.5)
                for (int j = 0; j < enCnt; j++)
                    if (mat2[i][j] < rowMin) rowMin = mat2[i][j];
            if (rowMin > safeMaxMin) safeMaxMin = rowMin;
        }
        return 0.50 * nashVal + 0.50 * safeMaxMin;
    }

    static double SolveLeaf2PlyProb(const FastState& s, int mySide, int perTankKeep, double timeCap, double drawProb)
    {
        GameResult gr = s.GetResult();
        if (gr != NotFinished) return EvaluateStateProb(s, mySide, 1, drawProb);
        if (ElapsedSec() > timeCap) return EvaluateStateProb(s, mySide, 1, drawProb);

        int enemy = 1 - mySide;
        const TerrainDistEntry& td = GetTerrainDistCached(s);
        const int (*distMy)[9] = (mySide == Blue) ? td.distToRed  : td.distToBlue;
        const int (*distEn)[9] = (mySide == Blue) ? td.distToBlue : td.distToRed;

        ActPair myP[81], enP[81];
        int myCnt = 0, enCnt = 0;
        GenerateBalancedPairs(s, mySide, myP, myCnt, perTankKeep, distMy, distEn);
        GenerateBalancedPairs(s, enemy,  enP, enCnt, perTankKeep, distEn, distMy);
        if (myCnt > 16) myCnt = 16;
        if (enCnt > 16) enCnt = 16;

        int myAl0 = (int)s.alive[mySide][0] + (int)s.alive[mySide][1];
        double leafMat[16][16];
        uint8_t leafLethal[16][16];
        for (int i = 0; i < myCnt; i++)
            for (int j = 0; j < enCnt; j++)
            {
                FastState ns = StepForSide(s, mySide, myP[i].a0, myP[i].a1, enP[j].a0, enP[j].a1);
                int myAl1 = (int)ns.alive[mySide][0] + (int)ns.alive[mySide][1];
                leafLethal[i][j] = (myAl1 < myAl0 || !ns.baseAlive[mySide]) ? 1 : 0;
                leafMat[i][j] = EvaluateStateProb(ns, mySide, 2, drawProb);
            }

        double p[16], q[16], rEV[16], cEV[16];
        double nashVal = SolveZeroSumNash<16>(leafMat, myCnt, enCnt, 24, p, q, rEV, cEV);

        double safeMaxMin = -1.0;
        for (int i = 0; i < myCnt; i++)
        {
            double rowMin = 2.0;
            for (int j = 0; j < enCnt; j++)
                if ((!enP[j].hasSpeculativePreFire || leafLethal[i][j]) && leafMat[i][j] < rowMin) rowMin = leafMat[i][j];
            if (rowMin > 1.5)
                for (int j = 0; j < enCnt; j++)
                    if (leafMat[i][j] < rowMin) rowMin = leafMat[i][j];
            if (rowMin > safeMaxMin) safeMaxMin = rowMin;
        }
        return 0.45 * nashVal + 0.55 * safeMaxMin;
    }

    // ------------------------------------------------------------------------
    // 6. 零堆分配 Joint-Tree-Matrix + 防僵局双头 SM-MCTS 引擎
    // ------------------------------------------------------------------------
    static const int MAX_MCTS_NODES = 160000;
    static const int MAX_MCTS_EDGES = 220000;
    static const int MAX_ACT_SLOTS  = 1600000;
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

    static MCTSNode   g_nodes[MAX_MCTS_NODES];
    static ChildEdge  g_edges[MAX_MCTS_EDGES];
    static ActSlot    g_slots[MAX_ACT_SLOTS];
    static int g_nodeCnt = 0, g_edgeCnt = 0, g_slotCnt = 0;

    static int32_t g_rootN[MAX_ROOT_K][MAX_ROOT_K];
    static double  g_rootW[MAX_ROOT_K][MAX_ROOT_K];
    static double  g_baseV[MAX_ROOT_K][MAX_ROOT_K];
    static uint8_t g_baseIs2Ply[MAX_ROOT_K][MAX_ROOT_K];
    static uint8_t g_rootTermType[MAX_ROOT_K][MAX_ROOT_K];
    static uint8_t g_rootLethal[MAX_ROOT_K][MAX_ROOT_K];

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
        int maxK = (depth <= 1) ? 10 : ((depth == 2) ? 8 : 6);
        if (g_slotCnt + maxK * 2 + 4 >= MAX_ACT_SLOTS) return false;

        int enemy = 1 - mySide;
        const TerrainDistEntry& td = GetTerrainDistCached(nd.state);
        const int (*distMy)[9] = (mySide == Blue) ? td.distToRed  : td.distToBlue;
        const int (*distEn)[9] = (mySide == Blue) ? td.distToBlue : td.distToRed;

        uint8_t enRayMy[9][9], enRayEn[9][9];
        float hMy[H1_DIM], hEn[H1_DIM];
        float tvMy[2][TV_DIM] = {}, tvEn[2][TV_DIM] = {};
        const float *pMy = nullptr, *pEn = nullptr;
        bool usePol = (POLICY_BLEND_WEIGHT > 0.01 && depth <= 1);
        if (usePol)
        {
            ComputeEnemyLoadedRayMap(nd.state, mySide, enRayMy);
            ComputeEnemyLoadedRayMap(nd.state, enemy,  enRayEn);
            SideInputV4 inB, inR;
            int ordB[2], ordR[2];
            if (mySide == Blue) ExtractFullInputV4(nd.state, inB, inR, nullptr, ordB, ordR, &td, enRayMy, enRayEn);
            else                ExtractFullInputV4(nd.state, inB, inR, nullptr, ordB, ordR, &td, enRayEn, enRayMy);

            float hB[H1_DIM], hR[H1_DIM], tvBOrd[2][TV_DIM], tvROrd[2][TV_DIM];
            g_net.ComputeBothPerspectives(inB, inR, hB, hR, tvBOrd, tvROrd);
            if (mySide == Blue)
            {
                memcpy(hMy, hB, sizeof(hB)); memcpy(hEn, hR, sizeof(hR));
                for (int k = 0; k < 2; k++)
                {
                    memcpy(tvMy[ordB[k]], tvBOrd[k], sizeof(tvBOrd[k]));
                    memcpy(tvEn[ordR[k]], tvROrd[k], sizeof(tvROrd[k]));
                }
            }
            else
            {
                memcpy(hMy, hR, sizeof(hR)); memcpy(hEn, hB, sizeof(hB));
                for (int k = 0; k < 2; k++)
                {
                    memcpy(tvMy[ordR[k]], tvROrd[k], sizeof(tvROrd[k]));
                    memcpy(tvEn[ordB[k]], tvBOrd[k], sizeof(tvBOrd[k]));
                }
            }
            pMy = hMy; pEn = hEn;
        }

        ActPair myP[81], enP[81];
        int myCnt = 0, enCnt = 0;
        GenerateBalancedPairs(nd.state, mySide, myP, myCnt, perTank, distMy, distEn, usePol ? enRayMy : nullptr, pMy, usePol ? tvMy : nullptr);
        GenerateBalancedPairs(nd.state, enemy,  enP, enCnt, perTank, distEn, distMy, usePol ? enRayEn : nullptr, pEn, usePol ? tvEn : nullptr);
        if (myCnt > maxK) myCnt = maxK;
        if (enCnt > maxK) enCnt = maxK;

        auto fillSlots = [&](const ActPair* arr, int cnt, int32_t& outOff, uint8_t& outCnt) {
            outOff = g_slotCnt;
            outCnt = (uint8_t)cnt;
            double maxS = (cnt > 0) ? arr[0].score : 0.0;
            double exps[20], sumE = 0.0, sumP = 0.0;
            for (int k = 0; k < cnt; k++)
            {
                exps[k] = std::exp(std::max(-10.0, (arr[k].score - maxS) / 52.0));
                sumE += exps[k];
                sumP += arr[k].polProb;
            }
            double pw = usePol ? POLICY_BLEND_WEIGHT : 0.0;
            for (int k = 0; k < cnt; k++)
            {
                double prH = exps[k] / sumE;
                double prP = (sumP > 1e-9) ? (arr[k].polProb / sumP) : prH;
                double pr = (1.0 - pw) * prH + pw * prP;
                g_slots[g_slotCnt++] = { arr[k].a0, arr[k].a1, (float)pr, 0.0f, 0 };
            }
        };

        fillSlots(myP, myCnt, nd.myActOff, nd.myCnt);
        fillSlots(enP, enCnt, nd.enActOff, nd.enCnt);
        nd.expanded = 1;
        return true;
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
    // 7. 位置级历史防死锁、无进展停滞统计与周期检测
    // ------------------------------------------------------------------------
    struct HistoryContext
    {
        int curPosRepeatCount = 0;
        int curFullRepeatCount = 0;
        int noProgTurns = 0;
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
        int CountVisitedFull(uint64_t fh) const
        {
            int c = 0;
            for (const auto& e : g_history) if (e.fullHash == fh) c++;
            return c;
        }
    };

    static HistoryContext BuildHistoryContext(const FastState& cur, int mySide)
    {
        HistoryContext ctx;
        int enemy = 1 - mySide;
        uint64_t curPH = cur.PosHash(), curFH = cur.FullHash(), curTH = cur.TerrainHash();
        uint8_t curAlSum = (uint8_t)((int)cur.alive[0][0] + cur.alive[0][1] + cur.alive[1][0] + cur.alive[1][1]);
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
        for (int k = (int)n - 1; k >= 0; k--)
        {
            if (g_history[k].terrainHash == curTH && g_history[k].aliveSum == curAlSum) ctx.noProgTurns++;
            else break;
        }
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
    // 8. 顶层决策引擎（Joint-Tree-Matrix + 树内重复动态判和 + 全合法预判防线）
    // ------------------------------------------------------------------------
    static pair<Action, Action> DecideBestAction(const TankField* f, int mySide, string& outDebug)
    {
        g_startTime = SteadyClock::now();
        InitNNUEWeights();

        int enemy = 1 - mySide;
        FastState root = FastState::FromTankField(f);
        g_nodeCnt = g_edgeCnt = g_slotCnt = g_cacheHits = g_proofHits = 0;

        ActPair winningPair;
        if (ForceWin1Ply(root, mySide, &winningPair, 0.035))
        {
            std::ostringstream oss;
            oss << "Bot23-V4Pro T" << (int)root.turn << " D1-Mate (" << (int)winningPair.a0
                << "," << (int)winningPair.a1 << ") ms=" << (int)(ElapsedSec() * 1000);
            outDebug = oss.str();
            return { (Action)winningPair.a0, (Action)winningPair.a1 };
        }

        HistoryContext hctx = BuildHistoryContext(root, mySide);
        double drawProb = (hctx.baselineProb > 0.46) ? 0.465 : 0.50;
        double inTreeDrawProb = 0.460;
        // 仅在真正陷入长回合墙边僵局 (turn>=24 且连续14回合无进展且已重复>=2次) 时才在树深 depth>=4 激活温和和棋轻蔑，绝不干扰正常中残局战术搜索！
        bool enableInTreeRepNow = (hctx.baselineProb >= 0.44 && root.turn >= 24 &&
                                   hctx.noProgTurns >= 14 && hctx.curPosRepeatCount >= 2);
        if (enableInTreeRepNow)
        {
            double pen = 0.006 * std::min(hctx.curPosRepeatCount - 1, 4) + 0.0015 * std::max(0, hctx.noProgTurns - 14);
            inTreeDrawProb = std::max(0.435, 0.460 - pen);
            drawProb = std::max(0.440, 0.465 - 0.5 * pen);
        }
        bool bothStagnant = (hctx.myStagnation[0] >= 6 && hctx.myStagnation[1] >= 6 && root.turn >= 12);
        bool avoidRepetition = (hctx.baselineProb > 0.48) || (bothStagnant && hctx.baselineProb > 0.46);

        const TerrainDistEntry& rootTD = GetTerrainDistCached(root);
        const int (*rootDistMy)[9] = (mySide == Blue) ? rootTD.distToRed  : rootTD.distToBlue;
        const int (*rootDistEn)[9] = (mySide == Blue) ? rootTD.distToBlue : rootTD.distToRed;
        int rootMyMin = std::min(EstimateTankTTK(root, mySide, 0, rootDistMy), EstimateTankTTK(root, mySide, 1, rootDistMy));
        int rootEnMin = std::min(EstimateTankTTK(root, enemy,  0, rootDistEn), EstimateTankTTK(root, enemy,  1, rootDistEn));

        bool myAllowSh[2] = {};
        for (int t = 0; t < 2; t++)
            if (root.alive[mySide][t])
                myAllowSh[t] = NeedsOwnDirectShieldExit(root, mySide, root.tx[mySide][t], root.ty[mySide][t], 4);

        ActPair myAll[81], enAll[81];
        int myAllCnt = 0, enAllCnt = 0;
        {
            int8_t a0[9], a1[9]; bool sp0[9], sp1[9]; int c0 = 0, c1 = 0;
            GenerateTankActionsV4(root, mySide, 0, a0, sp0, c0, false, myAllowSh[0]);
            GenerateTankActionsV4(root, mySide, 1, a1, sp1, c1, false, myAllowSh[1]);
            for (int i = 0; i < c0; i++)
                for (int j = 0; j < c1; j++)
                    myAll[myAllCnt++] = { a0[i], a1[j], (sp0[i] || sp1[j]), 0.0, 0.0 };

            c0 = c1 = 0;
            GenerateTankActionsV4(root, enemy, 0, a0, sp0, c0, false, true);
            GenerateTankActionsV4(root, enemy, 1, a1, sp1, c1, false, true);
            for (int i = 0; i < c0; i++)
                for (int j = 0; j < c1; j++)
                    enAll[enAllCnt++] = { a0[i], a1[j], (sp0[i] || sp1[j]), 0.0, 0.0 };
        }
        if (myAllCnt == 0) { outDebug = "Bot21 FallbackStay"; return { Stay, Stay }; }
        if (enAllCnt == 0) { enAll[0] = { Stay, Stay, false, 0.0, 1.0 }; enAllCnt = 1; }

        // Layer 1: 1-Ply 全量纳什矩阵 + 致死预判标记 L1
        int myAlive0 = (int)root.alive[mySide][0] + (int)root.alive[mySide][1];
        static double U1[81][81];
        static uint8_t L1[81][81];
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
                int myAl1 = (int)ns.alive[mySide][0] + (int)ns.alive[mySide][1];
                L1[i][j] = (myAl1 < myAlive0 || !ns.baseAlive[mySide]) ? 1 : 0;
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
                if ((!enAll[j].hasSpeculativePreFire || L1[i][j]) && U1[i][j] < sMin) sMin = U1[i][j];
            }
            if (sMin > 1.5) sMin = aMin;
            double sc = 0.48 * rowEV1[i] + 0.52 * sMin + 0.045 * p1[i];
            if (nonLossCnt > 0 && myIs1PlyLoss[i]) sc -= 1.0;
            if (nonHarmCnt > 0 && myIsSelfHarm[i]) sc -= 1.5;
            if (myAll[i].hasSpeculativePreFire && (rootEnMin > 3 || rootMyMin <= 6)) sc -= 0.018;
            myRank1[i] = sc;
        }
        for (int j = 0; j < enAllCnt; j++)
        {
            double bestForEn = 2.0;
            bool lethalThreat = false;
            for (int i = 0; i < myAllCnt; i++)
            {
                if (p1[i] > 0.02 && U1[i][j] < bestForEn) bestForEn = U1[i][j];
                if (p1[i] > 0.02 && L1[i][j]) lethalThreat = true;
            }
            if (bestForEn > 1.5) bestForEn = colEV1[j];
            enRank1[j] = (1.0 - colEV1[j]) * 0.6 + (1.0 - bestForEn) * 0.4 + q1[j] * 0.25 + (lethalThreat ? 0.12 : 0.0);
        }

        int myOrd[81], enOrd[81];
        for (int i = 0; i < myAllCnt; i++) myOrd[i] = i;
        for (int j = 0; j < enAllCnt; j++) enOrd[j] = j;
        std::stable_sort(myOrd, myOrd + myAllCnt, [&](int a, int b) { return myRank1[a] > myRank1[b]; });
        std::stable_sort(enOrd, enOrd + enAllCnt, [&](int a, int b) { return enRank1[a] > enRank1[b]; });

        // Layer 1.2: 完备 2-Ply 必胜/防必败证明（按射杀威胁优先排序对手全量合法动作，提速 5x-10x！）
        ActPair enLegal[81];
        int enLegalCnt = 0;
        GenerateAllLegalPairs(root, enemy, enLegal, enLegalCnt);
        // 优先检验含射击/高威胁的对手应手，让 2-Ply 证伪在 1~3 次迭代内秒级命中！
        std::stable_sort(enLegal, enLegal + enLegalCnt, [&](const ActPair& a, const ActPair& b) {
            int sa = (ActionIsShoot((Action)a.a0) ? 2 : 0) + (ActionIsShoot((Action)a.a1) ? 2 : 0)
                   + ((a.a0 != Stay) ? 1 : 0) + ((a.a1 != Stay) ? 1 : 0);
            int sb = (ActionIsShoot((Action)b.a0) ? 2 : 0) + (ActionIsShoot((Action)b.a1) ? 2 : 0)
                   + ((b.a0 != Stay) ? 1 : 0) + ((b.a1 != Stay) ? 1 : 0);
            return sa > sb;
        });

        bool myIs2PlyLoss[81] = {};
        int safeAfter2PlyCnt = 0;
        const double TIME_CAP_PROOF2 = ElapsedSec() + 0.032;
        const int PROOF_BEAM = std::min(myAllCnt, 18);
        for (int r = 0; r < PROOF_BEAM && ElapsedSec() < TIME_CAP_PROOF2; r++)
        {
            int idx = myOrd[r];
            if (nonLossCnt > 0 && (myIs1PlyLoss[idx] || myIsSelfHarm[idx])) continue;
            bool fLoss = false, inter = false;
            bool provedWin = Verify2PlyTactics(root, mySide, myAll[idx], enLegal, enLegalCnt,
                                               myIs1PlyLoss[idx], TIME_CAP_PROOF2, fLoss, inter);
            if (provedWin)
            {
                std::ostringstream oss;
                oss << "Bot23-V4Pro T" << (int)root.turn << " D2-Mate (" << (int)myAll[idx].a0
                    << "," << (int)myAll[idx].a1 << ") prf=" << g_proofHits
                    << " ms=" << (int)(ElapsedSec() * 1000);
                outDebug = oss.str();
                return { (Action)myAll[idx].a0, (Action)myAll[idx].a1 };
            }
            if (inter) break;
            myIs2PlyLoss[idx] = fLoss;
            if (!fLoss) safeAfter2PlyCnt++;
        }

        // Layer 1.3: 安全护栏版双车协同无损强吃证明器 (≤12ms 独立预算)
        if (root.alive[mySide][0] && root.alive[mySide][1] && safeAfter2PlyCnt > 0 && ElapsedSec() < 0.060)
        {
            bool nearEnemy = false;
            for (int t = 0; t < 2; t++)
            {
                int mx = root.tx[mySide][t], my = root.ty[mySide][t];
                if (std::abs(mx - baseX[enemy]) + std::abs(my - baseY[enemy]) <= 5) nearEnemy = true;
                for (int et = 0; et < 2; et++)
                    if (root.alive[enemy][et] && std::abs(mx - root.tx[enemy][et]) + std::abs(my - root.ty[enemy][et]) <= 5)
                        nearEnemy = true;
            }
            if (nearEnemy)
            {
                double teamCap = ElapsedSec() + 0.012;
                int teamBudget = 12000;
                int enBefore = AliveTankCount(root, enemy);
                int tested = 0;
                for (int r = 0; r < myAllCnt && tested < 10 && ElapsedSec() < teamCap && teamBudget > 0; r++)
                {
                    int idx = myOrd[r];
                    if (myIs1PlyLoss[idx] || myIs2PlyLoss[idx] || myIsSelfHarm[idx]) continue;
                    double minU1 = 2.0;
                    for (int j = 0; j < enAllCnt; j++)
                        if ((!enAll[j].hasSpeculativePreFire || L1[idx][j]) && U1[idx][j] < minU1) minU1 = U1[idx][j];
                    if (minU1 < 0.52) continue;
                    tested++;
                    if (ProveTeamTactic(root, mySide, myAll[idx], enLegal, enLegalCnt, enBefore, teamCap, teamBudget))
                    {
                        std::ostringstream oss;
                        oss << "Bot23-V4Pro T" << (int)root.turn << " TeamTactic (" << (int)myAll[idx].a0
                            << "," << (int)myAll[idx].a1 << ") prf=" << g_proofHits
                            << " ms=" << (int)(ElapsedSec() * 1000);
                        outDebug = oss.str();
                        return { (Action)myAll[idx].a0, (Action)myAll[idx].a1 };
                    }
                }
            }
        }

        if (safeAfter2PlyCnt > 0)
        {
            std::stable_sort(myOrd, myOrd + myAllCnt, [&](int a, int b) {
                bool badA = myIsSelfHarm[a] || myIs1PlyLoss[a] || myIs2PlyLoss[a];
                bool badB = myIsSelfHarm[b] || myIs1PlyLoss[b] || myIs2PlyLoss[b];
                if (badA != badB) return !badA;
                return myRank1[a] > myRank1[b];
            });
        }

        int R_MY = std::min(myAllCnt, MAX_ROOT_K);
        int R_EN = std::min(enAllCnt, MAX_ROOT_K);
        if (nonHarmCnt > 0) while (R_MY > 1 && myIsSelfHarm[myOrd[R_MY - 1]]) R_MY--;
        if (nonLossCnt > 0) while (R_MY > 1 && myIs1PlyLoss[myOrd[R_MY - 1]]) R_MY--;
        if (safeAfter2PlyCnt > 0) while (R_MY > 1 && myIs2PlyLoss[myOrd[R_MY - 1]]) R_MY--;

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
                g_rootLethal[i][j] = L1[myOrd[i]][enOrd[j]];
                FastState ns = StepForSide(root, mySide, rootMy[i].a0, rootMy[i].a1, rootEn[j].a0, rootEn[j].a1);
                GameResult gr = ns.GetResult();
                if (gr == (GameResult)mySide) { g_rootTermType[i][j] = 1; g_baseV[i][j] = 0.992; }
                else if (gr == (GameResult)enemy) { g_rootTermType[i][j] = 2; g_baseV[i][j] = 0.006; }
                else if (gr == Draw) { g_rootTermType[i][j] = 3; g_baseV[i][j] = drawProb; }
                else { g_rootTermType[i][j] = 0; g_baseV[i][j] = U1[myOrd[i]][enOrd[j]]; }
            }
        }

        // Layer 1.5: 2-Ply 精确战术基线（改用独立相对预算 +65ms，彻底根治被前置证明饿死！）
        const double TIME_CAP_STAGE15 = std::min(0.140, ElapsedSec() + 0.065);
        int k2My = std::min(R_MY, 14), k2En = std::min(R_EN, 10);
        for (int i = 0; i < k2My && ElapsedSec() < TIME_CAP_STAGE15; i++)
        {
            int colOrd[MAX_ROOT_K];
            for (int j = 0; j < R_EN; j++) colOrd[j] = j;
            std::stable_sort(colOrd, colOrd + R_EN, [&](int a, int b) {
                double sa = g_baseV[i][a] - ((rootEn[a].hasSpeculativePreFire && !g_rootLethal[i][a]) ? -0.02 : 0.0);
                double sb = g_baseV[i][b] - ((rootEn[b].hasSpeculativePreFire && !g_rootLethal[i][b]) ? -0.02 : 0.0);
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
                    if (ForceWin1Ply(s1, enemy, nullptr, TIME_CAP_STAGE15)) enMate2 = true;
                    else if (ForceWin1Ply(s1, mySide, nullptr, TIME_CAP_STAGE15)) myMate2 = true;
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

        // Layer 1.75: 精确 3-Ply 同步零和纳什精算（在完整 2-Ply 基线之上独立拨付 +75ms，前 5×5=25 格）
        const double TIME_CAP_STAGE175 = std::min(0.220, ElapsedSec() + 0.075);
        int cells3Ply = 0;
        if (R_MY >= 2 && R_EN >= 2 && ElapsedSec() < TIME_CAP_STAGE175 - 0.012)
        {
            double p2[MAX_ROOT_K], q2[MAX_ROOT_K], rEV2[MAX_ROOT_K], cEV2[MAX_ROOT_K];
            SolveZeroSumNash<MAX_ROOT_K>(g_baseV, R_MY, R_EN, 40, p2, q2, rEV2, cEV2);

            int rowOrd3[MAX_ROOT_K];
            double rowSc3[MAX_ROOT_K];
            for (int i = 0; i < R_MY; i++)
            {
                rowOrd3[i] = i;
                double sMin = 2.0;
                for (int j = 0; j < R_EN; j++)
                    if ((!rootEn[j].hasSpeculativePreFire || g_rootLethal[i][j]) && g_baseV[i][j] < sMin) sMin = g_baseV[i][j];
                if (sMin > 1.5) sMin = rEV2[i];
                rowSc3[i] = 0.50 * rEV2[i] + 0.50 * sMin + 0.10 * p2[i];
            }
            std::stable_sort(rowOrd3, rowOrd3 + R_MY, [&](int a, int b) { return rowSc3[a] > rowSc3[b]; });

            int k3My = std::min(R_MY, 5);
            int k3En = std::min(R_EN, 5);
            for (int r = 0; r < k3My && ElapsedSec() < TIME_CAP_STAGE175; r++)
            {
                int i = rowOrd3[r];
                int colOrd3[MAX_ROOT_K];
                for (int j = 0; j < R_EN; j++) colOrd3[j] = j;
                std::stable_sort(colOrd3, colOrd3 + R_EN, [&](int a, int b) {
                    double sa = g_baseV[i][a] - 0.12 * q2[a];
                    double sb = g_baseV[i][b] - 0.12 * q2[b];
                    return sa < sb;
                });
                for (int c = 0; c < k3En && ElapsedSec() < TIME_CAP_STAGE175; c++)
                {
                    int j = colOrd3[c];
                    if (g_rootTermType[i][j] != 0) continue;
                    FastState s1 = StepForSide(root, mySide, rootMy[i].a0, rootMy[i].a1, rootEn[j].a0, rootEn[j].a1);
                    bool completed = false;
                    double v3 = SolveLeaf3PlyProb(s1, mySide, TIME_CAP_STAGE175, drawProb, completed);
                    if (completed)
                    {
                        g_baseV[i][j] = 0.88 * v3 + 0.12 * g_baseV[i][j];
                        g_baseIs2Ply[i][j] = 2;
                        cells3Ply++;
                    }
                }
            }
        }

        // Layer 2: 深度 Joint-Tree-Matrix + 树内重复动态判和 SM-MCTS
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
                    if ((!rootEn[j].hasSpeculativePreFire || g_rootLethal[i][j]) && g_baseV[i][j] < sMin) sMin = g_baseV[i][j];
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

        const double TIME_LIMIT_MCTS = 0.48;
        const int MAX_TREE_DEPTH = 14;
        int simCount = 0, maxDepthReached = 0;
        int pathNodes[MAX_TREE_DEPTH + 2];
        uint8_t pathMi[MAX_TREE_DEPTH + 2], pathEi[MAX_TREE_DEPTH + 2];
        uint64_t pathFH[MAX_TREE_DEPTH + 2];

        while (true)
        {
            if ((simCount & 63) == 0 && ElapsedSec() >= TIME_LIMIT_MCTS) break;
            if (g_nodeCnt >= MAX_MCTS_NODES - 4 || g_edgeCnt >= MAX_MCTS_EDGES - 4) break;
            if (g_slotCnt >= MAX_ACT_SLOTS - 64) break;

            int curNode = rootId, depth = 0;
            uint8_t rootMi = 0, rootEi = 0;
            bool hitRepCycle = false;

            while (depth < MAX_TREE_DEPTH)
            {
                MCTSNode& nd = g_nodes[curNode];
                if (nd.isTerminal) break;
                if (!nd.expanded && !ExpandInternalNode(curNode, mySide, depth)) break;
                if (nd.myCnt == 0 || nd.enCnt == 0) break;

                pathFH[depth] = nd.state.FullHash();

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
                int child = -1;
                for (int e = nd.firstEdge; e != -1; e = g_edges[e].nextEdge)
                    if (g_edges[e].myIdx == mi && g_edges[e].enIdx == ei) { child = g_edges[e].childNode; break; }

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

                    // 仅在确认陷入长僵局且 depth>=4 时触发 FullHash 真周期判和，彻底保护所有短中盘战术线！
                    if (enableInTreeRepNow && depth >= 4 && !g_nodes[curNode].isTerminal)
                    {
                        uint64_t chFH = ns.FullHash();
                        for (int k = 0; k <= depth - 2; k++) if (pathFH[k] == chFH) { hitRepCycle = true; break; }
                        if (!hitRepCycle && hctx.CountVisitedFull(chFH) >= 2) hitRepCycle = true;
                    }
                    break;
                }
                curNode = child; depth++;

                if (enableInTreeRepNow && depth >= 4 && !g_nodes[curNode].isTerminal)
                {
                    uint64_t chFH = g_nodes[curNode].state.FullHash();
                    for (int k = 0; k <= depth - 2; k++) if (pathFH[k] == chFH) { hitRepCycle = true; break; }
                    if (!hitRepCycle && hctx.CountVisitedFull(chFH) >= 2) hitRepCycle = true;
                    if (hitRepCycle) break;
                }
            }

            if (depth > maxDepthReached) maxDepthReached = depth;
            double leafV = hitRepCycle ? inTreeDrawProb
                                       : (g_nodes[curNode].isTerminal ? (double)g_nodes[curNode].termV
                                                                      : EvaluateStateProb(g_nodes[curNode].state, mySide, depth, drawProb));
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

        // Layer 3: 贝叶斯后验矩阵 + 纳什均衡 & 致死预判安全底线决策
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
                size_t hn = g_history.size();
                for (int t = 0; t < 2; t++)
                {
                    if (!root.alive[mySide][t]) continue;
                    if (hctx.myStagnation[t] >= 3)
                    {
                        if (acts[t] == Stay) adj -= std::min(0.018, 0.005 * (hctx.myStagnation[t] - 2));
                        else if (hn >= 1 && ActionIsMove((Action)acts[t]) &&
                                 ActionDirectionIsOpposite((Action)acts[t], (Action)g_history.back().act[mySide][t]))
                            adj -= 0.012;
                        if (hctx.myStagnation[t] >= 5 && hn >= 2 && ActionIsMove((Action)acts[t]))
                        {
                            int nx = root.tx[mySide][t] + dx[acts[t]], ny = root.ty[mySide][t] + dy[acts[t]];
                            bool recentCell = (g_history[hn - 2].tx[mySide][t] == nx && g_history[hn - 2].ty[mySide][t] == ny) ||
                                              (hn >= 4 && g_history[hn - 4].tx[mySide][t] == nx && g_history[hn - 4].ty[mySide][t] == ny);
                            if (recentCell) adj -= 0.010;
                        }
                    }
                }
            }
            if (rootMy[i].hasSpeculativePreFire && (rootEnMin > 3 || rootMyMin <= 6)) adj -= 0.008;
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
                    double alpha = (g_baseIs2Ply[i][j] >= 2) ? 6.0 : (g_baseIs2Ply[i][j] ? 3.0 : 1.5);
                    v = (g_rootW[i][j] + alpha * g_baseV[i][j]) / (g_rootN[i][j] + alpha);
                    if (avoidRepetition)
                    {
                        FastState s1 = StepForSide(root, mySide, rootMy[i].a0, rootMy[i].a1, rootEn[j].a0, rootEn[j].a1);
                        int vis = hctx.CountVisitedPos(s1.PosHash());
                        if (vis > 0) v -= std::min(0.055, 0.015 * vis);
                    }
                    v += adj;
                }
                finalMat[i][j] = std::max(0.0, std::min(1.0, v));
            }
        }

        double pF[MAX_ROOT_K], qF[MAX_ROOT_K], rowEV[MAX_ROOT_K], colEV[MAX_ROOT_K];
        double nashVal = SolveZeroSumNash<MAX_ROOT_K>(finalMat, R_MY, R_EN, 85, pF, qF, rowEV, colEV);

        bool isStandoff = (root.turn >= 10 && nashVal >= 0.42 && nashVal <= 0.56 &&
                           (hctx.curPosRepeatCount >= 2 || hctx.noProgTurns >= 8 ||
                            (hctx.myStagnation[0] >= 5 && hctx.myStagnation[1] >= 5)));

        double wSafe, wNash, wSoft;
        if (nashVal >= 0.56)      { wSafe = 0.52; wNash = 0.38; wSoft = 0.10; }
        else if (isStandoff)      { wSafe = 0.34; wNash = 0.56; wSoft = 0.10; }
        else if (nashVal >= 0.43) { wSafe = 0.42; wNash = 0.48; wSoft = 0.10; }
        else                      { wSafe = 0.26; wNash = 0.64; wSoft = 0.10; }

        double repExploitW = (avoidRepetition && hctx.curFullRepeatCount >= 2 && enPrevRepIdx != -1) ? 0.45
                           : ((avoidRepetition && hctx.curFullRepeatCount == 1 && hctx.curPosRepeatCount >= 2 && enPrevRepIdx != -1) ? 0.25 : 0.0);

        int baseDistSum = 0;
        for (int t = 0; t < 2; t++)
            if (root.alive[mySide][t]) baseDistSum += std::min(30, rootDistMy[root.ty[mySide][t]][root.tx[mySide][t]]);

        // 吸收 Atlas 在线对手风格倾向权重（温和融合 15% 对手经验似然 + 85% 纳什均衡）
        double tendW[MAX_ROOT_K], sumTendW = 0.0;
        {
            const int* seen = g_tendency[enemy];
            double avgCat = (seen[0] + seen[1] + seen[2] + 12.0) / 3.0;
            for (int j = 0; j < R_EN; j++)
            {
                double w = 0.70 * qF[j] + 0.30 * (double)g_slots[rNd.enActOff + j].prior;
                int8_t ea[2] = { rootEn[j].a0, rootEn[j].a1 };
                for (int t = 0; t < 2; t++)
                {
                    if (!root.alive[enemy][t]) continue;
                    double ratio = std::max(0.55, std::min(1.55, (seen[ActionCategory(ea[t])] + 4.0) / avgCat));
                    w *= std::sqrt(ratio);
                }
                tendW[j] = w;
                sumTendW += w;
            }
            if (sumTendW > 1e-12) for (int j = 0; j < R_EN; j++) tendW[j] /= sumTendW;
        }

        int bestIdx = 0;
        double bestScore = -1e9;
        for (int i = 0; i < R_MY; i++)
        {
            double safeMin = 2.0, allMin = 2.0, likeEV = 0.0;
            int rowVisits = 0;
            for (int j = 0; j < R_EN; j++)
            {
                rowVisits += g_rootN[i][j];
                likeEV += tendW[j] * finalMat[i][j];
                if (finalMat[i][j] < allMin) allMin = finalMat[i][j];
                if ((!rootEn[j].hasSpeculativePreFire || g_rootLethal[i][j]) && finalMat[i][j] < safeMin) safeMin = finalMat[i][j];
            }
            if (safeMin > 1.5) safeMin = allMin;

            double sw = 0.0, swu = 0.0;
            for (int j = 0; j < R_EN; j++)
            {
                double w = std::exp(-std::min(25.0, (finalMat[i][j] - allMin) / 0.035));
                sw += w; swu += w * finalMat[i][j];
            }
            double softMin = (sw > 0.0) ? (swu / sw) : allMin;
            double blendedEV = 0.85 * rowEV[i] + 0.15 * likeEV;
            double ev = (enLoopIdx != -1) ? (0.85 * blendedEV + 0.15 * finalMat[i][enLoopIdx]) : blendedEV;

            double comb = wSafe * safeMin + wNash * ev + wSoft * softMin;
            if (repExploitW > 0.0 && enPrevRepIdx != -1)
                comb = (1.0 - repExploitW) * comb + repExploitW * finalMat[i][enPrevRepIdx];

            if (nashVal >= 0.85 && !rootMySelfHarm[i])
            {
                int8_t acts[2] = { rootMy[i].a0, rootMy[i].a1 };
                int newDistSum = 0;
                for (int t = 0; t < 2; t++)
                {
                    if (!root.alive[mySide][t]) continue;
                    int nx = root.tx[mySide][t], ny = root.ty[mySide][t];
                    if (acts[t] >= Up && acts[t] <= Left) { nx += dx[acts[t]]; ny += dy[acts[t]]; }
                    newDistSum += std::min(30, rootDistMy[ny][nx]);
                }
                double prog = std::max(-0.004, std::min(0.005, 0.0025 * (double)(baseDistSum - newDistSum)));
                comb += prog;
            }

            if (nashVal < 0.15)
            {
                double survBonus = 0.0;
                int cntNS = 0;
                for (int j = 0; j < R_EN; j++)
                {
                    if (rootEn[j].hasSpeculativePreFire && !g_rootLethal[i][j]) continue;
                    FastState s1 = StepForSide(root, mySide, rootMy[i].a0, rootMy[i].a1, rootEn[j].a0, rootEn[j].a1);
                    if (s1.GetResult() != (GameResult)enemy)
                        survBonus += 0.008 * ((int)s1.alive[mySide][0] + (int)s1.alive[mySide][1]);
                    cntNS++;
                }
                if (cntNS > 0) comb += survBonus / cntNS;
            }

            double visitW = (comb < 0.93) ? 0.0012 : 0.0001;
            comb += visitW * std::log(1.0 + (double)rowVisits);
            if (comb > 1.0) comb = 1.0;

            if (comb > bestScore) { bestScore = comb; bestIdx = i; }
        }

        // 彻底移除 bot21 的 usedMix 随机掷骰抽样，100% 确定性选择最优解
        std::ostringstream oss;
        oss << "Bot23-V4Pro T" << (int)root.turn
            << " (" << (int)rootMy[bestIdx].a0 << "," << (int)rootMy[bestIdx].a1 << ")"
            << " V=" << (int)(std::min(1.0, bestScore) * 1000) << "/1000"
            << " nash=" << (int)(nashVal * 1000)
            << " c3=" << cells3Ply
            << " sims=" << simCount
            << " nodes=" << g_nodeCnt
            << " maxD=" << maxDepthReached
            << " hit=" << g_cacheHits
            << " prf=" << g_proofHits
            << " ms=" << (int)(ElapsedSec() * 1000);
        outDebug = oss.str();
        return { (Action)rootMy[bestIdx].a0, (Action)rootMy[bestIdx].a1 };
    }
}

int main()
{
    std::ios::sync_with_stdio(false);
    cin.tie(nullptr);
    srand((unsigned)time(nullptr));
    try
    {
        string data, globaldata;
        TankGame::ReadInput(cin, data, globaldata);

        string dbg;
        auto bestPair = Bot23Engine::DecideBestAction(TankGame::field, TankGame::field->mySide, dbg);
        TankGame::SubmitAndExit(bestPair.first, bestPair.second, dbg);
    }
    catch (const std::exception& e)
    {
        TankGame::SubmitAndExit(TankGame::Stay, TankGame::Stay, string("Bot23 Catch: ") + e.what());
    }
    catch (...)
    {
        TankGame::SubmitAndExit(TankGame::Stay, TankGame::Stay, "Bot23 Catch: unknown");
    }
}
