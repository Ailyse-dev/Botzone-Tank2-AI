// ============================================================================
// Tank2 本地可视化编译与对战后台服务 (battle_server.cpp)
// 功能：接收 Tank2可视化回放器.html 传来的红蓝双方 C++ 源码，调用本地 g++ 实时编译，
//       按 Botzone 标准 JSON 协议驱动双方 .exe 对战，并将回放数据实时返回给网页。
// ============================================================================
#define _WINSOCK_DEPRECATED_NO_WARNINGS
#include <winsock2.h>
#include <windows.h>
#include <stack>
#include <set>
#include <vector>
#include <string>
#include <iostream>
#include <fstream>
#include <sstream>
#include <ctime>
#include <cstring>
#include <cstdlib>
#include "jsoncpp/json.h"

#pragma comment(lib, "ws2_32.lib")

using namespace std;

namespace TankGame
{
    enum GameResult { NotFinished = -2, Draw = -1, Blue = 0, Red = 1 };
    enum FieldItem { None = 0, Brick = 1, Steel = 2, Base = 4, Blue0 = 8, Blue1 = 16, Red0 = 32, Red1 = 64, Water = 128 };

    template<typename T> inline T operator~ (T a) { return (T)~(int)a; }
    template<typename T> inline T operator| (T a, T b) { return (T)((int)a | (int)b); }
    template<typename T> inline T operator& (T a, T b) { return (T)((int)a & (int)b); }
    template<typename T> inline T& operator|= (T& a, T b) { return (T&)((int&)a |= (int)b); }
    template<typename T> inline T& operator&= (T& a, T b) { return (T&)((int&)a &= (int)b); }

    enum Action { Invalid = -2, Stay = -1, Up, Right, Down, Left, UpShoot, RightShoot, DownShoot, LeftShoot };

    const int fieldHeight = 9, fieldWidth = 9, sideCount = 2, tankPerSide = 2;
    const int baseX[sideCount] = { 4, 4 };
    const int baseY[sideCount] = { 0, 8 };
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

    struct ShotEvent
    {
        int side, tank, dir;
        int fromX, fromY, toX, toY;
        bool canceled;
    };

    class TankField
    {
    public:
        FieldItem gameField[fieldHeight][fieldWidth] = {};
        bool tankAlive[sideCount][tankPerSide] = { { true, true }, { true, true } };
        bool baseAlive[sideCount] = { true, true };
        int tankX[sideCount][tankPerSide] = { { 2, 6 }, { 6, 2 } };
        int tankY[sideCount][tankPerSide] = { { 0, 0 }, { 8, 8 } };
        int currentTurn = 1;
        Action previousActions[105][sideCount][tankPerSide] = { { { Stay, Stay }, { Stay, Stay } } };
        Action nextAction[sideCount][tankPerSide] = { { Invalid, Invalid }, { Invalid, Invalid } };

        vector<ShotEvent> lastTurnShots;
        vector<pair<int, int>> lastTurnExplosions;

        bool ActionIsValid(int side, int tank, Action act)
        {
            if (int(act) > LeftShoot || int(act) < Invalid) return false;
            if (act == Invalid) return false;
            if (act > Left && previousActions[currentTurn - 1][side][tank] > Left) return false;
            if (act == Stay || act > Left) return true;
            int x = tankX[side][tank] + dx[act], y = tankY[side][tank] + dy[act];
            return CoordValid(x, y) && gameField[y][x] == None;
        }

        void _destroyTank(int side, int tank)
        {
            tankAlive[side][tank] = false;
            tankX[side][tank] = tankY[side][tank] = -1;
        }

        bool DoAction()
        {
            lastTurnShots.clear();
            lastTurnExplosions.clear();

            for (int side = 0; side < sideCount; side++)
                for (int tank = 0; tank < tankPerSide; tank++)
                {
                    Action act = nextAction[side][tank];
                    if (!tankAlive[side][tank] || !ActionIsValid(side, tank, act))
                        act = Stay;
                    nextAction[side][tank] = act;
                    previousActions[currentTurn][side][tank] = act;
                    if (tankAlive[side][tank] && ActionIsMove(act))
                    {
                        int &x = tankX[side][tank], &y = tankY[side][tank];
                        FieldItem &items = gameField[y][x];
                        FieldItem myItem = tankItemTypes[side][tank];
                        x += dx[act];
                        y += dy[act];
                        gameField[y][x] |= myItem;
                        items &= ~myItem;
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
                        int sx = x, sy = y;
                        bool hasMultiMe = HasMultipleTank(gameField[y][x]);
                        ShotEvent ev = { side, tank, dir, sx, sy, sx, sy, false };

                        while (true)
                        {
                            x += dx[dir];
                            y += dy[dir];
                            if (!CoordValid(x, y)) break;
                            ev.toX = x; ev.toY = y;
                            FieldItem items = gameField[y][x];
                            if (items != None && items != Water)
                            {
                                if (items >= Blue0 && !hasMultiMe && !HasMultipleTank(items))
                                {
                                    Action theirAction = nextAction[GetTankSide(items)][GetTankID(items)];
                                    if (ActionIsShoot(theirAction) && ActionDirectionIsOpposite(act, theirAction))
                                    {
                                        ev.canceled = true;
                                        break;
                                    }
                                }
                                for (int mask = 1; mask <= Red1; mask <<= 1)
                                    if (items & mask)
                                        itemsToBeDestroyed.insert({ (FieldItem)mask, currentTurn, x, y });
                                break;
                            }
                        }
                        lastTurnShots.push_back(ev);
                    }
                }

            for (auto& log : itemsToBeDestroyed)
            {
                switch (log.item)
                {
                case Base:
                    baseAlive[(log.x == 4 && log.y == 0) ? Blue : Red] = false;
                    break;
                case Blue0: _destroyTank(Blue, 0); break;
                case Blue1: _destroyTank(Blue, 1); break;
                case Red0:  _destroyTank(Red, 0);  break;
                case Red1:  _destroyTank(Red, 1);  break;
                case Steel: continue;
                default: ;
                }
                gameField[log.y][log.x] &= ~log.item;
                lastTurnExplosions.push_back({ log.x, log.y });
            }

            currentTurn++;
            return true;
        }

        GameResult GetGameResult()
        {
            bool fail[sideCount] = {};
            for (int side = 0; side < sideCount; side++)
                if ((!tankAlive[side][0] && !tankAlive[side][1]) || !baseAlive[side])
                    fail[side] = true;
            if (fail[0] == fail[1])
                return (fail[0] || currentTurn > maxTurn) ? Draw : NotFinished;
            return fail[Blue] ? Red : Blue;
        }

        TankField(int hasBrick[3], int hasWater[3], int hasSteel[3])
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
}

using namespace TankGame;

static string ReadFileAll(const string& path)
{
    ifstream fin(path, ios::binary);
    if (!fin) return "";
    ostringstream oss;
    oss << fin.rdbuf();
    return oss.str();
}

static void WriteFileAll(const string& path, const string& content)
{
    ofstream fout(path, ios::binary);
    fout << content;
}

static string EscapeJsonStr(const string& s)
{
    return Json::Detail::escapeString(s);
}

void GenerateMap(const string& mode, int hasBrick[3], int hasWater[3], int hasSteel[3])
{
    FieldItem grid[9][9] = {};
    grid[0][3] = grid[0][5] = Brick;
    grid[1][3] = grid[1][4] = grid[1][5] = Brick;
    grid[8][3] = grid[8][5] = Brick;
    grid[7][3] = grid[7][4] = grid[7][5] = Brick;
    grid[4][4] = Steel;

    if (mode == "fixed_cross")
    {
        grid[2][4] = grid[3][4] = grid[5][4] = grid[6][4] = Brick;
        grid[4][0] = grid[4][1] = grid[4][3] = grid[4][5] = grid[4][7] = grid[4][8] = Brick;
        grid[4][2] = grid[4][6] = Steel;
    }

    auto reserved = [&](int x, int y) {
        if ((y == 0 || y == 8) && (x >= 2 && x <= 6)) return true;
        if ((y == 1 || y == 7) && (x >= 3 && x <= 5)) return true;
        if (x == 4 && y == 4) return true;
        if (mode == "fixed_cross" && (x == 4 || y == 4)) return true;
        return false;
    };

    for (int y = 0; y <= 4; y++)
    {
        for (int x = 0; x < 9; x++)
        {
            if (y == 4 && x > 4) continue;
            if (reserved(x, y)) continue;
            int r = rand() % 100;
            FieldItem item = None;
            if (r < 26) item = Brick;
            else if (r < 34) item = Steel;
            else if (r < 42) item = Water;
            grid[y][x] = item;
            grid[8 - y][8 - x] = item;
        }
    }

    for (int i = 0; i < 3; i++)
    {
        hasBrick[i] = hasWater[i] = hasSteel[i] = 0;
        int mask = 1;
        for (int y = i * 3; y < (i + 1) * 3; y++)
            for (int x = 0; x < 9; x++)
            {
                if (grid[y][x] == Brick) hasBrick[i] |= mask;
                else if (grid[y][x] == Water) hasWater[i] |= mask;
                else if (grid[y][x] == Steel) hasSteel[i] |= mask;
                mask <<= 1;
            }
    }
}

void AppendFrameJson(ostringstream& out, TankField& f, Action act[2][2],
                     const string& blueDbg, const string& redDbg, bool isInitial)
{
    out << "    {\n";
    out << "      \"turn\": " << (f.currentTurn - 1) << ",\n";
    out << "      \"result\": " << (int)f.GetGameResult() << ",\n";
    out << "      \"blueDebug\": " << EscapeJsonStr(blueDbg) << ",\n";
    out << "      \"redDebug\": " << EscapeJsonStr(redDbg) << ",\n";
    out << "      \"baseAlive\": [" << (f.baseAlive[0] ? "true" : "false") << ", " << (f.baseAlive[1] ? "true" : "false") << "],\n";
    out << "      \"tankAlive\": [[" << (f.tankAlive[0][0] ? "true" : "false") << ", " << (f.tankAlive[0][1] ? "true" : "false") << "], ["
        << (f.tankAlive[1][0] ? "true" : "false") << ", " << (f.tankAlive[1][1] ? "true" : "false") << "]],\n";
    out << "      \"tankX\": [[" << f.tankX[0][0] << ", " << f.tankX[0][1] << "], [" << f.tankX[1][0] << ", " << f.tankX[1][1] << "]],\n";
    out << "      \"tankY\": [[" << f.tankY[0][0] << ", " << f.tankY[0][1] << "], [" << f.tankY[1][0] << ", " << f.tankY[1][1] << "]],\n";
    out << "      \"actions\": [[" << (int)act[0][0] << ", " << (int)act[0][1] << "], [" << (int)act[1][0] << ", " << (int)act[1][1] << "]],\n";
    out << "      \"grid\": [";
    for (int y = 0; y < 9; y++)
    {
        out << "[";
        for (int x = 0; x < 9; x++)
            out << (int)f.gameField[y][x] << (x < 8 ? "," : "");
        out << "]" << (y < 8 ? "," : "");
    }
    out << "],\n";
    out << "      \"shots\": [";
    if (!isInitial)
    {
        for (size_t i = 0; i < f.lastTurnShots.size(); i++)
        {
            auto& s = f.lastTurnShots[i];
            if (i > 0) out << ",";
            out << "{\"side\":" << s.side << ",\"tank\":" << s.tank << ",\"dir\":" << s.dir
                << ",\"fromX\":" << s.fromX << ",\"fromY\":" << s.fromY
                << ",\"toX\":" << s.toX << ",\"toY\":" << s.toY
                << ",\"canceled\":" << (s.canceled ? "true" : "false") << "}";
        }
    }
    out << "],\n";
    out << "      \"explosions\": [";
    if (!isInitial)
    {
        for (size_t i = 0; i < f.lastTurnExplosions.size(); i++)
        {
            if (i > 0) out << ",";
            out << "[" << f.lastTurnExplosions[i].first << "," << f.lastTurnExplosions[i].second << "]";
        }
    }
    out << "]\n    }";
}

// 调用单个 Bot 可执行文件获取本回合输出
bool RunSingleBotTurn(const string& exeName, const string& inputJson, Action& outAct0, Action& outAct1, string& outDebug)
{
    WriteFileAll("turn_in.json", inputJson + "\n");
    string cmd = exeName + " < turn_in.json > turn_out.json 2> nul";
    int rc = system(cmd.c_str());
    string rawOut = ReadFileAll("turn_out.json");

    Json::Reader reader;
    Json::Value root;
    if (!rawOut.empty() && reader.parse(rawOut, root) && root.isObject())
    {
        Json::Value resp = root["response"];
        if (resp.isArray() && resp.size() >= 2)
        {
            outAct0 = (Action)resp[0].asInt();
            outAct1 = (Action)resp[1].asInt();
            outDebug = root["debug"].asString();
            return true;
        }
    }
    outAct0 = Stay;
    outAct1 = Stay;
    outDebug = (rc != 0) ? "Bot运行异常或超时，默认等待" : "非标准JSON输出，默认等待";
    return false;
}

string HandleCompileAndBattle(const string& body)
{
    string mapMode = "random_sym";
    size_t mPos = body.find("MAP_MODE:");
    if (mPos != string::npos)
    {
        size_t eol = body.find('\n', mPos);
        if (eol != string::npos)
        {
            mapMode = body.substr(mPos + 9, eol - (mPos + 9));
            while (!mapMode.empty() && (mapMode.back() == '\r' || mapMode.back() == ' ')) mapMode.pop_back();
        }
    }

    auto extractSection = [&](const string& startTag, const string& endTag) -> string {
        size_t s = body.find(startTag);
        size_t e = body.find(endTag);
        if (s == string::npos || e == string::npos || e <= s) return "";
        s += startTag.size();
        if (s < body.size() && body[s] == '\r') s++;
        if (s < body.size() && body[s] == '\n') s++;
        return body.substr(s, e - s);
    };

    string blueCode = extractSection("===BLUE_CODE_START===", "===BLUE_CODE_END===");
    string redCode  = extractSection("===RED_CODE_START===", "===RED_CODE_END===");

    if (blueCode.empty() || redCode.empty())
    {
        return "{\"ok\":false,\"error\":\"请求中缺少蓝方或红方 C++ 源码！\"}";
    }

    // 1. 编译蓝方
    string oldBlue = ReadFileAll("custom_blue.cpp");
    if (oldBlue != blueCode || GetFileAttributesA("custom_blue.exe") == INVALID_FILE_ATTRIBUTES)
    {
        WriteFileAll("custom_blue.cpp", blueCode);
        int rcB = system("g++ -std=c++17 -O2 -I. custom_blue.cpp -o custom_blue.exe 2> blue_compile_err.txt");
        if (rcB != 0)
        {
            string err = ReadFileAll("blue_compile_err.txt");
            return string("{\"ok\":false,\"side\":\"蓝方 (0号)\",\"error\":") + EscapeJsonStr(err) + "}";
        }
    }

    // 2. 编译红方
    string oldRed = ReadFileAll("custom_red.cpp");
    if (oldRed != redCode || GetFileAttributesA("custom_red.exe") == INVALID_FILE_ATTRIBUTES)
    {
        WriteFileAll("custom_red.cpp", redCode);
        int rcR = system("g++ -std=c++17 -O2 -I. custom_red.cpp -o custom_red.exe 2> red_compile_err.txt");
        if (rcR != 0)
        {
            string err = ReadFileAll("red_compile_err.txt");
            return string("{\"ok\":false,\"side\":\"红方 (1号)\",\"error\":") + EscapeJsonStr(err) + "}";
        }
    }

    // 3. 开始对战模拟
    int hasBrick[3], hasWater[3], hasSteel[3];
    GenerateMap(mapMode, hasBrick, hasWater, hasSteel);
    TankField field(hasBrick, hasWater, hasSteel);

    vector<pair<Action, Action>> historyActions[2];

    ostringstream matchJson;
    matchJson << "{\n";
    matchJson << "  \"ok\": true,\n";
    matchJson << "  \"brickfield\": [" << hasBrick[0] << ", " << hasBrick[1] << ", " << hasBrick[2] << "],\n";
    matchJson << "  \"waterfield\": [" << hasWater[0] << ", " << hasWater[1] << ", " << hasWater[2] << "],\n";
    matchJson << "  \"steelfield\": [" << hasSteel[0] << ", " << hasSteel[1] << ", " << hasSteel[2] << "],\n";
    matchJson << "  \"frames\": [\n";

    Action initAct[2][2] = { { Stay, Stay }, { Stay, Stay } };
    AppendFrameJson(matchJson, field, initAct, "开局就绪", "开局就绪", true);

    auto buildSideInputJson = [&](int side) -> string {
        int enemy = 1 - side;
        ostringstream ss;
        ss << "{\"requests\":[{\"brickfield\":[" << hasBrick[0] << "," << hasBrick[1] << "," << hasBrick[2]
           << "],\"mySide\":" << side
           << ",\"steelfield\":[" << hasSteel[0] << "," << hasSteel[1] << "," << hasSteel[2]
           << "],\"waterfield\":[" << hasWater[0] << "," << hasWater[1] << "," << hasWater[2] << "]}";
        for (size_t i = 0; i < historyActions[enemy].size(); i++)
            ss << ",[" << (int)historyActions[enemy][i].first << "," << (int)historyActions[enemy][i].second << "]";
        ss << "],\"responses\":[";
        for (size_t i = 0; i < historyActions[side].size(); i++)
        {
            if (i > 0) ss << ",";
            ss << "[" << (int)historyActions[side][i].first << "," << (int)historyActions[side][i].second << "]";
        }
        ss << "]}";
        return ss.str();
    };

    while (field.GetGameResult() == NotFinished)
    {
        Action chosen[2][2];
        string blueDbg, redDbg;

        string blueIn = buildSideInputJson(0);
        RunSingleBotTurn("custom_blue.exe", blueIn, chosen[0][0], chosen[0][1], blueDbg);

        string redIn = buildSideInputJson(1);
        RunSingleBotTurn("custom_red.exe", redIn, chosen[1][0], chosen[1][1], redDbg);

        for (int s = 0; s < 2; s++)
            for (int t = 0; t < 2; t++)
                field.nextAction[s][t] = chosen[s][t];

        field.DoAction();

        historyActions[0].push_back({ field.previousActions[field.currentTurn - 1][0][0], field.previousActions[field.currentTurn - 1][0][1] });
        historyActions[1].push_back({ field.previousActions[field.currentTurn - 1][1][0], field.previousActions[field.currentTurn - 1][1][1] });

        matchJson << ",\n";
        Action actualAct[2][2] = {
            { field.previousActions[field.currentTurn - 1][0][0], field.previousActions[field.currentTurn - 1][0][1] },
            { field.previousActions[field.currentTurn - 1][1][0], field.previousActions[field.currentTurn - 1][1][1] }
        };
        AppendFrameJson(matchJson, field, actualAct, blueDbg, redDbg, false);
    }

    matchJson << "\n  ]\n}";
    string finalJson = matchJson.str();

    // 同步更新 latest_match.js，方便离线打开也能看最新一局
    WriteFileAll("latest_match.js", "window.LATEST_CPP_MATCH = " + finalJson + ";\n");
    return finalJson;
}

int main()
{
    srand((unsigned)time(nullptr));

    WSADATA wsaData;
    if (WSAStartup(MAKEWORD(2, 2), &wsaData) != 0)
    {
        cerr << "WSAStartup 失败" << endl;
        return 1;
    }

    SOCKET serverSock = socket(AF_INET, SOCK_STREAM, IPPROTO_TCP);
    int opt = 1;
    setsockopt(serverSock, SOL_SOCKET, SO_REUSEADDR, (const char*)&opt, sizeof(opt));

    sockaddr_in addr;
    memset(&addr, 0, sizeof(addr));
    addr.sin_family = AF_INET;
    addr.sin_addr.s_addr = inet_addr("127.0.0.1");
    addr.sin_port = htons(18080);

    if (bind(serverSock, (sockaddr*)&addr, sizeof(addr)) == SOCKET_ERROR)
    {
        cerr << "端口 18080 已被占用或绑定失败（可能后台服务已在运行）" << endl;
        return 0;
    }

    listen(serverSock, 5);
    cout << "==========================================================" << endl;
    cout << " Tank2 本地实时编译与可视化对战服务已启动！" << endl;
    cout << " 监听地址: http://127.0.0.1:18080" << endl;
    cout << " 你也可以直接双击打开 Tank2可视化回放器.html 使用在线编译对战功能" << endl;
    cout << "==========================================================" << endl;

    while (true)
    {
        SOCKET client = accept(serverSock, nullptr, nullptr);
        if (client == INVALID_SOCKET) continue;

        string req;
        char buf[8192];
        int contentLength = 0;
        size_t headerEnd = string::npos;

        while (true)
        {
            int n = recv(client, buf, sizeof(buf), 0);
            if (n <= 0) break;
            req.append(buf, n);
            if (headerEnd == string::npos)
            {
                headerEnd = req.find("\r\n\r\n");
                if (headerEnd != string::npos)
                {
                    string headers = req.substr(0, headerEnd);
                    size_t clPos = headers.find("Content-Length:");
                    if (clPos == string::npos) clPos = headers.find("content-length:");
                    if (clPos != string::npos)
                        contentLength = atoi(headers.c_str() + clPos + 15);
                }
            }
            if (headerEnd != string::npos && (int)(req.size() - (headerEnd + 4)) >= contentLength)
                break;
        }

        if (req.empty())
        {
            closesocket(client);
            continue;
        }

        string respBody;
        string contentType = "application/json; charset=utf-8";

        if (req.rfind("OPTIONS ", 0) == 0)
        {
            respBody = "";
        }
        else if (req.rfind("POST /api/battle", 0) == 0)
        {
            string body = (headerEnd != string::npos) ? req.substr(headerEnd + 4) : "";
            respBody = HandleCompileAndBattle(body);
        }
        else if (req.rfind("GET /api/presets", 0) == 0)
        {
            respBody = "{\"ok\":true}";
        }
        else
        {
            respBody = ReadFileAll("Tank2可视化回放器.html");
            contentType = "text/html; charset=utf-8";
        }

        ostringstream httpResp;
        httpResp << "HTTP/1.1 200 OK\r\n"
                 << "Content-Type: " << contentType << "\r\n"
                 << "Access-Control-Allow-Origin: *\r\n"
                 << "Access-Control-Allow-Methods: GET, POST, OPTIONS\r\n"
                 << "Access-Control-Allow-Headers: Content-Type\r\n"
                 << "Content-Length: " << respBody.size() << "\r\n"
                 << "Connection: close\r\n\r\n"
                 << respBody;

        string outStr = httpResp.str();
        send(client, outStr.c_str(), (int)outStr.size(), 0);
        closesocket(client);
    }

    closesocket(serverSock);
    WSACleanup();
    return 0;
}
