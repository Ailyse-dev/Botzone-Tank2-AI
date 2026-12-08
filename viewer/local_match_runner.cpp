// Tank2 本地自动对战生成器 (生成 latest_match.js 供 Tank2可视化回放器.html 直接播放)
#include <stack>
#include <set>
#include <vector>
#include <string>
#include <iostream>
#include <fstream>
#include <sstream>
#include <ctime>
#include <cstring>
#include <queue>
#include <cstdlib>

using namespace std;

namespace TankGame
{
    enum GameResult
    {
        NotFinished = -2,
        Draw = -1,
        Blue = 0,
        Red = 1
    };

    enum FieldItem
    {
        None = 0,
        Brick = 1,
        Steel = 2,
        Base = 4,
        Blue0 = 8,
        Blue1 = 16,
        Red0 = 32,
        Red1 = 64,
        Water = 128
    };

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
    const FieldItem tankItemTypes[sideCount][tankPerSide] = {
        { Blue0, Blue1 }, { Red0, Red1 }
    };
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
        int turn;
        int x, y;
        bool operator< (const DisappearLog& b) const
        {
            if (x == b.x)
            {
                if (y == b.y) return item < b.item;
                return y < b.y;
            }
            return x < b.x;
        }
    };

    struct ShotEvent
    {
        int side, tank, dir;
        int fromX, fromY;
        int toX, toY;
        bool canceled;
        bool hitAnything;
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

        vector<ShotEvent> lastTurnShots;
        vector<pair<int, int>> lastTurnExplosions;

        bool ActionIsValid(int side, int tank, Action act)
        {
            if (int(act) > LeftShoot || int(act) < Invalid) return false;
            if (act == Invalid) return false;
            if (act > Left && previousActions[currentTurn - 1][side][tank] > Left)
                return false;
            if (act == Stay || act > Left)
                return true;
            int x = tankX[side][tank] + dx[act],
                y = tankY[side][tank] + dy[act];
            return CoordValid(x, y) && gameField[y][x] == None;
        }

        bool ActionIsValid()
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

            lastTurnShots.clear();
            lastTurnExplosions.clear();

            // 1. 移动
            for (int side = 0; side < sideCount; side++)
                for (int tank = 0; tank < tankPerSide; tank++)
                {
                    Action act = nextAction[side][tank];
                    previousActions[currentTurn][side][tank] = act;
                    if (tankAlive[side][tank] && ActionIsMove(act))
                    {
                        int &x = tankX[side][tank], &y = tankY[side][tank];
                        FieldItem &items = gameField[y][x];

                        DisappearLog log;
                        log.x = x;
                        log.y = y;
                        log.item = tankItemTypes[side][tank];
                        log.turn = currentTurn;
                        logs.push(log);

                        x += dx[act];
                        y += dy[act];

                        gameField[y][x] |= log.item;
                        items &= ~log.item;
                    }
                }

            // 2. 射击
            set<DisappearLog> itemsToBeDestroyed;
            for (int side = 0; side < sideCount; side++)
                for (int tank = 0; tank < tankPerSide; tank++)
                {
                    Action act = nextAction[side][tank];
                    if (tankAlive[side][tank] && ActionIsShoot(act))
                    {
                        int dir = ExtractDirectionFromAction(act);
                        int x = tankX[side][tank], y = tankY[side][tank];
                        int startX = x, startY = y;
                        bool hasMultipleTankWithMe = HasMultipleTank(gameField[y][x]);
                        ShotEvent ev = { side, tank, dir, startX, startY, startX, startY, false, false };

                        while (true)
                        {
                            x += dx[dir];
                            y += dy[dir];
                            if (!CoordValid(x, y))
                                break;
                            ev.toX = x;
                            ev.toY = y;
                            FieldItem items = gameField[y][x];
                            if (items != None && items != Water)
                            {
                                ev.hitAnything = true;
                                if (items >= Blue0 &&
                                    !hasMultipleTankWithMe && !HasMultipleTank(items))
                                {
                                    Action theirAction = nextAction[GetTankSide(items)][GetTankID(items)];
                                    if (ActionIsShoot(theirAction) &&
                                        ActionDirectionIsOpposite(act, theirAction))
                                    {
                                        ev.canceled = true;
                                        break;
                                    }
                                }

                                for (int mask = 1; mask <= Red1; mask <<= 1)
                                    if (items & mask)
                                    {
                                        DisappearLog log;
                                        log.x = x;
                                        log.y = y;
                                        log.item = (FieldItem)mask;
                                        log.turn = currentTurn;
                                        itemsToBeDestroyed.insert(log);
                                    }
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
                {
                    int side = log.x == baseX[Blue] && log.y == baseY[Blue] ? Blue : Red;
                    baseAlive[side] = false;
                    break;
                }
                case Blue0: _destroyTank(Blue, 0); break;
                case Blue1: _destroyTank(Blue, 1); break;
                case Red0:  _destroyTank(Red, 0);  break;
                case Red1:  _destroyTank(Red, 1);  break;
                case Steel: continue;
                default: ;
                }
                gameField[log.y][log.x] &= ~log.item;
                logs.push(log);
                lastTurnExplosions.push_back({ log.x, log.y });
            }

            for (int side = 0; side < sideCount; side++)
                for (int tank = 0; tank < tankPerSide; tank++)
                    nextAction[side][tank] = Invalid;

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
                return fail[0] || currentTurn > maxTurn ? Draw : NotFinished;
            if (fail[Blue]) return Red;
            return Blue;
        }

        TankField(int hasBrick[3], int hasWater[3], int hasSteel[3], int mySide) : mySide(mySide)
        {
            for (int i = 0; i < 3; i++)
            {
                int mask = 1;
                for (int y = i * 3; y < (i + 1) * 3; y++)
                {
                    for (int x = 0; x < fieldWidth; x++)
                    {
                        if (hasBrick[i] & mask) gameField[y][x] = Brick;
                        else if (hasWater[i] & mask) gameField[y][x] = Water;
                        else if (hasSteel[i] & mask) gameField[y][x] = Steel;
                        mask <<= 1;
                    }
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

// 生成符合官方中心对称规则的地图
void GenerateSymmetricMap(int hasBrick[3], int hasWater[3], int hasSteel[3])
{
    FieldItem grid[9][9] = {};

    // 基地周围固定保护砖墙 & 中心钢墙
    grid[0][3] = grid[0][5] = Brick;
    grid[1][3] = grid[1][4] = grid[1][5] = Brick;
    grid[8][3] = grid[8][5] = Brick;
    grid[7][3] = grid[7][4] = grid[7][5] = Brick;
    grid[4][4] = Steel;

    // 预留出生点与基地
    bool reserved[9][9] = {};
    reserved[0][4] = reserved[8][4] = true; // Base
    reserved[0][2] = reserved[0][6] = true; // Blue tanks
    reserved[8][6] = reserved[8][2] = true; // Red tanks
    reserved[0][3] = reserved[0][5] = reserved[1][3] = reserved[1][4] = reserved[1][5] = true;
    reserved[8][3] = reserved[8][5] = reserved[7][3] = reserved[7][4] = reserved[7][5] = true;
    reserved[4][4] = true;

    // 在上半场 + 中线左半部随机生成地形并中心对称镜像到 (8-x, 8-y)
    for (int y = 0; y <= 4; y++)
    {
        for (int x = 0; x < 9; x++)
        {
            if (y == 4 && x > 4) continue;
            if (reserved[y][x]) continue;
            int r = rand() % 100;
            FieldItem item = None;
            if (r < 28) item = Brick;
            else if (r < 36) item = Steel;
            else if (r < 44) item = Water;
            grid[y][x] = item;
            grid[8 - y][8 - x] = item;
        }
    }

    for (int i = 0; i < 3; i++)
    {
        hasBrick[i] = hasWater[i] = hasSteel[i] = 0;
        int mask = 1;
        for (int y = i * 3; y < (i + 1) * 3; y++)
        {
            for (int x = 0; x < 9; x++)
            {
                if (grid[y][x] == Brick) hasBrick[i] |= mask;
                else if (grid[y][x] == Water) hasWater[i] |= mask;
                else if (grid[y][x] == Steel) hasSteel[i] |= mask;
                mask <<= 1;
            }
        }
    }
}

// 红方：官方随机策略（加以基础防误伤自家基地）
Action RandomBotAction(TankField& f, int side, int tank)
{
    if (!f.tankAlive[side][tank]) return Stay;
    vector<Action> validActs;
    for (int a = Stay; a <= LeftShoot; a++)
    {
        if (f.ActionIsValid(side, tank, (Action)a))
            validActs.push_back((Action)a);
    }
    if (validActs.empty()) return Stay;
    return validActs[rand() % validActs.size()];
}

// 蓝方：简单的寻路+瞄准演示策略（供本地回放观看精彩对局）
Action DemoSmartAction(TankField& f, int side, int tank)
{
    if (!f.tankAlive[side][tank]) return Stay;
    int enemy = 1 - side;
    int tx = f.tankX[side][tank], ty = f.tankY[side][tank];
    int eBaseX = baseX[enemy], eBaseY = baseY[enemy];

    // 1. 检查四个方向射击是否能直接命中敌方基地或敌方坦克（且不误伤自己基地/友军）
    for (int dir = 0; dir < 4; dir++)
    {
        Action sAct = (Action)(UpShoot + dir);
        if (!f.ActionIsValid(side, tank, sAct)) continue;
        int x = tx, y = ty;
        while (true)
        {
            x += dx[dir];
            y += dy[dir];
            if (!CoordValid(x, y)) break;
            FieldItem items = f.gameField[y][x];
            if (items != None && items != Water)
            {
                // 切勿误伤自家基地或友军
                if (x == baseX[side] && y == baseY[side]) break;
                if (items & (tankItemTypes[side][0] | tankItemTypes[side][1])) break;
                // 如果能打中敌方基地或敌方坦克，立即开火
                if ((x == eBaseX && y == eBaseY) ||
                    (items & (tankItemTypes[enemy][0] | tankItemTypes[enemy][1])))
                {
                    return sAct;
                }
                break;
            }
        }
    }

    // 2. 选择离敌方基地曼哈顿距离更近的移动或打砖墙动作
    Action bestAct = Stay;
    int bestScore = -999999;
    for (int a = Stay; a <= LeftShoot; a++)
    {
        Action act = (Action)a;
        if (!f.ActionIsValid(side, tank, act)) continue;
        int score = 0;
        if (ActionIsMove(act))
        {
            int nx = tx + dx[act], ny = ty + dy[act];
            int oldDist = abs(tx - eBaseX) + abs(ty - eBaseY);
            int newDist = abs(nx - eBaseX) + abs(ny - eBaseY);
            score += (oldDist - newDist) * 20 + (rand() % 7);
        }
        else if (ActionIsShoot(act))
        {
            int dir = ExtractDirectionFromAction(act);
            int x = tx, y = ty;
            bool safe = true, hitBrickTowardEnemy = false;
            while (true)
            {
                x += dx[dir];
                y += dy[dir];
                if (!CoordValid(x, y)) break;
                FieldItem items = f.gameField[y][x];
                if (items != None && items != Water)
                {
                    if ((x == baseX[side] && y == baseY[side]) ||
                        (items & (tankItemTypes[side][0] | tankItemTypes[side][1])))
                        safe = false;
                    else if (items == Brick)
                    {
                        int oldDist = abs(tx - eBaseX) + abs(ty - eBaseY);
                        int brickDist = abs(x - eBaseX) + abs(y - eBaseY);
                        if (brickDist < oldDist) hitBrickTowardEnemy = true;
                    }
                    break;
                }
            }
            if (!safe) score -= 10000;
            else if (hitBrickTowardEnemy) score += 25 + (rand() % 5);
            else score -= 10;
        }
        if (score > bestScore)
        {
            bestScore = score;
            bestAct = act;
        }
    }
    return bestAct;
}

void ExportFrame(ostringstream& out, TankField& f, Action act[2][2], bool isInitial)
{
    out << "    {\n";
    out << "      \"turn\": " << (f.currentTurn - 1) << ",\n";
    out << "      \"result\": " << (int)f.GetGameResult() << ",\n";
    out << "      \"baseAlive\": [" << (f.baseAlive[0] ? "true" : "false") << ", " << (f.baseAlive[1] ? "true" : "false") << "],\n";
    out << "      \"tankAlive\": [[" << (f.tankAlive[0][0] ? "true" : "false") << ", " << (f.tankAlive[0][1] ? "true" : "false") << "], ["
        << (f.tankAlive[1][0] ? "true" : "false") << ", " << (f.tankAlive[1][1] ? "true" : "false") << "]],\n";
    out << "      \"tankX\": [[" << f.tankX[0][0] << ", " << f.tankX[0][1] << "], [" << f.tankX[1][0] << ", " << f.tankX[1][1] << "]],\n";
    out << "      \"tankY\": [[" << f.tankY[0][0] << ", " << f.tankY[0][1] << "], [" << f.tankY[1][0] << ", " << f.tankY[1][1] << "]],\n";
    out << "      \"actions\": [[" << (int)act[0][0] << ", " << (int)act[0][1] << "], [" << (int)act[1][0] << ", " << (int)act[1][1] << "]],\n";
    out << "      \"grid\": [\n";
    for (int y = 0; y < 9; y++)
    {
        out << "        [";
        for (int x = 0; x < 9; x++)
        {
            out << (int)f.gameField[y][x] << (x < 8 ? "," : "");
        }
        out << "]" << (y < 8 ? ",\n" : "\n");
    }
    out << "      ],\n";
    out << "      \"shots\": [";
    if (!isInitial)
    {
        for (size_t i = 0; i < f.lastTurnShots.size(); i++)
        {
            auto& s = f.lastTurnShots[i];
            if (i > 0) out << ", ";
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
            if (i > 0) out << ", ";
            out << "[" << f.lastTurnExplosions[i].first << "," << f.lastTurnExplosions[i].second << "]";
        }
    }
    out << "]\n";
    out << "    }";
}

int main()
{
    srand((unsigned)time(nullptr));

    int hasBrick[3], hasWater[3], hasSteel[3];
    GenerateSymmetricMap(hasBrick, hasWater, hasSteel);

    TankField field(hasBrick, hasWater, hasSteel, 0);

    ostringstream js;
    js << "// 由 local_match_runner.exe 自动生成的本地 C++ 对局回放数据\n";
    js << "window.LATEST_CPP_MATCH = {\n";
    js << "  \"brickfield\": [" << hasBrick[0] << ", " << hasBrick[1] << ", " << hasBrick[2] << "],\n";
    js << "  \"waterfield\": [" << hasWater[0] << ", " << hasWater[1] << ", " << hasWater[2] << "],\n";
    js << "  \"steelfield\": [" << hasSteel[0] << ", " << hasSteel[1] << ", " << hasSteel[2] << "],\n";
    js << "  \"blueName\": \"C++ 蓝方 (寻路拆家策略)\",\n";
    js << "  \"redName\": \"C++ 红方 (官方随机样例)\",\n";
    js << "  \"frames\": [\n";

    Action initAct[2][2] = { { Stay, Stay }, { Stay, Stay } };
    ExportFrame(js, field, initAct, true);

    while (field.GetGameResult() == NotFinished)
    {
        Action chosen[2][2];
        for (int t = 0; t < 2; t++)
            chosen[0][t] = DemoSmartAction(field, 0, t);
        for (int t = 0; t < 2; t++)
            chosen[1][t] = RandomBotAction(field, 1, t);

        for (int s = 0; s < 2; s++)
            for (int t = 0; t < 2; t++)
                field.nextAction[s][t] = chosen[s][t];

        if (!field.DoAction())
            break;

        js << ",\n";
        ExportFrame(js, field, chosen, false);
    }

    js << "\n  ]\n};\n";

    ofstream fout("latest_match.js");
    fout << js.str();
    fout.close();

    cout << "已成功生成本地 C++ 对局回放文件: latest_match.js (共 " << (field.currentTurn - 1) << " 回合)" << endl;
    return 0;
}
