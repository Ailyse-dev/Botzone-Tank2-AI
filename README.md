# Botzone Tank2 AI & 本地实时编译对战平台

> 面向 Botzone Tank2 的 C++ AI 引擎（Bot23 / Bot16），附带支持自由输入代码、实时编译与可视化回放的本地对战平台。

## 前言

在参加Scut 自动化院cpp课设 Botzone Tank2 对战实践的过程中，我从最基础的寻路策略一路迭代到了带神经网络估值与博弈树搜索的版本，同时也为了方便本地调试，顺手写了一个可以直接在网页里实时编译并观看对战回放的小工具。现在把其中最具代表性的两代 AI（`Bot23`、`Bot16`）以及通用版对战平台整理开源出来，希望能给同样在研究 Tank2 或博弈树 AI 的同学提供一点参考。

## 声明

本项目仅用于学习交流与算法研究，不涉及任何商业用途。如需用于课程作业或比赛提交，请遵守相关学术规范，理解原理后自行改进。

## 文件说明

| 文件 | 用途 |
| :--- | :--- |
| `bots/bot23/bot23.cpp` | 旗舰版 AI — 空间雷达双头 NNUE + 双层战术证明 + 同步零和纳什矩阵树引擎 |
| `bots/bot23/README.md` | Bot23 架构设计与对称配对实测说明 |
| `bots/bot16/bot16.cpp` | 经典稳定版 AI — 对称双塔 NNUE + 战术底线护栏与极值防摆烂修正版 |
| `bots/bot16/README.md` | Bot16 实战复盘与核心修复说明 |
| `viewer/Tank2可视化回放器.html` | 网页对战与回放界面 — 支持自由粘贴或导入 `.cpp` 代码实时对战 |
| `viewer/battle_server.cpp` | 本地 HTTP 编译与对战裁判服务 — 调用 `g++` 实时编译红蓝双方源码 |
| `viewer/local_match_runner.cpp` | 命令行单局对战运行器 |
| `viewer/启动实时编译对战平台.bat` | Windows 一键启动脚本（首次运行自动编译 `battle_server.exe` 并打开网页） |

## 快速使用

### 1. 启动本地可视化对战平台（Windows）

确保本机已安装支持 C++17 的 `g++`（如 MinGW-w64），直接双击运行：

```bat
viewer\启动实时编译对战平台.bat
```

浏览器打开回放器后，在左右两侧直接粘贴（或点击 **📂 导入 .cpp** 加载）你自己的蓝方/红方 Tank2 C++ 代码，点击开始对战即可实时编译并观看回放。

### 2. 单独编译 Bot

```bash
# 编译 Bot23
cd bots/bot23
g++ -std=c++17 -O2 -I. bot23.cpp -o bot23.exe

# 编译 Bot16
cd bots/bot16
g++ -std=c++17 -O2 -I. bot16.cpp -o bot16.exe
```

### 3. 提交到 Botzone

直接上传 `bots/bot23/bot23.cpp` 或 `bots/bot16/bot16.cpp`，编译器选择 **`G++ 7.2.0 (-O2, C++17) [.cpp][.cc]`**，交互模式保持默认 JSON 即可。
