@echo off
chcp 65001 >nul
cd /d "%~dp0"

if not exist "battle_server.exe" (
    echo 未检测到 battle_server.exe，正在使用 g++ 自动编译...
    g++ -std=c++17 -O2 -I. battle_server.cpp -lws2_32 -o battle_server.exe
    if errorlevel 1 (
        echo [错误] 编译失败！请确认已安装 MinGW-w64 / g++ 并加入系统 PATH。
        pause
        exit /b 1
    )
    echo 编译成功！
)

echo 正在启动 Tank2 本地实时 C++ 编译与可视化对战后台服务...
start "" "Tank2可视化回放器.html"
battle_server.exe
