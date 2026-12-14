#include <winsock2.h>
#include <ws2tcpip.h>
#include <windows.h>
#include <shellapi.h>
#include <shobjidl.h>
#include <dwmapi.h>
#include <iphlpapi.h>
#include <tlhelp32.h>
#include <psapi.h>
#include <vector>
#include <string>
#include <unordered_map>
#include <algorithm>
#include <cstdio>
#include <cmath>
#include <dxgi1_4.h>
#include <pdh.h>
#include <pdhmsg.h>
#include <comdef.h>
#include <Wbemidl.h>
#include <intrin.h>

#pragma comment(lib, "ws2_32.lib")
#pragma comment(lib, "pdh.lib")
#pragma comment(lib, "dxgi.lib")
#pragma comment(lib, "advapi32.lib")
#pragma comment(lib, "wbemuuid.lib")
#pragma comment(lib, "ole32.lib")
#pragma comment(lib, "oleaut32.lib")
#pragma comment(lib, "shell32.lib")
#pragma comment(lib, "iphlpapi.lib")
#pragma comment(lib, "psapi.lib")
#pragma comment(lib, "gdiplus.lib")
#pragma comment(lib, "dwmapi.lib")

#include <gdiplus.h>

#include "imgui/imgui.h"
#include "imgui/backends/imgui_impl_win32.h"
#include "imgui/backends/imgui_impl_dx11.h"
#include <d3d11.h>
#include <tchar.h>

#ifndef WM_DPICHANGED
#define WM_DPICHANGED 0x02E0
#endif

#ifndef DWMWA_USE_IMMERSIVE_DARK_MODE
#define DWMWA_USE_IMMERSIVE_DARK_MODE 20
#endif

#ifndef DWMWA_BORDER_COLOR
#define DWMWA_BORDER_COLOR 34
#endif

#ifndef DWMWA_CAPTION_COLOR
#define DWMWA_CAPTION_COLOR 35
#endif

#ifndef DWMWA_WINDOW_CORNER_PREFERENCE
#define DWMWA_WINDOW_CORNER_PREFERENCE 33
#endif

#define HOTKEY_TOGGLE_OVERLAY   1001
#define WM_TRAYICON             (WM_USER + 1)
#define IDM_TRAY_OPEN_DASHBOARD 2001
#define IDM_TRAY_TOGGLE_OVERLAY 2002
#define IDM_TRAY_EXIT           2003

// ============================================================
//  Math & Color Helpers (safe alongside <gdiplus.h> min/max)
// ============================================================
static inline float ClampF(float v, float lo, float hi) { return v < lo ? lo : (v > hi ? hi : v); }
static inline float MaxF(float a, float b) { return a > b ? a : b; }
static inline float MinF(float a, float b) { return a < b ? a : b; }
static inline float LerpF(float a, float b, float t) { return a + (b - a) * t; }
static inline float SmoothExp(float current, float target, float speed, float dt)
{
    if (dt <= 0.0f) return current;
    float alpha = 1.0f - expf(-speed * ClampF(dt, 0.0f, 0.25f));
    return current + (target - current) * alpha;
}

static inline ImVec4 BlendCol(const ImVec4& a, const ImVec4& b, float t)
{
    return ImVec4(LerpF(a.x, b.x, t), LerpF(a.y, b.y, t), LerpF(a.z, b.z, t), LerpF(a.w, b.w, t));
}

static inline ImVec4 WithAlpha(const ImVec4& c, float a)
{
    return ImVec4(c.x, c.y, c.z, a);
}

static inline ImU32 ColU32(const ImVec4& c)
{
    return ImGui::ColorConvertFloat4ToU32(c);
}

static inline ImU32 ColU32Alpha(const ImVec4& c, float a)
{
    return ImGui::ColorConvertFloat4ToU32(ImVec4(c.x, c.y, c.z, a));
}

// ============================================================
//  D3D, Window, Fonts & Icon Globals
// ============================================================
static ID3D11Device*             g_pd3dDevice           = nullptr;
static ID3D11DeviceContext*      g_pd3dDeviceContext    = nullptr;
static IDXGISwapChain*           g_pSwapChain           = nullptr;
static ID3D11RenderTargetView*   g_mainRenderTargetView = nullptr;
static IDXGIAdapter3*            g_discreteAdapter3     = nullptr;
static HWND                      g_hwnd                 = nullptr;
static NOTIFYICONDATA            g_nid                  = {};

static ULONG_PTR                 g_gdiplusToken         = 0;
static HICON                     g_themeIcons[5]        = { NULL };
static HICON                     g_themeIconsSm[5]      = { NULL };
static ID3D11ShaderResourceView* g_themeLogoSRV[5]      = { nullptr };

static ImFont*                   g_fontRegular          = nullptr;
static ImFont*                   g_fontSemiBold         = nullptr;
static ImFont*                   g_fontBold             = nullptr;
static ImFont*                   g_osdFonts[5]          = { nullptr, nullptr, nullptr, nullptr, nullptr };

// Forward declarations
bool CreateDeviceD3D(HWND hWnd);
void CleanupDeviceD3D();
void CreateRenderTarget();
void CleanupRenderTarget();
LRESULT WINAPI WndProc(HWND hWnd, UINT msg, WPARAM wParam, LPARAM lParam);

// ============================================================
//  NtQuerySystemInformation for Per-Core CPU
// ============================================================
typedef LONG NTSTATUS;
#define SystemProcessorPerformanceInformation 8

typedef struct _SYSTEM_PROCESSOR_PERFORMANCE_INFORMATION {
    LARGE_INTEGER IdleTime;
    LARGE_INTEGER KernelTime;
    LARGE_INTEGER UserTime;
    LARGE_INTEGER DpcTime;
    LARGE_INTEGER InterruptTime;
    ULONG         InterruptCount;
} SYSTEM_PROCESSOR_PERFORMANCE_INFORMATION;

typedef NTSTATUS(WINAPI* PFN_NtQuerySystemInformation)(
    ULONG  SystemInformationClass,
    PVOID  SystemInformation,
    ULONG  SystemInformationLength,
    PULONG ReturnLength);

static PFN_NtQuerySystemInformation pNtQuerySystemInformation = nullptr;

// ============================================================
//  Dynamic NVML (NVIDIA GPU Temp) & WMI (ACPI Thermal Zone)
// ============================================================
typedef int (*PFN_nvmlInit_v2)(void);
typedef int (*PFN_nvmlShutdown)(void);
typedef int (*PFN_nvmlDeviceGetHandleByIndex_v2)(unsigned int index, void** device);
typedef int (*PFN_nvmlDeviceGetTemperature)(void* device, int sensorType, unsigned int* temp);

static HMODULE                          g_hNvml          = NULL;
static PFN_nvmlShutdown                 g_pNvmlShutdown  = nullptr;
static PFN_nvmlDeviceGetTemperature     g_pNvmlGetTemp   = nullptr;
static void*                            g_nvmlDevice     = nullptr;
static bool                             g_nvmlReady      = false;

static IWbemLocator*                    g_wmiLocator     = nullptr;
static IWbemServices*                   g_wmiServices    = nullptr;
static bool                             g_comInitialized = false;
static bool                             g_wmiReady       = false;

// ============================================================
//  Static System Info
// ============================================================
static int         g_numCores   = 0;
static std::string g_cpuName;
static std::string g_gpuName;
static double      g_totalRamGB = 0.0;

// ============================================================
//  Telemetry & Metrics Tracking
// ============================================================
static ULONGLONG g_lastIdleTime = 0, g_lastKernelTime = 0, g_lastUserTime = 0;
static bool      g_cpuBaselineReady = false;
static std::vector<float> g_cpuHistory(60, 0.0f);

static std::vector<SYSTEM_PROCESSOR_PERFORMANCE_INFORMATION> g_prevCoreInfo;
static std::vector<float>              g_coreUsage;
static std::vector<float>              g_smoothCoreUsage;
static std::vector<std::vector<float>> g_coreHistory;

static std::vector<float> g_ramHistory(60, 0.0f);

static std::vector<float>        g_gpuHistory(60, 0.0f);
static PDH_HQUERY                g_pdhQuery         = NULL;
static std::vector<PDH_HCOUNTER> g_gpuCounters;
static std::vector<PDH_HCOUNTER> g_vramCounters;
static SIZE_T                    g_gpuVramUsed      = 0;
static SIZE_T                    g_gpuVramTotal     = 0;

// Disk PDH counters
static PDH_HCOUNTER              g_diskReadCounter  = NULL;
static PDH_HCOUNTER              g_diskWriteCounter = NULL;
static float                     g_diskReadSpeedMB  = 0.0f;
static float                     g_diskWriteSpeedMB = 0.0f;
static std::vector<float>        g_diskReadHistory(60, 0.0f);
static std::vector<float>        g_diskWriteHistory(60, 0.0f);

struct DiskDriveInfo {
    std::string path;
    double freeGB;
    double totalGB;
    double usedGB;
    double percent;
};
static std::vector<DiskDriveInfo> g_diskDrives;

// Network tracking
static ULONG64            g_lastInBytes        = 0;
static ULONG64            g_lastOutBytes       = 0;
static bool               g_netBaselineReady   = false;
static float              g_netAdapterRefreshT = 10.0f;
static float              g_netDownSpeedMB     = 0.0f;
static float              g_netUpSpeedMB       = 0.0f;
static std::vector<float> g_netDownHistory(60, 0.0f);
static std::vector<float> g_netUpHistory(60, 0.0f);
static std::string        g_netAdapterName     = "Default Adapter";
static std::string        g_localIP            = "127.0.0.1";

// Temperature tracking (-1.0f = sensor unavailable)
static float g_cpuTemp = -1.0f;
static float g_gpuTemp = -1.0f;
static std::vector<float> g_cpuTempHistory(60, 0.0f);
static std::vector<float> g_gpuTempHistory(60, 0.0f);

// Process ranking (real CPU % delta + working set RAM)
struct ProcItem {
    DWORD       pid;
    std::string name;
    float       cpuUsage;
    DWORD       threads;
    SIZE_T      memMB;
};
static std::vector<ProcItem>             g_topCpuProcesses;
static std::vector<ProcItem>             g_topMemProcesses;
static std::unordered_map<DWORD, ULONGLONG> g_prevProcCpuTime;
static ULONGLONG                         g_prevProcSysTotal = 0;

// FPS tracking
static float g_fps         = 0.0f;
static float g_frameTimeMs = 0.0f;
static int   g_frameCount  = 0;
static float g_fpsTimer    = 0.0f;

// ============================================================
//  Navigation & Smooth Animation State
// ============================================================
enum AppTab {
    TAB_OVERVIEW = 0,
    TAB_CORES    = 1,
    TAB_NETWORK  = 2,
    TAB_STORAGE  = 3,
    TAB_PROCESSES= 4,
    TAB_SETTINGS = 5
};
static int g_activeTab = TAB_OVERVIEW;

struct SmoothState {
    float cpuPct       = 0.0f;
    float ramPct       = 0.0f;
    float gpuPct       = 0.0f;
    float netDownMB    = 0.0f;
    float netUpMB      = 0.0f;
    float diskReadMB   = 0.0f;
    float diskWriteMB  = 0.0f;
    float navPillX     = 0.0f;
    float navPillW     = 0.0f;
    bool  navPillInit  = false;
    std::unordered_map<ImGuiID, float> animMap;
};
static SmoothState g_smooth;

// ============================================================
//  Themes & Preferences
// ============================================================
enum ColorTheme { THEME_BLUE, THEME_GREEN, THEME_PURPLE, THEME_RED, THEME_ORANGE };
static ColorTheme g_currentTheme   = THEME_BLUE;
static float      g_updateInterval = 1.0f;

enum TempUnit { TEMP_CELSIUS, TEMP_FAHRENHEIT };
static TempUnit g_tempUnit = TEMP_CELSIUS;

enum OverlayCorner { CORNER_TOP_LEFT, CORNER_TOP_RIGHT, CORNER_BOTTOM_LEFT, CORNER_BOTTOM_RIGHT, CORNER_CUSTOM };
static OverlayCorner g_overlayCorner = CORNER_TOP_RIGHT;

// Dynamic Hotkey Customization
static UINT        g_hotkeyVk        = 'O';
static UINT        g_hotkeyMod       = MOD_CONTROL | MOD_SHIFT;
static bool        g_recordingHotkey = false;
static std::string g_hotkeyText      = "Ctrl + Shift + O";

// Dashboard UI Scaling State
enum UiScalePreset { SCALE_CUSTOM = 0, SCALE_100 = 1, SCALE_125 = 2, SCALE_150 = 3, SCALE_175 = 4, SCALE_200 = 5 };
static UiScalePreset g_uiScalePreset = SCALE_100;
static float         g_uiScale       = 1.00f;
static ImGuiStyle    g_baseStyle;
static bool          g_baseStyleInit = false;

// Floating Overlay Sizing & Customization State
enum OsdSizePreset { OSD_SMALL, OSD_NORMAL, OSD_LARGE, OSD_XLARGE };
enum OsdLayoutMode { OSD_LAYOUT_VERTICAL = 0, OSD_LAYOUT_HORIZONTAL = 1 };
enum OsdMetricType { OSD_METRIC_FPS = 0, OSD_METRIC_CPU = 1, OSD_METRIC_GPU = 2, OSD_METRIC_RAM = 3, OSD_METRIC_VRAM = 4, OSD_METRIC_COUNT = 5 };

static OsdSizePreset g_osdSizePreset      = OSD_NORMAL;
static OsdLayoutMode g_osdLayout          = OSD_LAYOUT_VERTICAL;
static int           g_osdFontIdx         = 0; // 0: Segoe UI, 1: Cascadia Mono, 2: Bahnschrift, 3: Consolas, 4: Segoe Light
static int           g_osdMetricOrder[5]  = { OSD_METRIC_FPS, OSD_METRIC_CPU, OSD_METRIC_GPU, OSD_METRIC_RAM, OSD_METRIC_VRAM };
static float         g_osdScale           = 1.00f;
static float         g_osdFontScale       = 1.00f;

// Floating Overlay State
static bool  g_overlayMode          = false;
static bool  g_overlayShowFps       = true;
static bool  g_overlayShowCpuLoad   = true;
static bool  g_overlayShowCpuTemp   = true;
static bool  g_overlayShowGpuLoad   = true;
static bool  g_overlayShowGpuTemp   = true;
static bool  g_overlayShowRam       = true;
static bool  g_overlayShowVram      = true;
static float g_overlayOpacity       = 0.85f;
static float g_dpiScale             = 1.0f;

// Thermal Alert & Auto-Start
static bool  g_enableThermalAlert   = true;
static float g_thermalThreshold     = 85.0f;
static bool  g_autoStartWithWindows = false;

// ============================================================
//  Palette & Theme Helpers (Option B: Soft Tinted Glass)
// ============================================================
struct AppPalette {
    ImVec4 canvasBg;
    ImVec4 cardBg;
    ImVec4 cardBgHover;
    ImVec4 pillBarBg;
    ImVec4 borderSubtle;
    ImVec4 textPrimary;
    ImVec4 textSecondary;
    ImVec4 textMuted;
    ImVec4 accentPrimary;   // Theme accent (nav, CPU, sliders)
    ImVec4 accentRam;       // Harmonious violet (or sky if purple theme)
    ImVec4 accentGpu;       // Harmonious emerald (or cyan if green theme)
    ImVec4 accentDown;      // Sky cyan
    ImVec4 accentUp;        // Warm coral
    ImVec4 accentDanger;    // Soft red
    ImVec4 accentWarn;      // Soft amber
};

static ImVec4 GetAccentColor()
{
    switch (g_currentTheme) {
    case THEME_BLUE:   return ImVec4(0.24f, 0.54f, 0.98f, 1.00f); // #3D8AFA
    case THEME_GREEN:  return ImVec4(0.16f, 0.80f, 0.44f, 1.00f); // #29CC70
    case THEME_PURPLE: return ImVec4(0.66f, 0.36f, 0.97f, 1.00f); // #A85CF7
    case THEME_RED:    return ImVec4(0.95f, 0.30f, 0.36f, 1.00f); // #F24D5C
    case THEME_ORANGE: return ImVec4(0.98f, 0.56f, 0.20f, 1.00f); // #FA8F33
    default:           return ImVec4(0.24f, 0.54f, 0.98f, 1.00f);
    }
}

static AppPalette GetPalette()
{
    AppPalette p;
    p.canvasBg      = ImVec4(0.043f, 0.055f, 0.078f, 1.00f); // #0B0E14
    p.cardBg        = ImVec4(0.072f, 0.088f, 0.122f, 1.00f); // #12161F
    p.cardBgHover   = ImVec4(0.094f, 0.114f, 0.156f, 1.00f); // #181D28
    p.pillBarBg     = ImVec4(0.080f, 0.098f, 0.138f, 0.95f); // #141923
    p.borderSubtle  = ImVec4(1.00f,  1.00f,  1.00f,  0.075f);
    p.textPrimary   = ImVec4(0.95f,  0.96f,  0.98f,  1.00f); // #F2F5FA
    p.textSecondary = ImVec4(0.58f,  0.63f,  0.72f,  1.00f); // #94A0B8
    p.textMuted     = ImVec4(0.40f,  0.45f,  0.54f,  1.00f); // #66738A
    p.accentPrimary = GetAccentColor();

    // Keep CPU / RAM / GPU visually distinct regardless of active theme
    p.accentRam     = (g_currentTheme == THEME_PURPLE)
                      ? ImVec4(0.22f, 0.74f, 0.97f, 1.00f)   // Sky Blue
                      : ImVec4(0.66f, 0.34f, 0.97f, 1.00f);  // Soft Violet #A855F7
    p.accentGpu     = (g_currentTheme == THEME_GREEN)
                      ? ImVec4(0.22f, 0.74f, 0.97f, 1.00f)   // Sky Cyan
                      : ImVec4(0.14f, 0.78f, 0.42f, 1.00f);  // Mint Emerald #24C76B

    p.accentDown    = ImVec4(0.22f, 0.74f, 0.97f, 1.00f);    // #38BDF8
    p.accentUp      = ImVec4(0.98f, 0.44f, 0.52f, 1.00f);    // #FA7085
    p.accentDanger  = ImVec4(0.96f, 0.30f, 0.36f, 1.00f);
    p.accentWarn    = ImVec4(0.98f, 0.72f, 0.22f, 1.00f);
    return p;
}

// ============================================================
//  Utility Helpers
// ============================================================
static std::string WideToUTF8(const wchar_t* wide)
{
    if (!wide) return "";
    char buf[512] = {};
    WideCharToMultiByte(CP_UTF8, 0, wide, -1, buf, sizeof(buf), NULL, NULL);
    char* p = buf;
    while (*p == ' ') ++p;
    return p;
}

static float DisplayTemp(float tempC)
{
    if (tempC <= 0.0f) return tempC;
    return (g_tempUnit == TEMP_FAHRENHEIT) ? (tempC * 1.8f + 32.0f) : tempC;
}

static const char* TempSymbol()
{
    return (g_tempUnit == TEMP_FAHRENHEIT) ? "\xC2\xB0" "F" : "\xC2\xB0" "C";
}

static void FormatTempBadge(float tempC, char* buf, size_t bufSz)
{
    if (tempC > 0.0f)
        snprintf(buf, bufSz, "%.0f%s", DisplayTemp(tempC), TempSymbol());
    else
        snprintf(buf, bufSz, "N/A");
}

static bool IsOverheating()
{
    if (!g_enableThermalAlert) return false;
    bool cpuHot = (g_cpuTemp > 0.0f && g_cpuTemp >= g_thermalThreshold);
    bool gpuHot = (g_gpuTemp > 0.0f && g_gpuTemp >= g_thermalThreshold);
    return cpuHot || gpuHot;
}

static bool IsModifierKey(int vk)
{
    return (vk == VK_SHIFT || vk == VK_CONTROL || vk == VK_MENU ||
            vk == VK_LSHIFT || vk == VK_RSHIFT || vk == VK_LCONTROL || vk == VK_RCONTROL ||
            vk == VK_LMENU || vk == VK_RMENU || vk == VK_LWIN || vk == VK_RWIN);
}

static std::string FormatKeyName(UINT vk)
{
    if (vk >= 'A' && vk <= 'Z') return std::string(1, (char)vk);
    if (vk >= '0' && vk <= '9') return std::string(1, (char)vk);
    if (vk >= VK_F1 && vk <= VK_F24) return "F" + std::to_string(vk - VK_F1 + 1);
    if (vk >= VK_NUMPAD0 && vk <= VK_NUMPAD9) return "NumPad " + std::to_string(vk - VK_NUMPAD0);

    switch (vk) {
    case VK_SPACE: return "Space";
    case VK_RETURN: return "Enter";
    case VK_TAB: return "Tab";
    case VK_ESCAPE: return "Esc";
    case VK_BACK: return "Backspace";
    case VK_DELETE: return "Delete";
    case VK_INSERT: return "Insert";
    case VK_HOME: return "Home";
    case VK_END: return "End";
    case VK_PRIOR: return "Page Up";
    case VK_NEXT: return "Page Down";
    case VK_UP: return "Up";
    case VK_DOWN: return "Down";
    case VK_LEFT: return "Left";
    case VK_RIGHT: return "Right";
    case VK_CAPITAL: return "Caps Lock";
    case VK_PAUSE: return "Pause";
    case VK_SNAPSHOT: return "Print Screen";
    case VK_OEM_1: return ";";
    case VK_OEM_PLUS: return "=";
    case VK_OEM_COMMA: return ",";
    case VK_OEM_MINUS: return "-";
    case VK_OEM_PERIOD: return ".";
    case VK_OEM_2: return "/";
    case VK_OEM_3: return "`";
    case VK_OEM_4: return "[";
    case VK_OEM_5: return "\\";
    case VK_OEM_6: return "]";
    case VK_OEM_7: return "'";
    case VK_MULTIPLY: return "Num *";
    case VK_ADD: return "Num +";
    case VK_SUBTRACT: return "Num -";
    case VK_DECIMAL: return "Num .";
    case VK_DIVIDE: return "Num /";
    }

    UINT scanCode = MapVirtualKeyA(vk, MAPVK_VK_TO_VSC);
    if (scanCode != 0) {
        LONG lParam = (scanCode << 16);
        char buf[64] = {};
        if (GetKeyNameTextA(lParam, buf, sizeof(buf)) > 0)
            return std::string(buf);
    }
    return "Key " + std::to_string(vk);
}

static std::string FormatHotkeyString(UINT mod, UINT vk)
{
    std::string s;
    if (mod & MOD_CONTROL) s += "Ctrl+";
    if (mod & MOD_ALT)     s += "Alt+";
    if (mod & MOD_SHIFT)   s += "Shift+";
    if (mod & MOD_WIN)     s += "Win+";
    s += FormatKeyName(vk);
    return s;
}

static void RegisterUserHotkey(HWND hwnd)
{
    if (!hwnd) return;
    UnregisterHotKey(hwnd, HOTKEY_TOGGLE_OVERLAY);
    RegisterHotKey(hwnd, HOTKEY_TOGGLE_OVERLAY, g_hotkeyMod, g_hotkeyVk);
}

static void ApplyDarkTitleBar(HWND hwnd)
{
    if (!hwnd) return;
    BOOL dark = TRUE;
    if (FAILED(DwmSetWindowAttribute(hwnd, DWMWA_USE_IMMERSIVE_DARK_MODE, &dark, sizeof(dark)))) {
        DwmSetWindowAttribute(hwnd, 19, &dark, sizeof(dark)); // Win10 1903 fallback
    }
    COLORREF captionColor = RGB(11, 14, 20);  // Matches #0B0E14 canvas seamlessly on Win11
    COLORREF borderColor  = RGB(28, 34, 48);
    DwmSetWindowAttribute(hwnd, DWMWA_CAPTION_COLOR, &captionColor, sizeof(captionColor));
    DwmSetWindowAttribute(hwnd, DWMWA_BORDER_COLOR, &borderColor, sizeof(borderColor));
}

static void UpdateWindowDpiScale(HWND hwnd)
{
    if (!hwnd) return;
    UINT dpi = GetDpiForWindow(hwnd);
    if (dpi >= 96) {
        g_dpiScale = (float)dpi / 96.0f;
    }
}

// ============================================================
//  Window & Floating OSD Overlay Management
// ============================================================
static void PositionWindowForCorner(OverlayCorner corner, int width, int height)
{
    if (!g_hwnd) return;

    RECT workArea = {};
    SystemParametersInfo(SPI_GETWORKAREA, 0, &workArea, 0);

    int margin = (int)(20.0f * g_dpiScale);
    int x = workArea.left + margin;
    int y = workArea.top + margin;

    switch (corner) {
    case CORNER_TOP_LEFT:
        x = workArea.left + margin;
        y = workArea.top + margin;
        break;
    case CORNER_TOP_RIGHT:
        x = workArea.right - width - margin;
        y = workArea.top + margin;
        break;
    case CORNER_BOTTOM_LEFT:
        x = workArea.left + margin;
        y = workArea.bottom - height - margin;
        break;
    case CORNER_BOTTOM_RIGHT:
        x = workArea.right - width - margin;
        y = workArea.bottom - height - margin;
        break;
    case CORNER_CUSTOM:
        SetWindowPos(g_hwnd, HWND_TOPMOST, 0, 0, width, height, SWP_NOMOVE | SWP_NOACTIVATE | SWP_FRAMECHANGED);
        return;
    }

    SetWindowPos(g_hwnd, HWND_TOPMOST, x, y, width, height, SWP_NOACTIVATE | SWP_FRAMECHANGED);
}

static int CountVisibleOsdMetrics()
{
    int count = 0;
    for (int i = 0; i < OSD_METRIC_COUNT; i++) {
        switch (g_osdMetricOrder[i]) {
        case OSD_METRIC_FPS:  if (g_overlayShowFps) count++; break;
        case OSD_METRIC_CPU:  if (g_overlayShowCpuLoad || g_overlayShowCpuTemp) count++; break;
        case OSD_METRIC_GPU:  if (g_overlayShowGpuLoad || g_overlayShowGpuTemp) count++; break;
        case OSD_METRIC_RAM:  if (g_overlayShowRam) count++; break;
        case OSD_METRIC_VRAM: if (g_overlayShowVram && g_gpuVramTotal > 0) count++; break;
        }
    }
    return count > 0 ? count : 1;
}

static void CalculateOsdDimensions(float dpiMul, int* outW, int* outH)
{
    int visible = CountVisibleOsdMetrics();
    float fScale = g_osdFontScale;

    if (g_osdLayout == OSD_LAYOUT_HORIZONTAL) {
        float itemW = 122.0f * g_osdScale * fScale;
        float w = (visible * itemW + 28.0f) * dpiMul;
        float h = (26.0f * fScale + 18.0f) * dpiMul;
        *outW = (int)ClampF(w, 160.0f * dpiMul, 1400.0f * dpiMul);
        *outH = (int)ClampF(h, 36.0f * dpiMul, 120.0f * dpiMul);
    } else {
        float rowH = 26.0f * fScale;
        float w = 228.0f * g_osdScale * dpiMul;
        float h = (visible * rowH + 22.0f) * dpiMul;
        *outW = (int)ClampF(w, 175.0f * dpiMul, 560.0f * dpiMul);
        *outH = (int)ClampF(h, 44.0f * dpiMul, 600.0f * dpiMul);
    }
}

static void ToggleOverlayMode(bool enable)
{
    g_overlayMode = enable;
    if (!g_hwnd) return;

    if (enable) {
        SetWindowLongPtrW(g_hwnd, GWL_STYLE, WS_POPUP | WS_VISIBLE);
        // WS_EX_TRANSPARENT makes the overlay truly click-through; WS_EX_TOOLWINDOW hides it from Alt+Tab
        SetWindowLongPtrW(g_hwnd, GWL_EXSTYLE, WS_EX_TOPMOST | WS_EX_LAYERED | WS_EX_TRANSPARENT | WS_EX_TOOLWINDOW);
        BYTE alphaByte = (BYTE)ClampF(g_overlayOpacity * 255.0f, 55.0f, 255.0f);
        SetLayeredWindowAttributes(g_hwnd, RGB(0, 0, 0), alphaByte, LWA_ALPHA);

        int oWidth = 228, oHeight = 140;
        CalculateOsdDimensions(g_dpiScale, &oWidth, &oHeight);
        PositionWindowForCorner(g_overlayCorner, oWidth, oHeight);

        // Clip Win32 popup cleanly to rounded pill corners (eliminates dark square corner ears)
        int cornerR = (int)((g_osdLayout == OSD_LAYOUT_HORIZONTAL ? 14.0f : 12.0f) * g_dpiScale);
        HRGN hRgn = CreateRoundRectRgn(0, 0, oWidth + 1, oHeight + 1, cornerR * 2, cornerR * 2);
        SetWindowRgn(g_hwnd, hRgn, TRUE);

        DWORD cornerPref = 2; // DWMWCP_ROUND on Windows 11
        DwmSetWindowAttribute(g_hwnd, DWMWA_WINDOW_CORNER_PREFERENCE, &cornerPref, sizeof(cornerPref));

        ShowWindow(g_hwnd, SW_SHOWNOACTIVATE);
    } else {
        ShowWindow(g_hwnd, SW_HIDE);
    }
}

static void OpenFullDashboard()
{
    g_overlayMode = false;
    if (!g_hwnd) return;

    SetWindowRgn(g_hwnd, NULL, TRUE);
    SetWindowLongPtrW(g_hwnd, GWL_STYLE, WS_OVERLAPPEDWINDOW | WS_VISIBLE);
    SetWindowLongPtrW(g_hwnd, GWL_EXSTYLE, 0);
    SetWindowPos(g_hwnd, HWND_NOTOPMOST, 0, 0, 0, 0, SWP_NOMOVE | SWP_NOSIZE | SWP_FRAMECHANGED);
    ::SetWindowTextW(g_hwnd, L"System Monitor");
    ApplyDarkTitleBar(g_hwnd);

    ShowWindow(g_hwnd, SW_SHOWMAXIMIZED);
    SetForegroundWindow(g_hwnd);
}

static void InitSystemTray(HWND hwnd)
{
    g_nid.cbSize = sizeof(NOTIFYICONDATA);
    g_nid.hWnd = hwnd;
    g_nid.uID = 1;
    g_nid.uFlags = NIF_ICON | NIF_MESSAGE | NIF_TIP;
    g_nid.uCallbackMessage = WM_TRAYICON;
    g_nid.hIcon = g_themeIconsSm[g_currentTheme] ? g_themeIconsSm[g_currentTheme] : LoadIcon(NULL, IDI_APPLICATION);
    lstrcpyA(g_nid.szTip, "System Monitor");
    Shell_NotifyIcon(NIM_ADD, &g_nid);
}

static void CleanupSystemTray()
{
    Shell_NotifyIcon(NIM_DELETE, &g_nid);
}

static void SetAutoStart(bool enable)
{
    HKEY hKey;
    if (RegOpenKeyExA(HKEY_CURRENT_USER, "Software\\Microsoft\\Windows\\CurrentVersion\\Run", 0, KEY_SET_VALUE, &hKey) == ERROR_SUCCESS) {
        if (enable) {
            char exePath[MAX_PATH] = {};
            GetModuleFileNameA(NULL, exePath, MAX_PATH);
            RegSetValueExA(hKey, "SystemMonitor", 0, REG_SZ, (const BYTE*)exePath, (DWORD)strlen(exePath) + 1);
            g_autoStartWithWindows = true;
        } else {
            RegDeleteValueA(hKey, "SystemMonitor");
            g_autoStartWithWindows = false;
        }
        RegCloseKey(hKey);
    }
}

static void CheckAutoStartStatus()
{
    HKEY hKey;
    if (RegOpenKeyExA(HKEY_CURRENT_USER, "Software\\Microsoft\\Windows\\CurrentVersion\\Run", 0, KEY_READ, &hKey) == ERROR_SUCCESS) {
        DWORD type = 0;
        char pathBuf[MAX_PATH] = {};
        DWORD cbData = sizeof(pathBuf);
        if (RegQueryValueExA(hKey, "SystemMonitor", NULL, &type, (LPBYTE)pathBuf, &cbData) == ERROR_SUCCESS) {
            g_autoStartWithWindows = true;
        } else {
            if (g_autoStartWithWindows) {
                SetAutoStart(true);
            } else {
                g_autoStartWithWindows = false;
            }
        }
        RegCloseKey(hKey);
    }
}

// ============================================================
//  Persistent Settings Configuration (settings.ini)
// ============================================================
static std::wstring GetSettingsFilePath()
{
    wchar_t exePath[MAX_PATH] = {};
    GetModuleFileNameW(NULL, exePath, MAX_PATH);
    wchar_t* lastSlash = wcsrchr(exePath, L'\\');
    if (lastSlash) *(lastSlash + 1) = L'\0';
    return std::wstring(exePath) + L"settings.ini";
}

static std::wstring GetFallbackSettingsFilePath()
{
    wchar_t appData[MAX_PATH] = {};
    if (GetEnvironmentVariableW(L"APPDATA", appData, MAX_PATH) > 0) {
        std::wstring fallbackDir = std::wstring(appData) + L"\\SystemMonitor";
        CreateDirectoryW(fallbackDir.c_str(), NULL);
        return fallbackDir + L"\\settings.ini";
    }
    return L"";
}

static void SaveSettings()
{
    std::wstring path = GetSettingsFilePath();
    FILE* f = _wfopen(path.c_str(), L"w");
    if (!f) {
        std::wstring fallback = GetFallbackSettingsFilePath();
        if (!fallback.empty()) f = _wfopen(fallback.c_str(), L"w");
    }
    if (!f) return;

    fprintf(f, "[General]\n");
    fprintf(f, "Theme=%d\n", (int)g_currentTheme);
    fprintf(f, "UpdateInterval=%.2f\n", g_updateInterval);
    fprintf(f, "TempUnit=%d\n", (int)g_tempUnit);
    fprintf(f, "EnableThermalAlert=%d\n", g_enableThermalAlert ? 1 : 0);
    fprintf(f, "ThermalThreshold=%.1f\n", g_thermalThreshold);
    fprintf(f, "AutoStart=%d\n", g_autoStartWithWindows ? 1 : 0);
    fprintf(f, "\n");

    fprintf(f, "[Hotkey]\n");
    fprintf(f, "HotkeyVk=%u\n", g_hotkeyVk);
    fprintf(f, "HotkeyMod=%u\n", g_hotkeyMod);
    fprintf(f, "HotkeyText=%s\n", g_hotkeyText.c_str());
    fprintf(f, "\n");

    fprintf(f, "[Dashboard]\n");
    fprintf(f, "UiScalePreset=%d\n", (int)g_uiScalePreset);
    fprintf(f, "UiScale=%.3f\n", g_uiScale);
    fprintf(f, "\n");

    fprintf(f, "[Overlay]\n");
    fprintf(f, "OsdSizePreset=%d\n", (int)g_osdSizePreset);
    fprintf(f, "OsdLayout=%d\n", (int)g_osdLayout);
    fprintf(f, "OsdFont=%d\n", g_osdFontIdx);
    fprintf(f, "OsdMetricOrder=%d,%d,%d,%d,%d\n",
            g_osdMetricOrder[0], g_osdMetricOrder[1], g_osdMetricOrder[2], g_osdMetricOrder[3], g_osdMetricOrder[4]);
    fprintf(f, "OsdScale=%.3f\n", g_osdScale);
    fprintf(f, "OsdFontScale=%.3f\n", g_osdFontScale);
    fprintf(f, "OsdCorner=%d\n", (int)g_overlayCorner);
    fprintf(f, "OsdOpacity=%.3f\n", g_overlayOpacity);
    fprintf(f, "OsdShowFps=%d\n", g_overlayShowFps ? 1 : 0);
    fprintf(f, "OsdShowCpuLoad=%d\n", g_overlayShowCpuLoad ? 1 : 0);
    fprintf(f, "OsdShowCpuTemp=%d\n", g_overlayShowCpuTemp ? 1 : 0);
    fprintf(f, "OsdShowGpuLoad=%d\n", g_overlayShowGpuLoad ? 1 : 0);
    fprintf(f, "OsdShowGpuTemp=%d\n", g_overlayShowGpuTemp ? 1 : 0);
    fprintf(f, "OsdShowRam=%d\n", g_overlayShowRam ? 1 : 0);
    fprintf(f, "OsdShowVram=%d\n", g_overlayShowVram ? 1 : 0);

    fflush(f);
    fclose(f);
}

static void LoadSettings()
{
    std::wstring path = GetSettingsFilePath();
    FILE* f = _wfopen(path.c_str(), L"r");
    if (!f) {
        std::wstring fallback = GetFallbackSettingsFilePath();
        if (!fallback.empty()) f = _wfopen(fallback.c_str(), L"r");
    }
    if (!f) {
        SaveSettings();
        return;
    }

    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (sz <= 0) {
        fclose(f);
        SaveSettings();
        return;
    }

    char line[512];
    while (fgets(line, sizeof(line), f)) {
        char* p = line + strlen(line) - 1;
        while (p >= line && (*p == '\r' || *p == '\n' || *p == ' ' || *p == '\t')) {
            *p = '\0';
            p--;
        }
        if (line[0] == '\0' || line[0] == '#' || line[0] == ';' || line[0] == '[') continue;

        char* eq = strchr(line, '=');
        if (!eq) continue;
        *eq = '\0';
        std::string key = line;
        std::string val = eq + 1;

        while (!key.empty() && (key.back() == ' ' || key.back() == '\t')) key.pop_back();
        size_t start = key.find_first_not_of(" \t");
        if (start != std::string::npos) key = key.substr(start);

        while (!val.empty() && (val.back() == ' ' || val.back() == '\t')) val.pop_back();
        start = val.find_first_not_of(" \t");
        if (start != std::string::npos) val = val.substr(start);

        if (key == "Theme") {
            int v = atoi(val.c_str());
            if (v >= 0 && v <= 4) g_currentTheme = (ColorTheme)v;
        } else if (key == "UpdateInterval") {
            float v = (float)atof(val.c_str());
            if (v >= 0.1f && v <= 10.0f) g_updateInterval = v;
        } else if (key == "TempUnit") {
            int v = atoi(val.c_str());
            if (v == 0) g_tempUnit = TEMP_CELSIUS;
            else if (v == 1) g_tempUnit = TEMP_FAHRENHEIT;
        } else if (key == "EnableThermalAlert") {
            g_enableThermalAlert = (atoi(val.c_str()) != 0);
        } else if (key == "ThermalThreshold") {
            float v = (float)atof(val.c_str());
            if (v >= 40.0f && v <= 120.0f) g_thermalThreshold = v;
        } else if (key == "AutoStart") {
            g_autoStartWithWindows = (atoi(val.c_str()) != 0);
        } else if (key == "HotkeyVk") {
            UINT v = (UINT)strtoul(val.c_str(), NULL, 0);
            if (v > 0 && v <= 255) g_hotkeyVk = v;
        } else if (key == "HotkeyMod") {
            g_hotkeyMod = (UINT)strtoul(val.c_str(), NULL, 0);
        } else if (key == "HotkeyText") {
            if (!val.empty()) g_hotkeyText = val;
        } else if (key == "UiScalePreset") {
            int v = atoi(val.c_str());
            if (v >= 0 && v <= 5) g_uiScalePreset = (UiScalePreset)v;
        } else if (key == "UiScale") {
            float v = (float)atof(val.c_str());
            if (v >= 0.70f && v <= 3.0f) {
                g_uiScale = v;
                if (fabs(g_uiScale - 1.00f) < 0.005f)       g_uiScalePreset = SCALE_100;
                else if (fabs(g_uiScale - 1.25f) < 0.005f)  g_uiScalePreset = SCALE_125;
                else if (fabs(g_uiScale - 1.50f) < 0.005f)  g_uiScalePreset = SCALE_150;
                else if (fabs(g_uiScale - 1.75f) < 0.005f)  g_uiScalePreset = SCALE_175;
                else if (fabs(g_uiScale - 2.00f) < 0.005f)  g_uiScalePreset = SCALE_200;
                else                                        g_uiScalePreset = SCALE_CUSTOM;
            }
        } else if (key == "OsdSizePreset") {
            int v = atoi(val.c_str());
            if (v >= 0 && v <= 3) g_osdSizePreset = (OsdSizePreset)v;
        } else if (key == "OsdLayout") {
            int v = atoi(val.c_str());
            if (v == 0 || v == 1) g_osdLayout = (OsdLayoutMode)v;
        } else if (key == "OsdFont") {
            int v = atoi(val.c_str());
            if (v >= 0 && v <= 4) g_osdFontIdx = v;
        } else if (key == "OsdMetricOrder") {
            int tmp[5] = {};
            if (sscanf(val.c_str(), "%d,%d,%d,%d,%d", &tmp[0], &tmp[1], &tmp[2], &tmp[3], &tmp[4]) == 5) {
                bool seen[5] = {};
                bool valid = true;
                for (int k = 0; k < 5; k++) {
                    if (tmp[k] < 0 || tmp[k] >= 5 || seen[tmp[k]]) { valid = false; break; }
                    seen[tmp[k]] = true;
                }
                if (valid) {
                    for (int k = 0; k < 5; k++) g_osdMetricOrder[k] = tmp[k];
                }
            }
        } else if (key == "OsdScale") {
            float v = (float)atof(val.c_str());
            if (v >= 0.5f && v <= 3.0f) g_osdScale = v;
        } else if (key == "OsdFontScale") {
            float v = (float)atof(val.c_str());
            if (v >= 0.5f && v <= 3.0f) g_osdFontScale = v;
        } else if (key == "OsdCorner") {
            int v = atoi(val.c_str());
            if (v >= 0 && v <= 3) g_overlayCorner = (OverlayCorner)v;
        } else if (key == "OsdOpacity") {
            float v = (float)atof(val.c_str());
            if (v >= 0.1f && v <= 1.0f) g_overlayOpacity = v;
        } else if (key == "OsdShowFps") {
            g_overlayShowFps = (atoi(val.c_str()) != 0);
        } else if (key == "OsdShowCpuLoad") {
            g_overlayShowCpuLoad = (atoi(val.c_str()) != 0);
        } else if (key == "OsdShowCpuTemp") {
            g_overlayShowCpuTemp = (atoi(val.c_str()) != 0);
        } else if (key == "OsdShowGpuLoad") {
            g_overlayShowGpuLoad = (atoi(val.c_str()) != 0);
        } else if (key == "OsdShowGpuTemp") {
            g_overlayShowGpuTemp = (atoi(val.c_str()) != 0);
        } else if (key == "OsdShowRam") {
            g_overlayShowRam = (atoi(val.c_str()) != 0);
        } else if (key == "OsdShowVram") {
            g_overlayShowVram = (atoi(val.c_str()) != 0);
        }
    }
    fclose(f);

    if (g_hotkeyVk != 0) {
        g_hotkeyText = FormatHotkeyString(g_hotkeyMod, g_hotkeyVk);
    }
}

static void UpdateAppThemeIcon(ColorTheme theme);

static void ResetSettingsToDefaults()
{
    g_currentTheme       = THEME_BLUE;
    g_updateInterval     = 1.0f;
    g_tempUnit           = TEMP_CELSIUS;
    g_enableThermalAlert = true;
    g_thermalThreshold   = 85.0f;
    g_hotkeyVk           = 'O';
    g_hotkeyMod          = MOD_CONTROL | MOD_SHIFT;
    g_hotkeyText         = FormatHotkeyString(g_hotkeyMod, g_hotkeyVk);
    RegisterUserHotkey(g_hwnd);
    g_uiScale            = 1.00f;
    g_uiScalePreset      = SCALE_100;
    g_osdSizePreset      = OSD_NORMAL;
    g_osdLayout          = OSD_LAYOUT_VERTICAL;
    g_osdFontIdx         = 0;
    for (int i = 0; i < 5; i++) g_osdMetricOrder[i] = i;
    g_osdScale           = 1.00f;
    g_osdFontScale       = 1.00f;
    g_overlayCorner      = CORNER_TOP_RIGHT;
    g_overlayOpacity     = 0.85f;
    g_overlayShowFps     = true;
    g_overlayShowCpuLoad = true;
    g_overlayShowCpuTemp = true;
    g_overlayShowGpuLoad = true;
    g_overlayShowGpuTemp = true;
    g_overlayShowRam     = true;
    g_overlayShowVram    = true;
    UpdateAppThemeIcon(g_currentTheme);
}

// ============================================================
//  Theme Icon & Texture Management
// ============================================================
static std::wstring GetAssetPath(const wchar_t* filename)
{
    wchar_t exePath[MAX_PATH] = {};
    GetModuleFileNameW(NULL, exePath, MAX_PATH);
    wchar_t* lastSlash = wcsrchr(exePath, L'\\');
    if (lastSlash) *(lastSlash + 1) = L'\0';

    std::wstring p1 = std::wstring(exePath) + L"assets\\" + filename;
    if (GetFileAttributesW(p1.c_str()) != INVALID_FILE_ATTRIBUTES) return p1;

    std::wstring p2 = std::wstring(exePath) + L"..\\assets\\" + filename;
    if (GetFileAttributesW(p2.c_str()) != INVALID_FILE_ATTRIBUTES) return p2;

    std::wstring p3 = std::wstring(L"assets\\") + filename;
    if (GetFileAttributesW(p3.c_str()) != INVALID_FILE_ATTRIBUTES) return p3;

    return p1;
}

static void LoadThemeIcons(HINSTANCE hInstance)
{
    int cxBig   = GetSystemMetrics(SM_CXICON);
    int cyBig   = GetSystemMetrics(SM_CYICON);
    int cxSmall = GetSystemMetrics(SM_CXSMICON);
    int cySmall = GetSystemMetrics(SM_CYSMICON);

    const wchar_t* icoFiles[] = {
        L"logo_blue.ico", L"logo_green.ico", L"logo_purple.ico", L"logo_red.ico", L"logo_orange.ico"
    };
    const wchar_t* pngFiles[] = {
        L"logo_blue.png", L"logo_green.png", L"logo_purple.png", L"logo_red.png", L"logo_orange.png"
    };

    for (int i = 0; i < 5; i++) {
        g_themeIcons[i]   = (HICON)LoadImageW(hInstance, MAKEINTRESOURCEW(101 + i), IMAGE_ICON, cxBig, cyBig, LR_DEFAULTCOLOR);
        g_themeIconsSm[i] = (HICON)LoadImageW(hInstance, MAKEINTRESOURCEW(101 + i), IMAGE_ICON, cxSmall, cySmall, LR_DEFAULTCOLOR);

        if (!g_themeIcons[i]) {
            std::wstring icoPath = GetAssetPath(icoFiles[i]);
            g_themeIcons[i] = (HICON)LoadImageW(NULL, icoPath.c_str(), IMAGE_ICON, cxBig, cyBig, LR_LOADFROMFILE | LR_DEFAULTCOLOR);
        }
        if (!g_themeIconsSm[i]) {
            std::wstring icoPath = GetAssetPath(icoFiles[i]);
            g_themeIconsSm[i] = (HICON)LoadImageW(NULL, icoPath.c_str(), IMAGE_ICON, cxSmall, cySmall, LR_LOADFROMFILE | LR_DEFAULTCOLOR);
        }

        if (!g_themeIcons[i] || !g_themeIconsSm[i]) {
            std::wstring pngPath = GetAssetPath(pngFiles[i]);
            Gdiplus::Bitmap bmp(pngPath.c_str());
            HICON h = NULL;
            if (bmp.GetHICON(&h) == Gdiplus::Ok && h) {
                if (!g_themeIcons[i])   g_themeIcons[i] = h;
                if (!g_themeIconsSm[i]) g_themeIconsSm[i] = CopyIcon(h);
            }
        }
    }
}

static void CleanupThemeIcons()
{
    for (int i = 0; i < 5; i++) {
        if (g_themeIconsSm[i] && g_themeIconsSm[i] != g_themeIcons[i]) {
            DestroyIcon(g_themeIconsSm[i]);
        }
        if (g_themeIcons[i]) {
            DestroyIcon(g_themeIcons[i]);
        }
        g_themeIcons[i]   = NULL;
        g_themeIconsSm[i] = NULL;
    }
}

static ID3D11ShaderResourceView* CreateTextureFromPngFile(ID3D11Device* device, const wchar_t* filename)
{
    Gdiplus::Bitmap bmp(filename);
    if (bmp.GetLastStatus() != Gdiplus::Ok) return nullptr;

    UINT width  = bmp.GetWidth();
    UINT height = bmp.GetHeight();
    if (width == 0 || height == 0) return nullptr;

    Gdiplus::Rect rect(0, 0, width, height);
    Gdiplus::BitmapData bmpData;
    if (bmp.LockBits(&rect, Gdiplus::ImageLockModeRead, PixelFormat32bppARGB, &bmpData) != Gdiplus::Ok)
        return nullptr;

    std::vector<BYTE> rgba(width * height * 4);
    const BYTE* src = (const BYTE*)bmpData.Scan0;
    for (UINT i = 0; i < width * height; i++) {
        rgba[i * 4 + 0] = src[i * 4 + 2];
        rgba[i * 4 + 1] = src[i * 4 + 1];
        rgba[i * 4 + 2] = src[i * 4 + 0];
        rgba[i * 4 + 3] = src[i * 4 + 3];
    }
    bmp.UnlockBits(&bmpData);

    D3D11_TEXTURE2D_DESC desc = {};
    desc.Width            = width;
    desc.Height           = height;
    desc.MipLevels        = 1;
    desc.ArraySize        = 1;
    desc.Format           = DXGI_FORMAT_R8G8B8A8_UNORM;
    desc.SampleDesc.Count = 1;
    desc.Usage            = D3D11_USAGE_DEFAULT;
    desc.BindFlags        = D3D11_BIND_SHADER_RESOURCE;

    D3D11_SUBRESOURCE_DATA subData = {};
    subData.pSysMem     = rgba.data();
    subData.SysMemPitch = width * 4;

    ID3D11Texture2D* pTexture = nullptr;
    if (FAILED(device->CreateTexture2D(&desc, &subData, &pTexture))) return nullptr;

    D3D11_SHADER_RESOURCE_VIEW_DESC srvDesc = {};
    srvDesc.Format                    = desc.Format;
    srvDesc.ViewDimension             = D3D11_SRV_DIMENSION_TEXTURE2D;
    srvDesc.Texture2D.MipLevels       = desc.MipLevels;
    srvDesc.Texture2D.MostDetailedMip = 0;

    ID3D11ShaderResourceView* pSRV = nullptr;
    device->CreateShaderResourceView(pTexture, &srvDesc, &pSRV);
    pTexture->Release();
    return pSRV;
}

static void LoadThemeTextures(ID3D11Device* device)
{
    const wchar_t* pngFiles[] = {
        L"logo_blue.png", L"logo_green.png", L"logo_purple.png", L"logo_red.png", L"logo_orange.png"
    };
    for (int i = 0; i < 5; i++) {
        std::wstring path = GetAssetPath(pngFiles[i]);
        g_themeLogoSRV[i] = CreateTextureFromPngFile(device, path.c_str());
    }
}

static void UpdateAppThemeIcon(ColorTheme theme)
{
    int idx = (int)theme;
    if (idx < 0 || idx > 4) return;

    HICON hBig   = g_themeIcons[idx];
    HICON hSmall = g_themeIconsSm[idx];

    if (g_hwnd) {
        if (hBig)   SendMessageW(g_hwnd, WM_SETICON, ICON_BIG, (LPARAM)hBig);
        if (hSmall) SendMessageW(g_hwnd, WM_SETICON, ICON_SMALL, (LPARAM)hSmall);
    }

    if (hSmall && g_nid.cbSize > 0) {
        g_nid.hIcon = hSmall;
        Shell_NotifyIcon(NIM_MODIFY, &g_nid);
    }
}

// ============================================================
//  Real Thermal Sensor Init / Poll / Cleanup (NVML + WMI ACPI)
// ============================================================
static void InitThermalSensors()
{
    // 1. Try NVIDIA NVML for real discrete GPU temperature
    g_hNvml = LoadLibraryW(L"nvml.dll");
    if (!g_hNvml) {
        g_hNvml = LoadLibraryW(L"C:\\Program Files\\NVIDIA Corporation\\NVSMI\\nvml.dll");
    }
    if (g_hNvml) {
        auto pInit      = (PFN_nvmlInit_v2)GetProcAddress(g_hNvml, "nvmlInit_v2");
        g_pNvmlShutdown = (PFN_nvmlShutdown)GetProcAddress(g_hNvml, "nvmlShutdown");
        auto pGetDev    = (PFN_nvmlDeviceGetHandleByIndex_v2)GetProcAddress(g_hNvml, "nvmlDeviceGetHandleByIndex_v2");
        g_pNvmlGetTemp  = (PFN_nvmlDeviceGetTemperature)GetProcAddress(g_hNvml, "nvmlDeviceGetTemperature");

        if (pInit && pGetDev && g_pNvmlGetTemp && pInit() == 0) {
            if (pGetDev(0, &g_nvmlDevice) == 0 && g_nvmlDevice != nullptr) {
                g_nvmlReady = true;
            }
        }
    }

    // 2. Try WMI root\WMI MSAcpi_ThermalZoneTemperature for real CPU/board temp
    HRESULT hr = CoInitializeEx(0, COINIT_APARTMENTTHREADED);
    if (SUCCEEDED(hr) || hr == S_FALSE) {
        g_comInitialized = true;
        CoInitializeSecurity(NULL, -1, NULL, NULL, RPC_C_AUTHN_LEVEL_DEFAULT,
                             RPC_C_IMP_LEVEL_IMPERSONATE, NULL, EOAC_NONE, NULL);
        if (SUCCEEDED(CoCreateInstance(CLSID_WbemLocator, 0, CLSCTX_INPROC_SERVER,
                                       IID_IWbemLocator, (LPVOID*)&g_wmiLocator)) && g_wmiLocator) {
            BSTR ns = SysAllocString(L"ROOT\\WMI");
            if (SUCCEEDED(g_wmiLocator->ConnectServer(ns, NULL, NULL, 0, NULL, 0, 0, &g_wmiServices)) && g_wmiServices) {
                CoSetProxyBlanket(g_wmiServices, RPC_C_AUTHN_WINNT, RPC_C_AUTHZ_NONE, NULL,
                                  RPC_C_AUTHN_LEVEL_CALL, RPC_C_IMP_LEVEL_IMPERSONATE, NULL, EOAC_NONE);
                g_wmiReady = true;
            }
            SysFreeString(ns);
        }
    }
}

static void PollTemperatures()
{
    // GPU temperature via NVML
    if (g_nvmlReady && g_pNvmlGetTemp && g_nvmlDevice) {
        unsigned int temp = 0;
        if (g_pNvmlGetTemp(g_nvmlDevice, 0 /* NVML_TEMPERATURE_GPU */, &temp) == 0 && temp > 0 && temp < 150) {
            g_gpuTemp = (float)temp;
        }
    }

    // CPU / ACPI thermal zone temperature via WMI (if exposed by BIOS/privileges)
    if (g_wmiReady && g_wmiServices) {
        IEnumWbemClassObject* pEnum = nullptr;
        BSTR lang  = SysAllocString(L"WQL");
        BSTR query = SysAllocString(L"SELECT CurrentTemperature FROM MSAcpi_ThermalZoneTemperature");
        HRESULT hr = g_wmiServices->ExecQuery(lang, query,
            WBEM_FLAG_FORWARD_ONLY | WBEM_FLAG_RETURN_IMMEDIATELY, NULL, &pEnum);
        SysFreeString(lang);
        SysFreeString(query);

        if (SUCCEEDED(hr) && pEnum) {
            IWbemClassObject* pObj = nullptr;
            ULONG returned = 0;
            float bestTemp = -1.0f;
            while (SUCCEEDED(pEnum->Next(50, 1, &pObj, &returned)) && returned > 0 && pObj) {
                VARIANT vtProp;
                VariantInit(&vtProp);
                if (SUCCEEDED(pObj->Get(L"CurrentTemperature", 0, &vtProp, 0, 0))) {
                    double dKelvin = 0.0;
                    if (vtProp.vt == VT_I4)       dKelvin = (double)vtProp.lVal;
                    else if (vtProp.vt == VT_UI4) dKelvin = (double)vtProp.ulVal;
                    else if (vtProp.vt == VT_I8)  dKelvin = (double)vtProp.llVal;
                    else if (vtProp.vt == VT_UI8) dKelvin = (double)vtProp.ullVal;
                    float c = (float)(dKelvin / 10.0 - 273.15);
                    if (c > 10.0f && c < 130.0f && c > bestTemp) {
                        bestTemp = c;
                    }
                }
                VariantClear(&vtProp);
                pObj->Release();
            }
            pEnum->Release();
            if (bestTemp > 0.0f) {
                g_cpuTemp = bestTemp;
            } else {
                // Disable WMI polling if thermal zone isn't accessible without admin so we don't stall frames
                g_wmiReady = false;
            }
        } else {
            g_wmiReady = false;
        }
    }
}

static void CleanupThermalSensors()
{
    if (g_nvmlReady && g_pNvmlShutdown) {
        g_pNvmlShutdown();
    }
    if (g_hNvml) {
        FreeLibrary(g_hNvml);
        g_hNvml = NULL;
    }
    g_nvmlReady = false;

    if (g_wmiServices) { g_wmiServices->Release(); g_wmiServices = nullptr; }
    if (g_wmiLocator)  { g_wmiLocator->Release();  g_wmiLocator  = nullptr; }
    if (g_comInitialized) {
        CoUninitialize();
        g_comInitialized = false;
    }
    g_wmiReady = false;
}

// ============================================================
//  Hardware Discovery & PDH Counters Initialization
// ============================================================
static float UpdateOverallCPU();

static void InitHardwareInfo()
{
    HMODULE hNtDll = GetModuleHandleW(L"ntdll.dll");
    if (hNtDll) {
        pNtQuerySystemInformation = (PFN_NtQuerySystemInformation)GetProcAddress(hNtDll, "NtQuerySystemInformation");
    }

    DWORD activeProcCount = GetActiveProcessorCount(ALL_PROCESSOR_GROUPS);
    if (activeProcCount > 0) {
        g_numCores = (int)activeProcCount;
    } else {
        SYSTEM_INFO si;
        GetSystemInfo(&si);
        g_numCores = (int)si.dwNumberOfProcessors;
    }
    if (g_numCores <= 0) g_numCores = 1;

    g_coreUsage.assign(g_numCores, 0.0f);
    g_smoothCoreUsage.assign(g_numCores, 0.0f);
    g_coreHistory.assign(g_numCores, std::vector<float>(60, 0.0f));
    g_prevCoreInfo.assign(g_numCores, SYSTEM_PROCESSOR_PERFORMANCE_INFORMATION{});
    if (pNtQuerySystemInformation) {
        ULONG len = 0;
        pNtQuerySystemInformation(SystemProcessorPerformanceInformation,
            g_prevCoreInfo.data(),
            (ULONG)(g_numCores * sizeof(SYSTEM_PROCESSOR_PERFORMANCE_INFORMATION)),
            &len);
    }

    // Prime overall CPU baseline
    UpdateOverallCPU();

    // CPU Name from Registry
    HKEY hKey = NULL;
    if (RegOpenKeyExW(HKEY_LOCAL_MACHINE, L"HARDWARE\\DESCRIPTION\\System\\CentralProcessor\\0", 0, KEY_READ, &hKey) == ERROR_SUCCESS) {
        wchar_t cpuBuf[256] = {};
        DWORD bufSize = sizeof(cpuBuf);
        if (RegQueryValueExW(hKey, L"ProcessorNameString", NULL, NULL, (LPBYTE)cpuBuf, &bufSize) == ERROR_SUCCESS) {
            std::string s = WideToUTF8(cpuBuf);
            size_t first = s.find_first_not_of(" \t\r\n");
            size_t last  = s.find_last_not_of(" \t\r\n");
            if (first != std::string::npos && last != std::string::npos)
                g_cpuName = s.substr(first, last - first + 1);
            else
                g_cpuName = s;
        }
        RegCloseKey(hKey);
    }

    if (g_cpuName.empty()) {
        int cpuInfo[4] = { -1 };
        char brand[64] = {};
        __cpuid(cpuInfo, 0x80000000);
        if ((unsigned int)cpuInfo[0] >= 0x80000004) {
            __cpuid((int*)(brand),      0x80000002);
            __cpuid((int*)(brand + 16), 0x80000003);
            __cpuid((int*)(brand + 32), 0x80000004);
            std::string s = brand;
            size_t first = s.find_first_not_of(" \t\r\n");
            size_t last  = s.find_last_not_of(" \t\r\n");
            if (first != std::string::npos && last != std::string::npos)
                g_cpuName = s.substr(first, last - first + 1);
        }
    }
    if (g_cpuName.empty()) g_cpuName = "Multi-Core Processor";

    MEMORYSTATUSEX memStatus = { sizeof(MEMORYSTATUSEX) };
    if (GlobalMemoryStatusEx(&memStatus)) {
        g_totalRamGB = (double)memStatus.ullTotalPhys / (1024.0 * 1024.0 * 1024.0);
    }

    // Open single unified PDH query for Disk + GPU 3D Engine counters
    if (!g_pdhQuery && PdhOpenQueryW(NULL, 0, &g_pdhQuery) == ERROR_SUCCESS) {
        PdhAddEnglishCounterW(g_pdhQuery, L"\\PhysicalDisk(_Total)\\Disk Read Bytes/sec",  0, &g_diskReadCounter);
        PdhAddEnglishCounterW(g_pdhQuery, L"\\PhysicalDisk(_Total)\\Disk Write Bytes/sec", 0, &g_diskWriteCounter);

        // Expand GPU 3D engine utilization counters (restored from v1 + fixed!)
        DWORD pathLen = 0;
        PDH_STATUS st = PdhExpandWildCardPathW(NULL, L"\\GPU Engine(*engtype_3D)\\Utilization Percentage", NULL, &pathLen, 0);
        if ((st == PDH_MORE_DATA || st == ERROR_SUCCESS) && pathLen > 0) {
            std::vector<wchar_t> pathList(pathLen);
            if (PdhExpandWildCardPathW(NULL, L"\\GPU Engine(*engtype_3D)\\Utilization Percentage",
                pathList.data(), &pathLen, 0) == ERROR_SUCCESS) {
                for (const wchar_t* p = pathList.data(); *p; p += wcslen(p) + 1) {
                    PDH_HCOUNTER counter = NULL;
                    if (PdhAddCounterW(g_pdhQuery, p, 0, &counter) == ERROR_SUCCESS) {
                        g_gpuCounters.push_back(counter);
                    }
                }
            }
        }

        // Expand system-wide Dedicated GPU VRAM Usage counters
        DWORD vramLen = 0;
        PDH_STATUS vst = PdhExpandWildCardPathW(NULL, L"\\GPU Adapter Memory(*)\\Dedicated Usage", NULL, &vramLen, 0);
        if ((vst == PDH_MORE_DATA || vst == ERROR_SUCCESS) && vramLen > 0) {
            std::vector<wchar_t> vList(vramLen);
            if (PdhExpandWildCardPathW(NULL, L"\\GPU Adapter Memory(*)\\Dedicated Usage",
                vList.data(), &vramLen, 0) == ERROR_SUCCESS) {
                for (const wchar_t* p = vList.data(); *p; p += wcslen(p) + 1) {
                    PDH_HCOUNTER counter = NULL;
                    if (PdhAddCounterW(g_pdhQuery, p, 0, &counter) == ERROR_SUCCESS) {
                        g_vramCounters.push_back(counter);
                    }
                }
            }
        }
        PdhCollectQueryData(g_pdhQuery);
    }

    InitThermalSensors();
}

// ============================================================
//  Metrics Update Functions (All Bugs Fixed)
// ============================================================
static void UpdateFPS(float deltaTime)
{
    g_frameCount++;
    g_fpsTimer += deltaTime;
    if (g_fpsTimer >= 0.4f) {
        g_fps         = (float)g_frameCount / g_fpsTimer;
        g_frameTimeMs = (g_fps > 0.0f) ? (1000.0f / g_fps) : 0.0f;
        g_frameCount  = 0;
        g_fpsTimer    = 0.0f;
    }
}

static float UpdateOverallCPU()
{
    FILETIME idle, kernel, user;
    if (!GetSystemTimes(&idle, &kernel, &user)) return 0.0f;

    ULONGLONG i = ((ULONGLONG)idle.dwHighDateTime   << 32) | idle.dwLowDateTime;
    ULONGLONG k = ((ULONGLONG)kernel.dwHighDateTime << 32) | kernel.dwLowDateTime;
    ULONGLONG u = ((ULONGLONG)user.dwHighDateTime   << 32) | user.dwLowDateTime;

    if (!g_cpuBaselineReady) {
        g_lastIdleTime = i; g_lastKernelTime = k; g_lastUserTime = u;
        g_cpuBaselineReady = true;
        return 0.0f;
    }

    ULONGLONG di    = i - g_lastIdleTime;
    ULONGLONG total = (k - g_lastKernelTime) + (u - g_lastUserTime);
    g_lastIdleTime = i; g_lastKernelTime = k; g_lastUserTime = u;

    if (total == 0) return 0.0f;
    double pct = (double)(total - di) * 100.0 / (double)total;
    return ClampF((float)pct, 0.0f, 100.0f);
}

static void UpdatePerCoreCPU()
{
    if (!pNtQuerySystemInformation || g_numCores <= 0) return;

    if ((int)g_prevCoreInfo.size() != g_numCores)
        g_prevCoreInfo.assign(g_numCores, SYSTEM_PROCESSOR_PERFORMANCE_INFORMATION{});
    if ((int)g_coreUsage.size() != g_numCores)
        g_coreUsage.assign(g_numCores, 0.0f);
    if ((int)g_smoothCoreUsage.size() != g_numCores)
        g_smoothCoreUsage.assign(g_numCores, 0.0f);
    if ((int)g_coreHistory.size() != g_numCores)
        g_coreHistory.assign(g_numCores, std::vector<float>(60, 0.0f));

    std::vector<SYSTEM_PROCESSOR_PERFORMANCE_INFORMATION> cur(g_numCores);
    ULONG len = 0;
    if (pNtQuerySystemInformation(SystemProcessorPerformanceInformation,
        cur.data(),
        (ULONG)(g_numCores * sizeof(SYSTEM_PROCESSOR_PERFORMANCE_INFORMATION)),
        &len) != 0) return;

    for (int i = 0; i < g_numCores; i++) {
        LONGLONG idleDiff   = cur[i].IdleTime.QuadPart   - g_prevCoreInfo[i].IdleTime.QuadPart;
        LONGLONG kernelDiff = cur[i].KernelTime.QuadPart - g_prevCoreInfo[i].KernelTime.QuadPart;
        LONGLONG userDiff   = cur[i].UserTime.QuadPart   - g_prevCoreInfo[i].UserTime.QuadPart;
        LONGLONG total      = kernelDiff + userDiff;

        if (total <= 0) {
            g_coreUsage[i] = 0.0f;
        } else {
            double pct = (double)(total - idleDiff) * 100.0 / (double)total;
            g_coreUsage[i] = ClampF((float)pct, 0.0f, 100.0f);
        }

        g_coreHistory[i].erase(g_coreHistory[i].begin());
        g_coreHistory[i].push_back(g_coreUsage[i]);
    }
    g_prevCoreInfo = cur;
}

struct MemInfo { double usedGB, totalGB, percent, pageUsedGB, pageTotalGB; };

static MemInfo GetMemInfo()
{
    MEMORYSTATUSEX m = { sizeof(MEMORYSTATUSEX) };
    GlobalMemoryStatusEx(&m);
    MemInfo info = {};
    info.totalGB     = m.ullTotalPhys / (1024.0 * 1024.0 * 1024.0);
    info.usedGB      = (m.ullTotalPhys - m.ullAvailPhys) / (1024.0 * 1024.0 * 1024.0);
    info.percent     = (double)m.dwMemoryLoad;
    info.pageTotalGB = m.ullTotalPageFile / (1024.0 * 1024.0 * 1024.0);
    info.pageUsedGB  = (m.ullTotalPageFile - m.ullAvailPageFile) / (1024.0 * 1024.0 * 1024.0);
    return info;
}

static float UpdateGPU()
{
    if (!g_pdhQuery || g_gpuCounters.empty()) return 0.0f;

    double total = 0.0;
    for (auto& counter : g_gpuCounters) {
        PDH_FMT_COUNTERVALUE val = {};
        if (PdhGetFormattedCounterValue(counter, PDH_FMT_DOUBLE, NULL, &val) == ERROR_SUCCESS &&
            (val.CStatus == PDH_CSTATUS_VALID_DATA || val.CStatus == PDH_CSTATUS_NEW_DATA)) {
            if (val.doubleValue > 0.0) total += val.doubleValue;
        }
    }
    return ClampF((float)total, 0.0f, 100.0f);
}

static void UpdateGPUVRAM()
{
    // Prefer system-wide Dedicated GPU Adapter Memory via PDH (reflects all apps/games, not just this process)
    if (g_pdhQuery && !g_vramCounters.empty()) {
        double maxDedicated = 0.0;
        for (auto& counter : g_vramCounters) {
            PDH_FMT_COUNTERVALUE val = {};
            if (PdhGetFormattedCounterValue(counter, PDH_FMT_DOUBLE, NULL, &val) == ERROR_SUCCESS &&
                (val.CStatus == PDH_CSTATUS_VALID_DATA || val.CStatus == PDH_CSTATUS_NEW_DATA)) {
                if (val.doubleValue > maxDedicated) {
                    maxDedicated = val.doubleValue;
                }
            }
        }
        if (maxDedicated > 0.0) {
            g_gpuVramUsed = (SIZE_T)maxDedicated;
            return;
        }
    }

    // Fallback: DXGI local memory query on discrete adapter
    if (g_discreteAdapter3) {
        DXGI_QUERY_VIDEO_MEMORY_INFO info = {};
        if (SUCCEEDED(g_discreteAdapter3->QueryVideoMemoryInfo(0, DXGI_MEMORY_SEGMENT_GROUP_LOCAL, &info))) {
            g_gpuVramUsed = info.CurrentUsage;
            return;
        }
    }

    if (!g_pd3dDevice) return;
    IDXGIDevice* dxgiDevice = nullptr;
    if (!SUCCEEDED(g_pd3dDevice->QueryInterface(IID_PPV_ARGS(&dxgiDevice)))) return;

    IDXGIAdapter* adapter = nullptr;
    if (SUCCEEDED(dxgiDevice->GetAdapter(&adapter))) {
        IDXGIAdapter3* adapter3 = nullptr;
        if (SUCCEEDED(adapter->QueryInterface(IID_PPV_ARGS(&adapter3)))) {
            DXGI_QUERY_VIDEO_MEMORY_INFO info = {};
            if (SUCCEEDED(adapter3->QueryVideoMemoryInfo(0, DXGI_MEMORY_SEGMENT_GROUP_LOCAL, &info))) {
                g_gpuVramUsed = info.CurrentUsage;
            }
            adapter3->Release();
        }
        adapter->Release();
    }
    dxgiDevice->Release();
}

static void UpdateNetworkStats(float elapsedSec)
{
    PMIB_IF_TABLE2 ifTable = NULL;
    if (GetIfTable2(&ifTable) == NO_ERROR && ifTable) {
        ULONG64 totalIn = 0, totalOut = 0;
        for (ULONG i = 0; i < ifTable->NumEntries; i++) {
            MIB_IF_ROW2& row = ifTable->Table[i];
            if (row.InterfaceAndOperStatusFlags.FilterInterface || row.Type == MIB_IF_TYPE_LOOPBACK) continue;
            if (row.OperStatus == IfOperStatusUp) {
                totalIn  += row.InOctets;
                totalOut += row.OutOctets;
            }
        }

        if (g_netBaselineReady && elapsedSec > 0.01f) {
            ULONG64 inDiff  = (totalIn  >= g_lastInBytes)  ? (totalIn  - g_lastInBytes)  : 0;
            ULONG64 outDiff = (totalOut >= g_lastOutBytes) ? (totalOut - g_lastOutBytes) : 0;

            g_netDownSpeedMB = (float)((double)inDiff  / (1024.0 * 1024.0) / (double)elapsedSec);
            g_netUpSpeedMB   = (float)((double)outDiff / (1024.0 * 1024.0) / (double)elapsedSec);
        }

        g_lastInBytes      = totalIn;
        g_lastOutBytes     = totalOut;
        g_netBaselineReady = true;
        FreeMibTable(ifTable);

        g_netDownHistory.erase(g_netDownHistory.begin());
        g_netDownHistory.push_back(g_netDownSpeedMB);
        g_netUpHistory.erase(g_netUpHistory.begin());
        g_netUpHistory.push_back(g_netUpSpeedMB);
    }

    // Refresh adapter friendly name & IPv4 periodically (every ~10s) rather than every tick
    g_netAdapterRefreshT += elapsedSec;
    if (g_netAdapterRefreshT >= 10.0f) {
        g_netAdapterRefreshT = 0.0f;
        ULONG outBufLen = 16384;
        std::vector<BYTE> buf(outBufLen);
        DWORD ret = GetAdaptersAddresses(AF_INET, GAA_FLAG_INCLUDE_PREFIX, NULL, (PIP_ADAPTER_ADDRESSES)buf.data(), &outBufLen);
        if (ret == ERROR_BUFFER_OVERFLOW && outBufLen > 0) {
            buf.resize(outBufLen);
            ret = GetAdaptersAddresses(AF_INET, GAA_FLAG_INCLUDE_PREFIX, NULL, (PIP_ADAPTER_ADDRESSES)buf.data(), &outBufLen);
        }
        if (ret == NO_ERROR) {
            for (PIP_ADAPTER_ADDRESSES pCurr = (PIP_ADAPTER_ADDRESSES)buf.data(); pCurr; pCurr = pCurr->Next) {
                if (pCurr->OperStatus == IfOperStatusUp && pCurr->IfType != IF_TYPE_SOFTWARE_LOOPBACK && pCurr->FirstUnicastAddress) {
                    g_netAdapterName = WideToUTF8(pCurr->FriendlyName);
                    sockaddr_in* sa = (sockaddr_in*)pCurr->FirstUnicastAddress->Address.lpSockaddr;
                    char ipStr[INET_ADDRSTRLEN] = {};
                    inet_ntop(AF_INET, &(sa->sin_addr), ipStr, INET_ADDRSTRLEN);
                    g_localIP = ipStr;
                    break;
                }
            }
        }
    }
}

static void UpdateDiskStats()
{
    g_diskDrives.clear();
    char driveBuf[256] = {};
    DWORD len = GetLogicalDriveStringsA(sizeof(driveBuf), driveBuf);
    if (len > 0 && len < sizeof(driveBuf)) {
        char* p = driveBuf;
        while (*p) {
            ULARGE_INTEGER freeBytes, totalBytes, totalFree;
            if (GetDiskFreeSpaceExA(p, &freeBytes, &totalBytes, &totalFree) && totalBytes.QuadPart > 0) {
                DiskDriveInfo info;
                info.path    = p;
                info.totalGB = (double)totalBytes.QuadPart / (1024.0 * 1024.0 * 1024.0);
                info.freeGB  = (double)totalFree.QuadPart  / (1024.0 * 1024.0 * 1024.0);
                info.usedGB  = info.totalGB - info.freeGB;
                info.percent = (info.totalGB > 0.0) ? (info.usedGB / info.totalGB * 100.0) : 0.0;
                g_diskDrives.push_back(info);
            }
            p += strlen(p) + 1;
        }
    }

    if (g_pdhQuery) {
        if (g_diskReadCounter) {
            PDH_FMT_COUNTERVALUE val = {};
            if (PdhGetFormattedCounterValue(g_diskReadCounter, PDH_FMT_DOUBLE, NULL, &val) == ERROR_SUCCESS &&
                (val.CStatus == PDH_CSTATUS_VALID_DATA || val.CStatus == PDH_CSTATUS_NEW_DATA)) {
                g_diskReadSpeedMB = MaxF(0.0f, (float)(val.doubleValue / (1024.0 * 1024.0)));
            }
        }
        if (g_diskWriteCounter) {
            PDH_FMT_COUNTERVALUE val = {};
            if (PdhGetFormattedCounterValue(g_diskWriteCounter, PDH_FMT_DOUBLE, NULL, &val) == ERROR_SUCCESS &&
                (val.CStatus == PDH_CSTATUS_VALID_DATA || val.CStatus == PDH_CSTATUS_NEW_DATA)) {
                g_diskWriteSpeedMB = MaxF(0.0f, (float)(val.doubleValue / (1024.0 * 1024.0)));
            }
        }
        g_diskReadHistory.erase(g_diskReadHistory.begin());
        g_diskReadHistory.push_back(g_diskReadSpeedMB);
        g_diskWriteHistory.erase(g_diskWriteHistory.begin());
        g_diskWriteHistory.push_back(g_diskWriteSpeedMB);
    }
}

static void UpdateTopProcesses()
{
    FILETIME ftIdle, ftSysKernel, ftSysUser;
    ULONGLONG sysTotalNow = 0;
    if (GetSystemTimes(&ftIdle, &ftSysKernel, &ftSysUser)) {
        ULONGLONG sk = ((ULONGLONG)ftSysKernel.dwHighDateTime << 32) | ftSysKernel.dwLowDateTime;
        ULONGLONG su = ((ULONGLONG)ftSysUser.dwHighDateTime   << 32) | ftSysUser.dwLowDateTime;
        sysTotalNow = sk + su;
    }
    ULONGLONG sysDelta = (g_prevProcSysTotal > 0 && sysTotalNow > g_prevProcSysTotal)
                         ? (sysTotalNow - g_prevProcSysTotal) : 0;
    g_prevProcSysTotal = sysTotalNow;

    std::vector<ProcItem> allProcs;
    std::unordered_map<DWORD, ULONGLONG> newProcTimes;

    HANDLE hSnap = CreateToolhelp32Snapshot(TH32CS_SNAPPROCESS, 0);
    if (hSnap == INVALID_HANDLE_VALUE) return;

    PROCESSENTRY32 pe = { sizeof(PROCESSENTRY32) };
    if (Process32First(hSnap, &pe)) {
        do {
            if (pe.th32ProcessID == 0) continue;
            HANDLE hProc = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION | PROCESS_VM_READ, FALSE, pe.th32ProcessID);
            if (!hProc) {
                hProc = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, FALSE, pe.th32ProcessID);
            }
            if (hProc) {
                ProcItem item = {};
                item.pid     = pe.th32ProcessID;
                item.name    = pe.szExeFile;
                item.threads = pe.cntThreads;

                PROCESS_MEMORY_COUNTERS pmc = { sizeof(PROCESS_MEMORY_COUNTERS) };
                if (GetProcessMemoryInfo(hProc, &pmc, sizeof(pmc))) {
                    item.memMB = pmc.WorkingSetSize / (1024 * 1024);
                }

                FILETIME ftCreate, ftExit, ftKernel, ftUser;
                if (GetProcessTimes(hProc, &ftCreate, &ftExit, &ftKernel, &ftUser)) {
                    ULONGLONG pk = ((ULONGLONG)ftKernel.dwHighDateTime << 32) | ftKernel.dwLowDateTime;
                    ULONGLONG pu = ((ULONGLONG)ftUser.dwHighDateTime   << 32) | ftUser.dwLowDateTime;
                    ULONGLONG procTimeNow = pk + pu;
                    newProcTimes[item.pid] = procTimeNow;

                    auto it = g_prevProcCpuTime.find(item.pid);
                    if (it != g_prevProcCpuTime.end() && sysDelta > 0 && procTimeNow >= it->second) {
                        double pct = (double)(procTimeNow - it->second) * 100.0 / (double)sysDelta;
                        item.cpuUsage = ClampF((float)pct, 0.0f, 100.0f);
                    }
                }

                allProcs.push_back(item);
                CloseHandle(hProc);
            }
        } while (Process32Next(hSnap, &pe));
    }
    CloseHandle(hSnap);

    g_prevProcCpuTime.swap(newProcTimes);

    g_topCpuProcesses = allProcs;
    std::sort(g_topCpuProcesses.begin(), g_topCpuProcesses.end(), [](const ProcItem& a, const ProcItem& b) {
        if (fabsf(a.cpuUsage - b.cpuUsage) > 0.05f) return a.cpuUsage > b.cpuUsage;
        return a.memMB > b.memMB;
    });
    if (g_topCpuProcesses.size() > 8) g_topCpuProcesses.resize(8);

    g_topMemProcesses = allProcs;
    std::sort(g_topMemProcesses.begin(), g_topMemProcesses.end(), [](const ProcItem& a, const ProcItem& b) {
        return a.memMB > b.memMB;
    });
    if (g_topMemProcesses.size() > 8) g_topMemProcesses.resize(8);
}

static float g_telemetryTimer = 10.0f; // Trigger first sample immediately

static void UpdateMetrics(float deltaTime)
{
    UpdateFPS(deltaTime);

    // Smooth interpolated UI values every frame so progress bars and numbers glide seamlessly
    if (!g_cpuHistory.empty()) g_smooth.cpuPct = SmoothExp(g_smooth.cpuPct, g_cpuHistory.back(), 7.5f, deltaTime);
    if (!g_ramHistory.empty()) g_smooth.ramPct = SmoothExp(g_smooth.ramPct, g_ramHistory.back(), 7.5f, deltaTime);
    if (!g_gpuHistory.empty()) g_smooth.gpuPct = SmoothExp(g_smooth.gpuPct, g_gpuHistory.back(), 7.5f, deltaTime);
    g_smooth.netDownMB   = SmoothExp(g_smooth.netDownMB,   g_netDownSpeedMB,   7.5f, deltaTime);
    g_smooth.netUpMB     = SmoothExp(g_smooth.netUpMB,     g_netUpSpeedMB,     7.5f, deltaTime);
    g_smooth.diskReadMB  = SmoothExp(g_smooth.diskReadMB,  g_diskReadSpeedMB,  7.5f, deltaTime);
    g_smooth.diskWriteMB = SmoothExp(g_smooth.diskWriteMB, g_diskWriteSpeedMB, 7.5f, deltaTime);
    for (size_t i = 0; i < g_coreUsage.size() && i < g_smoothCoreUsage.size(); i++) {
        g_smoothCoreUsage[i] = SmoothExp(g_smoothCoreUsage[i], g_coreUsage[i], 8.0f, deltaTime);
    }

    g_telemetryTimer += deltaTime;
    if (g_telemetryTimer < g_updateInterval)
        return;

    float elapsed = g_telemetryTimer;
    g_telemetryTimer = 0.0f;

    // Collect PDH once unconditionally for both GPU and Disk counters
    if (g_pdhQuery) {
        PdhCollectQueryData(g_pdhQuery);
    }

    float cpuUsage = UpdateOverallCPU();
    g_cpuHistory.erase(g_cpuHistory.begin());
    g_cpuHistory.push_back(cpuUsage);

    UpdatePerCoreCPU();

    MemInfo mem = GetMemInfo();
    g_ramHistory.erase(g_ramHistory.begin());
    g_ramHistory.push_back((float)mem.percent);

    float gpuUsage = UpdateGPU();
    g_gpuHistory.erase(g_gpuHistory.begin());
    g_gpuHistory.push_back(gpuUsage);

    UpdateGPUVRAM();
    UpdateNetworkStats(elapsed);
    UpdateDiskStats();
    UpdateTopProcesses();
    PollTemperatures();

    g_cpuTempHistory.erase(g_cpuTempHistory.begin());
    g_cpuTempHistory.push_back(g_cpuTemp > 0.0f ? g_cpuTemp : 0.0f);
    g_gpuTempHistory.erase(g_gpuTempHistory.begin());
    g_gpuTempHistory.push_back(g_gpuTemp > 0.0f ? g_gpuTemp : 0.0f);
}

// ============================================================
//  Option B Minimalist Vector Drawing Primitives
// ============================================================
static void PushFontSized(ImFont* font, float baseSize)
{
    ImGui::PushFont(font ? font : ImGui::GetFont(), baseSize);
}

// Anti-aliased rounded rectangle with vertical gradient (preserving AA outer-fringe alpha)
static void DrawRoundedRectVGrad(ImDrawList* dl, const ImVec2& pMin, const ImVec2& pMax,
                                 ImU32 colTop, ImU32 colBot, float rounding)
{
    int vtxStart = dl->VtxBuffer.Size;
    dl->AddRectFilled(pMin, pMax, IM_COL32_WHITE, rounding);
    int vtxEnd = dl->VtxBuffer.Size;

    float h = MaxF(pMax.y - pMin.y, 0.001f);
    ImVec4 cTop = ImGui::ColorConvertU32ToFloat4(colTop);
    ImVec4 cBot = ImGui::ColorConvertU32ToFloat4(colBot);

    for (int i = vtxStart; i < vtxEnd; i++) {
        ImDrawVert& v = dl->VtxBuffer[i];
        float origA = ((v.col >> IM_COL32_A_SHIFT) & 0xFF) / 255.0f;
        float t = ClampF((v.pos.y - pMin.y) / h, 0.0f, 1.0f);
        ImVec4 c(
            LerpF(cTop.x, cBot.x, t),
            LerpF(cTop.y, cBot.y, t),
            LerpF(cTop.z, cBot.z, t),
            LerpF(cTop.w, cBot.w, t) * origA
        );
        v.col = ImGui::ColorConvertFloat4ToU32(c);
    }
}

// Anti-aliased rounded rectangle with horizontal gradient (preserving AA outer-fringe alpha)
static void DrawRoundedRectHGrad(ImDrawList* dl, const ImVec2& pMin, const ImVec2& pMax,
                                 ImU32 colLeft, ImU32 colRight, float rounding)
{
    int vtxStart = dl->VtxBuffer.Size;
    dl->AddRectFilled(pMin, pMax, IM_COL32_WHITE, rounding);
    int vtxEnd = dl->VtxBuffer.Size;

    float w = MaxF(pMax.x - pMin.x, 0.001f);
    ImVec4 cL = ImGui::ColorConvertU32ToFloat4(colLeft);
    ImVec4 cR = ImGui::ColorConvertU32ToFloat4(colRight);

    for (int i = vtxStart; i < vtxEnd; i++) {
        ImDrawVert& v = dl->VtxBuffer[i];
        float origA = ((v.col >> IM_COL32_A_SHIFT) & 0xFF) / 255.0f;
        float t = ClampF((v.pos.x - pMin.x) / w, 0.0f, 1.0f);
        ImVec4 c(
            LerpF(cL.x, cR.x, t),
            LerpF(cL.y, cR.y, t),
            LerpF(cL.z, cR.z, t),
            LerpF(cL.w, cR.w, t) * origA
        );
        v.col = ImGui::ColorConvertFloat4ToU32(c);
    }
}

static void DrawThinProgressBar(ImDrawList* dl, const ImVec2& pos, float width, float height,
                                float fraction, const ImVec4& accent)
{
    float radius = height * 0.5f;
    ImVec2 pMax(pos.x + width, pos.y + height);

    // Subtle dark glass track
    dl->AddRectFilled(pos, pMax, ColU32(ImVec4(1.0f, 1.0f, 1.0f, 0.07f)), radius);

    float clamped = ClampF(fraction, 0.0f, 1.0f);
    float fillW   = width * clamped;
    if (fillW > 1.5f) {
        if (fillW < height) fillW = height;
        ImVec2 fMax(pos.x + fillW, pos.y + height);
        ImVec4 leftCol  = BlendCol(accent, ImVec4(0.05f, 0.07f, 0.12f, 1.0f), 0.20f);
        ImVec4 rightCol = BlendCol(accent, ImVec4(1.0f, 1.0f, 1.0f, 1.0f), 0.18f);
        // Subtle soft glow behind progress fill
        dl->AddRectFilled(ImVec2(pos.x, pos.y - 1.0f), ImVec2(fMax.x, fMax.y + 1.0f),
                          ColU32Alpha(accent, 0.18f), radius + 1.0f);
        DrawRoundedRectHGrad(dl, pos, fMax, ColU32(leftCol), ColU32(rightCol), radius);
    }
}

static bool DrawToggleSwitch(const char* id, bool* v, const ImVec4& accent)
{
    ImGui::PushID(id);
    float s = g_uiScale;
    float w = 38.0f * s;
    float h = 21.0f * s;
    float r = h * 0.5f;

    ImVec2 p = ImGui::GetCursorScreenPos();
    ImGui::InvisibleButton("##toggle", ImVec2(w, h));
    bool clicked = ImGui::IsItemClicked();
    bool hovered = ImGui::IsItemHovered();
    if (clicked) *v = !(*v);

    ImGuiID animId = ImGui::GetID("##anim");
    float target = *v ? 1.0f : 0.0f;
    auto it = g_smooth.animMap.find(animId);
    if (it == g_smooth.animMap.end()) {
        g_smooth.animMap[animId] = target;
    }
    float& t = g_smooth.animMap[animId];
    t = SmoothExp(t, target, 16.0f, ImGui::GetIO().DeltaTime);

    ImDrawList* dl = ImGui::GetWindowDrawList();
    ImVec4 offTrack = hovered ? ImVec4(0.18f, 0.21f, 0.28f, 1.0f) : ImVec4(0.13f, 0.16f, 0.22f, 1.0f);
    ImVec4 onTrack  = BlendCol(accent, ImVec4(0.10f, 0.14f, 0.22f, 1.0f), 0.25f);
    ImVec4 trackCol = BlendCol(offTrack, onTrack, t);

    dl->AddRectFilled(p, ImVec2(p.x + w, p.y + h), ColU32(trackCol), r);
    dl->AddRect(p, ImVec2(p.x + w, p.y + h),
                ColU32(BlendCol(ImVec4(1, 1, 1, 0.10f), WithAlpha(accent, 0.55f), t)), r, 0, 1.0f);

    float pad = 3.0f * s;
    float knobR = r - pad;
    float knobX = LerpF(p.x + r, p.x + w - r, t);
    ImVec4 knobCol = BlendCol(ImVec4(0.75f, 0.80f, 0.88f, 1.0f), ImVec4(1.0f, 1.0f, 1.0f, 1.0f), t);
    dl->AddCircleFilled(ImVec2(knobX, p.y + r), knobR, ColU32(knobCol), 20);

    ImGui::PopID();
    return clicked;
}

static bool DrawSegmentedControl(const char* id, const char* const* labels, int count, int* currentIdx, const ImVec4& accent)
{
    bool changed = false;
    float s = g_uiScale;
    float h = 32.0f * s;
    float pad = 3.0f * s;
    float availW = ImGui::GetContentRegionAvail().x;
    float segW = (availW - pad * 2.0f) / (float)count;
    float rounding = 9.0f * s;

    ImVec2 p = ImGui::GetCursorScreenPos();
    ImDrawList* dl = ImGui::GetWindowDrawList();

    // Outer recessed pill bar
    dl->AddRectFilled(p, ImVec2(p.x + availW, p.y + h), ColU32(ImVec4(0.055f, 0.068f, 0.098f, 1.0f)), rounding);
    dl->AddRect(p, ImVec2(p.x + availW, p.y + h), ColU32(ImVec4(1, 1, 1, 0.07f)), rounding, 0, 1.0f);

    ImGui::PushID(id);
    PushFontSized(g_fontSemiBold, 13.0f);
    for (int i = 0; i < count; i++) {
        ImVec2 sMin(p.x + pad + i * segW, p.y + pad);
        ImVec2 sMax(sMin.x + segW, p.y + h - pad);

        ImGui::SetCursorScreenPos(sMin);
        char btnId[32];
        snprintf(btnId, sizeof(btnId), "##seg_%d", i);
        if (ImGui::InvisibleButton(btnId, ImVec2(segW, h - pad * 2.0f))) {
            if (*currentIdx != i) {
                *currentIdx = i;
                changed = true;
            }
        }
        bool active  = (*currentIdx == i);
        bool hovered = ImGui::IsItemHovered();

        if (active) {
            ImVec4 topC = BlendCol(ImVec4(0.11f, 0.14f, 0.20f, 1.0f), accent, 0.24f);
            ImVec4 botC = BlendCol(ImVec4(0.09f, 0.11f, 0.17f, 1.0f), accent, 0.14f);
            DrawRoundedRectVGrad(dl, sMin, sMax, ColU32(topC), ColU32(botC), rounding - 2.0f * s);
            dl->AddRect(sMin, sMax, ColU32Alpha(accent, 0.40f), rounding - 2.0f * s, 0, 1.0f);
        } else if (hovered) {
            dl->AddRectFilled(sMin, sMax, ColU32(ImVec4(1, 1, 1, 0.04f)), rounding - 2.0f * s);
        }

        ImVec2 textSz = ImGui::CalcTextSize(labels[i]);
        ImVec2 textPos(sMin.x + (segW - textSz.x) * 0.5f, sMin.y + ((h - pad * 2.0f) - textSz.y) * 0.5f);
        ImU32 txtCol = active ? ColU32(ImVec4(0.96f, 0.97f, 1.0f, 1.0f))
                              : (hovered ? ColU32(ImVec4(0.80f, 0.85f, 0.93f, 1.0f))
                                         : ColU32(ImVec4(0.55f, 0.61f, 0.71f, 1.0f)));
        dl->AddText(textPos, txtCol, labels[i]);
    }
    ImGui::PopFont();
    ImGui::PopID();

    ImGui::SetCursorScreenPos(ImVec2(p.x, p.y + h));
    ImGui::Dummy(ImVec2(0, 0));
    return changed;
}

static bool DrawToggleChip(const char* label, bool* v, const ImVec4& accent)
{
    float s = g_uiScale;
    PushFontSized(g_fontSemiBold, 12.5f);
    ImVec2 textSz = ImGui::CalcTextSize(label);
    float padX = 12.0f * s;
    float h    = 28.0f * s;
    float w    = textSz.x + padX * 2.0f + (10.0f * s);

    ImVec2 p = ImGui::GetCursorScreenPos();
    char idBuf[64];
    snprintf(idBuf, sizeof(idBuf), "##chip_%s", label);
    ImGui::InvisibleButton(idBuf, ImVec2(w, h));
    bool clicked = ImGui::IsItemClicked();
    bool hovered = ImGui::IsItemHovered();
    if (clicked) *v = !(*v);

    ImDrawList* dl = ImGui::GetWindowDrawList();
    float r = h * 0.5f;
    if (*v) {
        ImVec4 bg = BlendCol(ImVec4(0.08f, 0.10f, 0.15f, 1.0f), accent, hovered ? 0.28f : 0.20f);
        dl->AddRectFilled(p, ImVec2(p.x + w, p.y + h), ColU32(bg), r);
        dl->AddRect(p, ImVec2(p.x + w, p.y + h), ColU32Alpha(accent, 0.50f), r, 0, 1.0f);
        dl->AddCircleFilled(ImVec2(p.x + padX + 2.0f * s, p.y + h * 0.5f), 3.2f * s, ColU32(accent), 12);
    } else {
        dl->AddRectFilled(p, ImVec2(p.x + w, p.y + h),
                          ColU32(hovered ? ImVec4(0.11f, 0.13f, 0.19f, 1.0f) : ImVec4(0.07f, 0.09f, 0.13f, 1.0f)), r);
        dl->AddRect(p, ImVec2(p.x + w, p.y + h), ColU32(ImVec4(1, 1, 1, 0.08f)), r, 0, 1.0f);
        dl->AddCircleFilled(ImVec2(p.x + padX + 2.0f * s, p.y + h * 0.5f), 3.0f * s, ColU32(ImVec4(0.35f, 0.40f, 0.50f, 1.0f)), 12);
    }

    ImU32 txtCol = *v ? ColU32(ImVec4(0.95f, 0.97f, 1.0f, 1.0f)) : ColU32(ImVec4(0.56f, 0.62f, 0.72f, 1.0f));
    dl->AddText(ImVec2(p.x + padX + 10.0f * s, p.y + (h - textSz.y) * 0.5f), txtCol, label);
    ImGui::PopFont();
    return clicked;
}

// ============================================================
//  Option B Soft Tinted Glass KPI Card
// ============================================================
static void DrawGlassKpiCard(const char* titleUpper, const char* heroValue, const char* pillBadge,
                             float progressFraction, const char* footerText, const ImVec4& accent,
                             float width, float height)
{
    const AppPalette pal = GetPalette();
    float s = g_uiScale;
    float rounding = 12.0f * s;
    float padX = 18.0f * s;
    float padY = 16.0f * s;

    ImVec2 pMin = ImGui::GetCursorScreenPos();
    ImVec2 pMax(pMin.x + width, pMin.y + height);
    ImDrawList* dl = ImGui::GetWindowDrawList();

    // Subtle vertical glass tint matching Option B mockup
    ImVec4 topBg = BlendCol(pal.cardBg, accent, 0.13f);
    ImVec4 botBg = BlendCol(pal.cardBg, accent, 0.05f);
    DrawRoundedRectVGrad(dl, pMin, pMax, ColU32(topBg), ColU32(botBg), rounding);

    // Subtle luminous tinted border + faint top sheen
    dl->AddRect(pMin, pMax, ColU32Alpha(accent, 0.24f), rounding, 0, 1.0f);
    dl->AddLine(ImVec2(pMin.x + rounding, pMin.y + 0.5f), ImVec2(pMax.x - rounding, pMin.y + 0.5f),
                ColU32Alpha(BlendCol(accent, ImVec4(1, 1, 1, 1), 0.35f), 0.22f), 1.0f);

    // Clip text safely inside card
    dl->PushClipRect(pMin, pMax, true);

    // Top row: uppercase label + right pill badge
    PushFontSized(g_fontSemiBold, 11.5f);
    dl->AddText(ImVec2(pMin.x + padX, pMin.y + padY), ColU32(pal.textSecondary), titleUpper);
    ImGui::PopFont();

    if (pillBadge && pillBadge[0] != '\0') {
        PushFontSized(g_fontSemiBold, 12.0f);
        ImVec2 bSz = ImGui::CalcTextSize(pillBadge);
        float bPadX = 9.0f * s;
        float bPadY = 3.5f * s;
        ImVec2 bMax(pMax.x - padX, pMin.y + padY - 2.0f * s + bSz.y + bPadY * 2.0f);
        ImVec2 bMin(bMax.x - (bSz.x + bPadX * 2.0f), pMin.y + padY - 2.0f * s);
        ImVec4 badgeBg = BlendCol(ImVec4(0.10f, 0.12f, 0.18f, 0.90f), accent, 0.14f);
        dl->AddRectFilled(bMin, bMax, ColU32(badgeBg), (bMax.y - bMin.y) * 0.5f);
        dl->AddRect(bMin, bMax, ColU32Alpha(accent, 0.24f), (bMax.y - bMin.y) * 0.5f, 0, 1.0f);
        dl->AddText(ImVec2(bMin.x + bPadX, bMin.y + bPadY), ColU32(pal.textPrimary), pillBadge);
        ImGui::PopFont();
    }

    // Middle: Large bold hero metric
    PushFontSized(g_fontBold, 34.0f);
    float heroY = pMin.y + padY + 22.0f * s;
    dl->AddText(ImVec2(pMin.x + padX, heroY), ColU32(pal.textPrimary), heroValue);
    ImGui::PopFont();

    // Smooth thin rounded progress bar
    float barY = pMax.y - padY - 26.0f * s;
    DrawThinProgressBar(dl, ImVec2(pMin.x + padX, barY), width - padX * 2.0f, 6.0f * s, progressFraction, accent);

    // Bottom metadata caption
    PushFontSized(g_fontRegular, 12.5f);
    dl->AddText(ImVec2(pMin.x + padX, pMax.y - padY - 14.0f * s), ColU32(pal.textSecondary), footerText);
    ImGui::PopFont();

    dl->PopClipRect();

    // Advance ImGui cursor cleanly
    ImGui::Dummy(ImVec2(width, height));
}

// ============================================================
//  Option B Custom Smooth Catmull-Rom Area Chart with Crosshair
// ============================================================
static float EvalCatmullRom(float p0, float p1, float p2, float p3, float t)
{
    float t2 = t * t;
    float t3 = t2 * t;
    return 0.5f * ((2.0f * p1) +
                   (-p0 + p2) * t +
                   (2.0f * p0 - 5.0f * p1 + 4.0f * p2 - p3) * t2 +
                   (-p0 + 3.0f * p1 - 3.0f * p2 + p3) * t3);
}

static void DrawSmoothAreaChart(const char* id, const char* title, const char* subtitle, const char* unit,
                                const float* values, int count, const ImVec4& accent,
                                float minVal, float maxVal, bool autoScaleMax, float cardHeight)
{
    if (count < 2) return;

    const AppPalette pal = GetPalette();
    float s = g_uiScale;
    float width    = ImGui::GetContentRegionAvail().x;
    float rounding = 12.0f * s;
    float padX     = 18.0f * s;
    float padTop   = 13.0f * s;
    float padBot   = 12.0f * s;

    float minObs = values[0], maxObs = values[0], sum = 0.0f;
    for (int i = 0; i < count; i++) {
        if (values[i] < minObs) minObs = values[i];
        if (values[i] > maxObs) maxObs = values[i];
        sum += values[i];
    }
    float avgObs  = sum / (float)count;
    float curVal  = values[count - 1];
    float effMax  = maxVal;
    if (autoScaleMax) {
        effMax = MaxF(maxVal, maxObs * 1.25f);
        if (effMax < 0.5f) effMax = 0.5f;
    }
    float range = MaxF(effMax - minVal, 0.001f);

    ImVec2 pMin = ImGui::GetCursorScreenPos();
    ImVec2 pMax(pMin.x + width, pMin.y + cardHeight);
    ImDrawList* dl = ImGui::GetWindowDrawList();

    // Dark glass card container
    ImVec4 cardTop = BlendCol(pal.cardBg, accent, 0.035f);
    ImVec4 cardBot = ImVec4(0.058f, 0.072f, 0.102f, 1.00f);
    DrawRoundedRectVGrad(dl, pMin, pMax, ColU32(cardTop), ColU32(cardBot), rounding);
    dl->AddRect(pMin, pMax, ColU32(pal.borderSubtle), rounding, 0, 1.0f);

    // Header row inside card
    PushFontSized(g_fontSemiBold, 14.0f);
    ImVec2 titleSz = ImGui::CalcTextSize(title);
    dl->AddText(ImVec2(pMin.x + padX, pMin.y + padTop), ColU32(pal.textPrimary), title);
    ImGui::PopFont();

    if (subtitle && subtitle[0] != '\0') {
        PushFontSized(g_fontRegular, 12.5f);
        dl->AddText(ImVec2(pMin.x + padX + titleSz.x + 10.0f * s, pMin.y + padTop + 1.5f * s),
                    ColU32(pal.textMuted), subtitle);
        ImGui::PopFont();
    }

    // Right-aligned inline stats: "Now 24% · Avg 21% · Max 38%"
    char statsBuf[160];
    if (strcmp(unit, "%") == 0) {
        snprintf(statsBuf, sizeof(statsBuf), "Now %.0f%%  \xC2\xB7  Avg %.0f%%  \xC2\xB7  Max %.0f%%", curVal, avgObs, maxObs);
    } else {
        snprintf(statsBuf, sizeof(statsBuf), "Now %.2f %s  \xC2\xB7  Avg %.2f %s  \xC2\xB7  Max %.2f %s",
                 curVal, unit, avgObs, unit, maxObs, unit);
    }
    PushFontSized(g_fontRegular, 12.5f);
    ImVec2 statsSz = ImGui::CalcTextSize(statsBuf);
    dl->AddText(ImVec2(pMax.x - padX - statsSz.x, pMin.y + padTop + 1.0f * s), ColU32(pal.textSecondary), statsBuf);
    ImGui::PopFont();

    // Inner chart plotting bounds
    float headerH = 34.0f * s;
    ImVec2 gMin(pMin.x + padX, pMin.y + padTop + headerH);
    ImVec2 gMax(pMax.x - padX, pMax.y - padBot);
    float gW = MaxF(gMax.x - gMin.x, 10.0f);
    float gH = MaxF(gMax.y - gMin.y, 10.0f);

    // Subtle horizontal gridlines (25%, 50%, 75%) + baseline
    ImU32 gridCol = ColU32(ImVec4(1.0f, 1.0f, 1.0f, 0.045f));
    for (int g = 1; g <= 3; g++) {
        float gy = gMin.y + gH * (0.25f * g);
        dl->AddLine(ImVec2(gMin.x, gy), ImVec2(gMax.x, gy), gridCol, 1.0f);
    }
    dl->AddLine(ImVec2(gMin.x, gMax.y), ImVec2(gMax.x, gMax.y), ColU32(ImVec4(1, 1, 1, 0.06f)), 1.0f);

    // Build smooth Catmull-Rom subdivided polyline points
    const int subDiv = 4;
    std::vector<ImVec2> pts;
    pts.reserve((count - 1) * subDiv + 1);

    for (int i = 0; i < count - 1; i++) {
        float v0 = values[i > 0 ? i - 1 : 0];
        float v1 = values[i];
        float v2 = values[i + 1];
        float v3 = values[i + 2 < count ? i + 2 : count - 1];

        for (int k = 0; k < subDiv; k++) {
            float t  = (float)k / (float)subDiv;
            float fi = (float)i + t;
            float x  = gMin.x + (fi / (float)(count - 1)) * gW;
            float sv = ClampF(EvalCatmullRom(v0, v1, v2, v3, t), minVal, effMax);
            float ny = (sv - minVal) / range;
            float y  = gMax.y - ny * (gH - 4.0f * s) - 2.0f * s;
            pts.push_back(ImVec2(x, y));
        }
    }
    // Final point
    {
        float ny = ClampF((values[count - 1] - minVal) / range, 0.0f, 1.0f);
        float y  = gMax.y - ny * (gH - 4.0f * s) - 2.0f * s;
        pts.push_back(ImVec2(gMax.x, y));
    }

    // Clip chart area cleanly
    dl->PushClipRect(ImVec2(gMin.x - 1.0f, gMin.y - 4.0f), ImVec2(gMax.x + 1.0f, gMax.y + 1.0f), true);

    // Hardware-accelerated vertical alpha-gradient filled area under curve
    if (pts.size() >= 2) {
        ImVec2 uv = ImGui::GetFontTexUvWhitePixel();
        ImU32 colTopFill = ColU32Alpha(accent, 0.28f);
        ImU32 colBotFill = ColU32Alpha(accent, 0.00f);
        int numQuads = (int)pts.size() - 1;
        dl->PrimReserve(numQuads * 6, numQuads * 4);
        for (int i = 0; i < numQuads; i++) {
            ImDrawIdx baseIdx = (ImDrawIdx)dl->_VtxCurrentIdx;
            dl->PrimWriteVtx(pts[i],                        uv, colTopFill);
            dl->PrimWriteVtx(pts[i + 1],                    uv, colTopFill);
            dl->PrimWriteVtx(ImVec2(pts[i + 1].x, gMax.y),  uv, colBotFill);
            dl->PrimWriteVtx(ImVec2(pts[i].x,     gMax.y),  uv, colBotFill);
            dl->PrimWriteIdx(baseIdx + 0); dl->PrimWriteIdx(baseIdx + 1); dl->PrimWriteIdx(baseIdx + 2);
            dl->PrimWriteIdx(baseIdx + 0); dl->PrimWriteIdx(baseIdx + 2); dl->PrimWriteIdx(baseIdx + 3);
        }

        // Soft outer glow stroke + crisp smooth curve
        dl->AddPolyline(pts.data(), (int)pts.size(), ColU32Alpha(accent, 0.22f), ImDrawFlags_None, 5.5f * s);
        dl->AddPolyline(pts.data(), (int)pts.size(), ColU32(BlendCol(accent, ImVec4(1, 1, 1, 1), 0.14f)), ImDrawFlags_None, 2.0f * s);
    }

    dl->PopClipRect();

    // Interactive invisible hit box over the chart area for hover crosshair + glass tooltip
    ImGui::SetCursorScreenPos(gMin);
    ImGui::InvisibleButton(id, ImVec2(gW, gH));

    if (ImGui::IsItemHovered()) {
        ImVec2 mp = ImGui::GetMousePos();
        float ratio = ClampF((mp.x - gMin.x) / gW, 0.0f, 1.0f);
        int idx = (int)roundf(ratio * (float)(count - 1));
        if (idx < 0) idx = 0;
        if (idx >= count) idx = count - 1;

        float hx = gMin.x + ((float)idx / (float)(count - 1)) * gW;
        float hv = values[idx];
        float ny = ClampF((hv - minVal) / range, 0.0f, 1.0f);
        float hy = gMax.y - ny * (gH - 4.0f * s) - 2.0f * s;

        // Vertical dashed crosshair
        float dashStep = 6.0f * s;
        for (float dy = gMin.y; dy < gMax.y; dy += dashStep) {
            float yEnd = MinF(dy + dashStep * 0.55f, gMax.y);
            dl->AddLine(ImVec2(hx, dy), ImVec2(hx, yEnd), ColU32Alpha(accent, 0.45f), 1.0f);
        }

        // Glowing node on the curve
        dl->AddCircleFilled(ImVec2(hx, hy), 6.5f * s, ColU32Alpha(accent, 0.28f), 18);
        dl->AddCircleFilled(ImVec2(hx, hy), 3.6f * s, ColU32(BlendCol(accent, ImVec4(1, 1, 1, 1), 0.25f)), 18);
        dl->AddCircle(ImVec2(hx, hy), 3.6f * s, ColU32(ImVec4(1, 1, 1, 0.85f)), 18, 1.2f);

        // Floating sleek glass tooltip card anchored cleanly near the crosshair
        float secsAgo = (float)(count - 1 - idx) * g_updateInterval;
        char timeBuf[48];
        if (idx == count - 1) snprintf(timeBuf, sizeof(timeBuf), "Now");
        else if (fabsf(secsAgo - roundf(secsAgo)) < 0.05f) snprintf(timeBuf, sizeof(timeBuf), "-%.0fs", secsAgo);
        else snprintf(timeBuf, sizeof(timeBuf), "-%.1fs", secsAgo);

        char valBuf[64];
        if (strcmp(unit, "%") == 0) snprintf(valBuf, sizeof(valBuf), "%.1f%%", hv);
        else snprintf(valBuf, sizeof(valBuf), "%.2f %s", hv, unit);

        PushFontSized(g_fontRegular, 11.5f);
        ImVec2 tSz = ImGui::CalcTextSize(timeBuf);
        ImGui::PopFont();
        PushFontSized(g_fontBold, 14.5f);
        ImVec2 vSz = ImGui::CalcTextSize(valBuf);
        ImGui::PopFont();

        float tipPadX = 11.0f * s;
        float tipPadY = 7.0f * s;
        float tipW = MaxF(tSz.x, vSz.x) + tipPadX * 2.0f;
        float tipH = tSz.y + vSz.y + tipPadY * 2.0f + 2.0f * s;

        float tipX = hx + 12.0f * s;
        if (tipX + tipW > gMax.x) tipX = hx - tipW - 12.0f * s;
        float tipY = hy - tipH - 8.0f * s;
        if (tipY < pMin.y + 6.0f * s) tipY = hy + 12.0f * s;

        ImVec2 tipMin(tipX, tipY);
        ImVec2 tipMax(tipX + tipW, tipY + tipH);
        dl->AddRectFilled(tipMin, tipMax, ColU32(ImVec4(0.08f, 0.10f, 0.15f, 0.96f)), 8.0f * s);
        dl->AddRect(tipMin, tipMax, ColU32Alpha(accent, 0.40f), 8.0f * s, 0, 1.0f);

        PushFontSized(g_fontRegular, 11.5f);
        dl->AddText(ImVec2(tipMin.x + tipPadX, tipMin.y + tipPadY), ColU32(pal.textSecondary), timeBuf);
        ImGui::PopFont();
        PushFontSized(g_fontBold, 14.5f);
        dl->AddText(ImVec2(tipMin.x + tipPadX, tipMin.y + tipPadY + tSz.y + 2.0f * s), ColU32(pal.textPrimary), valBuf);
        ImGui::PopFont();
    } else if (!pts.empty()) {
        // Subtle live pulse dot at the right-most latest point
        ImVec2 lastPt = pts.back();
        dl->AddCircleFilled(lastPt, 5.0f * s, ColU32Alpha(accent, 0.25f), 16);
        dl->AddCircleFilled(lastPt, 2.6f * s, ColU32(BlendCol(accent, ImVec4(1, 1, 1, 1), 0.30f)), 16);
    }

    ImGui::SetCursorScreenPos(ImVec2(pMin.x, pMax.y));
    ImGui::Dummy(ImVec2(0, 0));
}

// Compact smooth mini sparkline for Per-Core cards
static void DrawMiniSparkline(ImDrawList* dl, const ImVec2& pMin, const ImVec2& pMax,
                              const float* values, int count, const ImVec4& accent)
{
    if (count < 2) return;
    float w = MaxF(pMax.x - pMin.x, 4.0f);
    float h = MaxF(pMax.y - pMin.y, 4.0f);

    std::vector<ImVec2> pts(count);
    for (int i = 0; i < count; i++) {
        float x  = pMin.x + ((float)i / (float)(count - 1)) * w;
        float ny = ClampF(values[i] / 100.0f, 0.0f, 1.0f);
        float y  = pMax.y - ny * (h - 2.0f) - 1.0f;
        pts[i] = ImVec2(x, y);
    }

    dl->PushClipRect(pMin, pMax, true);
    ImVec2 uv = ImGui::GetFontTexUvWhitePixel();
    ImU32 cTop = ColU32Alpha(accent, 0.22f);
    ImU32 cBot = ColU32Alpha(accent, 0.00f);
    int numQuads = count - 1;
    dl->PrimReserve(numQuads * 6, numQuads * 4);
    for (int i = 0; i < numQuads; i++) {
        ImDrawIdx baseIdx = (ImDrawIdx)dl->_VtxCurrentIdx;
        dl->PrimWriteVtx(pts[i],                       uv, cTop);
        dl->PrimWriteVtx(pts[i + 1],                   uv, cTop);
        dl->PrimWriteVtx(ImVec2(pts[i + 1].x, pMax.y), uv, cBot);
        dl->PrimWriteVtx(ImVec2(pts[i].x,     pMax.y), uv, cBot);
        dl->PrimWriteIdx(baseIdx + 0); dl->PrimWriteIdx(baseIdx + 1); dl->PrimWriteIdx(baseIdx + 2);
        dl->PrimWriteIdx(baseIdx + 0); dl->PrimWriteIdx(baseIdx + 2); dl->PrimWriteIdx(baseIdx + 3);
    }
    dl->AddPolyline(pts.data(), count, ColU32(accent), ImDrawFlags_None, 1.5f * g_uiScale);
    dl->PopClipRect();
}

// ============================================================
//  Shared OSD Content Renderer (Used by both Live OSD & Preview)
// ============================================================
struct OsdEntry {
    ImVec4      dotCol;
    const char* label;
    std::string value;
};

static std::vector<OsdEntry> CollectOrderedOsdEntries()
{
    const AppPalette pal = GetPalette();
    std::vector<OsdEntry> out;
    char valBuf[96];

    for (int i = 0; i < OSD_METRIC_COUNT; i++) {
        switch (g_osdMetricOrder[i]) {
        case OSD_METRIC_FPS:
            if (g_overlayShowFps) {
                float fpsVal = (g_fps > 0.0f) ? g_fps : 60.0f;
                float ftVal  = (g_frameTimeMs > 0.0f) ? g_frameTimeMs : 16.6f;
                if (g_osdLayout == OSD_LAYOUT_HORIZONTAL)
                    snprintf(valBuf, sizeof(valBuf), "%.0f", fpsVal);
                else
                    snprintf(valBuf, sizeof(valBuf), "%.0f  (%.1f ms)", fpsVal, ftVal);
                out.push_back({ ImVec4(0.98f, 0.80f, 0.24f, 1.0f), "FPS", valBuf });
            }
            break;

        case OSD_METRIC_CPU:
            if (g_overlayShowCpuLoad || g_overlayShowCpuTemp) {
                float cpuVal = !g_cpuHistory.empty() ? g_smooth.cpuPct : 0.0f;
                char tempStr[24];
                FormatTempBadge(g_cpuTemp, tempStr, sizeof(tempStr));
                if (g_overlayShowCpuLoad && g_overlayShowCpuTemp && g_cpuTemp > 0.0f)
                    snprintf(valBuf, sizeof(valBuf), "%.0f%%  \xC2\xB7  %s", cpuVal, tempStr);
                else if (g_overlayShowCpuLoad)
                    snprintf(valBuf, sizeof(valBuf), "%.0f%%", cpuVal);
                else
                    snprintf(valBuf, sizeof(valBuf), "%s", g_cpuTemp > 0.0f ? tempStr : "--");
                out.push_back({ pal.accentPrimary, "CPU", valBuf });
            }
            break;

        case OSD_METRIC_GPU:
            if (g_overlayShowGpuLoad || g_overlayShowGpuTemp) {
                float gpuVal = !g_gpuHistory.empty() ? g_smooth.gpuPct : 0.0f;
                char tempStr[24];
                FormatTempBadge(g_gpuTemp, tempStr, sizeof(tempStr));
                if (g_overlayShowGpuLoad && g_overlayShowGpuTemp && g_gpuTemp > 0.0f)
                    snprintf(valBuf, sizeof(valBuf), "%.0f%%  \xC2\xB7  %s", gpuVal, tempStr);
                else if (g_overlayShowGpuLoad)
                    snprintf(valBuf, sizeof(valBuf), "%.0f%%", gpuVal);
                else
                    snprintf(valBuf, sizeof(valBuf), "%s", g_gpuTemp > 0.0f ? tempStr : "--");
                out.push_back({ pal.accentGpu, "GPU", valBuf });
            }
            break;

        case OSD_METRIC_RAM:
            if (g_overlayShowRam) {
                float ramVal = !g_ramHistory.empty() ? g_smooth.ramPct : 0.0f;
                snprintf(valBuf, sizeof(valBuf), "%.0f%%", ramVal);
                out.push_back({ pal.accentRam, "RAM", valBuf });
            }
            break;

        case OSD_METRIC_VRAM:
            if (g_overlayShowVram && g_gpuVramTotal > 0) {
                float vramGB    = (float)g_gpuVramUsed  / (1024.0f * 1024.0f * 1024.0f);
                float vramTotGB = (float)g_gpuVramTotal / (1024.0f * 1024.0f * 1024.0f);
                if (g_osdLayout == OSD_LAYOUT_HORIZONTAL)
                    snprintf(valBuf, sizeof(valBuf), "%.1f GB", vramGB);
                else
                    snprintf(valBuf, sizeof(valBuf), "%.1f / %.0f GB", vramGB, vramTotGB);
                out.push_back({ pal.accentDown, "VRAM", valBuf });
            }
            break;
        }
    }
    return out;
}

static void RenderOsdMetricsList(ImDrawList* dl, const ImVec2& boxMin, const ImVec2& boxMax,
                                 float fontScale, float opacity, bool isPreview)
{
    const AppPalette pal = GetPalette();
    float dpi = isPreview ? 1.0f : g_dpiScale;
    float r = (g_osdLayout == OSD_LAYOUT_HORIZONTAL ? 13.0f : 11.0f) * dpi;

    // Sleek dark tinted glass surface
    ImVec4 bgTop = BlendCol(ImVec4(0.052f, 0.064f, 0.094f, ClampF(opacity, 0.30f, 0.96f)), pal.accentPrimary, 0.06f);
    ImVec4 bgBot = ImVec4(0.036f, 0.044f, 0.066f, ClampF(opacity, 0.30f, 0.96f));
    DrawRoundedRectVGrad(dl, boxMin, boxMax, ColU32(bgTop), ColU32(bgBot), r);
    dl->AddRect(boxMin, boxMax, ColU32Alpha(pal.accentPrimary, 0.30f), r, 0, 1.0f);
    // Subtle top sheen
    dl->AddLine(ImVec2(boxMin.x + r, boxMin.y + 0.5f), ImVec2(boxMax.x - r, boxMin.y + 0.5f),
                ColU32Alpha(ImVec4(1, 1, 1, 1), 0.14f), 1.0f);

    std::vector<OsdEntry> entries = CollectOrderedOsdEntries();
    if (entries.empty()) return;

    ImFont* osdFont = (g_osdFontIdx >= 0 && g_osdFontIdx < 5 && g_osdFonts[g_osdFontIdx])
                      ? g_osdFonts[g_osdFontIdx] : g_fontSemiBold;

    float baseFont = 13.5f * fontScale * dpi;
    if (isPreview && g_uiScale > 0.1f) {
        baseFont = baseFont / g_uiScale;
    }

    dl->PushClipRect(boxMin, boxMax, true);
    PushFontSized(osdFont, baseFont);
    float lineH = ImGui::GetTextLineHeight();

    if (g_osdLayout == OSD_LAYOUT_HORIZONTAL) {
        float padX  = 14.0f * dpi;
        float boxH  = boxMax.y - boxMin.y;
        float innerW = (boxMax.x - boxMin.x) - padX * 2.0f;
        float cellW  = innerW / (float)entries.size();
        float textY  = boxMin.y + (boxH - lineH) * 0.5f;
        float dotY   = boxMin.y + boxH * 0.5f;

        for (size_t i = 0; i < entries.size(); i++) {
            const auto& e = entries[i];
            float cx = boxMin.x + padX + (float)i * cellW;

            if (i > 0) {
                dl->AddLine(ImVec2(cx - 5.0f * dpi, boxMin.y + 9.0f * dpi),
                            ImVec2(cx - 5.0f * dpi, boxMax.y - 9.0f * dpi),
                            ColU32(ImVec4(1, 1, 1, 0.09f)), 1.0f);
            }

            float dotR = 3.0f * dpi;
            dl->AddCircleFilled(ImVec2(cx + dotR + 2.0f * dpi, dotY), dotR, ColU32(e.dotCol), 14);

            float lblX = cx + dotR * 2.0f + 8.0f * dpi;
            dl->AddText(ImVec2(lblX, textY), ColU32(pal.textSecondary), e.label);
            ImVec2 lblSz = ImGui::CalcTextSize(e.label);
            dl->AddText(ImVec2(lblX + lblSz.x + 7.0f * dpi, textY), ColU32(pal.textPrimary), e.value.c_str());
        }
    } else {
        float padX  = 14.0f * dpi;
        float padY  = 10.0f * dpi;
        float boxH  = boxMax.y - boxMin.y;
        float availH = MaxF(boxH - padY * 2.0f, lineH);
        float rowH   = availH / (float)entries.size();

        // Subtle vertical accent bar along left edge
        dl->AddRectFilled(ImVec2(boxMin.x + 2.0f * dpi, boxMin.y + 10.0f * dpi),
                          ImVec2(boxMin.x + 4.2f * dpi, boxMax.y - 10.0f * dpi),
                          ColU32Alpha(pal.accentPrimary, 0.55f), 2.0f * dpi);

        for (size_t i = 0; i < entries.size(); i++) {
            const auto& e = entries[i];
            float rowTop = boxMin.y + padY + (float)i * rowH;
            float textY  = rowTop + (rowH - lineH) * 0.5f;
            float dotY   = rowTop + rowH * 0.5f;

            if (i > 0) {
                dl->AddLine(ImVec2(boxMin.x + padX, rowTop), ImVec2(boxMax.x - padX, rowTop),
                            ColU32(ImVec4(1, 1, 1, 0.045f)), 1.0f);
            }

            float dotR = 3.1f * dpi;
            dl->AddCircleFilled(ImVec2(boxMin.x + padX + dotR, dotY), dotR, ColU32(e.dotCol), 14);
            dl->AddText(ImVec2(boxMin.x + padX + dotR * 2.0f + 8.0f * dpi, textY), ColU32(pal.textSecondary), e.label);

            ImVec2 valSz = ImGui::CalcTextSize(e.value.c_str());
            dl->AddText(ImVec2(boxMax.x - padX - valSz.x, textY), ColU32(pal.textPrimary), e.value.c_str());
        }
    }

    ImGui::PopFont();
    dl->PopClipRect();
}

// ============================================================
//  ImGui Style Setup
// ============================================================
static void SetupBaseStyle()
{
    g_baseStyle = ImGui::GetStyle();
    g_baseStyle.WindowPadding      = ImVec2(0.0f, 0.0f);
    g_baseStyle.FramePadding       = ImVec2(12.0f, 7.0f);
    g_baseStyle.ItemSpacing        = ImVec2(12.0f, 10.0f);
    g_baseStyle.ItemInnerSpacing   = ImVec2(8.0f, 6.0f);
    g_baseStyle.ScrollbarSize      = 8.0f;
    g_baseStyle.ScrollbarRounding  = 8.0f;
    g_baseStyle.FrameRounding      = 8.0f;
    g_baseStyle.GrabRounding       = 8.0f;
    g_baseStyle.WindowRounding     = 0.0f;
    g_baseStyle.ChildRounding      = 12.0f;
    g_baseStyle.PopupRounding      = 10.0f;
    g_baseStyle.WindowBorderSize   = 0.0f;
    g_baseStyle.ChildBorderSize    = 1.0f;
    g_baseStyle.PopupBorderSize    = 1.0f;
    g_baseStyle.GrabMinSize        = 14.0f;
    g_baseStyleInit = true;
}

// ============================================================
//  Top Header Bar (Logo | Centered Pill Nav | OSD Toggle)
// ============================================================
static void RenderTopHeaderBar(float winW, float headerH)
{
    const AppPalette pal = GetPalette();
    float s = g_uiScale;
    float marginX = 24.0f * s;

    ImDrawList* dl = ImGui::GetWindowDrawList();
    ImVec2 hMin(0.0f, 0.0f);
    ImVec2 hMax(winW, headerH);

    // Subtle top ambient theme glow across the canvas top
    ImU32 glowTop = ColU32Alpha(pal.accentPrimary, 0.085f);
    ImU32 glowBot = ColU32Alpha(pal.accentPrimary, 0.00f);
    dl->AddRectFilledMultiColor(hMin, ImVec2(winW, headerH * 1.9f), glowTop, glowTop, glowBot, glowBot);

    // Subtle divider line beneath header
    dl->AddLine(ImVec2(marginX, headerH - 1.0f), ImVec2(winW - marginX, headerH - 1.0f),
                ColU32(ImVec4(1, 1, 1, 0.05f)), 1.0f);

    // --- LEFT: Logo + "System Monitor" ---
    float leftX = marginX;
    float midY  = headerH * 0.5f;
    if (g_themeLogoSRV[g_currentTheme]) {
        float logoSz = 26.0f * s;
        dl->AddImage((ImTextureID)g_themeLogoSRV[g_currentTheme],
                     ImVec2(leftX, midY - logoSz * 0.5f),
                     ImVec2(leftX + logoSz, midY + logoSz * 0.5f));
        leftX += logoSz + 10.0f * s;
    }
    PushFontSized(g_fontSemiBold, 17.0f);
    ImVec2 brandSz = ImGui::CalcTextSize("System Monitor");
    dl->AddText(ImVec2(leftX, midY - brandSz.y * 0.5f), ColU32(pal.textPrimary), "System Monitor");
    ImGui::PopFont();

    // --- RIGHT: OSD Toggle Switch + "OSD" + Shortcut Keycap Pill ---
    PushFontSized(g_fontRegular, 12.0f);
    ImVec2 hkSz = ImGui::CalcTextSize(g_hotkeyText.c_str());
    ImGui::PopFont();
    PushFontSized(g_fontSemiBold, 13.0f);
    ImVec2 osdLblSz = ImGui::CalcTextSize("OSD");
    ImGui::PopFont();

    float hkPadX   = 9.0f * s;
    float hkH      = 24.0f * s;
    float hkW      = hkSz.x + hkPadX * 2.0f;
    float toggleW  = 38.0f * s;
    float toggleH  = 21.0f * s;
    float rightGap = 10.0f * s;

    float hkX      = winW - marginX - hkW;
    float osdLblX  = hkX - rightGap - osdLblSz.x;
    float toggleX  = osdLblX - (8.0f * s) - toggleW;

    // Shortcut keycap pill
    ImVec2 hkMin(hkX, midY - hkH * 0.5f);
    ImVec2 hkMax(hkX + hkW, midY + hkH * 0.5f);
    dl->AddRectFilled(hkMin, hkMax, ColU32(ImVec4(0.08f, 0.10f, 0.14f, 0.90f)), 7.0f * s);
    dl->AddRect(hkMin, hkMax, ColU32(ImVec4(1, 1, 1, 0.10f)), 7.0f * s, 0, 1.0f);
    PushFontSized(g_fontRegular, 12.0f);
    dl->AddText(ImVec2(hkMin.x + hkPadX, midY - hkSz.y * 0.5f), ColU32(pal.textSecondary), g_hotkeyText.c_str());
    ImGui::PopFont();

    PushFontSized(g_fontSemiBold, 13.0f);
    dl->AddText(ImVec2(osdLblX, midY - osdLblSz.y * 0.5f), ColU32(pal.textSecondary), "OSD");
    ImGui::PopFont();

    ImGui::SetCursorScreenPos(ImVec2(toggleX, midY - toggleH * 0.5f));
    bool osdState = g_overlayMode;
    if (DrawToggleSwitch("HeaderOSDToggle", &osdState, pal.accentPrimary)) {
        ToggleOverlayMode(osdState);
    }
    if (ImGui::IsItemHovered()) {
        ImGui::SetTooltip("Switch to floating click-through Desktop OSD (%s)\nDouble-click the system tray icon to reopen the dashboard.", g_hotkeyText.c_str());
    }

    // --- CENTER: Frosted Rounded Pill Navigation Bar ---
    const char* tabLabels[] = { "Overview", "CPU Cores", "Network", "Storage", "Processes", "Settings" };
    const int   tabCount    = 6;

    PushFontSized(g_fontSemiBold, 13.5f);
    float pillPadX   = 15.0f * s;
    float pillInnerH = 30.0f * s;
    float barPad     = 4.0f * s;
    float tabGap     = 2.0f * s;

    float tabWidths[6];
    float totalTabsW = 0.0f;
    for (int i = 0; i < tabCount; i++) {
        tabWidths[i] = ImGui::CalcTextSize(tabLabels[i]).x + pillPadX * 2.0f;
        totalTabsW  += tabWidths[i];
        if (i + 1 < tabCount) totalTabsW += tabGap;
    }

    float barW = totalTabsW + barPad * 2.0f;
    float barH = pillInnerH + barPad * 2.0f;

    // Keep centered unless window is narrow, then clamp gracefully between brand and OSD controls
    float minCenterX = leftX + brandSz.x + 20.0f * s;
    float maxCenterX = toggleX - 20.0f * s - barW;
    float barX = (winW - barW) * 0.5f;
    if (maxCenterX > minCenterX) {
        barX = ClampF(barX, minCenterX, maxCenterX);
    } else {
        barX = minCenterX;
    }
    float barY = midY - barH * 0.5f;

    // Outer frosted pill bar
    dl->AddRectFilled(ImVec2(barX, barY), ImVec2(barX + barW, barY + barH), ColU32(pal.pillBarBg), barH * 0.5f);
    dl->AddRect(ImVec2(barX, barY), ImVec2(barX + barW, barY + barH), ColU32(ImVec4(1, 1, 1, 0.085f)), barH * 0.5f, 0, 1.0f);

    // Compute tab rects and smooth sliding active pill position
    float tabX[6];
    float curX = barX + barPad;
    for (int i = 0; i < tabCount; i++) {
        tabX[i] = curX;
        curX += tabWidths[i] + tabGap;
    }

    float targetPillX = tabX[g_activeTab];
    float targetPillW = tabWidths[g_activeTab];
    if (!g_smooth.navPillInit) {
        g_smooth.navPillX    = targetPillX;
        g_smooth.navPillW    = targetPillW;
        g_smooth.navPillInit = true;
    } else {
        float dt = ImGui::GetIO().DeltaTime;
        g_smooth.navPillX = SmoothExp(g_smooth.navPillX, targetPillX, 16.0f, dt);
        g_smooth.navPillW = SmoothExp(g_smooth.navPillW, targetPillW, 16.0f, dt);
    }

    // Active animated glowing pill background
    ImVec2 aMin(g_smooth.navPillX, barY + barPad);
    ImVec2 aMax(g_smooth.navPillX + g_smooth.navPillW, barY + barPad + pillInnerH);
    ImVec4 activeTop = BlendCol(ImVec4(0.12f, 0.15f, 0.22f, 1.0f), pal.accentPrimary, 0.30f);
    ImVec4 activeBot = BlendCol(ImVec4(0.10f, 0.13f, 0.20f, 1.0f), pal.accentPrimary, 0.18f);
    DrawRoundedRectVGrad(dl, aMin, aMax, ColU32(activeTop), ColU32(activeBot), pillInnerH * 0.5f);
    dl->AddRect(aMin, aMax, ColU32Alpha(pal.accentPrimary, 0.45f), pillInnerH * 0.5f, 0, 1.0f);

    // Interactive tab buttons
    for (int i = 0; i < tabCount; i++) {
        ImVec2 tMin(tabX[i], barY + barPad);
        ImVec2 tMax(tabX[i] + tabWidths[i], barY + barPad + pillInnerH);
        ImGui::SetCursorScreenPos(tMin);
        char btnId[32];
        snprintf(btnId, sizeof(btnId), "##nav_%d", i);
        if (ImGui::InvisibleButton(btnId, ImVec2(tabWidths[i], pillInnerH))) {
            g_activeTab = i;
        }
        bool hovered = ImGui::IsItemHovered();
        bool active  = (g_activeTab == i);

        if (hovered && !active) {
            dl->AddRectFilled(tMin, tMax, ColU32(ImVec4(1, 1, 1, 0.045f)), pillInnerH * 0.5f);
        }

        ImVec2 lblSz = ImGui::CalcTextSize(tabLabels[i]);
        ImU32 txtCol = active ? ColU32(pal.textPrimary)
                              : (hovered ? ColU32(ImVec4(0.84f, 0.88f, 0.95f, 1.0f)) : ColU32(pal.textSecondary));
        dl->AddText(ImVec2(tMin.x + (tabWidths[i] - lblSz.x) * 0.5f, tMin.y + (pillInnerH - lblSz.y) * 0.5f),
                    txtCol, tabLabels[i]);
    }
    ImGui::PopFont();
}

// ============================================================
//  Tab Views (Option B Minimalist Glass)
// ============================================================
static void RenderOverviewTab()
{
    const AppPalette pal = GetPalette();
    float s = g_uiScale;
    float gap = 16.0f * s;
    float availW = ImGui::GetContentRegionAvail().x;
    float cardW  = (availW - gap * 2.0f) / 3.0f;
    float cardH  = 136.0f * s;

    // 3 Top Soft-Tinted Glass KPI Cards
    char cpuHero[32], cpuBadge[32], cpuFoot[192];
    snprintf(cpuHero,  sizeof(cpuHero),  "%.0f%%", g_smooth.cpuPct);
    FormatTempBadge(g_cpuTemp, cpuBadge, sizeof(cpuBadge));
    snprintf(cpuFoot,  sizeof(cpuFoot),  "%s  \xC2\xB7  %d Threads", g_cpuName.c_str(), g_numCores);

    MemInfo mem = GetMemInfo();
    char ramHero[32], ramBadge[48], ramFoot[96];
    snprintf(ramHero,  sizeof(ramHero),  "%.0f%%", g_smooth.ramPct);
    snprintf(ramBadge, sizeof(ramBadge), "%.1f / %.0f GB", mem.usedGB, mem.totalGB);
    snprintf(ramFoot,  sizeof(ramFoot),  "Pagefile %.1f / %.1f GB", mem.pageUsedGB, mem.pageTotalGB);

    char gpuHero[32], gpuBadge[32], gpuFoot[192];
    snprintf(gpuHero,  sizeof(gpuHero),  "%.0f%%", g_smooth.gpuPct);
    FormatTempBadge(g_gpuTemp, gpuBadge, sizeof(gpuBadge));
    const char* gpuLabel = g_gpuName.empty() ? "Discrete Graphics" : g_gpuName.c_str();
    if (g_gpuVramTotal > 0) {
        double vUsed = (double)g_gpuVramUsed  / (1024.0 * 1024.0 * 1024.0);
        double vTot  = (double)g_gpuVramTotal / (1024.0 * 1024.0 * 1024.0);
        snprintf(gpuFoot, sizeof(gpuFoot), "%s  \xC2\xB7  %.1f/%.0f GB VRAM  \xC2\xB7  %.0f FPS", gpuLabel, vUsed, vTot, g_fps);
    } else {
        snprintf(gpuFoot, sizeof(gpuFoot), "%s  \xC2\xB7  %.0f FPS", gpuLabel, g_fps);
    }

    ImVec2 rowStart = ImGui::GetCursorScreenPos();
    DrawGlassKpiCard("CPU UTILIZATION", cpuHero, cpuBadge, g_smooth.cpuPct / 100.0f, cpuFoot, pal.accentPrimary, cardW, cardH);

    ImGui::SetCursorScreenPos(ImVec2(rowStart.x + cardW + gap, rowStart.y));
    DrawGlassKpiCard("MEMORY", ramHero, ramBadge, g_smooth.ramPct / 100.0f, ramFoot, pal.accentRam, cardW, cardH);

    ImGui::SetCursorScreenPos(ImVec2(rowStart.x + (cardW + gap) * 2.0f, rowStart.y));
    DrawGlassKpiCard("GPU ENGINE", gpuHero, gpuBadge, g_smooth.gpuPct / 100.0f, gpuFoot, pal.accentGpu, cardW, cardH);

    ImGui::SetCursorScreenPos(ImVec2(rowStart.x, rowStart.y + cardH + gap));

    // Calculate responsive chart height so all 3 charts fit cleanly on standard 1080p/1440p screens
    float remH = ImGui::GetContentRegionAvail().y;
    float chartH = ClampF((remH - gap * 2.0f - 8.0f * s) / 3.0f, 128.0f * s, 210.0f * s);

    DrawSmoothAreaChart("##chart_cpu", "CPU Load", "Real-time activity", "%",
                        g_cpuHistory.data(), (int)g_cpuHistory.size(), pal.accentPrimary, 0.0f, 100.0f, false, chartH);
    ImGui::Dummy(ImVec2(0, gap));

    DrawSmoothAreaChart("##chart_ram", "RAM Load", "Physical memory committed", "%",
                        g_ramHistory.data(), (int)g_ramHistory.size(), pal.accentRam, 0.0f, 100.0f, false, chartH);
    ImGui::Dummy(ImVec2(0, gap));

    DrawSmoothAreaChart("##chart_gpu", "GPU Load", g_gpuCounters.empty() ? "3D engine counters unavailable" : "3D engine utilization", "%",
                        g_gpuHistory.data(), (int)g_gpuHistory.size(), pal.accentGpu, 0.0f, 100.0f, false, chartH);
}

static void RenderCoresTab()
{
    const AppPalette pal = GetPalette();
    float s = g_uiScale;
    float availW = ImGui::GetContentRegionAvail().x;
    float gap = 12.0f * s;

    // Compact summary strip
    float stripH = 54.0f * s;
    ImVec2 sMin = ImGui::GetCursorScreenPos();
    ImVec2 sMax(sMin.x + availW, sMin.y + stripH);
    ImDrawList* dl = ImGui::GetWindowDrawList();
    DrawRoundedRectVGrad(dl, sMin, sMax,
                         ColU32(BlendCol(pal.cardBg, pal.accentPrimary, 0.08f)),
                         ColU32(pal.cardBg), 12.0f * s);
    dl->AddRect(sMin, sMax, ColU32Alpha(pal.accentPrimary, 0.22f), 12.0f * s, 0, 1.0f);

    float peakCore = 0.0f;
    int   peakIdx  = 0;
    for (int i = 0; i < (int)g_coreUsage.size(); i++) {
        if (g_coreUsage[i] > peakCore) { peakCore = g_coreUsage[i]; peakIdx = i; }
    }

    PushFontSized(g_fontSemiBold, 15.0f);
    dl->AddText(ImVec2(sMin.x + 18.0f * s, sMin.y + 10.0f * s), ColU32(pal.textPrimary), g_cpuName.c_str());
    ImGui::PopFont();
    PushFontSized(g_fontRegular, 12.5f);
    char sub[128];
    snprintf(sub, sizeof(sub), "%d Logical Processors  \xC2\xB7  Aggregate %.0f%%  \xC2\xB7  Peak Core #%02d (%.0f%%)",
             g_numCores, g_smooth.cpuPct, peakIdx, peakCore);
    dl->AddText(ImVec2(sMin.x + 18.0f * s, sMin.y + 30.0f * s), ColU32(pal.textSecondary), sub);
    ImGui::PopFont();

    ImGui::Dummy(ImVec2(availW, stripH + 14.0f * s));

    // Responsive core grid
    int cols = 4;
    if (g_numCores > 24)      cols = 8;
    else if (g_numCores > 16) cols = 6;
    else if (g_numCores <= 4) cols = 2;

    float cardW = (availW - gap * (cols - 1)) / (float)cols;
    float cardH = 98.0f * s;
    float rounding = 11.0f * s;

    ImVec2 gridOrigin = ImGui::GetCursorScreenPos();
    int rows = (g_numCores + cols - 1) / cols;

    for (int i = 0; i < g_numCores; i++) {
        int r = i / cols;
        int c = i % cols;
        ImVec2 pMin(gridOrigin.x + c * (cardW + gap), gridOrigin.y + r * (cardH + gap));
        ImVec2 pMax(pMin.x + cardW, pMin.y + cardH);

        float val = (i < (int)g_smoothCoreUsage.size()) ? g_smoothCoreUsage[i] : 0.0f;
        float raw = (i < (int)g_coreUsage.size()) ? g_coreUsage[i] : 0.0f;

        ImVec4 coreCol = pal.accentPrimary;
        if (raw > 85.0f)      coreCol = pal.accentDanger;
        else if (raw > 60.0f) coreCol = pal.accentWarn;

        ImVec4 topBg = BlendCol(pal.cardBg, coreCol, 0.06f);
        DrawRoundedRectVGrad(dl, pMin, pMax, ColU32(topBg), ColU32(pal.cardBg), rounding);
        dl->AddRect(pMin, pMax, ColU32(pal.borderSubtle), rounding, 0, 1.0f);

        float pad = 12.0f * s;
        char lbl[24], pct[16];
        snprintf(lbl, sizeof(lbl), "CORE %02d", i);
        snprintf(pct, sizeof(pct), "%.0f%%", val);

        PushFontSized(g_fontSemiBold, 11.5f);
        dl->AddText(ImVec2(pMin.x + pad, pMin.y + pad), ColU32(pal.textSecondary), lbl);
        ImGui::PopFont();

        PushFontSized(g_fontBold, 14.0f);
        ImVec2 pSz = ImGui::CalcTextSize(pct);
        dl->AddText(ImVec2(pMax.x - pad - pSz.x, pMin.y + pad - 1.5f * s), ColU32(coreCol), pct);
        ImGui::PopFont();

        DrawThinProgressBar(dl, ImVec2(pMin.x + pad, pMin.y + pad + 21.0f * s), cardW - pad * 2.0f, 4.5f * s, val / 100.0f, coreCol);

        if (i < (int)g_coreHistory.size() && !g_coreHistory[i].empty()) {
            ImVec2 spMin(pMin.x + pad, pMin.y + pad + 32.0f * s);
            ImVec2 spMax(pMax.x - pad, pMax.y - pad);
            DrawMiniSparkline(dl, spMin, spMax, g_coreHistory[i].data(), (int)g_coreHistory[i].size(), coreCol);
        }

        // Hover tooltip per core
        ImGui::SetCursorScreenPos(pMin);
        char hitId[32];
        snprintf(hitId, sizeof(hitId), "##core_%d", i);
        ImGui::InvisibleButton(hitId, ImVec2(cardW, cardH));
        if (ImGui::IsItemHovered()) {
            ImGui::SetTooltip("Logical Core #%02d\nCurrent Load: %.1f%%", i, raw);
        }
    }

    ImGui::SetCursorScreenPos(ImVec2(gridOrigin.x, gridOrigin.y + rows * (cardH + gap)));
    ImGui::Dummy(ImVec2(0, 0));
}

static void RenderNetworkTab()
{
    const AppPalette pal = GetPalette();
    float s = g_uiScale;
    float gap = 16.0f * s;
    float availW = ImGui::GetContentRegionAvail().x;

    // Compact Adapter Strip
    float stripH = 54.0f * s;
    ImVec2 sMin = ImGui::GetCursorScreenPos();
    ImVec2 sMax(sMin.x + availW, sMin.y + stripH);
    ImDrawList* dl = ImGui::GetWindowDrawList();
    DrawRoundedRectVGrad(dl, sMin, sMax, ColU32(BlendCol(pal.cardBg, pal.accentDown, 0.08f)), ColU32(pal.cardBg), 12.0f * s);
    dl->AddRect(sMin, sMax, ColU32Alpha(pal.accentDown, 0.22f), 12.0f * s, 0, 1.0f);

    PushFontSized(g_fontSemiBold, 14.5f);
    dl->AddText(ImVec2(sMin.x + 18.0f * s, sMin.y + 10.0f * s), ColU32(pal.textPrimary), g_netAdapterName.c_str());
    ImGui::PopFont();
    PushFontSized(g_fontRegular, 12.5f);
    char ipBuf[128];
    snprintf(ipBuf, sizeof(ipBuf), "IPv4 Address: %s  \xC2\xB7  Active Interface", g_localIP.c_str());
    dl->AddText(ImVec2(sMin.x + 18.0f * s, sMin.y + 30.0f * s), ColU32(pal.textSecondary), ipBuf);
    ImGui::PopFont();

    ImGui::Dummy(ImVec2(availW, stripH + gap));

    // 2 Top KPI cards (Download & Upload)
    float cardW = (availW - gap) * 0.5f;
    float cardH = 128.0f * s;
    char downHero[48], upHero[48], downBadge[32], upBadge[32];
    snprintf(downHero, sizeof(downHero), "%.2f MB/s", g_smooth.netDownMB);
    snprintf(upHero,   sizeof(upHero),   "%.2f MB/s", g_smooth.netUpMB);
    snprintf(downBadge, sizeof(downBadge), "%.1f Mbps", g_smooth.netDownMB * 8.0f);
    snprintf(upBadge,   sizeof(upBadge),   "%.1f Mbps", g_smooth.netUpMB * 8.0f);

    float maxDown = 1.0f, maxUp = 1.0f;
    for (float v : g_netDownHistory) if (v > maxDown) maxDown = v;
    for (float v : g_netUpHistory)   if (v > maxUp)   maxUp   = v;

    ImVec2 rowP = ImGui::GetCursorScreenPos();
    DrawGlassKpiCard("DOWNLOAD THROUGHPUT", downHero, downBadge, g_smooth.netDownMB / maxDown,
                     "Inbound network traffic across active adapters", pal.accentDown, cardW, cardH);
    ImGui::SetCursorScreenPos(ImVec2(rowP.x + cardW + gap, rowP.y));
    DrawGlassKpiCard("UPLOAD THROUGHPUT", upHero, upBadge, g_smooth.netUpMB / maxUp,
                     "Outbound network traffic across active adapters", pal.accentUp, cardW, cardH);

    ImGui::SetCursorScreenPos(ImVec2(rowP.x, rowP.y + cardH + gap));

    float chartH = ClampF((ImGui::GetContentRegionAvail().y - gap - 8.0f * s) * 0.5f, 155.0f * s, 250.0f * s);
    DrawSmoothAreaChart("##chart_net_down", "Download Activity", "Auto-scaled MB/s", "MB/s",
                        g_netDownHistory.data(), (int)g_netDownHistory.size(), pal.accentDown, 0.0f, 1.0f, true, chartH);
    ImGui::Dummy(ImVec2(0, gap));
    DrawSmoothAreaChart("##chart_net_up", "Upload Activity", "Auto-scaled MB/s", "MB/s",
                        g_netUpHistory.data(), (int)g_netUpHistory.size(), pal.accentUp, 0.0f, 1.0f, true, chartH);
}

static void RenderStorageTab()
{
    const AppPalette pal = GetPalette();
    float s = g_uiScale;
    float gap = 16.0f * s;
    float availW = ImGui::GetContentRegionAvail().x;

    // Mounted storage volume cards
    if (!g_diskDrives.empty()) {
        int cols = (int)g_diskDrives.size();
        if (cols > 3) cols = 3;
        if (cols < 1) cols = 1;
        float cardW = (availW - gap * (cols - 1)) / (float)cols;
        float cardH = 122.0f * s;

        ImVec2 origin = ImGui::GetCursorScreenPos();
        int rows = ((int)g_diskDrives.size() + cols - 1) / cols;

        for (int i = 0; i < (int)g_diskDrives.size(); i++) {
            const auto& d = g_diskDrives[i];
            int r = i / cols;
            int c = i % cols;
            ImGui::SetCursorScreenPos(ImVec2(origin.x + c * (cardW + gap), origin.y + r * (cardH + gap)));

            char title[48], hero[32], badge[48], foot[96];
            snprintf(title, sizeof(title), "VOLUME %s", d.path.c_str());
            snprintf(hero,  sizeof(hero),  "%.0f%%", d.percent);
            snprintf(badge, sizeof(badge), "%.0f GB Free", d.freeGB);
            snprintf(foot,  sizeof(foot),  "%.1f GB used of %.1f GB total", d.usedGB, d.totalGB);

            ImVec4 dCol = (d.percent > 90.0) ? pal.accentDanger : ((d.percent > 75.0) ? pal.accentWarn : pal.accentPrimary);
            DrawGlassKpiCard(title, hero, badge, (float)(d.percent / 100.0), foot, dCol, cardW, cardH);
        }
        ImGui::SetCursorScreenPos(ImVec2(origin.x, origin.y + rows * (cardH + gap)));
    }

    float chartH = ClampF((ImGui::GetContentRegionAvail().y - gap - 8.0f * s) * 0.5f, 155.0f * s, 250.0f * s);
    DrawSmoothAreaChart("##chart_disk_read", "Physical Disk Read", "Auto-scaled MB/s", "MB/s",
                        g_diskReadHistory.data(), (int)g_diskReadHistory.size(), pal.accentPrimary, 0.0f, 5.0f, true, chartH);
    ImGui::Dummy(ImVec2(0, gap));
    DrawSmoothAreaChart("##chart_disk_write", "Physical Disk Write", "Auto-scaled MB/s", "MB/s",
                        g_diskWriteHistory.data(), (int)g_diskWriteHistory.size(), pal.accentUp, 0.0f, 5.0f, true, chartH);
}

static void RenderProcessesTab()
{
    const AppPalette pal = GetPalette();
    float s = g_uiScale;
    float gap = 16.0f * s;
    float availW = ImGui::GetContentRegionAvail().x;
    float cardW  = (availW - gap) * 0.5f;
    float cardH  = ClampF(ImGui::GetContentRegionAvail().y - 8.0f * s, 320.0f * s, 600.0f * s);

    ImVec2 startP = ImGui::GetCursorScreenPos();
    ImDrawList* dl = ImGui::GetWindowDrawList();

    auto drawProcCard = [&](const char* id, const char* title, const char* subtitle,
                            const std::vector<ProcItem>& procs, bool isCpu, const ImVec4& accent, ImVec2 pos) {
        ImVec2 pMax(pos.x + cardW, pos.y + cardH);
        DrawRoundedRectVGrad(dl, pos, pMax, ColU32(BlendCol(pal.cardBg, accent, 0.06f)), ColU32(pal.cardBg), 12.0f * s);
        dl->AddRect(pos, pMax, ColU32Alpha(accent, 0.22f), 12.0f * s, 0, 1.0f);

        float pad = 18.0f * s;
        PushFontSized(g_fontSemiBold, 15.0f);
        dl->AddText(ImVec2(pos.x + pad, pos.y + pad), ColU32(pal.textPrimary), title);
        ImGui::PopFont();
        PushFontSized(g_fontRegular, 12.0f);
        dl->AddText(ImVec2(pos.x + pad, pos.y + pad + 20.0f * s), ColU32(pal.textSecondary), subtitle);
        ImGui::PopFont();

        ImGui::SetCursorScreenPos(ImVec2(pos.x + pad, pos.y + pad + 44.0f * s));
        ImGui::PushStyleColor(ImGuiCol_TableHeaderBg, ImVec4(1, 1, 1, 0.03f));
        ImGui::PushStyleColor(ImGuiCol_TableRowBg,    ImVec4(0, 0, 0, 0));
        ImGui::PushStyleColor(ImGuiCol_TableRowBgAlt, ImVec4(1, 1, 1, 0.018f));
        ImGui::PushStyleColor(ImGuiCol_TableBorderLight, ImVec4(1, 1, 1, 0.05f));
        ImGui::PushStyleVar(ImGuiStyleVar_CellPadding, ImVec2(8.0f * s, 9.0f * s));

        ImGuiTableFlags tFlags = ImGuiTableFlags_RowBg | ImGuiTableFlags_BordersInnerH | ImGuiTableFlags_SizingStretchProp;
        if (ImGui::BeginTable(id, 4, tFlags, ImVec2(cardW - pad * 2.0f, cardH - pad * 2.0f - 48.0f * s))) {
            ImGui::TableSetupColumn("PID",     ImGuiTableColumnFlags_WidthFixed, 68.0f * s);
            ImGui::TableSetupColumn("Process", ImGuiTableColumnFlags_WidthStretch, 2.2f);
            ImGui::TableSetupColumn(isCpu ? "Threads" : "CPU %", ImGuiTableColumnFlags_WidthFixed, 76.0f * s);
            ImGui::TableSetupColumn(isCpu ? "CPU %"   : "Memory", ImGuiTableColumnFlags_WidthFixed, 108.0f * s);

            PushFontSized(g_fontSemiBold, 12.0f);
            ImGui::PushStyleColor(ImGuiCol_Text, pal.textSecondary);
            ImGui::TableHeadersRow();
            ImGui::PopStyleColor();
            ImGui::PopFont();

            SIZE_T maxMem = 1;
            for (const auto& p : procs) if (p.memMB > maxMem) maxMem = p.memMB;

            PushFontSized(g_fontRegular, 13.5f);
            for (const auto& p : procs) {
                ImGui::TableNextRow();
                ImGui::TableSetColumnIndex(0);
                ImGui::TextColored(pal.textMuted, "%lu", p.pid);

                ImGui::TableSetColumnIndex(1);
                ImGui::TextColored(pal.textPrimary, "%s", p.name.c_str());

                ImGui::TableSetColumnIndex(2);
                if (isCpu) ImGui::TextColored(pal.textSecondary, "%lu", p.threads);
                else       ImGui::TextColored(pal.textSecondary, "%.1f%%", p.cpuUsage);

                ImGui::TableSetColumnIndex(3);
                if (isCpu) ImGui::TextColored(accent, "%.1f%%", p.cpuUsage);
                else       ImGui::TextColored(accent, "%zu MB", p.memMB);
            }
            ImGui::PopFont();
            ImGui::EndTable();
        }
        ImGui::PopStyleVar();
        ImGui::PopStyleColor(4);
    };

    drawProcCard("CpuProcTable", "Top CPU Processes", "Ranked by real-time processor time share",
                 g_topCpuProcesses, true, pal.accentPrimary, startP);

    drawProcCard("MemProcTable", "Top Memory Processes", "Ranked by active working set RAM",
                 g_topMemProcesses, false, pal.accentRam, ImVec2(startP.x + cardW + gap, startP.y));

    ImGui::SetCursorScreenPos(ImVec2(startP.x, startP.y + cardH));
    ImGui::Dummy(ImVec2(0, 0));
}

static void BeginSettingsCard(const char* id, const char* title, const char* subtitle, float width, float height = 0.0f)
{
    const AppPalette pal = GetPalette();
    float s = g_uiScale;

    ImGui::PushStyleColor(ImGuiCol_ChildBg, pal.cardBg);
    ImGui::PushStyleColor(ImGuiCol_Border,  pal.borderSubtle);
    ImGui::PushStyleVar(ImGuiStyleVar_WindowPadding, ImVec2(18.0f * s, 16.0f * s));
    ImGui::PushStyleVar(ImGuiStyleVar_ChildRounding, 12.0f * s);
    ImGuiChildFlags cFlags = ImGuiChildFlags_Borders | (height <= 0.0f ? ImGuiChildFlags_AutoResizeY : 0);
    ImGui::BeginChild(id, ImVec2(width, height), cFlags, ImGuiWindowFlags_NoScrollbar);

    PushFontSized(g_fontSemiBold, 15.0f);
    ImGui::TextColored(pal.textPrimary, "%s", title);
    ImGui::PopFont();
    if (subtitle && subtitle[0] != '\0') {
        PushFontSized(g_fontRegular, 12.0f);
        ImGui::TextColored(pal.textSecondary, "%s", subtitle);
        ImGui::PopFont();
    }
    ImGui::Dummy(ImVec2(0, 6.0f * s));
}

static void EndSettingsCard()
{
    ImGui::EndChild();
    ImGui::PopStyleVar(2);
    ImGui::PopStyleColor(2);
}

static void RenderSettingsTab()
{
    const AppPalette pal = GetPalette();
    float s = g_uiScale;
    float availW = ImGui::GetContentRegionAvail().x;
    float maxContentW = 1220.0f * s;
    float contentW = MinF(availW, maxContentW);
    float offsetX  = (availW - contentW) * 0.5f;
    float gap = 16.0f * s;
    float colW = (contentW - gap) * 0.5f;

    ImVec2 topOrigin = ImGui::GetCursorScreenPos();
    topOrigin.x += offsetX;

    // =================== LEFT COLUMN ===================
    ImGui::SetCursorScreenPos(topOrigin);
    ImGui::BeginGroup();

    // 1. Appearance & Theme Swatches
    BeginSettingsCard("SetThemeCard", "Appearance & Accent Theme",
                      "Syncs accent glow, header logo, taskbar icon, and system tray", colW);
    {
        const char* themeNames[5] = { "Blue", "Green", "Purple", "Red", "Orange" };
        const ImVec4 themeCols[5] = {
            ImVec4(0.24f, 0.54f, 0.98f, 1.0f),
            ImVec4(0.16f, 0.80f, 0.44f, 1.0f),
            ImVec4(0.66f, 0.36f, 0.97f, 1.0f),
            ImVec4(0.95f, 0.30f, 0.36f, 1.0f),
            ImVec4(0.98f, 0.56f, 0.20f, 1.0f)
        };

        float innerW = ImGui::GetContentRegionAvail().x;
        float swGap  = 8.0f * s;
        float swW    = (innerW - swGap * 4.0f) / 5.0f;
        float swH    = 58.0f * s;
        ImVec2 rowP  = ImGui::GetCursorScreenPos();
        ImDrawList* dl = ImGui::GetWindowDrawList();

        for (int i = 0; i < 5; i++) {
            ImVec2 pMin(rowP.x + i * (swW + swGap), rowP.y);
            ImVec2 pMax(pMin.x + swW, pMin.y + swH);
            ImGui::SetCursorScreenPos(pMin);
            char id[32];
            snprintf(id, sizeof(id), "##swatch_%d", i);
            if (ImGui::InvisibleButton(id, ImVec2(swW, swH))) {
                g_currentTheme = (ColorTheme)i;
                UpdateAppThemeIcon(g_currentTheme);
                SaveSettings();
            }
            bool active  = ((int)g_currentTheme == i);
            bool hovered = ImGui::IsItemHovered();

            ImVec4 bg = active ? BlendCol(pal.cardBg, themeCols[i], 0.22f)
                               : (hovered ? ImVec4(0.11f, 0.13f, 0.19f, 1.0f) : ImVec4(0.058f, 0.072f, 0.104f, 1.0f));
            dl->AddRectFilled(pMin, pMax, ColU32(bg), 10.0f * s);
            dl->AddRect(pMin, pMax, active ? ColU32Alpha(themeCols[i], 0.70f) : ColU32(pal.borderSubtle),
                        10.0f * s, 0, active ? 1.5f : 1.0f);

            dl->AddCircleFilled(ImVec2(pMin.x + swW * 0.5f, pMin.y + 21.0f * s), 8.0f * s, ColU32(themeCols[i]), 20);
            if (active) {
                dl->AddCircle(ImVec2(pMin.x + swW * 0.5f, pMin.y + 21.0f * s), 11.0f * s, ColU32Alpha(themeCols[i], 0.45f), 20, 1.5f);
            }

            PushFontSized(g_fontSemiBold, 11.5f);
            ImVec2 lSz = ImGui::CalcTextSize(themeNames[i]);
            dl->AddText(ImVec2(pMin.x + (swW - lSz.x) * 0.5f, pMax.y - lSz.y - 8.0f * s),
                        active ? ColU32(pal.textPrimary) : ColU32(pal.textSecondary), themeNames[i]);
            ImGui::PopFont();
        }
        ImGui::SetCursorScreenPos(ImVec2(rowP.x, rowP.y + swH));
        ImGui::Dummy(ImVec2(0, 0));
    }
    EndSettingsCard();

    ImGui::Dummy(ImVec2(0, gap));

    // 2. Telemetry, Units & Alerts
    BeginSettingsCard("SetTelemetryCard", "Telemetry & Alerts",
                      "Sampling interval, temperature units, and overheat protection", colW);
    {
        PushFontSized(g_fontSemiBold, 12.5f);
        ImGui::TextColored(pal.textSecondary, "Refresh Rate");
        ImGui::PopFont();
        const char* rateLabels[] = { "0.5s Fast", "1.0s Normal", "2.0s Relaxed" };
        int rateIdx = 1;
        if (fabsf(g_updateInterval - 0.5f) < 0.1f) rateIdx = 0;
        else if (fabsf(g_updateInterval - 2.0f) < 0.1f) rateIdx = 2;
        if (DrawSegmentedControl("RateSeg", rateLabels, 3, &rateIdx, pal.accentPrimary)) {
            g_updateInterval = (rateIdx == 0) ? 0.5f : (rateIdx == 1 ? 1.0f : 2.0f);
            SaveSettings();
        }

        ImGui::Dummy(ImVec2(0, 6.0f * s));
        PushFontSized(g_fontSemiBold, 12.5f);
        ImGui::TextColored(pal.textSecondary, "Temperature Unit");
        ImGui::PopFont();
        const char* unitLabels[] = { "Celsius (\xC2\xB0" "C)", "Fahrenheit (\xC2\xB0" "F)" };
        int unitIdx = (g_tempUnit == TEMP_FAHRENHEIT) ? 1 : 0;
        if (DrawSegmentedControl("UnitSeg", unitLabels, 2, &unitIdx, pal.accentPrimary)) {
            g_tempUnit = (unitIdx == 1) ? TEMP_FAHRENHEIT : TEMP_CELSIUS;
            SaveSettings();
        }

        ImGui::Dummy(ImVec2(0, 8.0f * s));

        // Overheat Banner Toggle Row
        float rowRightX = ImGui::GetCursorPosX() + ImGui::GetContentRegionAvail().x - 38.0f * s;
        PushFontSized(g_fontRegular, 13.5f);
        ImGui::TextColored(pal.textPrimary, "Overheat Warning Banner");
        ImGui::PopFont();
        ImGui::SameLine(rowRightX);
        if (DrawToggleSwitch("OverheatToggle", &g_enableThermalAlert, pal.accentPrimary)) {
            SaveSettings();
        }

        ImGui::SetNextItemWidth(-1);
        char threshFmt[32];
        snprintf(threshFmt, sizeof(threshFmt), "Threshold: %.0f \xC2\xB0" "C", g_thermalThreshold);
        if (ImGui::SliderFloat("##ThermalThresh", &g_thermalThreshold, 60.0f, 105.0f, threshFmt)) {
            SaveSettings();
        }

        ImGui::Dummy(ImVec2(0, 4.0f * s));
        PushFontSized(g_fontRegular, 13.5f);
        ImGui::TextColored(pal.textPrimary, "Launch on Windows Startup");
        ImGui::PopFont();
        ImGui::SameLine(rowRightX);
        bool autoStart = g_autoStartWithWindows;
        if (DrawToggleSwitch("AutoStartToggle", &autoStart, pal.accentPrimary)) {
            SetAutoStart(autoStart);
            SaveSettings();
        }
    }
    EndSettingsCard();

    ImGui::Dummy(ImVec2(0, gap));

    // 3. Display Scaling
    BeginSettingsCard("SetScaleCard", "Dashboard Display Scale",
                      "Crisp vector typography and spacing across any monitor DPI", colW);
    {
        const char* scaleLabels[] = { "100%", "125%", "150%", "175%", "200%" };
        int scaleIdx = -1;
        if (g_uiScalePreset == SCALE_100) scaleIdx = 0;
        else if (g_uiScalePreset == SCALE_125) scaleIdx = 1;
        else if (g_uiScalePreset == SCALE_150) scaleIdx = 2;
        else if (g_uiScalePreset == SCALE_175) scaleIdx = 3;
        else if (g_uiScalePreset == SCALE_200) scaleIdx = 4;

        if (DrawSegmentedControl("ScaleSeg", scaleLabels, 5, &scaleIdx, pal.accentPrimary)) {
            const float vals[] = { 1.00f, 1.25f, 1.50f, 1.75f, 2.00f };
            g_uiScale = vals[scaleIdx];
            g_uiScalePreset = (UiScalePreset)(scaleIdx + 1);
            SaveSettings();
        }

        ImGui::Dummy(ImVec2(0, 6.0f * s));
        float pct = g_uiScale * 100.0f;
        ImGui::SetNextItemWidth(-1);
        if (ImGui::SliderFloat("##CustomScale", &pct, 75.0f, 200.0f, "Custom Scale: %.0f%%")) {
            g_uiScale = pct / 100.0f;
            if (fabsf(g_uiScale - 1.00f) < 0.005f)      g_uiScalePreset = SCALE_100;
            else if (fabsf(g_uiScale - 1.25f) < 0.005f) g_uiScalePreset = SCALE_125;
            else if (fabsf(g_uiScale - 1.50f) < 0.005f) g_uiScalePreset = SCALE_150;
            else if (fabsf(g_uiScale - 1.75f) < 0.005f) g_uiScalePreset = SCALE_175;
            else if (fabsf(g_uiScale - 2.00f) < 0.005f) g_uiScalePreset = SCALE_200;
            else                                        g_uiScalePreset = SCALE_CUSTOM;
            SaveSettings();
        }
    }
    EndSettingsCard();

    ImGui::EndGroup();

    // =================== RIGHT COLUMN ===================
    ImGui::SetCursorScreenPos(ImVec2(topOrigin.x + colW + gap, topOrigin.y));
    ImGui::BeginGroup();

    // 4. Desktop OSD Overlay Configuration & Live Preview
    BeginSettingsCard("SetOsdCard", "Desktop OSD Overlay",
                      "Click-through floating telemetry HUD with live preview", colW);
    {
        // Global Hotkey Row
        PushFontSized(g_fontRegular, 13.5f);
        ImGui::TextColored(pal.textPrimary, "Global Toggle Hotkey");
        ImGui::PopFont();
        ImGui::SameLine();
        PushFontSized(g_fontSemiBold, 13.0f);
        ImGui::TextColored(pal.accentPrimary, "  %s", g_hotkeyText.c_str());
        ImGui::PopFont();

        if (!g_recordingHotkey) {
            if (ImGui::Button("Record Shortcut", ImVec2(148.0f * s, 30.0f * s))) {
                g_recordingHotkey = true;
            }
            ImGui::SameLine();
            if (ImGui::Button(g_overlayMode ? "Hide OSD" : "Launch Floating OSD", ImVec2(170.0f * s, 30.0f * s))) {
                ToggleOverlayMode(!g_overlayMode);
            }
        } else {
            ImGui::PushStyleColor(ImGuiCol_Button, WithAlpha(pal.accentPrimary, 0.35f));
            ImGui::Button("Press key combo... (Esc to cancel)", ImVec2(-1, 30.0f * s));
            ImGui::PopStyleColor();

            if (GetAsyncKeyState(VK_ESCAPE) & 0x8000) {
                g_recordingHotkey = false;
            } else {
                for (int vk = 8; vk <= 255; vk++) {
                    if (vk == VK_ESCAPE) continue;
                    if ((GetAsyncKeyState(vk) & 0x8000) && !IsModifierKey(vk)) {
                        UINT mod = 0;
                        if (GetAsyncKeyState(VK_CONTROL) & 0x8000) mod |= MOD_CONTROL;
                        if (GetAsyncKeyState(VK_MENU) & 0x8000)    mod |= MOD_ALT;
                        if (GetAsyncKeyState(VK_SHIFT) & 0x8000)   mod |= MOD_SHIFT;
                        if ((GetAsyncKeyState(VK_LWIN) & 0x8000) || (GetAsyncKeyState(VK_RWIN) & 0x8000)) mod |= MOD_WIN;

                        g_hotkeyVk   = vk;
                        g_hotkeyMod  = mod;
                        g_hotkeyText = FormatHotkeyString(mod, vk);
                        RegisterUserHotkey(g_hwnd);
                        g_recordingHotkey = false;
                        SaveSettings();
                        break;
                    }
                }
            }
        }

        ImGui::Dummy(ImVec2(0, 6.0f * s));
        PushFontSized(g_fontSemiBold, 12.5f);
        ImGui::TextColored(pal.textSecondary, "OSD Layout Style");
        ImGui::PopFont();
        const char* layoutLabels[] = { "Vertical Card", "Horizontal Bar" };
        int layoutIdx = (int)g_osdLayout;
        if (DrawSegmentedControl("OsdLayoutSeg", layoutLabels, 2, &layoutIdx, pal.accentPrimary)) {
            g_osdLayout = (OsdLayoutMode)layoutIdx;
            if (g_overlayMode) ToggleOverlayMode(true);
            SaveSettings();
        }

        ImGui::Dummy(ImVec2(0, 4.0f * s));
        PushFontSized(g_fontSemiBold, 12.5f);
        ImGui::TextColored(pal.textSecondary, "OSD Font Family");
        ImGui::PopFont();
        const char* fontLabels[] = { "Segoe", "Cascadia", "Bahnschrift", "Consolas", "Light" };
        int fontIdx = g_osdFontIdx;
        if (DrawSegmentedControl("OsdFontSeg", fontLabels, 5, &fontIdx, pal.accentPrimary)) {
            g_osdFontIdx = fontIdx;
            SaveSettings();
        }

        ImGui::Dummy(ImVec2(0, 4.0f * s));
        PushFontSized(g_fontSemiBold, 12.5f);
        ImGui::TextColored(pal.textSecondary, "OSD Size Preset");
        ImGui::PopFont();
        const char* osdSizes[] = { "Small", "Normal", "Large", "XL" };
        int osdIdx = (int)g_osdSizePreset;
        if (DrawSegmentedControl("OsdSizeSeg", osdSizes, 4, &osdIdx, pal.accentPrimary)) {
            g_osdSizePreset = (OsdSizePreset)osdIdx;
            if (osdIdx == 0)      { g_osdScale = 0.85f; g_osdFontScale = 0.88f; }
            else if (osdIdx == 1) { g_osdScale = 1.00f; g_osdFontScale = 1.00f; }
            else if (osdIdx == 2) { g_osdScale = 1.25f; g_osdFontScale = 1.22f; }
            else                  { g_osdScale = 1.48f; g_osdFontScale = 1.45f; }
            if (g_overlayMode) ToggleOverlayMode(true);
            SaveSettings();
        }

        ImGui::Dummy(ImVec2(0, 4.0f * s));
        PushFontSized(g_fontSemiBold, 12.5f);
        ImGui::TextColored(pal.textSecondary, "Snap Corner");
        ImGui::PopFont();
        const char* cornerLabels[] = { "Top-Left", "Top-Right", "Bot-Left", "Bot-Right" };
        int cornerIdx = (int)g_overlayCorner;
        if (cornerIdx > 3) cornerIdx = 1;
        if (DrawSegmentedControl("CornerSeg", cornerLabels, 4, &cornerIdx, pal.accentPrimary)) {
            g_overlayCorner = (OverlayCorner)cornerIdx;
            if (g_overlayMode) ToggleOverlayMode(true);
            SaveSettings();
        }

        ImGui::Dummy(ImVec2(0, 4.0f * s));
        ImGui::SetNextItemWidth(-1);
        float opPct = g_overlayOpacity * 100.0f;
        if (ImGui::SliderFloat("##OsdOpacity", &opPct, 25.0f, 100.0f, "Opacity: %.0f%%", ImGuiSliderFlags_None)) {
            g_overlayOpacity = opPct / 100.0f;
            if (g_overlayMode) ToggleOverlayMode(true);
            SaveSettings();
        }
        ImGui::SetNextItemWidth((ImGui::GetContentRegionAvail().x - 10.0f * s) * 0.5f);
        bool sc = ImGui::SliderFloat("##OsdW", &g_osdScale, 0.70f, 1.80f, "Width: %.2fx");
        ImGui::SameLine(0.0f, 10.0f * s);
        ImGui::SetNextItemWidth(-1);
        bool fc = ImGui::SliderFloat("##OsdF", &g_osdFontScale, 0.75f, 1.80f, "Font: %.2fx");
        if (sc || fc) {
            if (g_overlayMode) ToggleOverlayMode(true);
            SaveSettings();
        }

        // Interactive Reorderable Metric List (Drag & Drop + Up/Down Arrows + Toggles)
        ImGui::Dummy(ImVec2(0, 6.0f * s));
        PushFontSized(g_fontSemiBold, 12.5f);
        ImGui::TextColored(pal.textSecondary, "Metric Order & Visibility  (drag or use arrows to rearrange)");
        ImGui::PopFont();

        bool osdChanged = false;
        ImDrawList* dl = ImGui::GetWindowDrawList();
        float listW = ImGui::GetContentRegionAvail().x;
        float rowH  = 34.0f * s;

        for (int i = 0; i < OSD_METRIC_COUNT; i++) {
            int m = g_osdMetricOrder[i];
            const char* mName = "FPS";
            ImVec4 mCol = ImVec4(0.98f, 0.80f, 0.24f, 1.0f);
            if (m == OSD_METRIC_CPU)       { mName = "CPU";  mCol = pal.accentPrimary; }
            else if (m == OSD_METRIC_GPU)  { mName = "GPU";  mCol = pal.accentGpu; }
            else if (m == OSD_METRIC_RAM)  { mName = "RAM";  mCol = pal.accentRam; }
            else if (m == OSD_METRIC_VRAM) { mName = "VRAM"; mCol = pal.accentDown; }

            ImGui::PushID(i);
            ImVec2 rMin = ImGui::GetCursorScreenPos();
            ImVec2 rMax(rMin.x + listW, rMin.y + rowH);
            dl->AddRectFilled(rMin, rMax, ColU32(ImVec4(0.056f, 0.068f, 0.098f, 1.0f)), 8.0f * s);
            dl->AddRect(rMin, rMax, ColU32(ImVec4(1, 1, 1, 0.065f)), 8.0f * s, 0, 1.0f);

            // Drag handle + metric dot + name on left
            ImGui::SetCursorScreenPos(ImVec2(rMin.x + 6.0f * s, rMin.y + 3.0f * s));
            ImGui::InvisibleButton("##drag_row", ImVec2(110.0f * s, rowH - 6.0f * s));
            if (ImGui::BeginDragDropSource(ImGuiDragDropFlags_SourceNoDisableHover)) {
                ImGui::SetDragDropPayload("OSD_METRIC_ROW", &i, sizeof(int));
                ImGui::Text("Move %s", mName);
                ImGui::EndDragDropSource();
            }
            if (ImGui::BeginDragDropTarget()) {
                if (const ImGuiPayload* payload = ImGui::AcceptDragDropPayload("OSD_METRIC_ROW")) {
                    int srcIdx = *(const int*)payload->Data;
                    if (srcIdx >= 0 && srcIdx < OSD_METRIC_COUNT && srcIdx != i) {
                        int moved = g_osdMetricOrder[srcIdx];
                        if (srcIdx < i) {
                            for (int k = srcIdx; k < i; k++) g_osdMetricOrder[k] = g_osdMetricOrder[k + 1];
                        } else {
                            for (int k = srcIdx; k > i; k--) g_osdMetricOrder[k] = g_osdMetricOrder[k - 1];
                        }
                        g_osdMetricOrder[i] = moved;
                        osdChanged = true;
                    }
                }
                ImGui::EndDragDropTarget();
            }
            if (ImGui::IsItemHovered()) {
                dl->AddRect(rMin, rMax, ColU32Alpha(mCol, 0.45f), 8.0f * s, 0, 1.0f);
            }

            // Grip dots + colored metric dot + label
            float cy = rMin.y + rowH * 0.5f;
            for (int gx = 0; gx < 2; gx++) {
                for (int gy = -1; gy <= 1; gy++) {
                    dl->AddCircleFilled(ImVec2(rMin.x + (12.0f + gx * 4.0f) * s, cy + gy * 4.0f * s),
                                        1.1f * s, ColU32(pal.textMuted), 8);
                }
            }
            dl->AddCircleFilled(ImVec2(rMin.x + 30.0f * s, cy), 3.6f * s, ColU32(mCol), 12);
            PushFontSized(g_fontSemiBold, 13.0f);
            ImVec2 nSz = ImGui::CalcTextSize(mName);
            dl->AddText(ImVec2(rMin.x + 42.0f * s, cy - nSz.y * 0.5f), ColU32(pal.textPrimary), mName);
            ImGui::PopFont();

            // Up / Down reorder buttons on right edge
            float btnSz = 24.0f * s;
            float btnY  = rMin.y + (rowH - btnSz) * 0.5f;
            float downX = rMax.x - btnSz - 8.0f * s;
            float upX   = downX - btnSz - 4.0f * s;

            ImGui::SetCursorScreenPos(ImVec2(upX, btnY));
            ImGui::BeginDisabled(i == 0);
            if (ImGui::Button("^##up", ImVec2(btnSz, btnSz)) && i > 0) {
                std::swap(g_osdMetricOrder[i], g_osdMetricOrder[i - 1]);
                osdChanged = true;
            }
            ImGui::EndDisabled();

            ImGui::SetCursorScreenPos(ImVec2(downX, btnY));
            ImGui::BeginDisabled(i == OSD_METRIC_COUNT - 1);
            if (ImGui::Button("v##dn", ImVec2(btnSz, btnSz)) && i < OSD_METRIC_COUNT - 1) {
                std::swap(g_osdMetricOrder[i], g_osdMetricOrder[i + 1]);
                osdChanged = true;
            }
            ImGui::EndDisabled();

            // Metric visibility toggle(s) to the left of arrows
            float chipY = rMin.y + (rowH - 28.0f * s) * 0.5f;
            if (m == OSD_METRIC_CPU) {
                ImGui::SetCursorScreenPos(ImVec2(upX - 142.0f * s, chipY));
                if (DrawToggleChip("Load", &g_overlayShowCpuLoad, pal.accentPrimary)) osdChanged = true;
                ImGui::SameLine(0, 6.0f * s);
                if (DrawToggleChip("Temp", &g_overlayShowCpuTemp, pal.accentPrimary)) osdChanged = true;
            } else if (m == OSD_METRIC_GPU) {
                ImGui::SetCursorScreenPos(ImVec2(upX - 142.0f * s, chipY));
                if (DrawToggleChip("Load", &g_overlayShowGpuLoad, pal.accentGpu)) osdChanged = true;
                ImGui::SameLine(0, 6.0f * s);
                if (DrawToggleChip("Temp", &g_overlayShowGpuTemp, pal.accentGpu)) osdChanged = true;
            } else {
                bool* ptr = (m == OSD_METRIC_FPS) ? &g_overlayShowFps
                          : (m == OSD_METRIC_RAM ? &g_overlayShowRam : &g_overlayShowVram);
                ImGui::SetCursorScreenPos(ImVec2(upX - 50.0f * s, rMin.y + (rowH - 21.0f * s) * 0.5f));
                if (DrawToggleSwitch("vis", ptr, mCol)) osdChanged = true;
            }

            ImGui::SetCursorScreenPos(ImVec2(rMin.x, rMax.y + 5.0f * s));
            ImGui::Dummy(ImVec2(0, 0));
            ImGui::PopID();
        }

        if (osdChanged) {
            if (g_overlayMode) ToggleOverlayMode(true);
            SaveSettings();
        }

        // Live Glass OSD Preview (1:1 Layout, Font, Order & Opacity)
        ImGui::Dummy(ImVec2(0, 6.0f * s));
        PushFontSized(g_fontSemiBold, 12.0f);
        ImGui::TextColored(pal.textMuted, "LIVE OSD PREVIEW");
        ImGui::PopFont();

        int rawPrevW = 228, rawPrevH = 140;
        CalculateOsdDimensions(1.0f, &rawPrevW, &rawPrevH);
        float maxPrevW = ImGui::GetContentRegionAvail().x;
        float prevW = MinF((float)rawPrevW, maxPrevW);
        float prevH = MaxF((float)rawPrevH, 36.0f);

        ImVec2 pvMin = ImGui::GetCursorScreenPos();
        ImVec2 pvMax(pvMin.x + prevW, pvMin.y + prevH);
        RenderOsdMetricsList(ImGui::GetWindowDrawList(), pvMin, pvMax, g_osdFontScale, g_overlayOpacity, true);
        ImGui::Dummy(ImVec2(prevW, prevH));
    }
    EndSettingsCard();

    ImGui::Dummy(ImVec2(0, gap));

    // Reset strip
    BeginSettingsCard("SetResetCard", "Reset Preferences", nullptr, colW);
    {
        if (ImGui::Button("Reset All Settings to Defaults", ImVec2(220.0f * s, 28.0f * s))) {
            ResetSettingsToDefaults();
            SaveSettings();
        }
        ImGui::SameLine(0, 12.0f * s);
        PushFontSized(g_fontRegular, 12.0f);
        ImGui::SetCursorPosY(ImGui::GetCursorPosY() + 5.0f * s);
        ImGui::TextColored(pal.textMuted, "All changes auto-save immediately");
        ImGui::PopFont();
    }
    EndSettingsCard();

    ImGui::EndGroup();
    ImGui::Dummy(ImVec2(0, 12.0f * s));
}

// ============================================================
//  Main UI Entrypoint
// ============================================================
static void RenderAppUI()
{
    if (!g_baseStyleInit) SetupBaseStyle();

    const AppPalette pal = GetPalette();
    ImGuiStyle& style = ImGui::GetStyle();
    style = g_baseStyle;

    if (!g_overlayMode) {
        style.ScaleAllSizes(g_uiScale);
        style.FontScaleMain = g_uiScale;
    } else {
        style.FontScaleMain = 1.0f;
    }

    // Harmonious Option B dark glass ImGui style tokens
    style.Colors[ImGuiCol_WindowBg]             = pal.canvasBg;
    style.Colors[ImGuiCol_ChildBg]              = pal.cardBg;
    style.Colors[ImGuiCol_PopupBg]              = ImVec4(0.075f, 0.092f, 0.130f, 0.96f);
    style.Colors[ImGuiCol_Border]               = pal.borderSubtle;
    style.Colors[ImGuiCol_Text]                 = pal.textPrimary;
    style.Colors[ImGuiCol_TextDisabled]         = pal.textMuted;
    style.Colors[ImGuiCol_FrameBg]              = ImVec4(0.058f, 0.072f, 0.105f, 1.00f);
    style.Colors[ImGuiCol_FrameBgHovered]       = ImVec4(0.090f, 0.110f, 0.155f, 1.00f);
    style.Colors[ImGuiCol_FrameBgActive]        = ImVec4(0.115f, 0.140f, 0.195f, 1.00f);
    style.Colors[ImGuiCol_SliderGrab]           = pal.accentPrimary;
    style.Colors[ImGuiCol_SliderGrabActive]     = BlendCol(pal.accentPrimary, ImVec4(1, 1, 1, 1), 0.25f);
    style.Colors[ImGuiCol_Button]               = BlendCol(ImVec4(0.09f, 0.11f, 0.16f, 1.0f), pal.accentPrimary, 0.22f);
    style.Colors[ImGuiCol_ButtonHovered]        = BlendCol(ImVec4(0.11f, 0.14f, 0.20f, 1.0f), pal.accentPrimary, 0.36f);
    style.Colors[ImGuiCol_ButtonActive]         = BlendCol(ImVec4(0.13f, 0.16f, 0.24f, 1.0f), pal.accentPrimary, 0.50f);
    style.Colors[ImGuiCol_Header]               = WithAlpha(pal.accentPrimary, 0.20f);
    style.Colors[ImGuiCol_HeaderHovered]        = WithAlpha(pal.accentPrimary, 0.32f);
    style.Colors[ImGuiCol_HeaderActive]         = WithAlpha(pal.accentPrimary, 0.45f);
    style.Colors[ImGuiCol_ScrollbarBg]          = ImVec4(0, 0, 0, 0);
    style.Colors[ImGuiCol_ScrollbarGrab]        = ImVec4(1, 1, 1, 0.14f);
    style.Colors[ImGuiCol_ScrollbarGrabHovered] = ImVec4(1, 1, 1, 0.24f);
    style.Colors[ImGuiCol_ScrollbarGrabActive]  = WithAlpha(pal.accentPrimary, 0.60f);

    // Floating Click-Through Desktop OSD Mode
    if (g_overlayMode) {
        ImVec2 disp = ImGui::GetIO().DisplaySize;
        ImGui::SetNextWindowPos(ImVec2(0, 0), ImGuiCond_Always);
        ImGui::SetNextWindowSize(disp, ImGuiCond_Always);
        ImGuiWindowFlags flags = ImGuiWindowFlags_NoDecoration | ImGuiWindowFlags_NoInputs |
                                 ImGuiWindowFlags_NoBackground | ImGuiWindowFlags_NoMove |
                                 ImGuiWindowFlags_NoSavedSettings;

        ImGui::Begin("Desktop OSD", nullptr, flags);
        RenderOsdMetricsList(ImGui::GetWindowDrawList(), ImVec2(1, 1), ImVec2(disp.x - 1, disp.y - 1),
                             g_osdFontScale, g_overlayOpacity, false);
        ImGui::End();
        return;
    }

    // Full Dashboard Mode
    ImVec2 disp = ImGui::GetIO().DisplaySize;
    ImGui::SetNextWindowPos(ImVec2(0, 0), ImGuiCond_Always);
    ImGui::SetNextWindowSize(disp, ImGuiCond_Always);
    ImGuiWindowFlags dashFlags = ImGuiWindowFlags_NoTitleBar | ImGuiWindowFlags_NoResize |
                                 ImGuiWindowFlags_NoMove | ImGuiWindowFlags_NoCollapse |
                                 ImGuiWindowFlags_NoScrollbar | ImGuiWindowFlags_NoScrollWithMouse;

    ImGui::Begin("FullDashboard", nullptr, dashFlags);

    float s = g_uiScale;
    float headerH = 66.0f * s;
    float padX    = 24.0f * s;
    float padY    = 18.0f * s;

    // 1. Sticky Minimalist Top Pill Header Bar
    RenderTopHeaderBar(disp.x, headerH);

    // 2. Scrollable Main Content Viewport
    ImGui::SetCursorPos(ImVec2(0.0f, headerH));
    ImGui::PushStyleColor(ImGuiCol_ChildBg, ImVec4(0, 0, 0, 0));
    ImGui::PushStyleVar(ImGuiStyleVar_WindowPadding, ImVec2(padX, padY));
    ImGui::BeginChild("DashboardContent", ImVec2(disp.x, disp.y - headerH), ImGuiChildFlags_AlwaysUseWindowPadding, 0);

    // Subtle Overheat Alert Banner (only if real sensors report temperature >= threshold)
    if (IsOverheating()) {
        float bannerH = 38.0f * s;
        ImVec2 bMin = ImGui::GetCursorScreenPos();
        ImVec2 bMax(bMin.x + ImGui::GetContentRegionAvail().x, bMin.y + bannerH);
        ImDrawList* dl = ImGui::GetWindowDrawList();
        dl->AddRectFilled(bMin, bMax, ColU32(ImVec4(0.32f, 0.08f, 0.10f, 0.85f)), 10.0f * s);
        dl->AddRect(bMin, bMax, ColU32Alpha(pal.accentDanger, 0.55f), 10.0f * s, 0, 1.0f);

        char cBuf[24], gBuf[24], msg[160];
        FormatTempBadge(g_cpuTemp, cBuf, sizeof(cBuf));
        FormatTempBadge(g_gpuTemp, gBuf, sizeof(gBuf));
        snprintf(msg, sizeof(msg), "Thermal threshold exceeded  \xC2\xB7  CPU: %s  \xC2\xB7  GPU: %s", cBuf, gBuf);

        PushFontSized(g_fontSemiBold, 13.0f);
        ImVec2 tSz = ImGui::CalcTextSize(msg);
        dl->AddText(ImVec2(bMin.x + 16.0f * s, bMin.y + (bannerH - tSz.y) * 0.5f), ColU32(ImVec4(1.0f, 0.60f, 0.62f, 1.0f)), msg);
        ImGui::PopFont();
        ImGui::Dummy(ImVec2(0, bannerH + 12.0f * s));
    }

    switch (g_activeTab) {
    case TAB_OVERVIEW:  RenderOverviewTab();  break;
    case TAB_CORES:     RenderCoresTab();     break;
    case TAB_NETWORK:   RenderNetworkTab();   break;
    case TAB_STORAGE:   RenderStorageTab();   break;
    case TAB_PROCESSES: RenderProcessesTab(); break;
    case TAB_SETTINGS:  RenderSettingsTab();  break;
    }

    ImGui::EndChild();
    ImGui::PopStyleVar();
    ImGui::PopStyleColor();

    ImGui::End();
}

// ============================================================
//  DirectX 11 Device & Swapchain Helpers
// ============================================================
bool CreateDeviceD3D(HWND hWnd)
{
    DXGI_SWAP_CHAIN_DESC sd;
    ZeroMemory(&sd, sizeof(sd));
    sd.BufferCount                        = 2;
    sd.BufferDesc.Width                   = 0;
    sd.BufferDesc.Height                  = 0;
    sd.BufferDesc.Format                  = DXGI_FORMAT_R8G8B8A8_UNORM;
    sd.BufferDesc.RefreshRate.Numerator   = 60;
    sd.BufferDesc.RefreshRate.Denominator = 1;
    sd.Flags                              = DXGI_SWAP_CHAIN_FLAG_ALLOW_MODE_SWITCH;
    sd.BufferUsage                        = DXGI_USAGE_RENDER_TARGET_OUTPUT;
    sd.OutputWindow                       = hWnd;
    sd.SampleDesc.Count                   = 1;
    sd.SampleDesc.Quality                 = 0;
    sd.Windowed                           = TRUE;
    sd.SwapEffect                         = DXGI_SWAP_EFFECT_FLIP_DISCARD;

    UINT createDeviceFlags = 0;
    D3D_FEATURE_LEVEL featureLevel;
    const D3D_FEATURE_LEVEL featureLevelArray[2] = { D3D_FEATURE_LEVEL_11_0, D3D_FEATURE_LEVEL_10_0 };
    HRESULT res = D3D11CreateDeviceAndSwapChain(NULL, D3D_DRIVER_TYPE_HARDWARE, NULL,
        createDeviceFlags, featureLevelArray, 2, D3D11_SDK_VERSION, &sd,
        &g_pSwapChain, &g_pd3dDevice, &featureLevel, &g_pd3dDeviceContext);
    if (res == DXGI_ERROR_UNSUPPORTED)
        res = D3D11CreateDeviceAndSwapChain(NULL, D3D_DRIVER_TYPE_WARP, NULL,
            createDeviceFlags, featureLevelArray, 2, D3D11_SDK_VERSION, &sd,
            &g_pSwapChain, &g_pd3dDevice, &featureLevel, &g_pd3dDeviceContext);
    if (res != S_OK) return false;

    CreateRenderTarget();

    // Enumerate physical adapters to find primary discrete GPU and keep IDXGIAdapter3 for accurate VRAM queries
    IDXGIFactory1* pFactory = nullptr;
    if (SUCCEEDED(CreateDXGIFactory1(__uuidof(IDXGIFactory1), (void**)&pFactory))) {
        IDXGIAdapter1* pBestAdapter = nullptr;
        SIZE_T maxVram = 0;
        IDXGIAdapter1* pEnumAdapter = nullptr;

        for (UINT i = 0; pFactory->EnumAdapters1(i, &pEnumAdapter) != DXGI_ERROR_NOT_FOUND; ++i) {
            DXGI_ADAPTER_DESC1 desc;
            pEnumAdapter->GetDesc1(&desc);
            if (desc.Flags & DXGI_ADAPTER_FLAG_SOFTWARE) {
                pEnumAdapter->Release();
                continue;
            }
            if (desc.DedicatedVideoMemory > maxVram || pBestAdapter == nullptr) {
                if (pBestAdapter) pBestAdapter->Release();
                pBestAdapter = pEnumAdapter;
                pBestAdapter->AddRef();
                maxVram = desc.DedicatedVideoMemory;
            }
            pEnumAdapter->Release();
        }

        if (pBestAdapter) {
            DXGI_ADAPTER_DESC1 bestDesc;
            pBestAdapter->GetDesc1(&bestDesc);
            g_gpuName      = WideToUTF8(bestDesc.Description);
            g_gpuVramTotal = bestDesc.DedicatedVideoMemory;
            pBestAdapter->QueryInterface(IID_PPV_ARGS(&g_discreteAdapter3));
            pBestAdapter->Release();
        }
        pFactory->Release();
    }

    return true;
}

void CleanupDeviceD3D()
{
    CleanupRenderTarget();
    if (g_discreteAdapter3)  { g_discreteAdapter3->Release();  g_discreteAdapter3  = nullptr; }
    if (g_pSwapChain)        { g_pSwapChain->Release();        g_pSwapChain        = nullptr; }
    if (g_pd3dDeviceContext) { g_pd3dDeviceContext->Release(); g_pd3dDeviceContext = nullptr; }
    if (g_pd3dDevice)        { g_pd3dDevice->Release();        g_pd3dDevice        = nullptr; }
}

void CreateRenderTarget()
{
    ID3D11Texture2D* pBackBuffer = nullptr;
    if (SUCCEEDED(g_pSwapChain->GetBuffer(0, IID_PPV_ARGS(&pBackBuffer))) && pBackBuffer) {
        g_pd3dDevice->CreateRenderTargetView(pBackBuffer, NULL, &g_mainRenderTargetView);
        pBackBuffer->Release();
    }
}

void CleanupRenderTarget()
{
    if (g_mainRenderTargetView) { g_mainRenderTargetView->Release(); g_mainRenderTargetView = nullptr; }
}

extern IMGUI_IMPL_API LRESULT ImGui_ImplWin32_WndProcHandler(HWND hWnd, UINT msg, WPARAM wParam, LPARAM lParam);

LRESULT WINAPI WndProc(HWND hWnd, UINT msg, WPARAM wParam, LPARAM lParam)
{
    if (ImGui_ImplWin32_WndProcHandler(hWnd, msg, wParam, lParam))
        return true;

    switch (msg)
    {
    case WM_HOTKEY:
        if (wParam == HOTKEY_TOGGLE_OVERLAY) {
            ToggleOverlayMode(!g_overlayMode);
        }
        return 0;

    case WM_TRAYICON:
        if (lParam == WM_RBUTTONUP) {
            POINT pt;
            GetCursorPos(&pt);
            HMENU hMenu = CreatePopupMenu();
            AppendMenuW(hMenu, MF_STRING, IDM_TRAY_OPEN_DASHBOARD, L"Open Dashboard");
            AppendMenuW(hMenu, MF_STRING, IDM_TRAY_TOGGLE_OVERLAY, L"Toggle Overlay");
            AppendMenuW(hMenu, MF_SEPARATOR, 0, NULL);
            AppendMenuW(hMenu, MF_STRING, IDM_TRAY_EXIT, L"Exit");
            SetForegroundWindow(hWnd);
            TrackPopupMenu(hMenu, TPM_RIGHTBUTTON, pt.x, pt.y, 0, hWnd, NULL);
            DestroyMenu(hMenu);
        } else if (lParam == WM_LBUTTONDBLCLK) {
            OpenFullDashboard();
        }
        return 0;

    case WM_COMMAND:
        if (LOWORD(wParam) == IDM_TRAY_OPEN_DASHBOARD) {
            OpenFullDashboard();
        } else if (LOWORD(wParam) == IDM_TRAY_TOGGLE_OVERLAY) {
            ToggleOverlayMode(!g_overlayMode);
        } else if (LOWORD(wParam) == IDM_TRAY_EXIT) {
            SaveSettings();
            PostQuitMessage(0);
        }
        return 0;

    case WM_CLOSE:
        SaveSettings();
        ShowWindow(hWnd, SW_HIDE);
        return 0;

    case WM_SIZE:
        if (g_pd3dDevice != NULL && wParam != SIZE_MINIMIZED) {
            UINT w = (UINT)LOWORD(lParam);
            UINT h = (UINT)HIWORD(lParam);
            if (w > 0 && h > 0) {
                CleanupRenderTarget();
                g_pSwapChain->ResizeBuffers(0, w, h, DXGI_FORMAT_UNKNOWN, 0);
                CreateRenderTarget();
            }
        }
        return 0;

    case WM_SYSCOMMAND:
        if ((wParam & 0xfff0) == SC_KEYMENU)
            return 0;
        break;

    case WM_DESTROY:
        SaveSettings();
        ::PostQuitMessage(0);
        return 0;

    case WM_DPICHANGED:
        {
            UINT newDpi = HIWORD(wParam);
            if (newDpi >= 96) g_dpiScale = (float)newDpi / 96.0f;
            const RECT* r = (RECT*)lParam;
            ::SetWindowPos(hWnd, NULL, r->left, r->top,
                r->right - r->left, r->bottom - r->top,
                SWP_NOZORDER | SWP_NOACTIVATE);
        }
        break;
    }
    return ::DefWindowProcW(hWnd, msg, wParam, lParam);
}

int APIENTRY WinMain(HINSTANCE hInstance, HINSTANCE hPrevInstance, LPSTR lpCmdLine, int nCmdShow)
{
    (void)hPrevInstance; (void)lpCmdLine; (void)nCmdShow;

    SetProcessDpiAwarenessContext(DPI_AWARENESS_CONTEXT_PER_MONITOR_AWARE_V2);
    SetCurrentProcessExplicitAppUserModelID(L"SystemMonitor.HardwareDashboard");

    Gdiplus::GdiplusStartupInput gdiplusStartupInput;
    Gdiplus::GdiplusStartup(&g_gdiplusToken, &gdiplusStartupInput, NULL);

    LoadSettings();
    LoadThemeIcons(hInstance);

    WNDCLASSEXW wc = { sizeof(wc), CS_CLASSDC, WndProc, 0L, 0L, GetModuleHandle(NULL),
                       g_themeIcons[g_currentTheme], NULL, NULL, NULL, L"SystemMonitorClass",
                       g_themeIconsSm[g_currentTheme] };
    ::RegisterClassExW(&wc);
    g_hwnd = ::CreateWindowW(wc.lpszClassName, L"System Monitor", WS_OVERLAPPEDWINDOW,
                             100, 100, 1340, 820, NULL, NULL, wc.hInstance, NULL);
    ::SetWindowTextW(g_hwnd, L"System Monitor");
    ApplyDarkTitleBar(g_hwnd);
    UpdateWindowDpiScale(g_hwnd);
    UpdateAppThemeIcon(g_currentTheme);

    if (!CreateDeviceD3D(g_hwnd)) {
        CleanupDeviceD3D();
        ::UnregisterClassW(wc.lpszClassName, wc.hInstance);
        CleanupThemeIcons();
        Gdiplus::GdiplusShutdown(g_gdiplusToken);
        return 1;
    }

    LoadThemeTextures(g_pd3dDevice);

    ::ShowWindow(g_hwnd, SW_SHOWMAXIMIZED);
    ::UpdateWindow(g_hwnd);

    IMGUI_CHECKVERSION();
    ImGui::CreateContext();
    ImGuiIO& io = ImGui::GetIO();
    io.ConfigFlags |= ImGuiConfigFlags_NavEnableKeyboard;

    // Load Segoe UI Regular, Semibold, and Bold (dynamically rasterized at any size by ImGui 1.93)
    if (GetFileAttributesA("C:\\Windows\\Fonts\\segoeui.ttf") != INVALID_FILE_ATTRIBUTES)
        g_fontRegular = io.Fonts->AddFontFromFileTTF("C:\\Windows\\Fonts\\segoeui.ttf", 15.0f);
    if (!g_fontRegular) g_fontRegular = io.Fonts->AddFontDefault();

    if (GetFileAttributesA("C:\\Windows\\Fonts\\seguisb.ttf") != INVALID_FILE_ATTRIBUTES)
        g_fontSemiBold = io.Fonts->AddFontFromFileTTF("C:\\Windows\\Fonts\\seguisb.ttf", 15.0f);
    if (!g_fontSemiBold) g_fontSemiBold = g_fontRegular;

    if (GetFileAttributesA("C:\\Windows\\Fonts\\segoeuib.ttf") != INVALID_FILE_ATTRIBUTES)
        g_fontBold = io.Fonts->AddFontFromFileTTF("C:\\Windows\\Fonts\\segoeuib.ttf", 15.0f);
    if (!g_fontBold) g_fontBold = g_fontSemiBold;

    // Load 5 curated OSD HUD fonts (with safe fallback to Segoe UI Semibold)
    g_osdFonts[0] = g_fontSemiBold;
    const char* osdFontPaths[4] = {
        "C:\\Windows\\Fonts\\CascadiaMono.ttf",
        "C:\\Windows\\Fonts\\bahnschrift.ttf",
        "C:\\Windows\\Fonts\\consolab.ttf",
        "C:\\Windows\\Fonts\\segoeuil.ttf"
    };
    for (int i = 0; i < 4; i++) {
        if (GetFileAttributesA(osdFontPaths[i]) != INVALID_FILE_ATTRIBUTES) {
            g_osdFonts[i + 1] = io.Fonts->AddFontFromFileTTF(osdFontPaths[i], 15.0f);
        }
        if (!g_osdFonts[i + 1]) g_osdFonts[i + 1] = g_fontSemiBold;
    }

    ImGui_ImplWin32_Init(g_hwnd);
    ImGui_ImplDX11_Init(g_pd3dDevice, g_pd3dDeviceContext);

    InitHardwareInfo();
    InitSystemTray(g_hwnd);
    RegisterUserHotkey(g_hwnd);
    CheckAutoStartStatus();
    UpdateAppThemeIcon(g_currentTheme);

    bool done = false;
    while (!done) {
        MSG msg;
        while (::PeekMessage(&msg, NULL, 0U, 0U, PM_REMOVE)) {
            ::TranslateMessage(&msg);
            ::DispatchMessage(&msg);
            if (msg.message == WM_QUIT)
                done = true;
        }
        if (done) break;

        // Avoid burning GPU while hidden in tray
        if (!IsWindowVisible(g_hwnd)) {
            Sleep(50);
            UpdateMetrics(0.05f);
            continue;
        }

        UpdateMetrics(io.DeltaTime);

        ImGui_ImplDX11_NewFrame();
        ImGui_ImplWin32_NewFrame();
        ImGui::NewFrame();

        RenderAppUI();

        ImGui::Render();
        const float clear_color[4] = { 0.043f, 0.055f, 0.078f, 1.00f };
        g_pd3dDeviceContext->OMSetRenderTargets(1, &g_mainRenderTargetView, NULL);
        g_pd3dDeviceContext->ClearRenderTargetView(g_mainRenderTargetView, clear_color);
        ImGui_ImplDX11_RenderDrawData(ImGui::GetDrawData());

        g_pSwapChain->Present(1, 0);
    }

    SaveSettings();

    if (g_pdhQuery) {
        PdhCloseQuery(g_pdhQuery);
        g_pdhQuery = NULL;
    }
    CleanupThermalSensors();

    for (int i = 0; i < 5; i++) {
        if (g_themeLogoSRV[i]) {
            g_themeLogoSRV[i]->Release();
            g_themeLogoSRV[i] = nullptr;
        }
    }

    CleanupSystemTray();
    UnregisterHotKey(g_hwnd, HOTKEY_TOGGLE_OVERLAY);

    ImGui_ImplDX11_Shutdown();
    ImGui_ImplWin32_Shutdown();
    ImGui::DestroyContext();

    CleanupDeviceD3D();
    ::DestroyWindow(g_hwnd);
    ::UnregisterClassW(wc.lpszClassName, wc.hInstance);
    CleanupThemeIcons();

    Gdiplus::GdiplusShutdown(g_gdiplusToken);
    return 0;
}
