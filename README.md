# DeepSonar-Vulnology

DeepSonar 原生 Lean 4 形式化漏洞与门禁验证内核。

本项目将 [DeepSonar-Skills](https://github.com/SummerSec/DeepSonar-Skills) 的跨域证成门禁（G1–G5）、五大专项域门禁、全部 14 类漏洞机理（8 类通用机理 + 6 类 Web 扩展类型）、§7/§8 数据规模敏感度矩阵与调整条款、数学边界模型与执行轨迹见证模型编译为 Lean 4 机器可证明规则，通过进程内 Lean 4 内核完成校验、父级分类提升与公理审计，供 [DeepSonar](https://github.com/SummerSec/DeepSonar) 调度器调用。

## 架构层次

按 `DeepSonar-Skills/vuln-definitions/references/claim-gates.md` 的判定顺序组织，冲突时始终取更严的一方：

`域资产范围 → 跨域 G1–G5 证成门禁 → 域专项门禁 → 机理原语 → 报告策略`

| 目录 | 职责 |
|---|---|
| `DeepSonarVulnology/Core/` | 可判定/单向见证组合子、公理审计白名单（仅 `propext` / `Classical.choice` / `Quot.sound`）、纯 Lean 4 SHA-256 |
| `DeepSonarVulnology/Theories/` | 状态转移系统（`Transition.Trace`、`ReachableViolation`）、整数区间相交、变换方向与缓冲区边界理论 |
| `DeepSonarVulnology/Gates/` | 跨域证成门禁（G1–G5）、三态互斥定理（成立 / 信息性 Fact / 证据不足）、`platform_verifier` 确定性复现预言机（`PlatformOracle.lean`）与失败门禁诊断 |
| `DeepSonarVulnology/Domains/` | 全局报告铁律（`confidence=low` / `severity=none` / `ch_only` 拒绝）、§7/§8 规模敏感度矩阵与 ADJ 调整条款、五大域门禁（Web / OpenHarmony / Chrome / Database / Mobile） |
| `DeepSonarVulnology/Mechanisms/` | 内存越界、算术溢出、并发/TOCTOU 与 UAF/Double-Free/配额重放轨迹见证、全部 14 类 `vuln_type` 机理、`secrets/authz` 消歧与 A7 路由定理、统一 Finding 合成 |
| `DeepSonarVulnology/Runner/` | 进程内 Lean 4 C++ 内核验证器（35 条规则、`verify` / `serve` / `list`）、宿主侧 SHA-256 与防符号链接 `workspace` / `cas_blob` 证据绑定 |
| `DeepSonarVulnologyTests/` | 编译期正例证明、`expect_proof_error` 过度声明拒绝测试、SHA-256 向量与端到端内核测试、`lake lint` 公理审计 |

## 快速开始

安装 [Elan](https://lean-lang.org/install/) 后，`lake` 会自动激活 `lean-toolchain` 锁定的 Lean `v4.37.1`。

```bash
lake build   # 编译原生验证器可执行文件
lake test    # 编译证明与过度声明拒绝测试，执行 SHA-256 与端到端内核用例
lake lint    # 扫描 sorry/axiom/unsafe 并审计全部注册定理公理集合
```

## 命令行用法

```bash
# 查看所有支持的规则、别名、验证模式（decidable / witness）与父级提升链
lake exe deepsonar-vulnology list

# 单次验证 JSON 请求（支持文件或标准输入，可选 --base-dir 核验 workspace，--blob-dir 核验 cas_blob）
lake exe deepsonar-vulnology verify evidence.json --base-dir /path/to/repo --blob-dir /path/to/blobs

# 常驻 JSONL 服务模式（仅加载一次 .olean，供 DeepSonar Scheduler 毫秒级调用）
lake exe deepsonar-vulnology serve --base-dir /path/to/repo --blob-dir /path/to/blobs < requests.jsonl
```

### 示例 1：缓冲区越界读（`CWE-125` → 自动提升 `CWE-119`）

```bash
echo '{"cwe":"CWE-125","evidence":{"in_scope":true,"extent":16,"offset":16,"op":"read"}}' \
  | lake exe deepsonar-vulnology verify
```

### 示例 2：Use-After-Free 轨迹见证（`CWE-416` → 自动提升 `CWE-404`）

```bash
echo '{"cwe":"CWE-416","evidence":{"in_scope":true,"events":["alloc","free","use"]}}' \
  | lake exe deepsonar-vulnology verify
```

### 示例 3：DeepSonar 统一 Finding 门禁（`finding.gate`）

提交 `claim`（G1–G5）、`domain`（`web` / `openharmony` / `chrome` / `database` / `mobile`）、`domain_gate`、`severity`、`confidence`、`report_policy` 与可选 `platform_oracle`（配合 `sources` 中的 `cas_blob` 锚定），返回 `verdict`、`reportable`、`claim_state`、`failed_gates`、`axioms` 与 `verified_sources`。

### 示例 4：`platform_verifier` 确定性复现预言机（`platform.oracle`）

通过 `--blob-dir`（或环境变量 `DEEPSONAR_VULNOLOGY_BLOB_DIR`）绑定攻击与对照 `cas_blob` 不可变对象，支持 `exit_code_crash`、`differential_response`、`oast_receipt`、`log_pattern` 四类预言机，拒绝调用方自报 `attack_artifact_anchored`、`control_artifact_anchored` 与 `digests_distinct`。

## 许可证

本仓库沿用 DeepSonar 专有许可条款，详见 [LICENSE](LICENSE)（`LicenseRef-DeepSonar-Proprietary`）。
