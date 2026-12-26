# DeepSonar-Vulnology Design

> 状态：**当前主线 as-built 架构执行摘要与演进边界**。实现、形式化验证与外部调度联调分开记录。
> 同步日期：2026-12-26
> **事实入口**：本文为架构执行摘要；操作红线与开发流程见 [`AGENTS.md`](AGENTS.md)，工程踩坑与复盘见 [`LESSONS.md`](LESSONS.md)。实现事实以源码、[`lakefile.toml`](lakefile.toml)、[`Registry.lean`](DeepSonarVulnology/Runner/Registry.lean) 和 [`DeepSonarVulnologyTests/`](DeepSonarVulnologyTests/) 为准；**实现违反已采纳规范时登记缺陷，不改写规范迎合 bug**。

---

## 目录

1. [设计判断与核心理念](#1-设计判断与核心理念)（含[条件可靠性边界](#条件可靠性边界)、[优化人的注意力](#优化人的注意力)、[不向后兼容](#不向后兼容)）
2. [三仓分工与四层验证真相](#2-三仓分工与四层验证真相)
3. [判定优先级、三态互斥与全局铁律](#3-判定优先级三态互斥与全局铁律)
4. [两类验证模式与反过度声明架构](#4-两类验证模式与反过度声明架构)
5. [宿主源码绑定与公理审计安全硬门](#5-宿主源码绑定与公理审计安全硬门)
6. [运行协议与 DeepSonar 调度器集成契约](#6-运行协议与-deepsonar-调度器集成契约)
7. [当前规则覆盖全景（35 条内核规则）](#7-当前规则覆盖全景35-条内核规则)
8. [当前边界与开放演进](#8-当前边界与开放演进)

---

## 1. 设计判断与核心理念

`DeepSonar-Vulnology` 的产品定位是 **「把 `DeepSonar-Skills` 门禁手册与高价值漏洞数学/轨迹原语编译为 Lean 4 机器可证明内核」**。

在安全研究与自动化审计中，大模型最常犯的错误不是「不知道某个 CWE 的教科书定义」，而是：把弱信号当实害、把不相交的算术区间写成整数溢出、把 `MiraclePtr PROTECTED` 或 `third_party_*` 报成有效洞、把公开数据全量导出抬成 `critical`、或在仅有一条未触发轨迹时宣称系统安全。本系统用 Lean 4 类型检查内核把这些规则从「提示词约束」升级为「数学硬门」。

### 条件可靠性边界

网络安全是经验学科，没有天然物理公理。本系统**不宣称**证明物理世界绝对无洞，也**不能**用 Lean 4 内核凭空验证上游 Agent 自填布尔字段的真实性。

本系统严格保证 **条件可靠性（Conditional Soundness）**：

1. **宿主边界事实核验**：若提供源码切片，宿主层用真实 SHA-256 与防符号链接检查把输入绑定到具体字节。
2. **推理链零漏洞**：从显式前提、算术区间、缓冲区偏移或状态转移轨迹到漏洞结论、父级 CWE 提升与可报告判定，全部由 Lean 4 C++ 内核（`trustLevel := 0`）检验并通过公理审计。
3. **失败可行动**：命题不成立时返回精确的 `failed_gates` 列表，暴露到底是哪一条门禁或哪一项前提失效，而不是隐藏在模糊自然语言里。

### 优化人的注意力

沿用 DeepSonar 的核心设计理念：**在授权、安全、正确性与可追溯性成立的前提下，用尽可能少的人类注意力，交付尽可能多的有效成果。**

- 把 30 余份 Markdown 门禁与定级细则压缩为毫秒级确定的机器裁决，减少人工复核「明显不合规 Finding」的注意力消耗。
- 仅在内核裁决明确拒绝时向 Agent 回传精确失败门禁码（例如 `G2.arithmetic_interval_disjoint_or_incomplete`、`Chrome.GateC.MiraclePtr_PROTECTED`、`Policy.web_ch_only_rejects_medium_low`），支持 Agent 自主修正或诚实收敛，不把无谓的规则核对转嫁给人类。

### 不向后兼容

所有形式化模型与 JSON 协议只定义当前目标契约，不保留向后兼容层、旧字段别名回退或兼容模式。规则契约演进时同步更新模型、注册表、测试与文档，旧请求无法满足新契约时必须 fail closed。

---

## 2. 三仓分工与四层验证真相

### 三仓职责边界

| 仓库 | 唯一职责 | 不能做什么 |
| --- | --- | --- |
| **`DeepSonar-Skills`** | 漏洞定义、五大域门禁、定级矩阵与审计方法论的业务口径源 | 不充当强制执行的数学验证内核 |
| **`DeepSonar-Vulnology`**（本仓） | 将门禁、机理、数学与轨迹原语编译为 Lean 4 定理，提供进程内内核校验器 | 不持有数据库、沙箱、凭据或调度副作用；不伪造前提 |
| **`DeepSonar`** | 可信执行内核、沙箱与宿主字节核验、Verify 状态机、持久化与报告投影 | 不在 TypeScript 里重复手写无定理背书的证明逻辑 |

### 本仓四层架构与职责

```text
域资产范围 → 跨域 G1–G5 证成门禁 → 五大专项域门禁 → 机理原语 → 严重度矩阵与报告策略
                                          ↓
                             Lean 4 C++ 内核检验 + 公理审计
```

| 层 | 目录 | 核心模块 | 职责 |
| --- | --- | --- | --- |
| **内核原语与理论层** | `Core/`、`Theories/` | `Verify.lean`、`Audit.lean`、`Sha256.lean`、`TransitionSystem.lean`、`Arithmetic.lean` | 可判定/单向见证组合子、公理白名单、纯 Lean 4 SHA-256、有限轨迹状态机、闭区间相交与边界不等式 |
| **跨域证成与预言机门禁层** | `Gates/` | `ClaimGates.lean`、`PlatformOracle.lean` | 对齐 `claim-gates.md` G1–G5、三态互斥定理、`platform_verifier` 确定性复现预言机与精确失败诊断 |
| **域门禁与策略层** | `Domains/` | `Policy.lean`、`SeverityMatrix.lean`、`Web.lean`、`OpenHarmony.lean`、`Chrome.lean`、`Database.lean`、`Mobile.lean` | 全局报告铁律、§7 规模敏感度矩阵、§8 ADJ 调整条款与五大专项域门禁 |
| **机理与运行器层** | `Mechanisms/`、`Runner/` | `MemoryBounds.lean`、`ArithmeticOverflow.lean`、`TraceLifecycle.lean`、`CoreEight.lean`、`WebExtensions.lean`、`HighFreqCwe.lean`、`UnifiedFinding.lean`、`Types.lean`、`Registry.lean`、`Kernel.lean`、`Main.lean` | 全部 14 类 `vuln_type`、6 项高频 CWE 与父级提升链、统一 Finding 合成、宿主源码绑定与 `verify`/`serve`/`list` CLI |

---

## 3. 判定优先级、三态互斥与全局铁律

### 冲突取严原则

对齐 `DeepSonar-Skills/vuln-definitions/references/claim-gates.md`，`UnifiedFinding.lean` 将跨层条件以逻辑合取形式化为 `FormalFindingReportable`：

- `ClaimEstablished e.claim ∧ DomainGatePayloadHolds e.domainGate ∧ ReportableByPolicy e.toPolicyEvidence ∧ PlatformOracleHoldsOpt e.platformOracle`
- 任一层失败，整条 Finding 不可报告（`failed_claim_blocks_finding`、`failed_platformOracle_blocks_finding`、`strictest_conflict_wins`）。

### 证成三态互斥定理（`ClaimGates.lean`）

对任意 `ClaimEvidence`，系统证明以下三态两两互斥：

1. `ClaimEstablished`（成立）：G1–G5 全过且未标记为「确认无安全影响」，允许进入定级。
2. `InformationalFact`（信息性 Fact）：已确认只读、内容可公开、无已证实安全影响，仅记 Fact，不得写 Finding。
3. `InsufficientEvidence`（证据不足）：待核，不得冒充 `none`，也不得写 Finding。

### 全局不可违背铁律（均由 Lean 4 定理证明）

- `low_confidence_never_reportable`：`confidence = low` 在任何域、任何报告策略下永不可写正式 Finding。
- `none_severity_never_reportable`：`severity = none` 永不可写正式 Finding。
- `web_chOnly_rejects_medium_low`：Web 域默认 `ch_only` 模式下，`medium` 与 `low` 永不可写正式 Finding（四大专项域 OH / Chrome / DB / Mobile 官方四档可报）。
- `designedPublic_always_none`：设计上公开的数据无论规模多大（含 `full_dump`），§7 矩阵结果恒为 `none`。
- `exactDuplicate_blocks_severityClaim` / `unreratedRegression_blocks_severityClaim`：完全重复（`ADJ-B2`）与未按绕过后实际影响重评的修复绕过（`ADJ-B1`）均阻断严重度门禁。
- `aiAgent_execSink_routes_to_rce`（A7 边界）：AI/Agent 注入到达服务端执行 sink 时不得归入 `ai-agent`，必须路由至 `rce`。
- `unabusable_credential_never_secrets` / `both_root_causes_must_split`：`secrets` 与 `authz` 按四步消歧定理判定，凭据不可滥用永不归 `secrets`，双根因独立成立必须拆条。

---

## 4. 两类验证模式与反过度声明架构

| 模式 | 适用范围 | 可靠性签名 | `expect: "vulnerable"` | `expect: "safe"` |
| --- | --- | --- | --- | --- |
| `decidable` | 门禁、策略、矩阵、缓冲区越界、算术区间、机理结构体判定 | `∀ e, eval e = true ↔ P e` | 通过 `fromCheckTrue` 证明 `P e` | 通过 `fromCheckFalse` 证明 `¬ P e` |
| `witness` | 并发竞态/TOCTOU（`CWE-362/367`）、UAF（`CWE-416`）、Double-Free（`CWE-415`）、业务逻辑配额重放（`mech.logic-replay`） | `∀ e, eval e = true → P e` | 通过 `fromWitnessTrue` 证明存在可达违规轨迹 | **内核硬拒绝**（`Witness.cannot_prove_safety_from_single_trace`） |

编译期通过 [`Assert.lean`](DeepSonarVulnologyTests/Assert.lean) 提供的 `expect_proof_error`（显式关闭 `Lean.Elab.async` 同步检查），在每次 `lake test` 时验证 20 类典型过度声明必然无法通过 Lean 4 类型检查。

---

## 5. 宿主源码绑定与公理审计安全硬门

### 宿主侧源码绑定（`Runner/Types.lean`）

对齐 DeepSonar `docs/EVIDENCE_TRACE.md` 的留存字节核验边界：

- 拒绝空路径、绝对路径、反斜杠与 `..` 路径段。
- 对相对路径每一级前缀调用 `IO.FS.realPath`，与规范 `baseDir` 拼接路径逐字符比对，彻底拦截目录级与文件级符号链接。
- 跨单次请求全部 `sources` 共享 8 MiB 读取预算，超限直接拒绝。
- 支持 `workspace` 与 `cas_blob` 两类来源：`workspace` 仅允许 `path` 并相对 `--base-dir` 核验；`cas_blob` 仅允许 `blob_uri` 并相对 `--blob-dir`（或环境变量 `DEEPSONAR_VULNOLOGY_BLOB_DIR`）核验，严格匹配 DeepSonar `blob-store/keys.ts` 的三种受管不可变 URI（`shared-assets/sha256/<2-hex>/<64-hex>`、`workspace-snapshots/sha256/<2-hex>/<64-hex>`、`traffic-evidence/<uuid>/<uuid>/<2-hex>/<64-hex>`），拒绝 `.<uuid>` 暂存后缀、大写十六进制、错误分片与 URI 内嵌摘要不一致。
- 使用纯 Lean 4 原生 `Core.Sha256`（由前 64 个素数平方根/立方根定义推导初值与轮常量，已通过 NIST FIPS 180-4 向量校验）核对精确字节区间 `[start_byte, end_byte)` 的 SHA-256；`cas_blob` 切片额外要求 `slice_sha256` 并同时校验整文件 SHA-256。

### 进程内内核检验与公理审计（`Runner/Kernel.lean` & `Tests/Lint.lean`）

- 进程启动时以 `trustLevel := 0` 一次性加载预编译 `.olean` 模块（`serve` 模式单次校验耗时 1–5 ms）。
- 每次验证将构造出的定理与链式父级提升定理逐条调用 `Environment.addDeclCore` 送入真实 Lean 4 C++ 内核。
- 通过后调用 `CollectAxioms.collect` 核对所有参与证明的声明，若依赖 `propext`、`Classical.choice`、`Quot.sound` 之外的任何公理（包括 `sorryAx`、`Lean.ofReduceBool`、`Lean.trustCompiler` 或自定义公理），立即拒绝并报错。
- `lake lint` 额外扫描全仓源码，禁止出现 `sorry`、`admit`、`axiom`、`unsafe`、`implemented_by`、`@[extern`。

---

## 6. 运行协议与 DeepSonar 调度器集成契约

### CLI 与 JSONL 协议

- `deepsonar-vulnology list`：输出全部 35 条规则的 `id`、`aliases`、`mode` 与 `lifts`。
- `deepsonar-vulnology verify [file] [--base-dir DIR] [--blob-dir DIR] [--olean-dir DIR]`：单次校验并按 `proved`/`safe` 返回退出码 0，其余返回 1。
- `deepsonar-vulnology serve [--base-dir DIR] [--blob-dir DIR] [--olean-dir DIR]`：常驻行分隔 JSONL 守护进程，一次加载 `.olean` 持续服务。

`--blob-dir` 未传时回退读取 `DEEPSONAR_VULNOLOGY_BLOB_DIR`；未配置目录时拒绝任何 `cas_blob` 源绑定请求。

请求 JSON 字段：`rule`（或 `cwe`）、`expect`（默认 `"vulnerable"`）、可选 `sources`、`evidence`。
响应 JSON 字段：`verdict`（`proved` / `safe` / `rejected`）、`rule`、`reportable`、`claim_state`、`lifted_parents`、`failed_gates`、`axioms`、`verified_sources`、`elapsed_ms`、`error`。

### DeepSonar 调度器接入模式

DeepSonar 调度器通过 `apps/scheduler/src/vulnology-client.ts` 与 `vulnology-gate.ts` 复用常驻 `serve` 子进程，并挂载于 `verify.ts` 的三条确认主路径（仅在 `strategy.ok` 时触发）：

- **试用兼容观察模式（当前默认）**：`DEEPSONAR_VULNOLOGY_ENABLED=true`、`DEEPSONAR_VULNOLOGY_ENFORCE=false`、`DEEPSONAR_VULNOLOGY_REQUIRE_REQUEST=false`；与原有 `fact_first` 流程并行兼容，始终记录并向 Agent 透传 `formal_verified`、`mode`、`failed_gates` 与 `correction_hint`，不阻断原有收口；留空 `DEEPSONAR_VULNOLOGY_BIN` 时自动探测 `/usr/local/bin/deepsonar-vulnology`、同级构建目录或 `PATH`。
- **硬门阻断模式**（`ENFORCE=true`）：对显式提交的 `vulnology` 块执行硬门校验，未通过或验证器不可用时 fail closed 阻断确认；配合 `DEEPSONAR_VULNOLOGY_REQUIRE_REQUEST=true` 或 `DEEPSONAR_VULNOLOGY_REQUIRE_FOR_PROFILES`（如 `security.vulnerability`）时缺请求同样阻断。
- **关闭模式**（`ENABLED=false`）：完全跳过形式化核验。

---

## 7. 当前规则覆盖全景（35 条内核规则）

| 分组 | 规则数 | 规则 ID（含主要提升链） |
| --- | --- | --- |
| 统一 Finding、跨域证成与预言机门禁 | 3 | `finding.gate`（Web / OH / Chrome / DB / Mobile + G1–G5 + Policy + 可选 `platform_oracle`）、`claim.gates`（G1–G5）、`platform.oracle`（`exit_code_crash` / `differential_response` / `oast_receipt` / `log_pattern`，拒绝自报 `*_artifact_anchored` 与 `digests_distinct`） |
| §7/§8 严重度矩阵与调整条款 | 1 | `severity.matrix`（`ADJ-E1–E3`、`ADJ-B1/B2`、`ADJ-C1`） |
| 内存越界与整数算术 | 4 | `CWE-125 → CWE-119`、`CWE-787 → CWE-119`、`CWE-119`、`CWE-190/191/681 → CWE-682` |
| 执行轨迹见证（`witness`） | 4 | `CWE-362/367`、`CWE-416 → CWE-404`、`CWE-415 → CWE-404`、`mech.logic-replay` |
| 八类通用机理（`wb-*`/`bb-*`） | 10 | `mech.injection → CWE-74`、`mech.rce`、`mech.ssrf`、`CWE-862 → 285 → 284`、`CWE-863 → 285 → 284`、`mech.authz → 284`、`mech.deserialization`、`mech.file-access`、`mech.xxe`、`mech.secrets` |
| 六类 Web 扩展类型 | 6 | `mech.client-side`、`mech.logic-flaw`、`mech.ai-agent`、`mech.component`、`mech.cloud-native`、`mech.crypto` |
| 六项高频补充 CWE | 7 | `CWE-306 → CWE-287`、`CWE-287`、`CWE-352`、`CWE-23 → CWE-22`、`CWE-36 → CWE-22`、`CWE-78 → 77 → 74`、`CWE-77 → 74` |

---

## 8. 当前边界与开放演进

- **已交付**：零第三方依赖 Lean 4.37.1 形式化库、35 条内核验证规则（含 `platform.oracle` 与 `cas_blob` 不可变证据锚定）、136 项端到端测试、20 项编译期过度声明拒绝、零 `sorry` / 零自定义公理审计、GitHub Actions CI 以及 DeepSonar 调度器常驻 `serve` 接入分支。
- **未交付 / 外部依赖**：
  - **宿主命令执行回执（`execution_assurance`）**：本仓只负责在前提给定后保证逻辑链与 `workspace` / `cas_blob` 字节绑定无误；动态复现命令的宿主级签发回执属于 DeepSonar RuntimeHost 后续演进能力。
  - **主仓调度器联调升级**：DeepSonar 主仓需同步升级 `deploy/Dockerfile.scheduler` 的 `LEAN_VERSION` / `VULNOLOGY_COMMIT`，并在 `vulnology-client.ts`、`vulnology-gate.ts` 中透传 `--blob-dir`、`cas_blob` 与 `platform_oracle`。
  - **规则自动同步校验**：`DeepSonar-Skills` 条款演化后，当前需人工或 Agent 同步更新本仓 Lean 模型，后续可增加跨仓条款 ID 一致性检查脚本。
  - **独立第三方微内核复验**：当前由 Lean 4 官方 C++ 内核（`trustLevel := 0`）验证并执行公理审计；若未来需要外部导出证明证书再检（如 `lean4export` / 外部检查器），可在 `Runner/` 新增导出子命令。
