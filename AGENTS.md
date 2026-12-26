# AGENTS.md

本文件是 `DeepSonar-Vulnology` 仓库内编码 Agent 的操作手册：明确事实入口、形式化验证红线、许可边界、测试审计门禁与协作纪律。实现事实以源码、[`lakefile.toml`](lakefile.toml)、[`lean-toolchain`](lean-toolchain) 与 [`DeepSonarVulnologyTests/`](DeepSonarVulnologyTests/) 为准；**实现违反已采纳规范时必须登记缺陷，不得改写规范迎合 bug**。

> `CLAUDE.md` 是指向本文件的 Git 相对符号链接（`CLAUDE.md -> AGENTS.md`），不另维护副本。

## 快速导航（不可绕过红线）

| 主题 | 核心要求 | 事实入口 |
| --- | --- | --- |
| 零妥协健全性 | 严禁 `sorry`、`admit`、自定义 `axiom`、`unsafe`、`implemented_by`、`@[extern`；公理仅限 `propext`、`Classical.choice`、`Quot.sound` | [`Audit.lean`](DeepSonarVulnology/Core/Audit.lean) · [`Lint.lean`](DeepSonarVulnologyTests/Lint.lean) |
| 许可证净室红线 | 本仓采用 `LicenseRef-DeepSonar-Proprietary`；严禁拷贝或改写非商业许可仓库（如 `chainreactors/vulnology` 的 PolyForm Noncommercial 代码） | [`LICENSE`](LICENSE) |
| 反过度声明底线 | 轨迹见证规则（`mode = .witness`）禁止证明 `expect: "safe"`；每条关键阻断定理必须配 `expect_proof_error` 编译期拒绝测试 | [`Assert.lean`](DeepSonarVulnologyTests/Assert.lean) · [`Proofs.lean`](DeepSonarVulnologyTests/Proofs.lean) |
| 前提诚实原则 | 内核验证器与上游桥接层绝不替模型补填或伪造布尔前提；缺字段或摘要不匹配必须 fail closed 并返回精确 `failed_gates` | [`Kernel.lean`](DeepSonarVulnology/Runner/Kernel.lean) · [`Types.lean`](DeepSonarVulnology/Runner/Types.lean) |
| 不向后兼容 | 只维护当前目标契约；淘汰旧字段、旧规则或旧编码路径时直接删除，不保留 shim、fallback 或兼容别名 | [`DESIGN.md`](DESIGN.md#不向后兼容) |
| 强制验证门禁 | 提交前必须全绿通过 `lake build`、`lake build DeepSonarVulnology`、`lake test`、`lake lint` | [`.github/workflows/ci.yml`](.github/workflows/ci.yml) |
| 三仓职责边界 | 业务定级与门禁口径真相在 `DeepSonar-Skills`；本仓只负责形式化证明与进程内内核校验；调度执行与持久化在 `DeepSonar` | [`DESIGN.md`](DESIGN.md#2-三仓分工与四层验证真相) |
| 提交与分支纪律 | 分支仅用 `feat/`、`fix/`、`docs/`、`refactor/`、`test/`、`chore/`（禁 AI 工具前缀）；简体中文详尽 commit body；按模块拆分；无 `Co-Authored-By` | 本文件「提交与交付纪律」 |

## 事实入口（改动前按序核对）

1. [`DESIGN.md`](DESIGN.md)：当前 as-built 架构摘要、四层验证真相、公理与源码绑定安全硬门、35 条内核规则全景与开放边界。
2. [`LESSONS.md`](LESSONS.md)：本仓在 Lean 4.19.0、进程内内核、Git SHA-256 仓库与 DeepSonar 联调中的实操经验（操作经验，与本文件冲突时以本文件为准）。
3. [`lakefile.toml`](lakefile.toml) 与 [`lean-toolchain`](lean-toolchain)：锁定 Lean 4 工具链（`leanprover/lean4:v4.37.1`）、零第三方 Lean 依赖配置与原生 `testDriver` / `lintDriver`。
4. [`DeepSonarVulnology/Runner/Registry.lean`](DeepSonarVulnology/Runner/Registry.lean)：全部注册内核规则、别名、验证模式（`decidable` / `witness`）与父级提升链的单一代码真相源。
5. 上游口径与消费方：
   - 漏洞定义与域门禁真相源：`SummerSec/DeepSonar-Skills`（`vuln-definitions*`、`shared/finding-schema.md`、`shared/severity-policy.md`）
   - 调度器消费方：`SummerSec/DeepSonar`（`apps/scheduler/src/vulnology-client.ts`、`vulnology-gate.ts`、`verify.ts`）

## 核心工程约束

### 1. 形式化建模红线

- **只用纯 Init 零外部依赖**：不得引入 Mathlib 或非必要第三方 Lake 依赖，保证全量编译与常驻 `.olean` 加载在秒级完成。
- **区分可判定与轨迹见证**：
  - 有限布尔/算术/边界判定使用 `DecidableClaim`（`eval e = true ↔ Claim e`），支持 `expect: "vulnerable"` 与 `expect: "safe"`。
  - 存在量词与执行轨迹类模型（并发竞态、TOCTOU、UAF、Double-Free、业务逻辑重放）必须使用 `Transition.Trace` + `fromWitnessTrue`（`eval e = true → P e`）并标记 `mode := .witness`，内核运行器必须硬拒绝 `expect: "safe"`。
- **解析与诊断同源**：`Registry.lean` 中同一规则的 `encode`（构造内核 `Expr`）、`diagnose`（输出 `failed_gates`）与 `classifyState` 必须复用同一个 JSON 解析函数，防止编码与诊断口径漂移。
- **不把营销覆盖率当价值**：禁止批量生成无运行时入口、无数学/状态机实质约束的空壳 CWE 文件。新增规则必须对应 `DeepSonar-Skills` 真实门禁、高频 CWE 提升链或明确的数学/轨迹判定需求。

### 2. 宿主边界安全红线

- **源码绑定强制校验**：凡请求包含 `sources`，宿主边界（`Types.lean`）必须逐级使用 `IO.FS.realPath` 拒绝绝对路径、空段、`..` 穿越与任何符号链接，强制共享 8 MiB 读取预算，并用原生纯 Lean 4 `Core.Sha256` 核对真实字节区间摘要；`cas_blob` 模式必须显式传入 `--blob-dir`（或 `DEEPSONAR_VULNOLOGY_BLOB_DIR`）并严格校验受管不可变 URI 与内嵌 SHA-256。
- **内核零信任加载**：`Kernel.lean` 加载 `.olean` 环境必须固定 `trustLevel := 0`，并通过 `Environment.addDeclCore` 提交真实 Lean 4 C++ 内核检验，检验完成后立即对主定理与全部提升定理执行 `CollectAxioms.collect` 审计。

### 3. 新增或修改规则的标准流程

每新增或修改一条形式化规则，必须同步完成以下 5 步，缺一不可：

1. **形式化与证明**：在 `Gates/`、`Domains/` 或 `Mechanisms/` 编写命题、判定函数与可靠性定理（及必要的父级提升定理与阻断铁律定理）。
2. **注册与导出**：在 [`Registry.lean`](DeepSonarVulnology/Runner/Registry.lean) 注册 `adapterImports`、编码器、诊断器与 `registry` 条目，并在 [`DeepSonarVulnology.lean`](DeepSonarVulnology.lean) 导出模块。
3. **编译期正反例与公理审计**：在 [`Proofs.lean`](DeepSonarVulnologyTests/Proofs.lean) 增加 `#check_clean_axioms`、正例证明与至少 1 条 `expect_proof_error` 过度声明拒绝测试。
4. **端到端内核用例**：在 [`Main.lean`](DeepSonarVulnologyTests/Main.lean) 增加经 `verifyRequest` 走真实 Lean 4 C++ 内核的正例与反例断言（含 `lifted_parents` 与 `failed_gates` 校验）。
5. **文档与全绿验证**：规则总数或契约字段变化时同步更新 [`DESIGN.md`](DESIGN.md) 与 [`README.md`](README.md)，并执行全量验证命令。

## 验证命令

```bash
lake build                        # 编译原生验证器可执行文件
lake build DeepSonarVulnology     # 编译全部形式化库模块
lake test                         # 编译正反例定理并执行 SHA-256 与端到端内核用例
lake lint                         # 扫描禁止关键字并审计全部注册规则的内核公理集合
```

改动 `Runner/` 协议或 CLI 参数时，必须额外执行 `verify`、`serve`（多条 JSONL）与符号链接拒绝的实测。

## 提交与交付纪律

- **仓库哈希格式**：本仓库在 GitHub 上使用 `object-format=sha256`；克隆或初始化新工作副本时保持 SHA-256 对象格式，推送遇到 HTTP/2 异常时使用 `git -c http.version=HTTP/1.1 push`。
- **提交规范**：
  - 使用约定式提交 + 简体中文主题（如 `feat(mechanisms): ...`、`fix(runner): ...`、`docs(design): ...`）。
  - 提交正文详尽列出改动文件、具体变更与原因；多模块独立改动按依赖顺序拆分为多次提交。
  - 使用用户既有的 Git 身份配置（`SummerSec`），不擅自修改全局 `git config`，不附加任何 AI `Co-Authored-By` 署名。
- **如实汇报**：汇报严格区分「已完成 / 部分完成」与「已验证 / 未验证 / 失败」；引用具体命令、测试数量、审计规则数与提交号，不把编译通过写成运行验证通过。
