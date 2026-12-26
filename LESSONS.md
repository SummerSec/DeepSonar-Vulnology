# 经验：构建与联调 DeepSonar-Vulnology 形式化验证内核

> 来源：2026-12-12 `DeepSonar-Vulnology` 从零构建与 `DeepSonar` 调度器联调期。写法：每条均为「发生了什么 → 结论 → 下次怎么做」。
> 这份文件是操作经验，不是规范；与 [`AGENTS.md`](AGENTS.md) 冲突时以 [`AGENTS.md`](AGENTS.md) 为准。

## 一、Lean 4.19.0 异步证明 Elaboration 会让 `expect_proof_error` 假绿

- **现象**：初版 [`Assert.lean`](DeepSonarVulnologyTests/Assert.lean) 直接调用 `elabCommand cmd` 后检查 `after.messages.hasErrors`，结果 7 条明明不成立的过度声明定理全部报「竟然通过了类型检查」。
- **原因**：Lean 4.19.0 默认开启 `Lean.Elab.async = true`，`theorem` 的证明体在后台异步任务中检查，`elabCommand` 返回时证明错误尚未写回同步消息日志。
- **结论**：编写任何编译期负例断言宏时，必须显式关闭异步证明任务，否则负例检查会静默失效。
- **下次**：在自定义拒绝断言宏内固定包裹 `withScope (fun sc => { sc with opts := Lean.Elab.async.set sc.opts false })`，并在修改断言宏后用一条合法定理反向验证它会触发报错。

## 二、Node 宿主直接拉起 `deepsonar-vulnology serve` 报错 `process 'lean' exited with code 255`

- **现象**：通过 `lake exe deepsonar-vulnology serve` 运行正常，但 DeepSonar 调度器的 Node 子进程直接 `spawn` 二进制时退出码为 1，且初版客户端没有采集 `stderr`，排障缺少上下文。
- **原因**：`Kernel.lean` 中的 `Lean.findSysroot` 会从 `PATH` 调用 `lean --print-prefix` 定位 sysroot；非交互式子进程默认 `PATH` 不包含 `~/.elan/bin`。
- **结论**：常驻外部二进制在非交互式调度器环境里绝不能假设 shell profile 已生效，且必须采集有界 `stderr` 尾部随错误透出。
- **下次**：子进程客户端默认把 `~/.elan/bin` 兜底拼入 `PATH`（或在容器镜像中固定设置 `LEAN_SYSROOT`），并保留最后 2 KiB `stderr` 附带进退出异常。

## 三、GitHub 远端启用 `object-format=sha256` 导致本地 `sha1` 仓库推送失败

- **现象**：本地 `git init` 默认生成 `sha1` 仓库，向新建空仓 `SummerSec/DeepSonar-Vulnology` 推送时持续报错 `致命错误：接收端不支持这个仓库的哈希算法`。
- **原因**：用 `GIT_TRACE_PACKET=1` 抓包发现远端 `git-receive-pack` 宣告 `object-format=sha256`，与本地 `sha1` 不兼容。
- **结论**：遇到协议层报错不要盲猜凭据或分支问题，直接开 `GIT_TRACE_PACKET=1` 一次看清远端 capability 宣告。
- **下次**：向新建空仓推送前先确认对象格式；遇到 `object-format=sha256` 直接使用 `git init --object-format=sha256 -b main`。

## 四、本机代理环境下 SSH 22 端口被关闭，HTTPS 需要 `HTTP/1.1`

- **现象**：切换到 SSH 远程推送时报 `Connection closed by ... port 22`；HTTPS 默认 HTTP/2 在部分推送场景不稳定。
- **结论**：代理环境中 443 端口 HTTPS 更稳定，配合 `-c http.version=HTTP/1.1` 可避开代理对 HTTP/2 流式上传的兼容性问题。
- **下次**：仓库远程统一使用 HTTPS URL，推送异常时优先带 `-c http.version=HTTP/1.1` 复核。

## 五、Lean 4.19.0 没有 `System.FilePath.symlinkMetadata`，改用 `IO.FS.realPath` 逐级比对更严

- **现象**：初版 `Types.lean` 调用 `cur.symlinkMetadata` 编译报错 `unknown constant`。
- **原因**：Lean 4.19.0 标准库未暴露 `symlinkMetadata`，但内置了 `IO.FS.realPath`。
- **结论**：先规范化 `baseDir`，再对相对路径每一级目录/文件前缀调用 `IO.FS.realPath` 并要求结果与拼接路径完全相等，既能拒绝指向外部的符号链接，也能拒绝指向 `baseDir` 内部的符号链接。
- **下次**：涉及文件边界核验时，优先使用标准库确定存在的 `IO.FS.realPath` 逐级比对，并保留真实的符号链接拒绝端到端测试。

## 六、不要照搬 844 个静态 CWE 百科，先把业务门禁编译进内核

- **现象**：调研 `chainreactors/vulnology` 发现全仓有 4501 个文件、16.4 MB 代码、声明覆盖 844 个 CWE，但接入运行验证器的只有 32 个直接 CWE，其余 812 个在运行时完全调用不到；且原仓采用 `PolyForm Noncommercial 1.0.0` 非商业许可。
- **结论**：照搬 844 个静态 CWE 不仅触发许可证红线，还会把编译体量拖垮；真正能替 DeepSonar 拦住误报的是 `DeepSonar-Skills` 的 G1–G5、五大域门禁、§7/§8 严重度矩阵、数学边界与轨迹见证模型。
- **下次**：新增 CWE 只按「高频实战 + 存在明确提升链或数学/轨迹约束 + 不违背 DeepSonar-Skills 排除口径」三条标准净室纳入。

## 七、跨仓接入 DeepSonar 调度器必须先跑 `ci:unit:file-size`

- **现象**：在 DeepSonar 的 `apps/scheduler/src/verify.ts` 直接增加 12 行调用后，`pnpm ci:unit:file-size` 红灯报错：`verify.ts` 已被棘轮清单锁在 `maxLines=1921`。
- **结论**：对受棘轮门禁保护的核心大文件做功能接入时，不能只顾着往原文件里塞代码，必须把相关数据结构与投影同步拆到独立模块，让原文件行数净减少。
- **下次**：修改 DeepSonar 核心文件前先检查 `file-size` 棘轮清单，新增能力独立成模块（如 `vulnology-client.ts`、`vulnology-gate.ts`、`verify-evidence-state.ts`），把原文件改动压缩到最小接线。

## 八、本机默认 Node v26 与 DeepSonar 测试套件不兼容，必须切到 CI 同款 Node v24

- **现象**：本机默认 `node` 为 `v26.13.0`，跑 DeepSonar `pnpm ci:unit:verify-eligibility` 时在无关模块 `dsh-request-budget.ts` 触发 `ERR_INVALID_ARG_VALUE: options.mode must be 'strip'`。
- **原因**：Node 26 收紧了实验性 `stripTypeScriptTypes` 参数检查，而 DeepSonar CI 与 `fnm` 本地安装的运行基线是 Node `v24.23.0`。
- **结论**：跨仓库跑单测前先核对 `package.json` 的 `engines.node` 与 `fnm list`，不要把 Node 主版本差异误判成代码回归。
- **下次**：验证 DeepSonar 调度器测试套件时统一执行 `eval "$(fnm env)" && fnm use v24.23.0`。

## 九、`git config --global` 缺失会导致新仓库默认回退系统主机名

- **现象**：新建 `DeepSonar-Vulnology` 初次提交时，作者落成了 `sum <sum@sumdeMacBook-Pro.local>`，因为 `SummerSec` 之前只写在 `DeepSonar/.git/config` 局部配置中，本机不存在 `~/.gitconfig`。
- **结论**：新建仓库执行首次提交前，必须先检查 `git config user.name` 与 `git config user.email`，避免推上远端后再变基重写历史。
- **下次**：若遇未配置全局身份，先请用户确认再设置全局配置，绝不擅自改写用户 `git config` 或静默强推。

## 十、`actions/checkout@v4` 无法直接检出 GitHub SHA-256 对象格式仓库

- **现象**：`.github/workflows/ci.yml` 使用 `actions/checkout@v4` 时，在 GitHub Actions 上连续报 `fatal: couldn't find remote ref <64位SHA-256>`。
- **原因**：`actions/checkout@v4` 内部执行裸 `git init`（默认创建 `sha1` 仓库），再 `fetch` 64 位 SHA-256 提交号时被 Git 拒绝。
- **结论**：SHA-256 仓库在 Actions 中必须通过 `git clone` 自动协商 `object-format=sha256`，而不是依赖 `actions/checkout@v4` 的 `git init + fetch`。
- **下次**：在 SHA-256 仓库的工作流里直接使用 `git clone --filter=blob:none` 加 `git checkout --detach "$GITHUB_SHA"` 检出目标提交。

## 十一、Lean 4.19.0 升级到 4.37.1 的 4 处标准库与内核 API 变更

- **现象**：切换 `lean-toolchain` 到 `leanprover/lean4:v4.37.1` 后，全部形式化模型与证明模块零报错通过，仅在 `Core/`、`Runner/` 与 `Lint.lean` 命中 4 处 API 变更：`String.mk` 弃用、`String.trim` 移除、`CollectAxioms.collect` 转为模块内部符号、`Environment.addDeclCore` 新增 `maxRecDepth : USize` 参数。
- **原因**：Lean 4.26+ 将 `String` 裁剪接口重构为返回 `String.Slice` 的 `trimAscii`；Lean 4.33+ 起内核与 `CollectAxioms` 模块收紧了公开导出边界，并显式区分 `maxHeartbeats` 与 `maxRecDepth`。
- **结论**：
  - `String.mk` 改为 `String.ofList`，`String.trim` 改为 `String.trimAscii.toString`。
  - `Environment.addDeclCore 0 decl none` 改为 `Environment.addDeclCore 0 0 decl none`（`0` 保持不限制递归深度的既有语义）。
  - 在 `Core/Audit.lean` 增加基于 `Lean.collectAxioms` 与局部 `MonadEnv (ReaderT Environment Id)` 的纯函数封装 `collectEnvAxioms`，供 `Kernel.lean` 与 `Lint.lean` 复用。
- **下次**：升级 Lean 工具链后除跑通 `lake build`、`lake test`、`lake lint` 外，必须反向验证 `expect_proof_error` 会拒绝合法定理（确认异步证明检查行为未回归）。
