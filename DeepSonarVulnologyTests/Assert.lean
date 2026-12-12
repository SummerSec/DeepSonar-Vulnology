/-
  编译期过度声明拒绝断言指令 `expect_proof_error`。
  关闭异步证明任务后同步执行 `elabCommand`，验证不成立的漏洞断言在 Lean 4 内核类型检查阶段必然失败。
-/
import Lean

namespace DeepSonarVulnologyTests

open Lean Elab Command

elab "expect_proof_error " cmd:command : command => do
  let savedState ← get
  let prevMsgs := savedState.messages
  modify fun st => { st with messages := {} }
  let mut failed := false
  try
    withScope (fun sc => { sc with opts := Lean.Elab.async.set sc.opts false }) do
      elabCommand cmd
    let after ← get
    if after.messages.hasErrors then
      failed := true
  catch _ =>
    failed := true
  set { savedState with messages := prevMsgs }
  if !failed then
    throwError "expect_proof_error 失败：预期被拒绝的过度声明竟然通过了类型检查"

end DeepSonarVulnologyTests
