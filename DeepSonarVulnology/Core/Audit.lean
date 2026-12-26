/-
  DeepSonarVulnology 公理审计模块。
  仅允许 Lean 4 三个标准数学公理，明确排除 `sorryAx`、自定义公理、
  `Lean.ofReduceBool` 与 `Lean.trustCompiler`。
-/
import Lean

namespace DeepSonarVulnology.Core

open Lean Elab Command

/-- 内核证明允许依赖的公理白名单。 -/
def permittedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

/-- 从给定内核环境中纯函数式收集声明依赖的全部公理。 -/
def collectEnvAxioms (env : Environment) (declName : Name) : List Name :=
  letI : MonadEnv (ReaderT Environment Id) := {
    getEnv := read
    modifyEnv := fun _ => pure ()
  }
  (Lean.collectAxioms (m := ReaderT Environment Id) declName env).toList

/-- 编译期公理审计指令：若目标声明依赖白名单之外的公理，则直接编译报错。 -/
elab "#check_clean_axioms " target:ident : command => do
  let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo target
  let used ← liftCoreM <| Lean.collectAxioms declName
  let rejected := used.toList.filter fun ax => !permittedAxioms.contains ax
  if !rejected.isEmpty then
    throwError "声明 {declName} 依赖了禁止的公理: {rejected}"

end DeepSonarVulnology.Core
