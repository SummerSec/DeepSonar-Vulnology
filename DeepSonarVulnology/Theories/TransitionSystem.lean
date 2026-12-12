/-
  通用有标号状态转移系统理论。
  用于并发竞态（TOCTOU）、内存生命周期（UAF / Double-Free）
  与业务逻辑状态重入等基于有限执行轨迹的漏洞见证建模。
-/
namespace DeepSonarVulnology.Theories.Transition

/-- 有限步执行关系：`Trace step start events stop` 表示从 `start` 经 `events` 到达 `stop`。 -/
inductive Trace {S E : Type} (step : S → E → S → Prop) : S → List E → S → Prop where
  | empty (s : S) : Trace step s [] s
  | extend {s mid stop : S} {ev : E} {rest : List E} :
      step s ev mid → Trace step mid rest stop → Trace step s (ev :: rest) stop

/-- 存在至少一条有限执行轨迹进入违反安全不变式 `safe` 的状态。 -/
def ReachableViolation {S E : Type} (step : S → E → S → Prop)
    (safe : S → Prop) (init : S) : Prop :=
  ∃ (events : List E) (final : S), Trace step init events final ∧ ¬ safe final

/-- 归纳不变式定理：初始安全且单步保持安全，则任意有限轨迹终点安全。 -/
theorem safePreserved {S E : Type} {step : S → E → S → Prop} {safe : S → Prop}
    (hStep : ∀ s ev t, step s ev t → safe s → safe t)
    {s t : S} {events : List E} (hInit : safe s) (hTrace : Trace step s events t) :
    safe t := by
  induction hTrace with
  | empty => exact hInit
  | extend hMove _ ih => exact ih (hStep _ _ _ hMove hInit)

/-- 不变式排除可达违规：一旦证明不变式，系统不存在任何有限长度攻击轨迹。 -/
theorem invariantBlocksViolation {S E : Type} {step : S → E → S → Prop}
    {safe : S → Prop} {init : S}
    (hInit : safe init)
    (hStep : ∀ s ev t, step s ev t → safe s → safe t) :
    ¬ ReachableViolation step safe init := by
  rintro ⟨events, final, hTrace, hBad⟩
  exact hBad (safePreserved hStep hInit hTrace)

/-- 轨迹拼接定理：两段合法轨迹可拼接为一条更长轨迹。 -/
theorem traceAppend {S E : Type} {step : S → E → S → Prop}
    {a b c : S} {xs ys : List E}
    (h1 : Trace step a xs b) (h2 : Trace step b ys c) :
    Trace step a (xs ++ ys) c := by
  induction h1 with
  | empty => exact h2
  | extend hMove _ ih => exact .extend hMove (ih h2)

end DeepSonarVulnology.Theories.Transition
