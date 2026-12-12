/-
  DeepSonarVulnology 核心验证原语。
  将布尔判定函数与 Lean 4 命题的可靠等价/单向蕴含证明解耦，
  供进程内内核验证器直接构造证明项并提交 Lean 4 内核检查。
-/
namespace DeepSonarVulnology.Core

/-- 可判定性质接口：判定函数 `eval` 返回 `true` 当且仅当命题 `Claim e` 成立。 -/
class DecidableClaim (Evidence : Type u) (Claim : Evidence → Prop) where
  eval : Evidence → Bool
  complete : ∀ e, eval e = true ↔ Claim e

/-- 正向证明构造子：用于可判定命题（`eval e = true → Claim e`）。 -/
theorem fromCheckTrue {E : Type} {P : E → Prop} {eval : E → Bool}
    (hSound : ∀ e, eval e = true ↔ P e) (e : E) (h : eval e = true) : P e :=
  (hSound e).mp h

/-- 反向反驳构造子：仅适用于双向可判定命题（`eval e = false → ¬ P e`）。 -/
theorem fromCheckFalse {E : Type} {P : E → Prop} {eval : E → Bool}
    (hSound : ∀ e, eval e = true ↔ P e) (e : E) (h : eval e = false) : ¬ P e := by
  intro hp
  have ht := (hSound e).mpr hp
  rw [h] at ht
  exact Bool.false_ne_true ht

/-- 单向见证构造子：用于存在量词 / 执行轨迹见证类命题。
    有效见证可证漏洞成立，但未触发轨迹绝不能推导出 `¬ P e`。 -/
theorem fromWitnessTrue {E : Type} {P : E → Prop} {eval : E → Bool}
    (hSound : ∀ e, eval e = true → P e) (e : E) (h : eval e = true) : P e :=
  hSound e h

end DeepSonarVulnology.Core
