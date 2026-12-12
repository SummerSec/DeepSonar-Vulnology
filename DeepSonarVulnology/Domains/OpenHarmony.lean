/-
  OpenHarmony / Phone OS 领域门禁（Gate S / V / A–D）。
  对齐 `DeepSonar-Skills/vuln-definitions-oh/references/gates.md`。
-/
import DeepSonarVulnology.Core.Verify

namespace DeepSonarVulnology.Domains.OpenHarmony

open DeepSonarVulnology.Core

/-- OpenHarmony 仓库资产类别。 -/
inductive OhRepoKind where
  | firstPartyListed -- 官方在册自研仓
  | thirdParty       -- `third_party_*` 或上游通用 Linux 树
  | vendorOrBoard    -- `vendor_*` / `device_board_*` / `device_soc_*`
  | testOrBuild      -- `xts_*` / `docs` / `developtools_*` / `kernel_linux_build`
  | notInList        -- 未命中官方清单
  deriving DecidableEq, Repr

/-- OpenHarmony 门禁证据。 -/
structure OhGateEvidence where
  -- Gate S & V: 资产与活跃版本
  repoKind : OhRepoKind
  thirdPartyDefaultE2E : Bool -- 仅当 thirdParty 在 OH 默认路径可独立 e2e 演示实害
  activePublicRelease : Bool  -- 拒绝停更仓 `in_list_stale`
  -- Gate A: 攻击者边界
  remoteOrThirdPartyHap : Bool
  noSystemOrRootPrereq : Bool -- 拒绝 TOKEN_NATIVE / system_app / system UID / root
  noDevModeOrUnlockedBl : Bool
  -- Gate B: 默认可达
  standardSystemDefaultPath : Bool
  selinuxSeccompReachable : Bool
  -- Gate C & D: 实害与闭合链
  impactExceedsExistingCapability : Bool
  chainClosedWithRepro : Bool
  deriving DecidableEq, Repr

def OhRepoAccepted (k : OhRepoKind) (tpE2E : Bool) : Prop :=
  match k with
  | .firstPartyListed => True
  | .thirdParty => tpE2E = true
  | .vendorOrBoard | .testOrBuild | .notInList => False

def checkOhRepo (k : OhRepoKind) (tpE2E : Bool) : Bool :=
  match k with
  | .firstPartyListed => true
  | .thirdParty => tpE2E
  | .vendorOrBoard | .testOrBuild | .notInList => false

theorem checkOhRepo_sound (k : OhRepoKind) (tpE2E : Bool) :
    checkOhRepo k tpE2E = true ↔ OhRepoAccepted k tpE2E := by
  cases k <;> simp [checkOhRepo, OhRepoAccepted]

def OhGateHolds (e : OhGateEvidence) : Prop :=
  OhRepoAccepted e.repoKind e.thirdPartyDefaultE2E ∧
  e.activePublicRelease = true ∧
  e.remoteOrThirdPartyHap = true ∧
  e.noSystemOrRootPrereq = true ∧
  e.noDevModeOrUnlockedBl = true ∧
  e.standardSystemDefaultPath = true ∧
  e.selinuxSeccompReachable = true ∧
  e.impactExceedsExistingCapability = true ∧
  e.chainClosedWithRepro = true

def checkOhGate (e : OhGateEvidence) : Bool :=
  checkOhRepo e.repoKind e.thirdPartyDefaultE2E &&
  e.activePublicRelease && e.remoteOrThirdPartyHap &&
  e.noSystemOrRootPrereq && e.noDevModeOrUnlockedBl &&
  e.standardSystemDefaultPath && e.selinuxSeccompReachable &&
  e.impactExceedsExistingCapability && e.chainClosedWithRepro

theorem checkOhGate_sound (e : OhGateEvidence) :
    checkOhGate e = true ↔ OhGateHolds e := by
  cases e
  simp [checkOhGate, OhGateHolds, checkOhRepo_sound, Bool.and_eq_true, and_assoc]

instance : DecidableClaim OhGateEvidence OhGateHolds where
  eval := checkOhGate
  complete := checkOhGate_sound

/-- 停更仓（`in_list_stale`）不得确认通过 OH 门禁。 -/
theorem stale_repo_blocks_oh (e : OhGateEvidence)
    (hStale : e.activePublicRelease = false) : ¬ OhGateHolds e := by
  intro h
  have ha := h.2.1
  rw [hStale] at ha
  exact Bool.false_ne_true ha

/-- `vendor_*` 与 `xts_*` 永远不得通过 OH 门禁。 -/
theorem vendor_or_test_blocks_oh (e : OhGateEvidence)
    (hBad : e.repoKind = .vendorOrBoard ∨ e.repoKind = .testOrBuild) : ¬ OhGateHolds e := by
  intro h
  have hr := h.1
  rcases hBad with hv | ht
  · rw [hv] at hr; exact hr
  · rw [ht] at hr; exact hr

def diagnoseOhFailures (e : OhGateEvidence) : List String := Id.run do
  let mut out : List String := []
  if !checkOhRepo e.repoKind e.thirdPartyDefaultE2E then
    out := out ++ ["OH.GateS.ineligible_repo_kind"]
  if !e.activePublicRelease then out := out ++ ["OH.GateV.stale_or_non_public_release"]
  if !e.remoteOrThirdPartyHap then out := out ++ ["OH.GateA.invalid_attacker_model"]
  if !e.noSystemOrRootPrereq then out := out ++ ["OH.GateA.requires_system_or_root"]
  if !e.noDevModeOrUnlockedBl then out := out ++ ["OH.GateA.requires_dev_mode_or_unlocked_bl"]
  if !e.standardSystemDefaultPath then out := out ++ ["OH.GateB.not_default_standard_path"]
  if !e.selinuxSeccompReachable then out := out ++ ["OH.GateB.blocked_by_selinux_or_seccomp"]
  if !e.impactExceedsExistingCapability then out := out ++ ["OH.GateC.privilege_equivalent"]
  if !e.chainClosedWithRepro then out := out ++ ["OH.GateD.chain_not_closed"]
  return out

end DeepSonarVulnology.Domains.OpenHarmony
