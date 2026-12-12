/-
  移动端 App（Android / iOS）领域门禁（Gate T / S / E / C / R）。
  对齐 `DeepSonar-Skills/vuln-definitions-mobile/references/gates.md`。
-/
import DeepSonarVulnology.Core.Verify

namespace DeepSonarVulnology.Domains.Mobile

open DeepSonarVulnology.Core

/-- 移动端 App 门禁证据。 -/
structure MobileGateEvidence where
  -- Gate T & S
  inMobileAppScope : Bool
  notSelfHarm : Bool
  -- Gate E: 官方分发与默认环境
  latestOfficialReleaseBuild : Bool -- 非 debug / debuggable / 模拟器专属
  noRootOrJailbreakRequired : Bool
  noUserDisabledProtection : Bool   -- 非安装不可信证书/关闭保护
  -- Gate C & R: 安全实害（拒绝 INV1 与 INV26）
  notLocalCrashOrDosOnly : Bool     -- 拒绝 INV1
  notExportedSurfaceOnly : Bool     -- 拒绝 INV26（仅 exported / scheme 无敏感 sink）
  impactExceedsExistingCapability : Bool
  minimalReproReady : Bool
  deriving DecidableEq, Repr

def MobileGateHolds (e : MobileGateEvidence) : Prop :=
  e.inMobileAppScope = true ∧
  e.notSelfHarm = true ∧
  e.latestOfficialReleaseBuild = true ∧
  e.noRootOrJailbreakRequired = true ∧
  e.noUserDisabledProtection = true ∧
  e.notLocalCrashOrDosOnly = true ∧
  e.notExportedSurfaceOnly = true ∧
  e.impactExceedsExistingCapability = true ∧
  e.minimalReproReady = true

def checkMobileGate (e : MobileGateEvidence) : Bool :=
  e.inMobileAppScope && e.notSelfHarm &&
  e.latestOfficialReleaseBuild && e.noRootOrJailbreakRequired &&
  e.noUserDisabledProtection && e.notLocalCrashOrDosOnly &&
  e.notExportedSurfaceOnly && e.impactExceedsExistingCapability &&
  e.minimalReproReady

theorem checkMobileGate_sound (e : MobileGateEvidence) :
    checkMobileGate e = true ↔ MobileGateHolds e := by
  cases e
  simp [checkMobileGate, MobileGateHolds, Bool.and_eq_true, and_assoc]

instance : DecidableClaim MobileGateEvidence MobileGateHolds where
  eval := checkMobileGate
  complete := checkMobileGate_sound

/-- `INV1`（纯本地崩溃与本地 DoS）永远不得通过移动端门禁。 -/
theorem inv1_localDos_blocks_mobile (e : MobileGateEvidence)
    (hInv1 : e.notLocalCrashOrDosOnly = false) : ¬ MobileGateHolds e := by
  intro h
  have hi := h.2.2.2.2.2.1
  rw [hInv1] at hi
  exact Bool.false_ne_true hi

/-- `INV26`（仅导出组件或自定义 scheme 无敏感 sink）永远不得通过移动端门禁。 -/
theorem inv26_surfaceOnly_blocks_mobile (e : MobileGateEvidence)
    (hInv26 : e.notExportedSurfaceOnly = false) : ¬ MobileGateHolds e := by
  intro h
  have hi := h.2.2.2.2.2.2.1
  rw [hInv26] at hi
  exact Bool.false_ne_true hi

def diagnoseMobileFailures (e : MobileGateEvidence) : List String := Id.run do
  let mut out : List String := []
  if !e.inMobileAppScope then out := out ++ ["Mobile.GateS.out_of_scope"]
  if !e.notSelfHarm then out := out ++ ["Mobile.GateT.self_harm"]
  if !e.latestOfficialReleaseBuild then out := out ++ ["Mobile.GateE.non_official_or_debug_build"]
  if !e.noRootOrJailbreakRequired then out := out ++ ["Mobile.GateE.requires_root_or_jailbreak"]
  if !e.noUserDisabledProtection then out := out ++ ["Mobile.GateE.requires_disabled_protection"]
  if !e.notLocalCrashOrDosOnly then out := out ++ ["Mobile.GateC.INV1_local_crash_or_dos"]
  if !e.notExportedSurfaceOnly then out := out ++ ["Mobile.GateC.INV26_surface_only_without_sink"]
  if !e.impactExceedsExistingCapability then out := out ++ ["Mobile.GateC.privilege_equivalent"]
  if !e.minimalReproReady then out := out ++ ["Mobile.GateR.repro_missing"]
  return out

end DeepSonarVulnology.Domains.Mobile
