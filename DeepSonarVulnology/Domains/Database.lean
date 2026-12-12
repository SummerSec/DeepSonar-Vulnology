/-
  数据库领域门禁（Gate T / S / E / C / R）。
  对齐 `DeepSonar-Skills/vuln-definitions-db/references/gates.md`。
-/
import DeepSonarVulnology.Core.Verify

namespace DeepSonarVulnology.Domains.Database

open DeepSonarVulnology.Core

/-- Bugcrowd VRT 优先级（P1–P4 可报；P5 不报）。 -/
inductive VrtPriority where
  | p1 | p2 | p3 | p4 | p5
  deriving DecidableEq, Repr

/-- 数据库域门禁证据。 -/
structure DbGateEvidence where
  -- Gate T & S
  inDbScope : Bool
  serverComponentOrCrossTenantCloud : Bool -- 拒绝纯 client/benchmark/租户内 Postgres
  notSelfHarm : Bool
  -- Gate E: OSS 复现纪律
  latestReleaseUnpatched : Bool
  ciReleaseBuildNotDebug : Bool
  noExperimentalFlags : Bool -- 拒绝 allow_experimental_*
  -- Gate C & R: 安全实害与 VRT 档位
  notCrashOnly : Bool
  impactExceedsExistingCapability : Bool
  vrt : VrtPriority
  minimalReproReady : Bool
  deriving DecidableEq, Repr

def DbGateHolds (e : DbGateEvidence) : Prop :=
  e.inDbScope = true ∧
  e.serverComponentOrCrossTenantCloud = true ∧
  e.notSelfHarm = true ∧
  e.latestReleaseUnpatched = true ∧
  e.ciReleaseBuildNotDebug = true ∧
  e.noExperimentalFlags = true ∧
  e.notCrashOnly = true ∧
  e.impactExceedsExistingCapability = true ∧
  e.vrt ≠ .p5 ∧
  e.minimalReproReady = true

def checkDbGate (e : DbGateEvidence) : Bool :=
  e.inDbScope && e.serverComponentOrCrossTenantCloud && e.notSelfHarm &&
  e.latestReleaseUnpatched && e.ciReleaseBuildNotDebug && e.noExperimentalFlags &&
  e.notCrashOnly && e.impactExceedsExistingCapability &&
  (e.vrt != .p5) && e.minimalReproReady

theorem checkDbGate_sound (e : DbGateEvidence) :
    checkDbGate e = true ↔ DbGateHolds e := by
  cases e with
  | mk sc srv sh rel ci exp nc cap vrt rep =>
    cases vrt <;> simp [checkDbGate, DbGateHolds, Bool.and_eq_true, and_assoc]

instance : DecidableClaim DbGateEvidence DbGateHolds where
  eval := checkDbGate
  complete := checkDbGate_sound

/-- 依赖实验特性旗标（`allow_experimental_*`）永远不得通过数据库门禁。 -/
theorem experimentalFlag_blocks_db (e : DbGateEvidence)
    (hExp : e.noExperimentalFlags = false) : ¬ DbGateHolds e := by
  intro h
  have he := h.2.2.2.2.2.1
  rw [hExp] at he
  exact Bool.false_ne_true he

/-- Bugcrowd VRT P5 永远不得写入数据库正式 Finding。 -/
theorem vrtP5_blocks_db (e : DbGateEvidence) (hP5 : e.vrt = .p5) : ¬ DbGateHolds e := by
  intro h
  exact h.2.2.2.2.2.2.2.2.1 hP5

def diagnoseDbFailures (e : DbGateEvidence) : List String := Id.run do
  let mut out : List String := []
  if !e.inDbScope then out := out ++ ["DB.GateS.out_of_scope"]
  if !e.serverComponentOrCrossTenantCloud then out := out ++ ["DB.GateS.non_server_or_intra_tenant"]
  if !e.notSelfHarm then out := out ++ ["DB.GateT.self_harm"]
  if !e.latestReleaseUnpatched then out := out ++ ["DB.GateE.not_on_latest_release"]
  if !e.ciReleaseBuildNotDebug then out := out ++ ["DB.GateE.non_ci_release_build"]
  if !e.noExperimentalFlags then out := out ++ ["DB.GateE.requires_experimental_flag"]
  if !e.notCrashOnly then out := out ++ ["DB.GateC.crash_only_excluded"]
  if !e.impactExceedsExistingCapability then out := out ++ ["DB.GateC.privilege_equivalent"]
  if e.vrt == .p5 then out := out ++ ["DB.GateC.vrt_p5_excluded"]
  if !e.minimalReproReady then out := out ++ ["DB.GateR.repro_missing"]
  return out

end DeepSonarVulnology.Domains.Database
