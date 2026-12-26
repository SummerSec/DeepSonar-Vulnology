/-
  平台确定性复现验证器（`platform_verifier`）客观预言机形式化模型。
  对齐 DeepSonar `d415228ac` 中的 `packages/shared-types/src/deterministic-poc.ts`
  与 `apps/scheduler/src/deterministic-poc-verifier.ts`：
  - 4 类域无关客观预言机：`exit_code_crash`、`differential_response`、`oast_receipt`、`log_pattern`
  - 强制授权核验、重放策略允许、阴性对照存在且命令不同、平台 CAS Blob 实测锚定
  - 严禁依赖模型自报布尔锚定字段（由运行器从宿主校验通过的 `cas_blob` 摘要实时派生）
-/
import DeepSonarVulnology.Core.Verify

namespace DeepSonarVulnology.Gates.PlatformOracle

open DeepSonarVulnology.Core

/-- 1. 崩溃/信号类预言机观测。 -/
structure ExitCodeCrashObservation where
  expectedExitCodes : List Nat
  controlExpectedExitCode : Nat
  attackExitCode : Nat
  controlExitCode : Nat
  requiresCrashSignature : Bool
  crashSignatureNonTautological : Bool
  attackMatchedSignature : Bool
  controlMatchedSignature : Bool
  deriving DecidableEq, Repr

/-- 2. 差分响应类预言机观测。 -/
structure DifferentialResponseObservation where
  expectedAttackStatus : Option Nat
  expectedControlStatus : Option Nat
  attackStatus : Option Nat
  controlStatus : Option Nat
  markerNonTautological : Bool
  attackContainsMarker : Bool
  controlContainsMarker : Bool
  requireDistinctDigest : Bool
  digestsDistinct : Bool
  deriving DecidableEq, Repr

/-- 3. 带外回执类预言机观测（OAST）。 -/
structure OastReceiptObservation where
  tokenLength : Nat
  minReceipts : Nat
  attackReceipts : Nat
  requireZeroControl : Bool
  controlReceipts : Nat
  deriving DecidableEq, Repr

/-- 4. 日志/轨迹模式类预言机观测。 -/
structure LogPatternObservation where
  patternNonTautological : Bool
  attackMatched : Bool
  mustNotMatchControl : Bool
  controlMatched : Bool
  deriving DecidableEq, Repr

/-- 四类客观预言机联合载荷。 -/
inductive OraclePayload where
  | exitCodeCrash (o : ExitCodeCrashObservation)
  | differentialResponse (o : DifferentialResponseObservation)
  | oastReceipt (o : OastReceiptObservation)
  | logPattern (o : LogPatternObservation)
  deriving DecidableEq, Repr

/-- 平台确定性复现验证器完整证据包。 -/
structure PlatformOracleEvidence where
  authorizationVerified : Bool
  replayPolicyAllowed : Bool
  controlBaselinePresent : Bool
  controlCommandDistinct : Bool
  attackArtifactAnchored : Bool
  controlArtifactAnchored : Bool
  oracle : OraclePayload
  deriving DecidableEq, Repr

/-! ### 1. `exit_code_crash` 预言机 -/

def ExitCodeCrashHolds (o : ExitCodeCrashObservation) : Prop :=
  o.expectedExitCodes ≠ [] ∧
  (∀ c ∈ o.expectedExitCodes, 1 ≤ c ∧ c ≤ 255) ∧
  o.controlExpectedExitCode ≤ 255 ∧
  o.controlExpectedExitCode ∉ o.expectedExitCodes ∧
  o.attackExitCode ∈ o.expectedExitCodes ∧
  o.controlExitCode = o.controlExpectedExitCode ∧
  (o.requiresCrashSignature = false ∨
    (o.crashSignatureNonTautological = true ∧
     o.attackMatchedSignature = true ∧
     o.controlMatchedSignature = false))

def checkExitCodeCrash (o : ExitCodeCrashObservation) : Bool :=
  !o.expectedExitCodes.isEmpty &&
  o.expectedExitCodes.all (fun c => decide (1 ≤ c ∧ c ≤ 255)) &&
  decide (o.controlExpectedExitCode ≤ 255) &&
  !o.expectedExitCodes.contains o.controlExpectedExitCode &&
  o.expectedExitCodes.contains o.attackExitCode &&
  decide (o.controlExitCode = o.controlExpectedExitCode) &&
  (!o.requiresCrashSignature ||
    (o.crashSignatureNonTautological &&
     o.attackMatchedSignature &&
     !o.controlMatchedSignature))

theorem checkExitCodeCrash_sound (o : ExitCodeCrashObservation) :
    checkExitCodeCrash o = true ↔ ExitCodeCrashHolds o := by
  cases o with
  | mk expCodes ctrlExp atkCode ctrlCode reqSig sigNonTaut atkSig ctrlSig =>
    simp [checkExitCodeCrash, ExitCodeCrashHolds, Bool.and_eq_true, Bool.or_eq_true,
          List.all_eq_true, and_assoc]

/-! ### 2. `differential_response` 预言机 -/

def optStatusMatch (expected actual : Option Nat) : Prop :=
  match expected with
  | none => True
  | some s => actual = some s

def checkOptStatusMatch (expected actual : Option Nat) : Bool :=
  match expected with
  | none => true
  | some s => decide (actual = some s)

theorem checkOptStatusMatch_sound (expected actual : Option Nat) :
    checkOptStatusMatch expected actual = true ↔ optStatusMatch expected actual := by
  cases expected <;> simp [checkOptStatusMatch, optStatusMatch]

def DifferentialResponseHolds (o : DifferentialResponseObservation) : Prop :=
  optStatusMatch o.expectedAttackStatus o.attackStatus ∧
  optStatusMatch o.expectedControlStatus o.controlStatus ∧
  o.markerNonTautological = true ∧
  o.attackContainsMarker = true ∧
  o.controlContainsMarker = false ∧
  (o.requireDistinctDigest = false ∨ o.digestsDistinct = true)

def checkDifferentialResponse (o : DifferentialResponseObservation) : Bool :=
  checkOptStatusMatch o.expectedAttackStatus o.attackStatus &&
  checkOptStatusMatch o.expectedControlStatus o.controlStatus &&
  o.markerNonTautological &&
  o.attackContainsMarker &&
  !o.controlContainsMarker &&
  (!o.requireDistinctDigest || o.digestsDistinct)

theorem checkDifferentialResponse_sound (o : DifferentialResponseObservation) :
    checkDifferentialResponse o = true ↔ DifferentialResponseHolds o := by
  cases o
  simp [checkDifferentialResponse, DifferentialResponseHolds, checkOptStatusMatch_sound,
        Bool.and_eq_true, Bool.or_eq_true, and_assoc]

/-! ### 3. `oast_receipt` 预言机 -/

def OastReceiptHolds (o : OastReceiptObservation) : Prop :=
  12 ≤ o.tokenLength ∧
  1 ≤ o.minReceipts ∧
  o.minReceipts ≤ o.attackReceipts ∧
  (o.requireZeroControl = false ∨ o.controlReceipts = 0)

def checkOastReceipt (o : OastReceiptObservation) : Bool :=
  decide (12 ≤ o.tokenLength) &&
  decide (1 ≤ o.minReceipts) &&
  decide (o.minReceipts ≤ o.attackReceipts) &&
  (!o.requireZeroControl || decide (o.controlReceipts = 0))

theorem checkOastReceipt_sound (o : OastReceiptObservation) :
    checkOastReceipt o = true ↔ OastReceiptHolds o := by
  cases o
  simp [checkOastReceipt, OastReceiptHolds, Bool.and_eq_true, Bool.or_eq_true, and_assoc]

/-! ### 4. `log_pattern` 预言机 -/

def LogPatternHolds (o : LogPatternObservation) : Prop :=
  o.patternNonTautological = true ∧
  o.attackMatched = true ∧
  (o.mustNotMatchControl = false ∨ o.controlMatched = false)

def checkLogPattern (o : LogPatternObservation) : Bool :=
  o.patternNonTautological &&
  o.attackMatched &&
  (!o.mustNotMatchControl || !o.controlMatched)

theorem checkLogPattern_sound (o : LogPatternObservation) :
    checkLogPattern o = true ↔ LogPatternHolds o := by
  cases o
  simp [checkLogPattern, LogPatternHolds, Bool.and_eq_true, Bool.or_eq_true, and_assoc]

/-! ### 5. 联合预言机与公共信任前提 -/

def OraclePayloadHolds : OraclePayload → Prop
  | .exitCodeCrash o => ExitCodeCrashHolds o
  | .differentialResponse o => DifferentialResponseHolds o
  | .oastReceipt o => OastReceiptHolds o
  | .logPattern o => LogPatternHolds o

def checkOraclePayload : OraclePayload → Bool
  | .exitCodeCrash o => checkExitCodeCrash o
  | .differentialResponse o => checkDifferentialResponse o
  | .oastReceipt o => checkOastReceipt o
  | .logPattern o => checkLogPattern o

theorem checkOraclePayload_sound (p : OraclePayload) :
    checkOraclePayload p = true ↔ OraclePayloadHolds p := by
  cases p with
  | exitCodeCrash o => exact checkExitCodeCrash_sound o
  | differentialResponse o => exact checkDifferentialResponse_sound o
  | oastReceipt o => exact checkOastReceipt_sound o
  | logPattern o => exact checkLogPattern_sound o

def PlatformOracleEstablished (e : PlatformOracleEvidence) : Prop :=
  e.authorizationVerified = true ∧
  e.replayPolicyAllowed = true ∧
  e.controlBaselinePresent = true ∧
  e.controlCommandDistinct = true ∧
  e.attackArtifactAnchored = true ∧
  e.controlArtifactAnchored = true ∧
  OraclePayloadHolds e.oracle

def checkPlatformOracle (e : PlatformOracleEvidence) : Bool :=
  e.authorizationVerified &&
  e.replayPolicyAllowed &&
  e.controlBaselinePresent &&
  e.controlCommandDistinct &&
  e.attackArtifactAnchored &&
  e.controlArtifactAnchored &&
  checkOraclePayload e.oracle

theorem checkPlatformOracle_sound (e : PlatformOracleEvidence) :
    checkPlatformOracle e = true ↔ PlatformOracleEstablished e := by
  cases e
  simp [checkPlatformOracle, PlatformOracleEstablished, checkOraclePayload_sound,
        Bool.and_eq_true, and_assoc]

instance : DecidableClaim PlatformOracleEvidence PlatformOracleEstablished where
  eval := checkPlatformOracle
  complete := checkPlatformOracle_sound

/-! ### 6. 反作弊阻断铁律定理 -/

theorem unverified_auth_blocks_oracle (e : PlatformOracleEvidence)
    (h : e.authorizationVerified = false) : ¬ PlatformOracleEstablished e := by
  intro he
  simp [PlatformOracleEstablished, h] at he

theorem disallowed_replay_blocks_oracle (e : PlatformOracleEvidence)
    (h : e.replayPolicyAllowed = false) : ¬ PlatformOracleEstablished e := by
  intro he
  simp [PlatformOracleEstablished, h] at he

theorem missing_control_blocks_oracle (e : PlatformOracleEvidence)
    (h : e.controlBaselinePresent = false) : ¬ PlatformOracleEstablished e := by
  intro he
  simp [PlatformOracleEstablished, h] at he

theorem same_control_command_blocks_oracle (e : PlatformOracleEvidence)
    (h : e.controlCommandDistinct = false) : ¬ PlatformOracleEstablished e := by
  intro he
  simp [PlatformOracleEstablished, h] at he

theorem unanchored_attack_blocks_oracle (e : PlatformOracleEvidence)
    (h : e.attackArtifactAnchored = false) : ¬ PlatformOracleEstablished e := by
  intro he
  simp [PlatformOracleEstablished, h] at he

theorem unanchored_control_blocks_oracle (e : PlatformOracleEvidence)
    (h : e.controlArtifactAnchored = false) : ¬ PlatformOracleEstablished e := by
  intro he
  simp [PlatformOracleEstablished, h] at he

theorem exit_zero_never_proves_crash (o : ExitCodeCrashObservation)
    (hZero : o.attackExitCode = 0) : ¬ ExitCodeCrashHolds o := by
  intro h
  have hmem := h.2.2.2.2.1
  have hbounds := h.2.1 o.attackExitCode hmem
  omega

theorem overlapping_control_exit_blocks_crash (o : ExitCodeCrashObservation)
    (hOverlap : o.controlExpectedExitCode ∈ o.expectedExitCodes) : ¬ ExitCodeCrashHolds o := by
  intro h
  exact h.2.2.2.1 hOverlap

theorem control_marker_match_blocks_differential (o : DifferentialResponseObservation)
    (hCtrl : o.controlContainsMarker = true) : ¬ DifferentialResponseHolds o := by
  intro h
  simp [DifferentialResponseHolds, hCtrl] at h

theorem identical_digest_blocks_differential (o : DifferentialResponseObservation)
    (hReq : o.requireDistinctDigest = true)
    (hSame : o.digestsDistinct = false) : ¬ DifferentialResponseHolds o := by
  intro h
  simp [DifferentialResponseHolds, hReq, hSame] at h

theorem short_oast_token_blocks_oast (o : OastReceiptObservation)
    (hShort : o.tokenLength < 12) : ¬ OastReceiptHolds o := by
  intro h
  have hMin := h.1
  omega

theorem control_receipt_blocks_oast (o : OastReceiptObservation)
    (hReq : o.requireZeroControl = true)
    (hPos : 0 < o.controlReceipts) : ¬ OastReceiptHolds o := by
  intro h
  simp [OastReceiptHolds, hReq] at h
  omega

theorem control_match_blocks_log_pattern (o : LogPatternObservation)
    (hReq : o.mustNotMatchControl = true)
    (hCtrl : o.controlMatched = true) : ¬ LogPatternHolds o := by
  intro h
  simp [LogPatternHolds, hReq, hCtrl] at h

/-! ### 7. 精确失败诊断 -/

def diagnoseExitCodeCrash (o : ExitCodeCrashObservation) : List String :=
  (if o.expectedExitCodes.isEmpty then ["PlatformOracle.exit_code_list_empty"] else []) ++
  (if o.expectedExitCodes.all (fun c => decide (1 ≤ c ∧ c ≤ 255)) then [] else ["PlatformOracle.exit_code_out_of_range"]) ++
  (if o.controlExpectedExitCode ≤ 255 then [] else ["PlatformOracle.control_exit_code_out_of_range"]) ++
  (if o.expectedExitCodes.contains o.controlExpectedExitCode then ["PlatformOracle.control_exit_code_overlaps_expected"] else []) ++
  (if o.expectedExitCodes.contains o.attackExitCode then [] else ["PlatformOracle.attack_exit_code_mismatch"]) ++
  (if o.controlExitCode == o.controlExpectedExitCode then [] else ["PlatformOracle.control_exit_code_mismatch"]) ++
  (if o.requiresCrashSignature && !o.crashSignatureNonTautological then ["PlatformOracle.tautological_crash_signature"] else []) ++
  (if o.requiresCrashSignature && !o.attackMatchedSignature then ["PlatformOracle.attack_crash_signature_missing"] else []) ++
  (if o.requiresCrashSignature && o.controlMatchedSignature then ["PlatformOracle.control_matched_crash_signature"] else [])

def diagnoseDifferentialResponse (o : DifferentialResponseObservation) : List String :=
  (if checkOptStatusMatch o.expectedAttackStatus o.attackStatus then [] else ["PlatformOracle.attack_status_mismatch"]) ++
  (if checkOptStatusMatch o.expectedControlStatus o.controlStatus then [] else ["PlatformOracle.control_status_mismatch"]) ++
  (if o.markerNonTautological then [] else ["PlatformOracle.tautological_diff_marker"]) ++
  (if o.attackContainsMarker then [] else ["PlatformOracle.attack_marker_missing"]) ++
  (if o.controlContainsMarker then ["PlatformOracle.control_contains_attack_marker"] else []) ++
  (if o.requireDistinctDigest && !o.digestsDistinct then ["PlatformOracle.identical_body_digest"] else [])

def diagnoseOastReceipt (o : OastReceiptObservation) : List String :=
  (if o.tokenLength ≥ 12 then [] else ["PlatformOracle.oast_token_too_short"]) ++
  (if o.minReceipts ≥ 1 then [] else ["PlatformOracle.oast_min_receipts_invalid"]) ++
  (if o.attackReceipts ≥ o.minReceipts then [] else ["PlatformOracle.oast_receipts_insufficient"]) ++
  (if o.requireZeroControl && o.controlReceipts ≠ 0 then ["PlatformOracle.oast_control_received_callback"] else [])

def diagnoseLogPattern (o : LogPatternObservation) : List String :=
  (if o.patternNonTautological then [] else ["PlatformOracle.tautological_log_pattern"]) ++
  (if o.attackMatched then [] else ["PlatformOracle.attack_log_pattern_missing"]) ++
  (if o.mustNotMatchControl && o.controlMatched then ["PlatformOracle.control_matched_log_pattern"] else [])

def diagnosePlatformOracleFailures (e : PlatformOracleEvidence) : List String :=
  (if e.authorizationVerified then [] else ["PlatformOracle.authorization_unverified"]) ++
  (if e.replayPolicyAllowed then [] else ["PlatformOracle.replay_policy_disallowed"]) ++
  (if e.controlBaselinePresent then [] else ["PlatformOracle.control_baseline_missing"]) ++
  (if e.controlCommandDistinct then [] else ["PlatformOracle.control_command_identical"]) ++
  (if e.attackArtifactAnchored then [] else ["PlatformOracle.attack_artifact_unanchored"]) ++
  (if e.controlArtifactAnchored then [] else ["PlatformOracle.control_artifact_unanchored"]) ++
  (match e.oracle with
   | .exitCodeCrash o => diagnoseExitCodeCrash o
   | .differentialResponse o => diagnoseDifferentialResponse o
   | .oastReceipt o => diagnoseOastReceipt o
   | .logPattern o => diagnoseLogPattern o)

end DeepSonarVulnology.Gates.PlatformOracle
