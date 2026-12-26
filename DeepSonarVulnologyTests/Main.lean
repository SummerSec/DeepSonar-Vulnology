/-
  `lake test` 原生测试驱动：
  1. 编译期导入 `Proofs.lean`（正例定理 + 公理审计 + `expect_proof_error` 过度声明拒绝）
  2. 执行 NIST FIPS 180-4 SHA-256 向量校验
  3. 执行覆盖五大域、G1–G5、八类核心机理、数学/轨迹见证与宿主源码绑定的端到端内核验证用例
-/
import Lean
import DeepSonarVulnology.Core.Sha256
import DeepSonarVulnology.Runner.Kernel
import DeepSonarVulnologyTests.Proofs

open Lean
open DeepSonarVulnology.Core.Sha256
open DeepSonarVulnology.Runner

private def validClaimJson : Json := Json.mkObj [
  ("g1", Json.mkObj [
    ("attacker_in_threat_model", .bool true),
    ("no_extra_high_privilege", .bool true),
    ("no_non_default_switch", .bool true),
    ("no_unproven_second_bug", .bool true),
    ("present_in_shipping_channel", .bool true)
  ]),
  ("g2", Json.mkObj [
    ("attacker_controlled_input", .bool true),
    ("every_hop_reachable", .bool true)
  ]),
  ("g3", Json.mkObj [
    ("callee_check_ruled_out", .bool true),
    ("platform_mechanism_ruled_out", .bool true),
    ("caller_whitelist_ruled_out", .bool true),
    ("victim_secondary_check_ruled_out", .bool true),
    ("upstream_fix_ruled_out", .bool true)
  ]),
  ("g4", Json.mkObj [
    ("concrete_victim", .bool true),
    ("default_config_hit", .bool true),
    ("real_observed_outcome", .bool true),
    ("weak_signal_only", .bool false),
    ("self_harm_only", .bool false)
  ]),
  ("g5", Json.mkObj [
    ("revision_pinned", .bool true),
    ("source_binding_verified", .bool true),
    ("target_branch_verified", .bool true)
  ])
]

private def validWebGateJson (envStr : String := "prod") : Json := Json.mkObj [
  ("valid_threat_role", .bool true),
  ("impact_exceeds_existing_capability", .bool true),
  ("not_self_harm", .bool true),
  ("not_third_party_owned", .bool true),
  ("scope", .str "in_scope"),
  ("unlisted_justified", .bool false),
  ("environment", .str envStr),
  ("has_observable_security_impact", .bool true),
  ("not_excluded_category", .bool true)
]

private def validOhGateJson (repoKind : String := "first_party_listed") (active : Bool := true) : Json :=
  Json.mkObj [
    ("repo_kind", .str repoKind),
    ("third_party_default_e2e", .bool false),
    ("active_public_release", .bool active),
    ("remote_or_third_party_hap", .bool true),
    ("no_system_or_root_prereq", .bool true),
    ("no_dev_mode_or_unlocked_bl", .bool true),
    ("standard_system_default_path", .bool true),
    ("selinux_seccomp_reachable", .bool true),
    ("impact_exceeds_existing_capability", .bool true),
    ("chain_closed_with_repro", .bool true)
  ]

private def validChromeGateJson (notMiraclePtr : Bool := true) (notSiteIsoErr : Bool := true) : Json :=
  Json.mkObj [
    ("in_chrome_scope", .bool true),
    ("not_pure_ai_jailbreak", .bool true),
    ("target_process", .str "renderer"),
    ("sandbox_classified_by_weakest_platform", .bool true),
    ("not_misclassified_site_isolation", .bool notSiteIsoErr),
    ("shipping_channel_reachable", .bool true),
    ("no_unsafe_or_single_process_flag", .bool true),
    ("not_miracle_ptr_protected", .bool notMiraclePtr),
    ("not_crash_only", .bool true),
    ("impact_exceeds_existing_capability", .bool true),
    ("repro_meets_official_harness", .bool true)
  ]

private def validDbGateJson (noExp : Bool := true) (vrt : String := "P2") : Json :=
  Json.mkObj [
    ("in_db_scope", .bool true),
    ("server_component_or_cross_tenant_cloud", .bool true),
    ("not_self_harm", .bool true),
    ("latest_release_unpatched", .bool true),
    ("ci_release_build_not_debug", .bool true),
    ("no_experimental_flags", .bool noExp),
    ("not_crash_only", .bool true),
    ("impact_exceeds_existing_capability", .bool true),
    ("vrt", .str vrt),
    ("minimal_repro_ready", .bool true)
  ]

private def validMobileGateJson (notInv1 : Bool := true) (notInv26 : Bool := true) : Json :=
  Json.mkObj [
    ("in_mobile_app_scope", .bool true),
    ("not_self_harm", .bool true),
    ("latest_official_release_build", .bool true),
    ("no_root_or_jailbreak_required", .bool true),
    ("no_user_disabled_protection", .bool true),
    ("not_local_crash_or_dos_only", .bool notInv1),
    ("not_exported_surface_only", .bool notInv26),
    ("impact_exceeds_existing_capability", .bool true),
    ("minimal_repro_ready", .bool true)
  ]

private def getStrField (j : Json) (k : String) : String :=
  match j.getObjValAs? String k with
  | .ok s => s
  | .error _ => ""

private def getStrListField (j : Json) (k : String) : List String :=
  match j.getObjVal? k with
  | .ok (.arr arr) =>
    arr.toList.filterMap fun item =>
      match item with
      | .str s => some s
      | _ => none
  | _ => []

private structure CaseResult where
  passed : Nat := 0
  failed : Nat := 0

private def assertEq (st : CaseResult) (name : String) (actual expected : String) : IO CaseResult := do
  if actual == expected then
    return { st with passed := st.passed + 1 }
  else
    IO.eprintln s!"[FAIL] {name}: 期望 '{expected}'，实测 '{actual}'"
    return { st with failed := st.failed + 1 }

private def assertContains (st : CaseResult) (name : String) (xs : List String) (needle : String) : IO CaseResult := do
  if xs.contains needle then
    return { st with passed := st.passed + 1 }
  else
    IO.eprintln s!"[FAIL] {name}: 列表 {xs} 未包含 '{needle}'"
    return { st with failed := st.failed + 1 }

private def runCase
    (env : Environment) (baseDir : System.FilePath) (st : CaseResult)
    (name : String) (req : Json) (expectedVerdict : String)
    (expectedLift : Option String := none)
    (expectedFailGate : Option String := none)
    (expectedClaimState : Option String := none)
    (blobDir : Option System.FilePath := none) : IO CaseResult := do
  let resp ← verifyRequest env baseDir req blobDir
  let mut cur ← assertEq st s!"{name}.verdict" (getStrField resp "verdict") expectedVerdict
  if let some lift := expectedLift then
    cur ← assertContains cur s!"{name}.lift" (getStrListField resp "lifted_parents") lift
  if let some fg := expectedFailGate then
    cur ← assertContains cur s!"{name}.failed_gate" (getStrListField resp "failed_gates") fg
  if let some cs := expectedClaimState then
    cur ← assertEq cur s!"{name}.claim_state" (getStrField resp "claim_state") cs
  return cur

private def writeCasBlobFile (blobDir : System.FilePath) (relUri : String) (bytes : ByteArray) : IO Unit := do
  let full := blobDir / relUri
  if let some parent := full.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile full bytes

private def shardOf (sha : String) : String :=
  String.ofList (sha.toList.take 2)

def main : IO UInt32 := do
  let mut st : CaseResult := {}

  -- 1. SHA-256 NIST FIPS 180-4 向量测试
  st ← assertEq st "sha256.empty"
    (digestString "")
    "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
  st ← assertEq st "sha256.abc"
    (digestString "abc")
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
  st ← assertEq st "sha256.448bit"
    (digestString "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")
    "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"

  -- 2. 加载进程内 Lean 4 内核环境
  let dirs ← resolveOleanDirs none
  let env ← loadKernelEnv dirs
  let baseDir := System.FilePath.mk "."

  -- 3. Web 域统一 Finding 测试（ch_only / program_table / ADJ-E2 / ADJ-E3 / confidence=low）
  st ← runCase env baseDir st "web.critical.ch_only" (Json.mkObj [
    ("rule", .str "finding.gate"),
    ("evidence", Json.mkObj [
      ("claim", validClaimJson),
      ("domain", .str "web"),
      ("domain_gate", validWebGateJson "prod"),
      ("severity", .str "critical"),
      ("confidence", .str "high"),
      ("report_policy", .str "ch_only")
    ])
  ]) "proved" (expectedClaimState := some "established")

  st ← runCase env baseDir st "web.medium.ch_only.rejected" (Json.mkObj [
    ("rule", .str "finding.gate"),
    ("evidence", Json.mkObj [
      ("claim", validClaimJson),
      ("domain", .str "web"),
      ("domain_gate", validWebGateJson "prod"),
      ("severity", .str "medium"),
      ("confidence", .str "high"),
      ("report_policy", .str "ch_only")
    ])
  ]) "rejected" (expectedFailGate := some "Policy.web_ch_only_rejects_medium_low")

  st ← runCase env baseDir st "web.medium.program_table.proved" (Json.mkObj [
    ("rule", .str "finding.gate"),
    ("evidence", Json.mkObj [
      ("claim", validClaimJson),
      ("domain", .str "web"),
      ("domain_gate", validWebGateJson "prod"),
      ("severity", .str "medium"),
      ("confidence", .str "medium"),
      ("report_policy", .str "program_table")
    ])
  ]) "proved"

  st ← runCase env baseDir st "web.adj_e2_downgrade_high_to_medium_rejected" (Json.mkObj [
    ("rule", .str "finding.gate"),
    ("evidence", Json.mkObj [
      ("claim", validClaimJson),
      ("domain", .str "web"),
      ("domain_gate", validWebGateJson "preprod_mocked"),
      ("severity", .str "high"),
      ("confidence", .str "high"),
      ("report_policy", .str "ch_only")
    ])
  ]) "rejected" (expectedFailGate := some "Policy.web_ch_only_rejects_medium_low")

  st ← runCase env baseDir st "web.adj_e3_local_dev_rejected" (Json.mkObj [
    ("rule", .str "finding.gate"),
    ("evidence", Json.mkObj [
      ("claim", validClaimJson),
      ("domain", .str "web"),
      ("domain_gate", validWebGateJson "local_dev_only"),
      ("severity", .str "critical"),
      ("confidence", .str "high")
    ])
  ]) "rejected" (expectedFailGate := some "Web.GateE.ADJ_E3_local_dev_only")

  st ← runCase env baseDir st "policy.low_confidence_rejected" (Json.mkObj [
    ("rule", .str "finding.gate"),
    ("evidence", Json.mkObj [
      ("claim", validClaimJson),
      ("domain", .str "web"),
      ("domain_gate", validWebGateJson "prod"),
      ("severity", .str "critical"),
      ("confidence", .str "low")
    ])
  ]) "rejected" (expectedFailGate := some "Policy.confidence_low_forbidden")

  -- 4. 跨域 G1–G5 算术区间、变换方向与三态分类测试
  st ← runCase env baseDir st "claim.g2.arithmetic_overlap" (Json.mkObj [
    ("rule", .str "claim.gates"),
    ("evidence", Json.mkObj [
      ("g1", validClaimJson.getObjValD "g1"),
      ("g2", Json.mkObj [
        ("attacker_controlled_input", .bool true),
        ("every_hop_reachable", .bool true),
        ("arithmetic_trigger", Json.mkObj [("lo", .num 100), ("hi", .num 500)]),
        ("arithmetic_impl_bound", Json.mkObj [("lo", .num 0), ("hi", .num 256)]),
        ("transform_direction", .str "larger")
      ]),
      ("g3", validClaimJson.getObjValD "g3"),
      ("g4", validClaimJson.getObjValD "g4"),
      ("g5", validClaimJson.getObjValD "g5")
    ])
  ]) "proved" (expectedClaimState := some "established")

  st ← runCase env baseDir st "claim.g2.arithmetic_disjoint_rejected" (Json.mkObj [
    ("rule", .str "claim.gates"),
    ("evidence", Json.mkObj [
      ("g1", validClaimJson.getObjValD "g1"),
      ("g2", Json.mkObj [
        ("attacker_controlled_input", .bool true),
        ("every_hop_reachable", .bool true),
        ("arithmetic_trigger", Json.mkObj [("lo", .num 1000), ("hi", .num 2000)]),
        ("arithmetic_impl_bound", Json.mkObj [("lo", .num 0), ("hi", .num 256)])
      ]),
      ("g3", validClaimJson.getObjValD "g3"),
      ("g4", validClaimJson.getObjValD "g4"),
      ("g5", validClaimJson.getObjValD "g5")
    ])
  ]) "rejected" (expectedFailGate := some "G2.arithmetic_interval_disjoint_or_incomplete")

  st ← runCase env baseDir st "claim.informational_fact_state" (Json.mkObj [
    ("rule", .str "claim.gates"),
    ("evidence", Json.mkObj [
      ("g1", validClaimJson.getObjValD "g1"),
      ("g2", validClaimJson.getObjValD "g2"),
      ("g3", validClaimJson.getObjValD "g3"),
      ("g4", validClaimJson.getObjValD "g4"),
      ("g5", validClaimJson.getObjValD "g5"),
      ("confirmed_read_only", .bool true),
      ("confirmed_public_content", .bool true),
      ("confirmed_no_security_impact", .bool true)
    ])
  ]) "rejected" (expectedClaimState := some "informational_fact")

  -- 5. 四大专项域（OH / Chrome / DB / Mobile）正反例测试
  st ← runCase env baseDir st "oh.first_party_low_proved" (Json.mkObj [
    ("rule", .str "finding.gate"),
    ("evidence", Json.mkObj [
      ("claim", validClaimJson),
      ("domain", .str "openharmony"),
      ("domain_gate", validOhGateJson "first_party_listed" true),
      ("severity", .str "low"),
      ("confidence", .str "high")
    ])
  ]) "proved"

  st ← runCase env baseDir st "oh.vendor_and_stale_rejected" (Json.mkObj [
    ("rule", .str "finding.gate"),
    ("evidence", Json.mkObj [
      ("claim", validClaimJson),
      ("domain", .str "openharmony"),
      ("domain_gate", validOhGateJson "vendor_or_board" false),
      ("severity", .str "high"),
      ("confidence", .str "high")
    ])
  ]) "rejected" (expectedFailGate := some "OH.GateS.ineligible_repo_kind")

  st ← runCase env baseDir st "chrome.valid_s1_proved" (Json.mkObj [
    ("rule", .str "finding.gate"),
    ("evidence", Json.mkObj [
      ("claim", validClaimJson),
      ("domain", .str "chrome"),
      ("domain_gate", validChromeGateJson true true),
      ("severity", .str "high"),
      ("confidence", .str "high")
    ])
  ]) "proved"

  st ← runCase env baseDir st "chrome.miracleptr_protected_rejected" (Json.mkObj [
    ("rule", .str "finding.gate"),
    ("evidence", Json.mkObj [
      ("claim", validClaimJson),
      ("domain", .str "chrome"),
      ("domain_gate", validChromeGateJson false true),
      ("severity", .str "high"),
      ("confidence", .str "high")
    ])
  ]) "rejected" (expectedFailGate := some "Chrome.GateC.MiraclePtr_PROTECTED")

  st ← runCase env baseDir st "db.valid_p2_proved" (Json.mkObj [
    ("rule", .str "finding.gate"),
    ("evidence", Json.mkObj [
      ("claim", validClaimJson),
      ("domain", .str "database"),
      ("domain_gate", validDbGateJson true "P2"),
      ("severity", .str "high"),
      ("confidence", .str "high")
    ])
  ]) "proved"

  st ← runCase env baseDir st "db.experimental_and_p5_rejected" (Json.mkObj [
    ("rule", .str "finding.gate"),
    ("evidence", Json.mkObj [
      ("claim", validClaimJson),
      ("domain", .str "database"),
      ("domain_gate", validDbGateJson false "P5"),
      ("severity", .str "low"),
      ("confidence", .str "high")
    ])
  ]) "rejected" (expectedFailGate := some "DB.GateE.requires_experimental_flag")

  st ← runCase env baseDir st "mobile.valid_medium_proved" (Json.mkObj [
    ("rule", .str "finding.gate"),
    ("evidence", Json.mkObj [
      ("claim", validClaimJson),
      ("domain", .str "mobile"),
      ("domain_gate", validMobileGateJson true true),
      ("severity", .str "medium"),
      ("confidence", .str "high")
    ])
  ]) "proved"

  st ← runCase env baseDir st "mobile.inv26_surface_only_rejected" (Json.mkObj [
    ("rule", .str "finding.gate"),
    ("evidence", Json.mkObj [
      ("claim", validClaimJson),
      ("domain", .str "mobile"),
      ("domain_gate", validMobileGateJson true false),
      ("severity", .str "high"),
      ("confidence", .str "high")
    ])
  ]) "rejected" (expectedFailGate := some "Mobile.GateC.INV26_surface_only_without_sink")

  -- 6. 数学边界、算术溢出与轨迹见证测试
  st ← runCase env baseDir st "cwe125.oob_read_lifts_119" (Json.mkObj [
    ("cwe", .str "CWE-125"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("extent", .num 16), ("offset", .num 16), ("op", .str "read")
    ])
  ]) "proved" (expectedLift := some "CWE-119")

  st ← runCase env baseDir st "cwe787.negative_offset_lifts_119" (Json.mkObj [
    ("cwe", .str "CWE-787"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("extent", .num 16), ("offset", .num (-1)), ("op", .str "write")
    ])
  ]) "proved" (expectedLift := some "CWE-119")

  st ← runCase env baseDir st "cwe125.in_bounds_safe" (Json.mkObj [
    ("cwe", .str "CWE-125"),
    ("expect", .str "safe"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("extent", .num 16), ("offset", .num 15), ("op", .str "read")
    ])
  ]) "safe"

  st ← runCase env baseDir st "cwe190.arithmetic_lifts_682" (Json.mkObj [
    ("cwe", .str "CWE-190"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true),
      ("trigger_range", Json.mkObj [("lo", .num 65536), ("hi", .num 131072)]),
      ("impl_bound", Json.mkObj [("lo", .num 0), ("hi", .num 100000)]),
      ("direction", .str "larger"),
      ("reaches_security_sink", .bool true)
    ])
  ]) "proved" (expectedLift := some "CWE-682")

  st ← runCase env baseDir st "cwe362.race_witness_proved" (Json.mkObj [
    ("cwe", .str "CWE-362"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true),
      ("shared_resource", .bool true),
      ("requires_exclusive_window", .bool true),
      ("events", Json.arr #[
        Json.mkObj [("kind", .str "enter_exclusive"), ("actor", .num 1)],
        Json.mkObj [("kind", .str "modify"), ("actor", .num 2)],
        Json.mkObj [("kind", .str "exit_exclusive"), ("actor", .num 1)]
      ])
    ])
  ]) "proved"

  st ← runCase env baseDir st "cwe362.witness_cannot_prove_safe" (Json.mkObj [
    ("cwe", .str "CWE-362"),
    ("expect", .str "safe"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true),
      ("shared_resource", .bool true),
      ("requires_exclusive_window", .bool true),
      ("events", Json.arr #[])
    ])
  ]) "rejected" (expectedFailGate := some "Witness.cannot_prove_safety_from_single_trace")

  st ← runCase env baseDir st "cwe416.uaf_witness_lifts_404" (Json.mkObj [
    ("cwe", .str "CWE-416"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true),
      ("events", Json.arr #[.str "alloc", .str "free", .str "use"])
    ])
  ]) "proved" (expectedLift := some "CWE-404")

  st ← runCase env baseDir st "cwe415.double_free_witness_lifts_404" (Json.mkObj [
    ("cwe", .str "CWE-415"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true),
      ("events", Json.arr #[.str "alloc", .str "free", .str "free"])
    ])
  ]) "proved" (expectedLift := some "CWE-404")

  -- 7. 八类通用机理测试
  st ← runCase env baseDir st "mech.injection_lifts_74" (Json.mkObj [
    ("rule", .str "mech.injection"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("kind", .str "sql"),
      ("attacker_controlled", .bool true), ("reaches_interpreter_sink", .bool true),
      ("breaks_intended_structure", .bool true), ("neutralization_missing_or_bypassed", .bool true)
    ])
  ]) "proved" (expectedLift := some "CWE-74")

  st ← runCase env baseDir st "mech.rce.relay_uncorroborated_rejected" (Json.mkObj [
    ("rule", .str "mech.rce"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("attacker_controlled", .bool true),
      ("reaches_exec_sink", .bool true), ("via_relay", .bool true),
      ("relay_corroborated", .bool false), ("executes_attacker_payload", .bool true)
    ])
  ]) "rejected"

  st ← runCase env baseDir st "mech.rce.relay_corroborated_proved" (Json.mkObj [
    ("rule", .str "mech.rce"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("attacker_controlled", .bool true),
      ("reaches_exec_sink", .bool true), ("via_relay", .bool true),
      ("relay_corroborated", .bool true), ("executes_attacker_payload", .bool true)
    ])
  ]) "proved"

  st ← runCase env baseDir st "cwe862.missing_authz_lifts_285_284" (Json.mkObj [
    ("cwe", .str "CWE-862"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("authorization_required", .bool true),
      ("intended_authorized", .bool false), ("check_performed", .null),
      ("exceeds_assigned_role", .bool true), ("effective_action_occurred", .bool true)
    ])
  ]) "proved" (expectedLift := some "CWE-284")

  st ← runCase env baseDir st "mech.ssrf_proved" (Json.mkObj [
    ("rule", .str "mech.ssrf"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("attacker_controls_target", .bool true),
      ("server_issues_outbound_request", .bool true),
      ("crosses_internal_or_metadata_boundary", .bool true),
      ("has_observable_impact_or_sensitive_read", .bool true)
    ])
  ]) "proved"

  st ← runCase env baseDir st "mech.deserialization_proved" (Json.mkObj [
    ("rule", .str "mech.deserialization"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("untrusted_input", .bool true),
      ("reaches_deserializer", .bool true), ("gadget_chain_reachable", .bool true),
      ("no_effective_type_allowlist", .bool true)
    ])
  ]) "proved"

  st ← runCase env baseDir st "mech.file_access_proved" (Json.mkObj [
    ("rule", .str "mech.file-access"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("attacker_controls_path_or_file", .bool true),
      ("escapes_intended_root_or_writes_exec", .bool true),
      ("normalization_check_missing_or_bypassed", .bool true),
      ("reads_sensitive_or_executes", .bool true)
    ])
  ]) "proved"

  st ← runCase env baseDir st "mech.xxe_proved" (Json.mkObj [
    ("rule", .str "mech.xxe"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("attacker_controls_xml", .bool true),
      ("external_entities_enabled", .bool true), ("reads_file_or_triggers_ssrf", .bool true)
    ])
  ]) "proved"

  st ← runCase env baseDir st "mech.secrets_proved" (Json.mkObj [
    ("rule", .str "mech.secrets"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("credential_exposed", .bool true),
      ("credential_valid_and_abusable", .bool true), ("holds_without_missing_authz", .bool true)
    ])
  ]) "proved"

  -- 8. 宿主侧源码 SHA-256 与路径穿越核验测试
  let toolchainBytes ← IO.FS.readBinFile (System.FilePath.mk "lean-toolchain")
  let toolchainSha := digestHex toolchainBytes
  st ← runCase env baseDir st "source_binding.valid_sha256" (Json.mkObj [
    ("cwe", .str "CWE-125"),
    ("sources", Json.arr #[
      Json.mkObj [
        ("path", .str "lean-toolchain"),
        ("sha256", .str toolchainSha),
        ("start_byte", .num 0),
        ("end_byte", .num toolchainBytes.size)
      ]
    ]),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("extent", .num 8), ("offset", .num 8), ("op", .str "read")
    ])
  ]) "proved"

  st ← runCase env baseDir st "source_binding.tampered_sha256_rejected" (Json.mkObj [
    ("cwe", .str "CWE-125"),
    ("sources", Json.arr #[
      Json.mkObj [
        ("path", .str "lean-toolchain"),
        ("sha256", .str "0000000000000000000000000000000000000000000000000000000000000000")
      ]
    ]),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("extent", .num 8), ("offset", .num 8), ("op", .str "read")
    ])
  ]) "rejected" (expectedFailGate := some "SourceBinding.verification_failed")

  st ← runCase env baseDir st "source_binding.traversal_rejected" (Json.mkObj [
    ("cwe", .str "CWE-125"),
    ("sources", Json.arr #[
      Json.mkObj [
        ("path", .str "../DeepSonar/LICENSE"),
        ("sha256", .str toolchainSha)
      ]
    ]),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("extent", .num 8), ("offset", .num 8), ("op", .str "read")
    ])
  ]) "rejected" (expectedFailGate := some "SourceBinding.verification_failed")

  -- 9. 六类 Web 扩展机理与严重度矩阵/调整条款端到端内核测试
  st ← runCase env baseDir st "mech.client_side.open_redirect_exfil_proved" (Json.mkObj [
    ("rule", .str "mech.client-side"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("kind", .str "open_redirect"),
      ("attacker_controlled_context", .bool true), ("reaches_other_user_session", .bool true),
      ("steals_cred_or_cross_origin_exec_or_sensitive_action", .bool true),
      ("credential_left_origin", .bool true)
    ])
  ]) "proved"

  st ← runCase env baseDir st "mech.client_side.open_redirect_no_exfil_rejected" (Json.mkObj [
    ("rule", .str "mech.client-side"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("kind", .str "open_redirect"),
      ("attacker_controlled_context", .bool true), ("reaches_other_user_session", .bool true),
      ("steals_cred_or_cross_origin_exec_or_sensitive_action", .bool true),
      ("credential_left_origin", .bool false), ("chains_to_script_exec", .bool false)
    ])
  ]) "rejected"

  st ← runCase env baseDir st "mech.logic_flaw_proved" (Json.mkObj [
    ("rule", .str "mech.logic-flaw"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("server_rule_bypassed", .bool true),
      ("independent_of_missing_authz", .bool true),
      ("grants_unauthorized_value_or_state", .bool true), ("reproducible_outcome", .bool true)
    ])
  ]) "proved"

  st ← runCase env baseDir st "mech.logic_replay.double_redeem_proved" (Json.mkObj [
    ("rule", .str "mech.logic-replay"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("initial_quota", .num 100),
      ("events", Json.arr #[
        Json.mkObj [("kind", .str "redeem_once"), ("token_id", .num 42)],
        Json.mkObj [("kind", .str "redeem_once"), ("token_id", .num 42)]
      ])
    ])
  ]) "proved"

  st ← runCase env baseDir st "mech.logic_replay.cannot_prove_safe" (Json.mkObj [
    ("rule", .str "mech.logic-replay"),
    ("expect", .str "safe"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("initial_quota", .num 100),
      ("events", Json.arr #[])
    ])
  ]) "rejected" (expectedFailGate := some "Witness.cannot_prove_safety_from_single_trace")

  st ← runCase env baseDir st "mech.ai_agent.cross_tenant_proved" (Json.mkObj [
    ("rule", .str "mech.ai-agent"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("controls_context_or_tool_channel", .bool true),
      ("boundary_check_missing", .bool true), ("gains_unauthorized_data_cred_or_action", .bool true),
      ("text_echo_only", .bool false), ("self_session_jailbreak_only", .bool false),
      ("reaches_server_exec_sink", .bool false)
    ])
  ]) "proved"

  st ← runCase env baseDir st "mech.ai_agent.a7_exec_sink_rejected_route_rce" (Json.mkObj [
    ("rule", .str "mech.ai-agent"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("controls_context_or_tool_channel", .bool true),
      ("boundary_check_missing", .bool true), ("gains_unauthorized_data_cred_or_action", .bool true),
      ("reaches_server_exec_sink", .bool true)
    ])
  ]) "rejected" (expectedFailGate := some "AiAgent.A7_reaches_server_exec_sink_must_route_to_rce")

  st ← runCase env baseDir st "mech.component.reachable_cve_proved" (Json.mkObj [
    ("rule", .str "mech.component"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("reachable_in_deployment", .bool true),
      ("realistic_preconditions", .bool true), ("target_unpatched", .bool true),
      ("not_sbom_or_version_only", .bool true)
    ])
  ]) "proved"

  st ← runCase env baseDir st "mech.component.supply_chain_not_executed_rejected" (Json.mkObj [
    ("rule", .str "mech.component"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("reachable_in_deployment", .bool true),
      ("realistic_preconditions", .bool true), ("target_unpatched", .bool true),
      ("not_sbom_or_version_only", .bool true),
      ("is_supply_chain_pkg", .bool true), ("supply_chain_code_executed", .bool false)
    ])
  ]) "rejected"

  st ← runCase env baseDir st "mech.cloud_native_proved" (Json.mkObj [
    ("rule", .str "mech.cloud-native"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("not_designed_public", .bool true),
      ("not_already_cloud_admin", .bool true), ("isolation_or_policy_broken", .bool true),
      ("gains_cross_boundary_access_or_exec", .bool true)
    ])
  ]) "proved"

  st ← runCase env baseDir st "mech.crypto.forged_accepted_proved" (Json.mkObj [
    ("rule", .str "mech.crypto"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("trusted_authenticity_or_integrity_check", .bool true),
      ("check_missing_bypassable_or_malleable", .bool true),
      ("forged_data_accepted_by_system", .bool true), ("realistic_attacker_model", .bool true)
    ])
  ]) "proved"

  st ← runCase env baseDir st "mech.crypto.unaccepted_forgery_rejected" (Json.mkObj [
    ("rule", .str "mech.crypto"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("trusted_authenticity_or_integrity_check", .bool true),
      ("check_missing_bypassable_or_malleable", .bool true),
      ("forged_data_accepted_by_system", .bool false), ("realistic_attacker_model", .bool true)
    ])
  ]) "rejected"

  st ← runCase env baseDir st "severity.matrix.full_dump_high_critical_proved" (Json.mkObj [
    ("rule", .str "severity.matrix"),
    ("evidence", Json.mkObj [
      ("claimed_severity", .str "critical"), ("designed_public", .bool false),
      ("unauthorized_access_established", .bool true),
      ("data_scale", .str "full_dump"), ("data_sensitivity", .str "high"),
      ("environment", .str "prod")
    ])
  ]) "proved"

  st ← runCase env baseDir st "severity.matrix.designed_public_full_dump_rejected" (Json.mkObj [
    ("rule", .str "severity.matrix"),
    ("evidence", Json.mkObj [
      ("claimed_severity", .str "high"), ("designed_public", .bool true),
      ("unauthorized_access_established", .bool true),
      ("data_scale", .str "full_dump"), ("data_sensitivity", .str "high"),
      ("environment", .str "prod")
    ])
  ]) "rejected" (expectedFailGate := some "SeverityMatrix.designed_public_data_is_none")

  st ← runCase env baseDir st "severity.matrix.adj_b1_unrerated_regression_rejected" (Json.mkObj [
    ("rule", .str "severity.matrix"),
    ("evidence", Json.mkObj [
      ("claimed_severity", .str "high"), ("designed_public", .bool false),
      ("unauthorized_access_established", .bool true),
      ("data_scale", .str "enumerable"), ("data_sensitivity", .str "high"),
      ("environment", .str "prod"),
      ("is_regression_bypass", .bool true), ("regression_rerated_by_actual_impact", .bool false)
    ])
  ]) "rejected" (expectedFailGate := some "ADJ_B1.regression_must_rerate_by_actual_impact")

  st ← runCase env baseDir st "severity.matrix.adj_c1_unproven_terminal_caps_at_high" (Json.mkObj [
    ("rule", .str "severity.matrix"),
    ("evidence", Json.mkObj [
      ("claimed_severity", .str "critical"), ("designed_public", .bool false),
      ("unauthorized_access_established", .bool true),
      ("data_scale", .str "single"), ("data_sensitivity", .str "medium"),
      ("environment", .str "prod"),
      ("chain_terminal_severity", .str "critical"), ("chain_terminal_proven", .bool false)
    ])
  ]) "rejected" (expectedFailGate := some "SeverityMatrix.overclaimed_severity_exceeds_matrix_and_adj_cap")

  -- 10. 六项高频 CWE（306/287/352/23/36/78/77）及父级提升链测试
  st ← runCase env baseDir st "cwe306.missing_auth_lifts_287" (Json.mkObj [
    ("cwe", .str "CWE-306"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("critical_function", .bool true),
      ("auth_required", .bool true), ("auth_checked", .bool false),
      ("grants_protected_access", .bool true)
    ])
  ]) "proved" (expectedLift := some "CWE-287")

  st ← runCase env baseDir st "cwe287.bypassed_auth_proved" (Json.mkObj [
    ("cwe", .str "CWE-287"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("auth_required", .bool true),
      ("auth_checked", .bool true), ("auth_bypassed_or_forged", .bool true),
      ("grants_protected_access", .bool true)
    ])
  ]) "proved"

  st ← runCase env baseDir st "cwe352.high_impact_csrf_proved" (Json.mkObj [
    ("cwe", .str "CWE-352"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("state_changing_action", .bool true),
      ("ambient_credential_used", .bool true), ("anti_csrf_missing_or_bypassed", .bool true),
      ("causes_funds_privilege_or_takeover_impact", .bool true)
    ])
  ]) "proved"

  st ← runCase env baseDir st "cwe352.nonsensitive_csrf_rejected" (Json.mkObj [
    ("cwe", .str "CWE-352"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("state_changing_action", .bool true),
      ("ambient_credential_used", .bool true), ("anti_csrf_missing_or_bypassed", .bool true),
      ("causes_funds_privilege_or_takeover_impact", .bool false)
    ])
  ]) "rejected"

  st ← runCase env baseDir st "cwe23.relative_traversal_lifts_22" (Json.mkObj [
    ("cwe", .str "CWE-23"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("attacker_controls_path", .bool true),
      ("uses_relative_dot_dot", .bool true), ("escapes_intended_root", .bool true),
      ("normalization_missing_or_bypassed", .bool true), ("reaches_file_op", .bool true)
    ])
  ]) "proved" (expectedLift := some "CWE-22")

  st ← runCase env baseDir st "cwe36.absolute_traversal_lifts_22" (Json.mkObj [
    ("cwe", .str "CWE-36"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("attacker_controls_path", .bool true),
      ("uses_absolute_path", .bool true), ("escapes_intended_root", .bool true),
      ("normalization_missing_or_bypassed", .bool true), ("reaches_file_op", .bool true)
    ])
  ]) "proved" (expectedLift := some "CWE-22")

  st ← runCase env baseDir st "cwe78.os_cmd_lifts_77_and_74" (Json.mkObj [
    ("cwe", .str "CWE-78"),
    ("evidence", Json.mkObj [
      ("in_scope", .bool true), ("attacker_controlled", .bool true),
      ("is_os_shell_command", .bool true), ("reaches_command_sink", .bool true),
      ("breaks_command_structure", .bool true), ("neutralization_missing_or_bypassed", .bool true)
    ])
  ]) "proved" (expectedLift := some "CWE-74")

  -- 11. CAS Blob 不可变证据锚定与 platform.oracle 端到端测试
  let tmpBlobDir ← IO.FS.createTempDir
  try
    let atkBytes := "ASAN_SEGV_ATTACK_PAYLOAD".toUTF8
    let ctrlBytes := "NORMAL_CONTROL_BASELINE_OK".toUTF8
    let trafBytes := "HTTP/1.1 200 OK\r\nX-Secret: leaked".toUTF8
    let atkSha := digestHex atkBytes
    let ctrlSha := digestHex ctrlBytes
    let trafSha := digestHex trafBytes
    let sliceBytes := trafBytes.extract 0 15
    let sliceSha := digestHex sliceBytes

    let atkUri := s!"shared-assets/sha256/{shardOf atkSha}/{atkSha}"
    let ctrlUri := s!"workspace-snapshots/sha256/{shardOf ctrlSha}/{ctrlSha}"
    let pid := "11111111-2222-3333-4444-555555555555"
    let aid := "aaaaaaaa-bbbb-cccc-dddd-eeeeeeeeeeee"
    let trafUri := s!"traffic-evidence/{pid}/{aid}/{shardOf trafSha}/{trafSha}"

    writeCasBlobFile tmpBlobDir atkUri atkBytes
    writeCasBlobFile tmpBlobDir ctrlUri ctrlBytes
    writeCasBlobFile tmpBlobDir trafUri trafBytes

    let atkSrc := Json.mkObj [
      ("kind", .str "cas_blob"), ("blob_uri", .str atkUri), ("sha256", .str atkSha)
    ]
    let ctrlSrc := Json.mkObj [
      ("kind", .str "cas_blob"), ("blob_uri", .str ctrlUri), ("sha256", .str ctrlSha)
    ]
    let trafSrc := Json.mkObj [
      ("kind", .str "cas_blob"), ("blob_uri", .str trafUri), ("sha256", .str trafSha),
      ("start_byte", .num 0), ("end_byte", .num 15), ("slice_sha256", .str sliceSha)
    ]

    let cwe125Ev := Json.mkObj [
      ("in_scope", .bool true), ("extent", .num 16), ("offset", .num 16), ("op", .str "read")
    ]

    -- 11.1 三类受管 CAS Blob 正例 + 切片正例
    st ← runCase env baseDir st "cas.shared_asset.proved" (Json.mkObj [
      ("cwe", .str "CWE-125"), ("sources", Json.arr #[atkSrc]), ("evidence", cwe125Ev)
    ]) "proved" (blobDir := some tmpBlobDir)

    st ← runCase env baseDir st "cas.workspace_snapshot.proved" (Json.mkObj [
      ("cwe", .str "CWE-125"), ("sources", Json.arr #[ctrlSrc]), ("evidence", cwe125Ev)
    ]) "proved" (blobDir := some tmpBlobDir)

    st ← runCase env baseDir st "cas.traffic_evidence_slice.proved" (Json.mkObj [
      ("cwe", .str "CWE-125"), ("sources", Json.arr #[trafSrc]), ("evidence", cwe125Ev)
    ]) "proved" (blobDir := some tmpBlobDir)

    -- 11.2 CAS Blob 负例
    st ← runCase env baseDir st "cas.missing_blob_dir_rejected" (Json.mkObj [
      ("cwe", .str "CWE-125"), ("sources", Json.arr #[atkSrc]), ("evidence", cwe125Ev)
    ]) "rejected" (expectedFailGate := some "SourceBinding.verification_failed") (blobDir := none)

    let badShardUri := s!"shared-assets/sha256/00/{atkSha}"
    st ← runCase env baseDir st "cas.bad_shard_rejected" (Json.mkObj [
      ("cwe", .str "CWE-125"),
      ("sources", Json.arr #[Json.mkObj [
        ("kind", .str "cas_blob"), ("blob_uri", .str badShardUri), ("sha256", .str atkSha)
      ]]),
      ("evidence", cwe125Ev)
    ]) "rejected" (expectedFailGate := some "SourceBinding.verification_failed") (blobDir := some tmpBlobDir)

    st ← runCase env baseDir st "cas.uri_sha_mismatch_rejected" (Json.mkObj [
      ("cwe", .str "CWE-125"),
      ("sources", Json.arr #[Json.mkObj [
        ("kind", .str "cas_blob"), ("blob_uri", .str atkUri), ("sha256", .str ctrlSha)
      ]]),
      ("evidence", cwe125Ev)
    ]) "rejected" (expectedFailGate := some "SourceBinding.verification_failed") (blobDir := some tmpBlobDir)

    st ← runCase env baseDir st "cas.upload_suffix_rejected" (Json.mkObj [
      ("cwe", .str "CWE-125"),
      ("sources", Json.arr #[Json.mkObj [
        ("kind", .str "cas_blob"),
        ("blob_uri", .str s!"{atkUri}.{pid}"),
        ("sha256", .str atkSha)
      ]]),
      ("evidence", cwe125Ev)
    ]) "rejected" (expectedFailGate := some "SourceBinding.verification_failed") (blobDir := some tmpBlobDir)

    st ← runCase env baseDir st "cas.traversal_rejected" (Json.mkObj [
      ("cwe", .str "CWE-125"),
      ("sources", Json.arr #[Json.mkObj [
        ("kind", .str "cas_blob"),
        ("blob_uri", .str s!"shared-assets/sha256/../sha256/{shardOf atkSha}/{atkSha}"),
        ("sha256", .str atkSha)
      ]]),
      ("evidence", cwe125Ev)
    ]) "rejected" (expectedFailGate := some "SourceBinding.verification_failed") (blobDir := some tmpBlobDir)

    st ← runCase env baseDir st "cas.missing_slice_sha_rejected" (Json.mkObj [
      ("cwe", .str "CWE-125"),
      ("sources", Json.arr #[Json.mkObj [
        ("kind", .str "cas_blob"), ("blob_uri", .str trafUri), ("sha256", .str trafSha),
        ("start_byte", .num 0), ("end_byte", .num 15)
      ]]),
      ("evidence", cwe125Ev)
    ]) "rejected" (expectedFailGate := some "SourceBinding.verification_failed") (blobDir := some tmpBlobDir)

    -- 磁盘内容篡改负例
    let tamperBytes := "TAMPERED_CONTENT_BYTES".toUTF8
    let tamperDeclaredSha := digestString "ORIGINAL_EXPECTED_CONTENT"
    let tamperUri := s!"shared-assets/sha256/{shardOf tamperDeclaredSha}/{tamperDeclaredSha}"
    writeCasBlobFile tmpBlobDir tamperUri tamperBytes
    st ← runCase env baseDir st "cas.tampered_content_rejected" (Json.mkObj [
      ("cwe", .str "CWE-125"),
      ("sources", Json.arr #[Json.mkObj [
        ("kind", .str "cas_blob"), ("blob_uri", .str tamperUri), ("sha256", .str tamperDeclaredSha)
      ]]),
      ("evidence", cwe125Ev)
    ]) "rejected" (expectedFailGate := some "SourceBinding.verification_failed") (blobDir := some tmpBlobDir)

    -- 符号链接负例
    let symSha := digestString "SYMLINK_TARGET_CONTENT"
    let symUri := s!"shared-assets/sha256/{shardOf symSha}/{symSha}"
    let symTarget := tmpBlobDir / "symlink_real_target"
    IO.FS.writeBinFile symTarget "SYMLINK_TARGET_CONTENT".toUTF8
    let symPath := tmpBlobDir / symUri
    if let some parent := symPath.parent then
      IO.FS.createDirAll parent
    let _ ← IO.Process.output { cmd := "ln", args := #["-s", symTarget.toString, symPath.toString] }
    st ← runCase env baseDir st "cas.symlink_rejected" (Json.mkObj [
      ("cwe", .str "CWE-125"),
      ("sources", Json.arr #[Json.mkObj [
        ("kind", .str "cas_blob"), ("blob_uri", .str symUri), ("sha256", .str symSha)
      ]]),
      ("evidence", cwe125Ev)
    ]) "rejected" (expectedFailGate := some "SourceBinding.verification_failed") (blobDir := some tmpBlobDir)

    -- 11.3 platform.oracle 四类预言机正例（绑定真实 CAS Blob）
    let exitCrashEv := Json.mkObj [
      ("authorization_verified", .bool true), ("replay_policy_allowed", .bool true),
      ("control_baseline_present", .bool true), ("control_command_distinct", .bool true),
      ("attack_sha256", .str atkSha), ("control_sha256", .str ctrlSha),
      ("oracle", Json.mkObj [
        ("kind", .str "exit_code_crash"),
        ("expected_exit_codes", Json.arr #[.num 139, .num 134]),
        ("control_expected_exit_code", .num 0),
        ("attack_exit_code", .num 139), ("control_exit_code", .num 0),
        ("requires_crash_signature", .bool true),
        ("crash_signature_non_tautological", .bool true),
        ("attack_matched_signature", .bool true),
        ("control_matched_signature", .bool false)
      ])
    ]
    st ← runCase env baseDir st "oracle.exit_code_crash.proved" (Json.mkObj [
      ("rule", .str "platform.oracle"),
      ("sources", Json.arr #[atkSrc, ctrlSrc]),
      ("evidence", exitCrashEv)
    ]) "proved" (blobDir := some tmpBlobDir)

    let diffEv := Json.mkObj [
      ("authorization_verified", .bool true), ("replay_policy_allowed", .bool true),
      ("control_baseline_present", .bool true), ("control_command_distinct", .bool true),
      ("attack_sha256", .str atkSha), ("control_sha256", .str ctrlSha),
      ("oracle", Json.mkObj [
        ("kind", .str "differential_response"),
        ("expected_attack_status", .num 200), ("expected_control_status", .num 403),
        ("attack_status", .num 200), ("control_status", .num 403),
        ("marker_non_tautological", .bool true),
        ("attack_contains_marker", .bool true), ("control_contains_marker", .bool false),
        ("require_distinct_digest", .bool true)
      ])
    ]
    st ← runCase env baseDir st "oracle.differential_response.proved" (Json.mkObj [
      ("rule", .str "platform.oracle"),
      ("sources", Json.arr #[atkSrc, ctrlSrc]),
      ("evidence", diffEv)
    ]) "proved" (blobDir := some tmpBlobDir)

    let oastEv := Json.mkObj [
      ("authorization_verified", .bool true), ("replay_policy_allowed", .bool true),
      ("control_baseline_present", .bool true), ("control_command_distinct", .bool true),
      ("attack_sha256", .str atkSha), ("control_sha256", .str ctrlSha),
      ("oracle", Json.mkObj [
        ("kind", .str "oast_receipt"),
        ("token_length", .num 16), ("min_receipts", .num 1),
        ("attack_receipts", .num 1), ("require_zero_control", .bool true),
        ("control_receipts", .num 0)
      ])
    ]
    st ← runCase env baseDir st "oracle.oast_receipt.proved" (Json.mkObj [
      ("rule", .str "platform.oracle"),
      ("sources", Json.arr #[atkSrc, ctrlSrc]),
      ("evidence", oastEv)
    ]) "proved" (blobDir := some tmpBlobDir)

    let logEv := Json.mkObj [
      ("authorization_verified", .bool true), ("replay_policy_allowed", .bool true),
      ("control_baseline_present", .bool true), ("control_command_distinct", .bool true),
      ("attack_sha256", .str atkSha), ("control_sha256", .str ctrlSha),
      ("oracle", Json.mkObj [
        ("kind", .str "log_pattern"),
        ("pattern_non_tautological", .bool true), ("attack_matched", .bool true),
        ("must_not_match_control", .bool true), ("control_matched", .bool false)
      ])
    ]
    st ← runCase env baseDir st "oracle.log_pattern.proved" (Json.mkObj [
      ("rule", .str "platform.oracle"),
      ("sources", Json.arr #[atkSrc, ctrlSrc]),
      ("evidence", logEv)
    ]) "proved" (blobDir := some tmpBlobDir)

    -- 11.4 platform.oracle 反作弊负例
    st ← runCase env baseDir st "oracle.spoof_attack_anchored_rejected" (Json.mkObj [
      ("rule", .str "platform.oracle"),
      ("sources", Json.arr #[atkSrc, ctrlSrc]),
      ("evidence", Json.mkObj [
        ("authorization_verified", .bool true), ("replay_policy_allowed", .bool true),
        ("control_baseline_present", .bool true), ("control_command_distinct", .bool true),
        ("attack_artifact_anchored", .bool true),
        ("attack_sha256", .str atkSha), ("control_sha256", .str ctrlSha),
        ("oracle", Json.mkObj [
          ("kind", .str "log_pattern"), ("pattern_non_tautological", .bool true),
          ("attack_matched", .bool true), ("control_matched", .bool false)
        ])
      ])
    ]) "rejected" (blobDir := some tmpBlobDir)

    st ← runCase env baseDir st "oracle.spoof_digests_distinct_rejected" (Json.mkObj [
      ("rule", .str "platform.oracle"),
      ("sources", Json.arr #[atkSrc, ctrlSrc]),
      ("evidence", Json.mkObj [
        ("authorization_verified", .bool true), ("replay_policy_allowed", .bool true),
        ("control_baseline_present", .bool true), ("control_command_distinct", .bool true),
        ("attack_sha256", .str atkSha), ("control_sha256", .str ctrlSha),
        ("oracle", Json.mkObj [
          ("kind", .str "differential_response"),
          ("marker_non_tautological", .bool true),
          ("attack_contains_marker", .bool true), ("control_contains_marker", .bool false),
          ("digests_distinct", .bool true)
        ])
      ])
    ]) "rejected" (blobDir := some tmpBlobDir)

    st ← runCase env baseDir st "oracle.unanchored_attack_rejected" (Json.mkObj [
      ("rule", .str "platform.oracle"),
      ("sources", Json.arr #[ctrlSrc]),
      ("evidence", exitCrashEv)
    ]) "rejected" (expectedFailGate := some "PlatformOracle.attack_artifact_unanchored") (blobDir := some tmpBlobDir)

    st ← runCase env baseDir st "oracle.same_digest_diff_rejected" (Json.mkObj [
      ("rule", .str "platform.oracle"),
      ("sources", Json.arr #[atkSrc]),
      ("evidence", Json.mkObj [
        ("authorization_verified", .bool true), ("replay_policy_allowed", .bool true),
        ("control_baseline_present", .bool true), ("control_command_distinct", .bool true),
        ("attack_sha256", .str atkSha), ("control_sha256", .str atkSha),
        ("oracle", Json.mkObj [
          ("kind", .str "differential_response"),
          ("marker_non_tautological", .bool true),
          ("attack_contains_marker", .bool true), ("control_contains_marker", .bool false),
          ("require_distinct_digest", .bool true)
        ])
      ])
    ]) "rejected" (expectedFailGate := some "PlatformOracle.identical_body_digest") (blobDir := some tmpBlobDir)

    st ← runCase env baseDir st "oracle.exit_zero_rejected" (Json.mkObj [
      ("rule", .str "platform.oracle"),
      ("sources", Json.arr #[atkSrc, ctrlSrc]),
      ("evidence", Json.mkObj [
        ("authorization_verified", .bool true), ("replay_policy_allowed", .bool true),
        ("control_baseline_present", .bool true), ("control_command_distinct", .bool true),
        ("attack_sha256", .str atkSha), ("control_sha256", .str ctrlSha),
        ("oracle", Json.mkObj [
          ("kind", .str "exit_code_crash"),
          ("expected_exit_codes", Json.arr #[.num 139]),
          ("control_expected_exit_code", .num 0),
          ("attack_exit_code", .num 0), ("control_exit_code", .num 0)
        ])
      ])
    ]) "rejected" (expectedFailGate := some "PlatformOracle.attack_exit_code_mismatch") (blobDir := some tmpBlobDir)

    st ← runCase env baseDir st "oracle.auth_unverified_rejected" (Json.mkObj [
      ("rule", .str "platform.oracle"),
      ("sources", Json.arr #[atkSrc, ctrlSrc]),
      ("evidence", Json.mkObj [
        ("authorization_verified", .bool false), ("replay_policy_allowed", .bool true),
        ("control_baseline_present", .bool true), ("control_command_distinct", .bool true),
        ("attack_sha256", .str atkSha), ("control_sha256", .str ctrlSha),
        ("oracle", Json.mkObj [
          ("kind", .str "log_pattern"), ("pattern_non_tautological", .bool true),
          ("attack_matched", .bool true), ("control_matched", .bool false)
        ])
      ])
    ]) "rejected" (expectedFailGate := some "PlatformOracle.authorization_unverified") (blobDir := some tmpBlobDir)

    st ← runCase env baseDir st "oracle.oast_control_receipt_rejected" (Json.mkObj [
      ("rule", .str "platform.oracle"),
      ("sources", Json.arr #[atkSrc, ctrlSrc]),
      ("evidence", Json.mkObj [
        ("authorization_verified", .bool true), ("replay_policy_allowed", .bool true),
        ("control_baseline_present", .bool true), ("control_command_distinct", .bool true),
        ("attack_sha256", .str atkSha), ("control_sha256", .str ctrlSha),
        ("oracle", Json.mkObj [
          ("kind", .str "oast_receipt"),
          ("token_length", .num 16), ("min_receipts", .num 1),
          ("attack_receipts", .num 1), ("require_zero_control", .bool true),
          ("control_receipts", .num 1)
        ])
      ])
    ]) "rejected" (expectedFailGate := some "PlatformOracle.oast_control_received_callback") (blobDir := some tmpBlobDir)

    st ← runCase env baseDir st "oracle.oast_short_token_rejected" (Json.mkObj [
      ("rule", .str "platform.oracle"),
      ("sources", Json.arr #[atkSrc, ctrlSrc]),
      ("evidence", Json.mkObj [
        ("authorization_verified", .bool true), ("replay_policy_allowed", .bool true),
        ("control_baseline_present", .bool true), ("control_command_distinct", .bool true),
        ("attack_sha256", .str atkSha), ("control_sha256", .str ctrlSha),
        ("oracle", Json.mkObj [
          ("kind", .str "oast_receipt"),
          ("token_length", .num 8), ("min_receipts", .num 1),
          ("attack_receipts", .num 1), ("require_zero_control", .bool true),
          ("control_receipts", .num 0)
        ])
      ])
    ]) "rejected" (expectedFailGate := some "PlatformOracle.oast_token_too_short") (blobDir := some tmpBlobDir)

    st ← runCase env baseDir st "oracle.tautological_log_pattern_rejected" (Json.mkObj [
      ("rule", .str "platform.oracle"),
      ("sources", Json.arr #[atkSrc, ctrlSrc]),
      ("evidence", Json.mkObj [
        ("authorization_verified", .bool true), ("replay_policy_allowed", .bool true),
        ("control_baseline_present", .bool true), ("control_command_distinct", .bool true),
        ("attack_sha256", .str atkSha), ("control_sha256", .str ctrlSha),
        ("oracle", Json.mkObj [
          ("kind", .str "log_pattern"), ("pattern_non_tautological", .bool false),
          ("attack_matched", .bool true), ("control_matched", .bool false)
        ])
      ])
    ]) "rejected" (expectedFailGate := some "PlatformOracle.tautological_log_pattern") (blobDir := some tmpBlobDir)

    -- 11.5 finding.gate 组合 platform_oracle 正反例
    st ← runCase env baseDir st "finding.with_platform_oracle.proved" (Json.mkObj [
      ("rule", .str "finding.gate"),
      ("sources", Json.arr #[atkSrc, ctrlSrc]),
      ("evidence", Json.mkObj [
        ("claim", validClaimJson), ("domain", .str "web"),
        ("domain_gate", validWebGateJson "prod"),
        ("severity", .str "high"), ("confidence", .str "high"),
        ("report_policy", .str "ch_only"),
        ("platform_oracle", diffEv)
      ])
    ]) "proved" (blobDir := some tmpBlobDir)

    st ← runCase env baseDir st "finding.with_unanchored_platform_oracle.rejected" (Json.mkObj [
      ("rule", .str "finding.gate"),
      ("sources", Json.arr #[ctrlSrc]),
      ("evidence", Json.mkObj [
        ("claim", validClaimJson), ("domain", .str "web"),
        ("domain_gate", validWebGateJson "prod"),
        ("severity", .str "high"), ("confidence", .str "high"),
        ("report_policy", .str "ch_only"),
        ("platform_oracle", diffEv)
      ])
    ]) "rejected" (expectedFailGate := some "PlatformOracle.attack_artifact_unanchored") (blobDir := some tmpBlobDir)
  finally
    IO.FS.removeDirAll tmpBlobDir

  IO.println s!"DeepSonarVulnology 测试完成: 通过 {st.passed} 项，失败 {st.failed} 项"
  return if st.failed == 0 then 0 else 1
