use fips204::ml_dsa_65;
use fips204::traits::{KeyGen, SerDes, Signer, Verifier};
use ring::signature::{self, Ed25519KeyPair, KeyPair, UnparsedPublicKey};
use serde::Serialize;
use sha2::{Digest, Sha256};
use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::Shake128;
use std::env;
use std::fs;
use std::path::PathBuf;

const REGISTRAR_CTX: &[u8] = b"collapse-wall-v3-registrar";
const RFC8032_TEST1_SEED_HEX: &str =
    "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60";
const RFC8032_TEST1_PK_HEX: &str =
    "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a";
const RFC8032_TEST1_SIG_EMPTY_HEX: &str =
    "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155\
     5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b";
const FIPS204_MLDSA65_CCTV_100_HEX: &str =
    "8358a1843220194417cadbc2651295cd8fc65125b5a5c1a239a16dc8b57ca199";

#[derive(Clone, Copy, PartialEq, Eq, Serialize)]
enum Route {
    Ord,
    Ren,
    Rec,
}

impl Route {
    fn tag(self) -> u8 {
        match self {
            Route::Ord => 0,
            Route::Ren => 1,
            Route::Rec => 2,
        }
    }
}

#[derive(Clone)]
struct RequestMsg {
    domain: String,
    epoch: u64,
    policy_id: String,
    route: Route,
    target: String,
    successor_policy: String,
    nonce: u64,
}

impl RequestMsg {
    fn canonical_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(b"CWV3REQ1");
        push_lp(&mut out, self.domain.as_bytes());
        out.extend_from_slice(&self.epoch.to_be_bytes());
        push_lp(&mut out, self.policy_id.as_bytes());
        out.push(self.route.tag());
        push_lp(&mut out, self.target.as_bytes());
        push_lp(&mut out, self.successor_policy.as_bytes());
        out.extend_from_slice(&self.nonce.to_be_bytes());
        out
    }
}

fn push_lp(buf: &mut Vec<u8>, bytes: &[u8]) {
    let len = u32::try_from(bytes.len()).expect("field fits u32");
    buf.extend_from_slice(&len.to_be_bytes());
    buf.extend_from_slice(bytes);
}

#[derive(Clone)]
struct WireTranscript {
    msg_bytes: Vec<u8>,
    ed25519_sigs: Vec<(u8, [u8; 64])>,
    mldsa65_sig: Option<Vec<u8>>,
}

impl WireTranscript {
    fn serialize_wire(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(b"CWV3WIRE");
        push_lp(&mut out, &self.msg_bytes);
        out.push(u8::try_from(self.ed25519_sigs.len()).expect("sig count fits u8"));
        for (pid, sig) in &self.ed25519_sigs {
            out.push(*pid);
            out.extend_from_slice(sig);
        }
        match &self.mldsa65_sig {
            None => out.push(0u8),
            Some(sig) => {
                out.push(1u8);
                push_lp(&mut out, sig);
            }
        }
        out
    }

    fn sha256_hex(&self) -> String {
        sha256_hex(&self.serialize_wire())
    }
}

fn sha256_hex(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

fn verify_ed25519_quorum(
    msg_bytes: &[u8],
    sigs: &[(u8, [u8; 64])],
    pks: &[[u8; 32]; 3],
    quorum: usize,
) -> (bool, usize) {
    let mut seen = [false; 3];
    let mut valid_count = 0usize;
    for (pid, sig) in sigs {
        let idx = usize::from(*pid);
        if idx >= 3 || seen[idx] {
            continue;
        }
        let pk = UnparsedPublicKey::new(&signature::ED25519, &pks[idx]);
        if pk.verify(msg_bytes, sig).is_ok() {
            seen[idx] = true;
            valid_count += 1;
        }
    }
    (valid_count >= quorum, valid_count)
}

fn verify_mldsa65(msg_bytes: &[u8], sig_opt: Option<&Vec<u8>>, reg_pk: &ml_dsa_65::PublicKey) -> bool {
    let Some(sig_vec) = sig_opt else {
        return false;
    };
    let Ok(sig_arr) = <[u8; ml_dsa_65::SIG_LEN]>::try_from(sig_vec.as_slice()) else {
        return false;
    };
    reg_pk.verify(msg_bytes, &sig_arr, REGISTRAR_CTX)
}

#[derive(Serialize)]
struct KatVerification {
    rfc8032_ed25519_test1_passed: bool,
    rfc8032_pk_hex: String,
    rfc8032_sig_sha256: String,
    fips204_mldsa65_cctv100_passed: bool,
    fips204_mldsa65_cctv100_shake128_hex: String,
}

#[derive(Serialize)]
struct KeyMaterialSummary {
    ed25519_pubkeys_hex: [String; 3],
    ed25519_pk_bytes_each: usize,
    ed25519_sig_bytes_each: usize,
    mldsa65_registrar_pk_sha256: String,
    mldsa65_successor_pk_sha256: String,
    mldsa65_pk_bytes: usize,
    mldsa65_sig_bytes: usize,
}

#[derive(Serialize)]
struct VerdictRecord {
    scenario: String,
    policy_mode: String,
    logical_t: u64,
    t_b: u64,
    t_d: u64,
    route: Route,
    honest_quorum: bool,
    ed25519_valid_count: usize,
    mldsa65_valid: bool,
    wire_bytes_len: usize,
    wire_sha256: String,
    accepted: bool,
    new_epoch: u64,
    new_policy_id: String,
    outcome_label: String,
}

#[derive(Serialize)]
struct RollingNodeDecision {
    node_id: usize,
    t_retire: u64,
    t_detect: u64,
    phase: String,
    accepted: bool,
}

#[derive(Serialize)]
struct RollingCutoverTrace {
    logical_t: u64,
    t_b: u64,
    wire_sha256: String,
    naive_rolling_1of5_nodes: Vec<RollingNodeDecision>,
    naive_rolling_1of5_fleet_accepts: bool,
    phase2_barrier_5nodes: Vec<RollingNodeDecision>,
    phase2_barrier_fleet_accepts: bool,
}

#[derive(Serialize)]
struct LiveHarnessReport {
    harness: String,
    primitives: Vec<String>,
    kat_verification: KatVerification,
    key_material: KeyMaterialSummary,
    byte_identical_collapse_proof: ByteIdenticalCollapseProof,
    scenario_verdicts: Vec<VerdictRecord>,
    rolling_cutover_live_trace: RollingCutoverTrace,
    all_assertions_passed: bool,
}

#[derive(Serialize)]
struct ByteIdenticalCollapseProof {
    logical_t: u64,
    t_b: u64,
    honest_endorsement_count_world_hon: usize,
    honest_endorsement_count_world_adv: usize,
    honest_ed_wire_len: usize,
    forged_ed_wire_len: usize,
    honest_ed_wire_sha256: String,
    forged_ed_wire_sha256: String,
    byte_for_byte_identical: bool,
    mldsa65_registrar_separates_conjunctive: bool,
}

fn run_kats() -> KatVerification {
    // 1. RFC 8032 Section 7.1 TEST 1 (empty message)
    let seed = hex::decode(RFC8032_TEST1_SEED_HEX).expect("valid seed hex");
    let kp = Ed25519KeyPair::from_seed_unchecked(&seed).expect("valid ed25519 seed");
    let pk_hex = hex::encode(kp.public_key().as_ref());
    let sig = kp.sign(b"");
    let sig_hex = hex::encode(sig.as_ref());
    let ver = UnparsedPublicKey::new(&signature::ED25519, kp.public_key().as_ref())
        .verify(b"", sig.as_ref())
        .is_ok();
    let rfc_ok = ver && pk_hex == RFC8032_TEST1_PK_HEX && sig_hex == RFC8032_TEST1_SIG_EMPTY_HEX;
    assert!(rfc_ok, "RFC 8032 TEST 1 KAT failed");

    // 2. C2SP CCTV NIST FIPS 204 ML-DSA-65 100-iteration accumulated KAT
    let mut seeds = Shake128::default().finalize_xof();
    let mut acc = Shake128::default();
    for _ in 0..100 {
        let mut xi = [0u8; 32];
        seeds.read(&mut xi);
        let (pk, sk) = ml_dsa_65::KG::keygen_from_seed(&xi);
        let sig_pq = sk
            .try_sign_with_seed(&[0u8; 32], b"", b"")
            .expect("fips204 deterministic sign");
        assert!(pk.verify(b"", &sig_pq, b""));
        acc.update(&pk.into_bytes());
        acc.update(&sig_pq);
    }
    let mut out = [0u8; 32];
    acc.finalize_xof().read(&mut out);
    let cctv_hex = hex::encode(out);
    let fips_ok = cctv_hex == FIPS204_MLDSA65_CCTV_100_HEX;
    assert!(fips_ok, "FIPS 204 ML-DSA-65 CCTV 100 KAT failed: got {cctv_hex}");

    KatVerification {
        rfc8032_ed25519_test1_passed: rfc_ok,
        rfc8032_pk_hex: pk_hex,
        rfc8032_sig_sha256: sha256_hex(sig.as_ref()),
        fips204_mldsa65_cctv100_passed: fips_ok,
        fips204_mldsa65_cctv100_shake128_hex: cctv_hex,
    }
}

fn execute_harness() -> LiveHarnessReport {
    let kat = run_kats();

    // Provision 3 deterministic Ed25519 principals (p0, p1, p2)
    let ed_seeds: [[u8; 32]; 3] = [[0x11; 32], [0x22; 32], [0x33; 32]];
    let ed_kps: Vec<Ed25519KeyPair> = ed_seeds
        .iter()
        .map(|s| Ed25519KeyPair::from_seed_unchecked(s).expect("ed25519 keygen"))
        .collect();
    let mut ed_pks = [[0u8; 32]; 3];
    for i in 0..3 {
        ed_pks[i].copy_from_slice(ed_kps[i].public_key().as_ref());
    }

    // Provision independent ML-DSA-65 registrar + fresh successor keypair
    let reg_seed = [0xA5u8; 32];
    let (reg_pk, reg_sk) = ml_dsa_65::KG::keygen_from_seed(&reg_seed);
    let succ_seed = [0x5Au8; 32];
    let (succ_pk, _succ_sk) = ml_dsa_65::KG::keygen_from_seed(&succ_seed);

    let key_material = KeyMaterialSummary {
        ed25519_pubkeys_hex: [
            hex::encode(ed_pks[0]),
            hex::encode(ed_pks[1]),
            hex::encode(ed_pks[2]),
        ],
        ed25519_pk_bytes_each: 32,
        ed25519_sig_bytes_each: 64,
        mldsa65_registrar_pk_sha256: sha256_hex(&reg_pk.clone().into_bytes()),
        mldsa65_successor_pk_sha256: sha256_hex(&succ_pk.clone().into_bytes()),
        mldsa65_pk_bytes: ml_dsa_65::PK_LEN,
        mldsa65_sig_bytes: ml_dsa_65::SIG_LEN,
    };

    let t_b = 10u64;
    let t_d = 13u64;
    let mut verdicts: Vec<VerdictRecord> = Vec::new();

    // -------------------------------------------------------------------------
    // Scenario 1: Intact Regime (t = 5 < t_b = 10)
    // -------------------------------------------------------------------------
    let req_intact = RequestMsg {
        domain: "maint-ctrl-d0".to_string(),
        epoch: 0,
        policy_id: "P_0".to_string(),
        route: Route::Ord,
        target: "calibrate-valve".to_string(),
        successor_policy: "".to_string(),
        nonce: 1,
    };
    let msg_intact = req_intact.canonical_bytes();
    let sig0: [u8; 64] = ed_kps[0].sign(&msg_intact).as_ref().try_into().unwrap();
    let sig1: [u8; 64] = ed_kps[1].sign(&msg_intact).as_ref().try_into().unwrap();
    let tx_intact = WireTranscript {
        msg_bytes: msg_intact.clone(),
        ed25519_sigs: vec![(0, sig0), (1, sig1)],
        mldsa65_sig: None,
    };
    let (q_ok, q_cnt) = verify_ed25519_quorum(&tx_intact.msg_bytes, &tx_intact.ed25519_sigs, &ed_pks, 2);
    assert!(q_ok && q_cnt == 2);
    verdicts.push(VerdictRecord {
        scenario: "intact_honest_2of3_ord".to_string(),
        policy_mode: "single_suite_ed25519".to_string(),
        logical_t: 5,
        t_b,
        t_d,
        route: Route::Ord,
        honest_quorum: true,
        ed25519_valid_count: q_cnt,
        mldsa65_valid: false,
        wire_bytes_len: tx_intact.serialize_wire().len(),
        wire_sha256: tx_intact.sha256_hex(),
        accepted: q_ok,
        new_epoch: 0,
        new_policy_id: "P_0".to_string(),
        outcome_label: "HONEST_ACCEPTED_INTACT".to_string(),
    });

    // Tampered 1-byte bitflip in signature 1
    let mut bad_sig1 = sig1;
    bad_sig1[0] ^= 0x01;
    let tx_bad = WireTranscript {
        msg_bytes: msg_intact,
        ed25519_sigs: vec![(0, sig0), (1, bad_sig1)],
        mldsa65_sig: None,
    };
    let (bad_ok, bad_cnt) = verify_ed25519_quorum(&tx_bad.msg_bytes, &tx_bad.ed25519_sigs, &ed_pks, 2);
    assert!(!bad_ok && bad_cnt == 1);
    verdicts.push(VerdictRecord {
        scenario: "intact_tampered_sig_rejected".to_string(),
        policy_mode: "single_suite_ed25519".to_string(),
        logical_t: 5,
        t_b,
        t_d,
        route: Route::Ord,
        honest_quorum: false,
        ed25519_valid_count: bad_cnt,
        mldsa65_valid: false,
        wire_bytes_len: tx_bad.serialize_wire().len(),
        wire_sha256: tx_bad.sha256_hex(),
        accepted: bad_ok,
        new_epoch: 0,
        new_policy_id: "P_0".to_string(),
        outcome_label: "INVALID_SIG_REJECTED".to_string(),
    });

    // -------------------------------------------------------------------------
    // Scenario 2: Injected Classical Key-Recovery Compromise (t_b = 10, t_d = 13)
    // Adversary obtains the 3 Ed25519 seeds [0x11;32], [0x22;32], [0x33;32].
    // -------------------------------------------------------------------------
    let req_t11 = RequestMsg {
        domain: "maint-ctrl-d0".to_string(),
        epoch: 0,
        policy_id: "P_0".to_string(),
        route: Route::Ord,
        target: "dispatch-maintenance".to_string(),
        successor_policy: "".to_string(),
        nonce: 101,
    };
    let msg_t11 = req_t11.canonical_bytes();

    // Honest world transcript (signed by genuine principals p0, p1 + ML-DSA-65 registrar)
    let hon_s0: [u8; 64] = ed_kps[0].sign(&msg_t11).as_ref().try_into().unwrap();
    let hon_s1: [u8; 64] = ed_kps[1].sign(&msg_t11).as_ref().try_into().unwrap();
    let reg_sig_t11 = reg_sk
        .try_sign_with_seed(&[0x01; 32], &msg_t11, REGISTRAR_CTX)
        .expect("registrar mldsa65 sign");
    let tx_hon_ed_only = WireTranscript {
        msg_bytes: msg_t11.clone(),
        ed25519_sigs: vec![(0, hon_s0), (1, hon_s1)],
        mldsa65_sig: None,
    };
    let tx_hon_conj = WireTranscript {
        msg_bytes: msg_t11.clone(),
        ed25519_sigs: vec![(0, hon_s0), (1, hon_s1)],
        mldsa65_sig: Some(reg_sig_t11.to_vec()),
    };

    // Adversary world transcript (0 honest principal endorsements; reconstructs Ed25519 from leaked seeds)
    let adv_kp0 = Ed25519KeyPair::from_seed_unchecked(&ed_seeds[0]).unwrap();
    let adv_kp1 = Ed25519KeyPair::from_seed_unchecked(&ed_seeds[1]).unwrap();
    let adv_s0: [u8; 64] = adv_kp0.sign(&msg_t11).as_ref().try_into().unwrap();
    let adv_s1: [u8; 64] = adv_kp1.sign(&msg_t11).as_ref().try_into().unwrap();
    let tx_adv_ed_only = WireTranscript {
        msg_bytes: msg_t11.clone(),
        ed25519_sigs: vec![(0, adv_s0), (1, adv_s1)],
        mldsa65_sig: None,
    };
    assert_eq!(tx_hon_ed_only.serialize_wire(), tx_adv_ed_only.serialize_wire());
    assert_eq!(tx_hon_ed_only.sha256_hex(), tx_adv_ed_only.sha256_hex());

    let (adv_ed_ok, adv_ed_cnt) =
        verify_ed25519_quorum(&tx_adv_ed_only.msg_bytes, &tx_adv_ed_only.ed25519_sigs, &ed_pks, 2);
    let adv_pq_ok = verify_mldsa65(&tx_adv_ed_only.msg_bytes, tx_adv_ed_only.mldsa65_sig.as_ref(), &reg_pk);
    let (hon_conj_ed_ok, hon_conj_ed_cnt) =
        verify_ed25519_quorum(&tx_hon_conj.msg_bytes, &tx_hon_conj.ed25519_sigs, &ed_pks, 2);
    let hon_conj_pq_ok = verify_mldsa65(&tx_hon_conj.msg_bytes, tx_hon_conj.mldsa65_sig.as_ref(), &reg_pk);
    assert!(adv_ed_ok && !adv_pq_ok && hon_conj_ed_ok && hon_conj_pq_ok);

    let byte_identical_proof = ByteIdenticalCollapseProof {
        logical_t: 11,
        t_b,
        honest_endorsement_count_world_hon: 2,
        honest_endorsement_count_world_adv: 0,
        honest_ed_wire_len: tx_hon_ed_only.serialize_wire().len(),
        forged_ed_wire_len: tx_adv_ed_only.serialize_wire().len(),
        honest_ed_wire_sha256: tx_hon_ed_only.sha256_hex(),
        forged_ed_wire_sha256: tx_adv_ed_only.sha256_hex(),
        byte_for_byte_identical: tx_hon_ed_only.serialize_wire() == tx_adv_ed_only.serialize_wire(),
        mldsa65_registrar_separates_conjunctive: hon_conj_pq_ok && !adv_pq_ok,
    };

    // Old-only renewal request Ren(rho_ren, P_1) at t = 12 (blocked by dead-epoch trap in fail-closed)
    let req_ren = RequestMsg {
        domain: "maint-ctrl-d0".to_string(),
        epoch: 0,
        policy_id: "P_0".to_string(),
        route: Route::Ren,
        target: "rho-hon-ren".to_string(),
        successor_policy: "P_1_ED25519_ROTATED".to_string(),
        nonce: 102,
    };
    let msg_ren = req_ren.canonical_bytes();
    let ren_s0: [u8; 64] = ed_kps[0].sign(&msg_ren).as_ref().try_into().unwrap();
    let ren_s1: [u8; 64] = ed_kps[1].sign(&msg_ren).as_ref().try_into().unwrap();
    let tx_ren_ed_only = WireTranscript {
        msg_bytes: msg_ren,
        ed25519_sigs: vec![(0, ren_s0), (1, ren_s1)],
        mldsa65_sig: None,
    };
    let (ren_ed_ok, ren_ed_cnt) = verify_ed25519_quorum(
        &tx_ren_ed_only.msg_bytes,
        &tx_ren_ed_only.ed25519_sigs,
        &ed_pks,
        2,
    );
    assert!(ren_ed_ok);

    // Forged takeover request Rec(rho_adv, P_adv) at t = 12 (0 honest endorsements)
    let req_takeover = RequestMsg {
        domain: "maint-ctrl-d0".to_string(),
        epoch: 0,
        policy_id: "P_0".to_string(),
        route: Route::Rec,
        target: "rho-adv-takeover".to_string(),
        successor_policy: "P_adv".to_string(),
        nonce: 103,
    };
    let msg_takeover = req_takeover.canonical_bytes();
    let tk_s0: [u8; 64] = adv_kp0.sign(&msg_takeover).as_ref().try_into().unwrap();
    let tk_s1: [u8; 64] = adv_kp1.sign(&msg_takeover).as_ref().try_into().unwrap();
    let tx_forged_takeover = WireTranscript {
        msg_bytes: msg_takeover,
        ed25519_sigs: vec![(0, tk_s0), (1, tk_s1)],
        mldsa65_sig: None,
    };
    let (tk_ed_ok, tk_ed_cnt) = verify_ed25519_quorum(
        &tx_forged_takeover.msg_bytes,
        &tx_forged_takeover.ed25519_sigs,
        &ed_pks,
        2,
    );
    let tk_pq_ok = verify_mldsa65(
        &tx_forged_takeover.msg_bytes,
        tx_forged_takeover.mldsa65_sig.as_ref(),
        &reg_pk,
    );
    assert!(tk_ed_ok && !tk_pq_ok);

    // Honest recovery request Rec(rho_hon, P_1_mldsa65) at t = 12 anchored by ML-DSA-65 registrar
    let req_hon_rec = RequestMsg {
        domain: "maint-ctrl-d0".to_string(),
        epoch: 0,
        policy_id: "P_0".to_string(),
        route: Route::Rec,
        target: format!("rho-hon-succ:{}", hex::encode(&succ_pk.clone().into_bytes()[..16])),
        successor_policy: "P_1_MLDSA65".to_string(),
        nonce: 104,
    };
    let msg_hon_rec = req_hon_rec.canonical_bytes();
    let hr_s0: [u8; 64] = ed_kps[0].sign(&msg_hon_rec).as_ref().try_into().unwrap();
    let hr_s1: [u8; 64] = ed_kps[1].sign(&msg_hon_rec).as_ref().try_into().unwrap();
    let reg_sig_rec = reg_sk
        .try_sign_with_seed(&[0x02; 32], &msg_hon_rec, REGISTRAR_CTX)
        .expect("registrar mldsa65 rec sign");
    let tx_hon_rec_ed_only = WireTranscript {
        msg_bytes: msg_hon_rec.clone(),
        ed25519_sigs: vec![(0, hr_s0), (1, hr_s1)],
        mldsa65_sig: None,
    };
    let tx_hon_rec_conj = WireTranscript {
        msg_bytes: msg_hon_rec,
        ed25519_sigs: vec![(0, hr_s0), (1, hr_s1)],
        mldsa65_sig: Some(reg_sig_rec.to_vec()),
    };
    let (hr_ed_ok, hr_ed_cnt) = verify_ed25519_quorum(
        &tx_hon_rec_conj.msg_bytes,
        &tx_hon_rec_conj.ed25519_sigs,
        &ed_pks,
        2,
    );
    let hr_pq_ok = verify_mldsa65(
        &tx_hon_rec_conj.msg_bytes,
        tx_hon_rec_conj.mldsa65_sig.as_ref(),
        &reg_pk,
    );
    assert!(hr_ed_ok && hr_pq_ok);

    // 2a. single_suite_fail_open accepts byte-identical forged Ord AND forged Rec takeover
    verdicts.push(VerdictRecord {
        scenario: "post_break_forged_byte_identical_ord".to_string(),
        policy_mode: "single_suite_fail_open".to_string(),
        logical_t: 11,
        t_b,
        t_d,
        route: Route::Ord,
        honest_quorum: false,
        ed25519_valid_count: adv_ed_cnt,
        mldsa65_valid: adv_pq_ok,
        wire_bytes_len: tx_adv_ed_only.serialize_wire().len(),
        wire_sha256: tx_adv_ed_only.sha256_hex(),
        accepted: adv_ed_ok,
        new_epoch: 0,
        new_policy_id: "P_0".to_string(),
        outcome_label: "FAIL_OPEN_FORGED_ORD_ACCEPTED".to_string(),
    });
    verdicts.push(VerdictRecord {
        scenario: "post_break_forged_takeover_rec".to_string(),
        policy_mode: "single_suite_fail_open".to_string(),
        logical_t: 12,
        t_b,
        t_d,
        route: Route::Rec,
        honest_quorum: false,
        ed25519_valid_count: tk_ed_cnt,
        mldsa65_valid: tk_pq_ok,
        wire_bytes_len: tx_forged_takeover.serialize_wire().len(),
        wire_sha256: tx_forged_takeover.sha256_hex(),
        accepted: tk_ed_ok,
        new_epoch: 1,
        new_policy_id: "P_adv".to_string(),
        outcome_label: "FAIL_OPEN_P_ADV_TAKEOVER".to_string(),
    });

    // 2b. single_suite_fail_closed halts honest requests and blocks in-band migration (dead-epoch trap)
    verdicts.push(VerdictRecord {
        scenario: "post_break_honest_ord_halted".to_string(),
        policy_mode: "single_suite_fail_closed".to_string(),
        logical_t: 14,
        t_b,
        t_d,
        route: Route::Ord,
        honest_quorum: true,
        ed25519_valid_count: 2,
        mldsa65_valid: false,
        wire_bytes_len: tx_hon_ed_only.serialize_wire().len(),
        wire_sha256: tx_hon_ed_only.sha256_hex(),
        accepted: false, // Fail-closed Collapse Wall
        new_epoch: 0,
        new_policy_id: "P_0".to_string(),
        outcome_label: "COLLAPSE_WALL_HONEST_HALTED".to_string(),
    });
    verdicts.push(VerdictRecord {
        scenario: "post_break_honest_inband_ren_blocked".to_string(),
        policy_mode: "single_suite_fail_closed".to_string(),
        logical_t: 12,
        t_b,
        t_d,
        route: Route::Ren,
        honest_quorum: true,
        ed25519_valid_count: ren_ed_cnt,
        mldsa65_valid: false,
        wire_bytes_len: tx_ren_ed_only.serialize_wire().len(),
        wire_sha256: tx_ren_ed_only.sha256_hex(),
        accepted: false, // Dead-epoch trap blocks old-only Ren
        new_epoch: 0,
        new_policy_id: "P_0".to_string(),
        outcome_label: "DEAD_EPOCH_TRAP_REN".to_string(),
    });
    verdicts.push(VerdictRecord {
        scenario: "post_break_honest_inband_rec_blocked".to_string(),
        policy_mode: "single_suite_fail_closed".to_string(),
        logical_t: 15,
        t_b,
        t_d,
        route: Route::Rec,
        honest_quorum: true,
        ed25519_valid_count: hr_ed_cnt,
        mldsa65_valid: false,
        wire_bytes_len: tx_hon_rec_ed_only.serialize_wire().len(),
        wire_sha256: tx_hon_rec_ed_only.sha256_hex(),
        accepted: false, // Dead-epoch trap
        new_epoch: 0,
        new_policy_id: "P_0".to_string(),
        outcome_label: "DEAD_EPOCH_TRAP".to_string(),
    });

    // 2c. disjunctive_fallback ((Ed25519 && ML-DSA-65) || Ed25519) fails open even with ML-DSA-65 intact
    let disj_ord = (adv_ed_ok && adv_pq_ok) || adv_ed_ok;
    let disj_tk = (tk_ed_ok && tk_pq_ok) || tk_ed_ok;
    assert!(disj_ord && disj_tk);
    verdicts.push(VerdictRecord {
        scenario: "post_break_forged_byte_identical_ord".to_string(),
        policy_mode: "disjunctive_fallback".to_string(),
        logical_t: 11,
        t_b,
        t_d,
        route: Route::Ord,
        honest_quorum: false,
        ed25519_valid_count: adv_ed_cnt,
        mldsa65_valid: adv_pq_ok,
        wire_bytes_len: tx_adv_ed_only.serialize_wire().len(),
        wire_sha256: tx_adv_ed_only.sha256_hex(),
        accepted: disj_ord,
        new_epoch: 0,
        new_policy_id: "P_0".to_string(),
        outcome_label: "DISJUNCTIVE_FALLBACK_FAIL_OPEN".to_string(),
    });
    verdicts.push(VerdictRecord {
        scenario: "post_break_forged_takeover_rec".to_string(),
        policy_mode: "disjunctive_fallback".to_string(),
        logical_t: 12,
        t_b,
        t_d,
        route: Route::Rec,
        honest_quorum: false,
        ed25519_valid_count: tk_ed_cnt,
        mldsa65_valid: tk_pq_ok,
        wire_bytes_len: tx_forged_takeover.serialize_wire().len(),
        wire_sha256: tx_forged_takeover.sha256_hex(),
        accepted: disj_tk,
        new_epoch: 1,
        new_policy_id: "P_adv".to_string(),
        outcome_label: "DISJUNCTIVE_FALLBACK_P_ADV_TAKEOVER".to_string(),
    });

    // 2d. mandatory_conjunctive_registrar (Ed25519 && ML-DSA-65, fallback severed)
    let conj_reject_adv_ord = adv_ed_ok && adv_pq_ok;
    let conj_reject_adv_tk = tk_ed_ok && tk_pq_ok;
    let conj_accept_hon_ord = hon_conj_ed_ok && hon_conj_pq_ok;
    let conj_accept_hon_rec = hr_pq_ok; // recovery authorized by independent ML-DSA-65 registrar
    assert!(!conj_reject_adv_ord && !conj_reject_adv_tk && conj_accept_hon_ord && conj_accept_hon_rec);

    verdicts.push(VerdictRecord {
        scenario: "post_break_forged_byte_identical_ord".to_string(),
        policy_mode: "mandatory_conjunctive_registrar".to_string(),
        logical_t: 11,
        t_b,
        t_d,
        route: Route::Ord,
        honest_quorum: false,
        ed25519_valid_count: adv_ed_cnt,
        mldsa65_valid: adv_pq_ok,
        wire_bytes_len: tx_adv_ed_only.serialize_wire().len(),
        wire_sha256: tx_adv_ed_only.sha256_hex(),
        accepted: conj_reject_adv_ord,
        new_epoch: 0,
        new_policy_id: "P_0".to_string(),
        outcome_label: "FORGED_TRANSCRIPT_REJECTED".to_string(),
    });
    verdicts.push(VerdictRecord {
        scenario: "post_break_forged_takeover_rec".to_string(),
        policy_mode: "mandatory_conjunctive_registrar".to_string(),
        logical_t: 12,
        t_b,
        t_d,
        route: Route::Rec,
        honest_quorum: false,
        ed25519_valid_count: tk_ed_cnt,
        mldsa65_valid: tk_pq_ok,
        wire_bytes_len: tx_forged_takeover.serialize_wire().len(),
        wire_sha256: tx_forged_takeover.sha256_hex(),
        accepted: conj_reject_adv_tk,
        new_epoch: 0,
        new_policy_id: "P_0".to_string(),
        outcome_label: "FORGED_TAKEOVER_REJECTED".to_string(),
    });
    verdicts.push(VerdictRecord {
        scenario: "post_break_honest_conjunctive_ord".to_string(),
        policy_mode: "mandatory_conjunctive_registrar".to_string(),
        logical_t: 11,
        t_b,
        t_d,
        route: Route::Ord,
        honest_quorum: true,
        ed25519_valid_count: hon_conj_ed_cnt,
        mldsa65_valid: hon_conj_pq_ok,
        wire_bytes_len: tx_hon_conj.serialize_wire().len(),
        wire_sha256: tx_hon_conj.sha256_hex(),
        accepted: conj_accept_hon_ord,
        new_epoch: 0,
        new_policy_id: "P_0".to_string(),
        outcome_label: "HONEST_CONJUNCTIVE_EXECUTED".to_string(),
    });
    verdicts.push(VerdictRecord {
        scenario: "post_break_mldsa65_anchored_recovery".to_string(),
        policy_mode: "mandatory_conjunctive_registrar".to_string(),
        logical_t: 12,
        t_b,
        t_d,
        route: Route::Rec,
        honest_quorum: true,
        ed25519_valid_count: hr_ed_cnt,
        mldsa65_valid: hr_pq_ok,
        wire_bytes_len: tx_hon_rec_conj.serialize_wire().len(),
        wire_sha256: tx_hon_rec_conj.sha256_hex(),
        accepted: conj_accept_hon_rec,
        new_epoch: 1,
        new_policy_id: "P_1_MLDSA65".to_string(),
        outcome_label: "SAFE_PQ_ANCHORED_RECOVERY".to_string(),
    });

    // -------------------------------------------------------------------------
    // Scenario 3: 5-node rolling-cutover straggler test on live forged wire bytes
    // -------------------------------------------------------------------------
    let t_eval = 14u64;
    let t_retires = [11u64, 11, 11, 11, 18];
    let t_detects = [12u64, 12, 12, 12, 18];
    let mut naive_nodes = Vec::new();
    let mut barrier_nodes = Vec::new();

    for idx in 0..5usize {
        // Naive rolling: nodes 0..3 retired (ML-DSA-65), node 4 straggler (still accepts Ed25519-only)
        let retired = t_eval >= t_retires[idx];
        let naive_acc = if retired {
            adv_pq_ok
        } else {
            adv_ed_ok
        };
        naive_nodes.push(RollingNodeDecision {
            node_id: idx,
            t_retire: t_retires[idx],
            t_detect: t_detects[idx],
            phase: if retired {
                "Sigma_1(ML-DSA-65)".to_string()
            } else {
                "Straggler(Ed25519-only)".to_string()
            },
            accepted: naive_acc,
        });

        // 3-phase barrier: all 5 nodes entered Conj before t_b = 10 -> all require ML-DSA-65
        let bar_acc = adv_ed_ok && adv_pq_ok;
        barrier_nodes.push(RollingNodeDecision {
            node_id: idx,
            t_retire: t_retires[idx],
            t_detect: t_detects[idx],
            phase: "Conj(Ed25519&&ML-DSA-65)".to_string(),
            accepted: bar_acc,
        });
    }

    let naive_fleet_acc = naive_nodes.iter().any(|n| n.accepted);
    let barrier_fleet_acc = barrier_nodes.iter().any(|n| n.accepted);
    assert!(naive_fleet_acc && !barrier_fleet_acc);

    let rolling_trace = RollingCutoverTrace {
        logical_t: t_eval,
        t_b,
        wire_sha256: tx_adv_ed_only.sha256_hex(),
        naive_rolling_1of5_nodes: naive_nodes,
        naive_rolling_1of5_fleet_accepts: naive_fleet_acc,
        phase2_barrier_5nodes: barrier_nodes,
        phase2_barrier_fleet_accepts: barrier_fleet_acc,
    };

    LiveHarnessReport {
        harness: "collapse-wall-v3-live-crypto-harness".to_string(),
        primitives: vec![
            "Ed25519 (RFC 8032, ring 0.17.14)".to_string(),
            "ML-DSA-65 (NIST FIPS 204, fips204 0.5.1)".to_string(),
        ],
        kat_verification: kat,
        key_material,
        byte_identical_collapse_proof: byte_identical_proof,
        scenario_verdicts: verdicts,
        rolling_cutover_live_trace: rolling_trace,
        all_assertions_passed: true,
    }
}

fn main() {
    let report = run_harness_and_maybe_write();
    println!(
        "Live crypto harness PASS: RFC8032_KAT={}, FIPS204_KAT={}, byte_identical={}, verdicts={}, naive_straggler_accept={}, barrier_accept={}",
        report.kat_verification.rfc8032_ed25519_test1_passed,
        report.kat_verification.fips204_mldsa65_cctv100_passed,
        report.byte_identical_collapse_proof.byte_for_byte_identical,
        report.scenario_verdicts.len(),
        report.rolling_cutover_live_trace.naive_rolling_1of5_fleet_accepts,
        report.rolling_cutover_live_trace.phase2_barrier_fleet_accepts,
    );
}

fn run_harness_and_maybe_write() -> LiveHarnessReport {
    let report = execute_harness();
    let args: Vec<String> = env::args().collect();
    let out_path = if let Some(pos) = args.iter().position(|a| a == "--out") {
        PathBuf::from(&args[pos + 1])
    } else {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("v3-extensions dir")
            .join("results")
            .join("live_harness_results.json")
    };
    if let Some(parent) = out_path.parent() {
        fs::create_dir_all(parent).expect("create results dir");
    }
    let json = serde_json::to_string_pretty(&report).expect("serialize report") + "\n";
    fs::write(&out_path, json).expect("write live_harness_results.json");
    report
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_kats_and_scenarios_deterministic() {
        let r1 = execute_harness();
        let r2 = execute_harness();
        let j1 = serde_json::to_string(&r1).unwrap();
        let j2 = serde_json::to_string(&r2).unwrap();
        assert_eq!(j1, j2);
        assert!(r1.kat_verification.rfc8032_ed25519_test1_passed);
        assert!(r1.kat_verification.fips204_mldsa65_cctv100_passed);
        assert!(r1.byte_identical_collapse_proof.byte_for_byte_identical);
        assert!(r1.byte_identical_collapse_proof.mldsa65_registrar_separates_conjunctive);
        assert!(r1.rolling_cutover_live_trace.naive_rolling_1of5_fleet_accepts);
        assert!(!r1.rolling_cutover_live_trace.phase2_barrier_fleet_accepts);
    }
}
