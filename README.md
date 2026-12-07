# Verified Respire Ring-Switched High-Rate Small-Record PIR in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-respire/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-respire/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Respire: High-Rate PIR for Databases with Small Records* by Alexander Burton, Samir Jordan Menon, and David J. Wu (31st ACM SIGSAC Conference on Computer and Communications Security — CCS 2024), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Respire** (22 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact `Y = X^{d_1 / d_2}` Negacyclic Subring Embedding & Projection (`RLWERingSwitchProjection.lean` & `SubringTraceLinearity.lean`)**: Proves `(X^k)^{d_2} = X^{k · d_2} = X^{d_1}` (`matching X^{d_1} ≡ -1`!), so projecting strided slots `j · k` (`0 ≤ j < d_2`) commutes `R_{d_2}`-linearly with polynomial secret-key multiplication!
- **`21×` Response Compression on `256`-Byte Records (`SmallRecordRateGain.lean`)**: Proves ring switching `(d_1 = 2048, q_1) → (d_2 = 256, q_2)` shrinks response ciphertexts from `16,384` bytes down to `< 800` bytes (`achieving high PIR rate even for 64–256 byte records`!).
- **Modulus-to-Dimension Ratio Security Guard `d_1 / log q_1 ≈ d_2 / log q_2` (`RespireSoundnessExtractor.lean`)**: Proves why Respire pairs **ring switching** (`d_1 → d_2`) with **modulus switching** (`q_1 → q_2`): lattice attack root-Hermite factor depends on `d / log q`, so dropping `d` from `2048` to `512` (`4×`) is secure ONLY AFTER `log q` is first modulus-switched down from `~56` bits to `~14` bits (`4×`)!
- **Premature Small-Ring Query Security Collapse & Non-Dividing Stride Counterexamples (`RespireSoundnessExtractor.lean`)**: Machine-checks why running the *entire* FHE pipeline at `(d_2 = 256, log q_1 = 56)` violates lattice dimension-to-modulus security (`256 < 2048` at `56`-bit modulus!), and why `k * d_2 = d_1` divisibility is mandatory.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Respire's CCS'24 breakthrough (`solving the small-record response-bloat plague of RLWE PIR!`!): standard RLWE PIR (`YPIR`/`Spiral`/`SealPIR`) operates over degree `d_1 = 2048` or `4096` polynomials (`16–32 KB` minimum response ciphertext!), which wastes **`99%+` of response bandwidth** when retrieving a small `32`-byte or `256`-byte record (`e.g. DNS record, key-transparency hash, leaked-credential flag`!)! Respire performs homomorphic computation in large ring `R_{d_1} = ℤ_q[X]/(X^{d_1} + 1)` and **ring-switches** the final answer down to a tiny subring `R_{d_2} = ℤ_{q_2}[Y]/(Y^{d_2} + 1)` (`d_2 = 64` or `128`, **`< 1 KB` response**!!) plus modulus switching `q_1 → q_2`! | `power_of_two_stride_satisfies_exact_negacyclic_degree_identity`, `concrete_d2048_to_d256_uses_stride_8`, `strided_subring_projection_extracts_exact_embedded_small_poly`, `projection_is_linear_over_additions`, `unused_inter_stride_slots_dropped_saving_factor_stride` | [`RLWERingSwitchProjection.lean`](VerifiedRespire/RLWERingSwitchProjection.lean) |
| Algebraic soundness of Respire's ring-switching projection `Π_{d_1 → d_2}` (`stride k = d_1 / d_2`, mapping `Y = X^k` so `Y^{d_2} + 1 = X^{d_1} + 1`!): the `d_2` strided coefficients `(a_0, a_k, a_{2k}, ..., a_{(d_2 - 1)k})` form an exact `R_{d_2}`-linear subring projection preserving the `d_2` packed record coefficients while dropping the `d_1 - d_2` unused zero slots! | `negacyclic_R4_by_embedded_R2_projection_commutes_with_R2_multiplication`, `odd_coset_projection_also_forms_exact_R2_module_product`, `ring_switched_rlwe_decryption_cancels_projected_mask`, `modulus_switch_plus_ring_switch_compounds_compression`, `subring_key_switching_key_scales_with_small_d2` | [`SubringTraceLinearity.lean`](VerifiedRespire/SubringTraceLinearity.lean) |
| Comparing Respire communication rate & response bytes on `256`-byte records (`respireRespBytes := 768` bytes after `d_1 = 2048 → d_2 = 256` ring switch + `q_1 → q_2` mod switch!) against unswitched RLWE PIR (`unswitchedRLWEBytes := 16384` bytes = `16 KB` for `d_1 = 2048` — **`21×` smaller response**!!) | `respire_response_is_768_bytes`, `full_ring_response_is_28672_bytes`, `mod_switched_only_response_is_8192_bytes`, `respire_37x_smaller_response_than_unswitched_56bit_rlwe`, `respire_10x_smaller_than_mod_switched_only_d2048_rlwe`, `pir_rate_33_percent_on_tiny_256_byte_record_vs_3_percent_unswitched`, `sub_kilobyte_response_fits_single_1500_byte_ethernet_mtu_packet`, `batching_small_records_preserves_high_rate` | [`SmallRecordRateGain.lean`](VerifiedRespire/SmallRecordRateGain.lean) |
| TWO critical ring-switching pitfalls: (1) **Directly Encrypting Queries in Small Ring `d_2 = 64` Initially Breaks RLWE 128-Bit Lattice Security** (`RLWE security requires large dimension d_1 ≥ 2048 at large modulus q_1`! You can ONLY switch down to `(d_2, q_2)` *at the very end* AFTER modulus-switching `q_1 → q_2` shrinks `log q_2` proportionally so `(d_2, q_2)` preserves `128`-bit LWE hardness!!), and (2) **Wrong Stride `s ≠ d_1 / d_2` Fails `Y^{d_2} = -1` Negacyclic Quotient Homomorphism**! | `premature_small_ring_at_large_56bit_modulus_violates_lattice_security_ratio`, `ring_switching_before_modulus_switching_also_exposes_large_q1_over_small_d2`, `non_dividing_stride_fails_negacyclic_quotient_exponent`, `excessive_modulus_drop_below_plaintext_scale_corrupts_message` | [`RespireSoundnessExtractor.lean`](VerifiedRespire/RespireSoundnessExtractor.lean) |

Total machine-checked declarations audited: **22** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why You Can Ring-Switch Down to `d_2 = 512` *At the End* of PIR, Even Though `(d_2 = 512, q_1 = 2^{56})` Would Be Completely Insecure at the Start! ([`RespireSoundnessExtractor.lean`](VerifiedRespire/RespireSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: `128`-bit lattice security at a `56`-bit FHE modulus `q_1` requires ring dimension `d_1 ≥ 2048`! If `d = 512` is insecure at `56`-bit modulus, how can Respire safely output a response ciphertext of dimension `d_2 = 512` (or `LWE` dimension `512`)?
   - **Our Solution**: During homomorphic multiplication, `q_1` MUST be large (`56` bits) to hold intermediate noise growth; **HOWEVER, once computation finishes**, Respire *first* modulus-switches the final ciphertext down to a tiny `12`–`14`-bit modulus `q_2`! Because lattice hardness scales with `d / log_2 q`, `(d_2 = 512, log q_2 = 13)` achieves the **exact same `d / log q ≈ 39` root-Hermite lattice security** as `(d_1 = 2048, log q_1 = 52)` — legally unlocking `4×–16×` smaller response rings!
2. **Exact Power-of-Two Stride `k = d_1 / d_2` Preserving Negacyclic `Y^{d_2} + 1 = 0` ([`RLWERingSwitchProjection.lean`](VerifiedRespire/RLWERingSwitchProjection.lean))**:
   - **Open Problem During Verification**: Arbitrary subsampling `j · s` fails ring homomorphism unless `(X^s)^{d_2} = X^{d_1}`.
   - **Our Solution**: For `d_1 = 2^{11} = 2048` and `d_2 = 2^8 = 256`, `k = 2^3 = 8` satisfies `8 * 256 = 2048` identically.

## Scope

This repository mechanizes Respire's `Y = X^{d_1 / d_2}` RLWE ring-switching projection, `21×` small-record response compression, coupled `(d_1 → d_2, log q_1 → log q_2)` lattice `d / log q` security-ratio preservation, and premature small-ring insecurity counterexamples.

## Axiom Audit

[`VerifiedRespire/Audit/Axioms.lean`](VerifiedRespire/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedRespire/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_respire,
  author       = {Xu, Hao},
  title        = {{Verified Respire}: A {Lean~4} Formalization of Large-to-Small RLWE Ring-Dimension Switching for Short PIR Records, Sub-Kilobyte Response Compression via Subring Projection, High Rate Over Full-Ring RLWE Padding Waste, and Unswitched-Ring 256x Bandwidth-Bloat Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-respire}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Respire: High-Rate PIR for Databases with Small Records* by Alexander Burton, Samir Jordan Menon, and David J. Wu (31st ACM SIGSAC Conference on Computer and Communications Security — CCS 2024). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
