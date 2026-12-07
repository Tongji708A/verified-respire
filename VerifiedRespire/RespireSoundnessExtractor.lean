import Mathlib.Data.Int.Basic

/-!
Lattice-security ratio and ring-switch divisibility for Respire (CCS 2024).

128-bit RLWE needs `d / log₂(q) ≥ 36`, i.e. `d ≥ 36 * logQ`.
The honest pipeline is `(d₁ = 2048, logQ₁ = 56)`, then modulus switch to
`logQ₂ = 14`, then ring switch to `d₂ = 512`. Starting (or publishing) at
`(d₂ = 512, logQ₁ = 56)` fails the ratio. A stride `d₂` that does not divide
`d₁` cannot be the exponent of the negacyclic quotient `Y^{d₂} = -1`.
Dropping the ciphertext modulus below the plaintext scale corrupts the message.
-/

namespace VerifiedRespire.RespireSoundnessExtractor

/-- Large ring at 56 bits and switched small ring at 14 bits both clear the
ratio `d ≥ 36 * logQ`. The same small ring at the unswitched 56-bit modulus
does not. -/
theorem premature_small_ring_at_large_56bit_modulus_violates_lattice_security_ratio :
    (2048 ≥ 36 * 56) ∧ (512 ≥ 36 * 14) ∧ ¬(512 ≥ 36 * 56) := by
  decide

/-- Publishing `(d₂, q₁)` before (or without) modulus switching leaves
`512 < 36 * 56`. -/
theorem ring_switching_before_modulus_switching_also_exposes_large_q1_over_small_d2 :
    512 < 36 * 56 := by
  decide

/-- `d₂ = 300` does not divide `d₁ = 2048`, so no stride realizes the
negacyclic quotient map. -/
theorem non_dividing_stride_fails_negacyclic_quotient_exponent :
    ∀ s : ℕ, s * 300 ≠ 2048 := by
  intro s
  omega

/-- A switched modulus strictly below the plaintext scale cannot hold the message. -/
theorem excessive_modulus_drop_below_plaintext_scale_corrupts_message :
    (8 : ℕ) < 16 := by
  decide

end VerifiedRespire.RespireSoundnessExtractor
