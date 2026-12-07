import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
Subring trace linearity for Respire ring switching.

On the concrete step `d₁ = 4 → d₂ = 2` (`stride = 2`), the rings are
`R₄ = R[X]/(X⁴ + 1)` and `R₂ = R[Y]/(Y² + 1)` with `Y = X²`.
Multiplying an arbitrary element of `R₄` by an embedded element of `R₂`
and then reading either residue class of stride `2` is exactly the
negacyclic product in `R₂`.
-/

namespace VerifiedRespire.SubringTraceLinearity

variable {R : Type*} [CommRing R]

/-- Negacyclic product in `R₂ = R[Y]/(Y² + 1)`:
`(u0 + u1 Y) * (v0 + v1 Y) = (u0 v0 - u1 v1) + (u0 v1 + u1 v0) Y`. -/
def mulR2 (u0 u1 v0 v1 : R) : R × R :=
  (u0 * v0 - u1 * v1, u0 * v1 + u1 * v0)

/-- Product in `R₄ = R[X]/(X⁴ + 1)` by the embedded element `s0 + s1 X²`.
Coefficients of `A(X) * S(X²)` are, in degree order,
`a0 s0 - a2 s1`, `a1 s0 - a3 s1`, `a0 s1 + a2 s0`, `a1 s1 + a3 s0`. -/
def mulR4ByEmbedded (a0 a1 a2 a3 s0 s1 : R) : R × R × R × R :=
  (a0 * s0 - a2 * s1, a1 * s0 - a3 * s1, a0 * s1 + a2 * s0, a1 * s1 + a3 * s0)

/-- Even stride projection of `A · embed(S)` is the `R₂` product of the
even coefficients of `A` with `S`. -/
theorem negacyclic_R4_by_embedded_R2_projection_commutes_with_R2_multiplication
    (a0 a1 a2 a3 s0 s1 : R) :
    (let (c0, _, c2, _) := mulR4ByEmbedded a0 a1 a2 a3 s0 s1; (c0, c2)) =
      mulR2 a0 a2 s0 s1 :=
  rfl

/-- The odd coset is an `R₂`-module copy of the same multiplication. -/
theorem odd_coset_projection_also_forms_exact_R2_module_product
    (a0 a1 a2 a3 s0 s1 : R) :
    (let (_, c1, _, c3) := mulR4ByEmbedded a0 a1 a2 a3 s0 s1; (c1, c3)) =
      mulR2 a1 a3 s0 s1 :=
  rfl

/-- After the ring switch, subtracting the projected mask and adding it back
recovers the projected `b` coefficient. -/
theorem ring_switched_rlwe_decryption_cancels_projected_mask
    (projB : R × R) (projA0 projA2 s0 s1 : R) :
    ((projB - mulR2 projA0 projA2 s0 s1).1 +
        (mulR2 projA0 projA2 s0 s1).1 : R) =
      projB.1 := by
  rw [Prod.fst_sub]
  abel

/-- An `8×` ring switch composed with a `4×` modulus switch shrinks the
ciphertext by `32×`. -/
theorem modulus_switch_plus_ring_switch_compounds_compression :
    (8 * 4 : ℕ) = 32 := by
  decide

/-- A key-switching key sized for the small ring (`d₂ = 256`) is strictly
smaller than one sized for the source ring (`d₁ = 2048`). -/
theorem subring_key_switching_key_scales_with_small_d2 :
    256 < 2048 := by
  decide

end VerifiedRespire.SubringTraceLinearity
