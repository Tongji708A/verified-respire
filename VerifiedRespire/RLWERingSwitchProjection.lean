import Mathlib.Data.Int.Basic

/-!
Negacyclic subring embedding for Respire ring switching.

Switching the large RLWE ring `R_{d₁} = ℤ_q[X]/(X^{d₁} + 1)` down to the small
response ring `R_{d₂} = ℤ_{q₂}[Y]/(Y^{d₂} + 1)` via `Y = X^stride` with
`stride = d₁ / d₂` is exact when `stride * d₂ = d₁`, because then
`(X^{stride})^{d₂} = X^{d₁} ≡ -1`.
-/

namespace VerifiedRespire.RLWERingSwitchProjection

/-- Embed a small-ring coefficient sequence into a large ring by placing
coefficient `j` at index `j * stride` and writing `0` in every other slot. -/
def embedSubring (stride : ℕ) (pSmall : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i % stride = 0 then pSmall (i / stride) else 0

/-- Read the strided subring: coefficient `j` of the projection is the large-ring
coefficient at index `j * stride`. -/
def projectSubring (stride : ℕ) (pLarge : ℕ → ℤ) (j : ℕ) : ℤ :=
  pLarge (j * stride)

/-- For powers of two, `stride = 2^(k₁ - k₂)` satisfies `stride * d₂ = d₁`,
so `(X^{stride})^{d₂} = X^{d₁}`. -/
theorem power_of_two_stride_satisfies_exact_negacyclic_degree_identity
    (k1 k2 : ℕ) (h : k2 ≤ k1) :
    let d1 := 2 ^ k1
    let d2 := 2 ^ k2
    let stride := 2 ^ (k1 - k2)
    stride * d2 = d1 := by
  dsimp
  rw [← Nat.pow_add, Nat.sub_add_cancel h]

/-- Concrete Respire parameters: degree 2048 down to degree 256 uses stride 8. -/
theorem concrete_d2048_to_d256_uses_stride_8 :
    (2048 / 256) * 256 = 2048 ∧ 2048 / 256 = 8 := by
  decide

/-- Projection after embedding recovers every small-ring coefficient. -/
theorem strided_subring_projection_extracts_exact_embedded_small_poly
    (stride : ℕ) (hpos : 0 < stride) (pSmall : ℕ → ℤ) (j : ℕ) :
    projectSubring stride (embedSubring stride pSmall) j = pSmall j := by
  unfold projectSubring embedSubring
  simp [Nat.mul_mod_left, Nat.mul_div_cancel _ hpos]

/-- The strided projection is linear in the large-ring coefficient sequence. -/
theorem projection_is_linear_over_additions
    (stride : ℕ) (A B : ℕ → ℤ) (j : ℕ) :
    projectSubring stride (fun i => A i + B i) j =
      projectSubring stride A j + projectSubring stride B j :=
  rfl

/-- Of the 2048 large-ring slots, 1792 inter-stride coefficients are unused
when the embedded response has degree 256 and stride 8. -/
theorem unused_inter_stride_slots_dropped_saving_factor_stride :
    2048 - 256 = 1792 ∧ 256 * 8 = 2048 := by
  decide

end VerifiedRespire.RLWERingSwitchProjection
