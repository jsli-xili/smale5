/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.Valuation.Basic

/-!
# Geometric decay at a rescaled Newton corner

The positive exponent allows integral ramification without a divisible value
group. Decay is required for the lower rows only. The top row is monic.
-/
namespace Smale5
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {d : ℕ} {c : ℕ → ℕ → K}

def GeometricBound (v : Valuation K Γ) (c : ℕ → ℕ → K) (d : ℕ) : Prop :=
  ∃ (e : ℕ) (r : Γ), 0 < e ∧ 0 < r ∧ r < 1 ∧
    ∀ j < d, ∃ B : Γ, 0 < B ∧ ∀ k, v (c j k) ^ e ≤ B * r ^ k

theorem geometricBound_scale {x z : K} {u : ℕ → ℕ → K}
    (hx : x ≠ 0) (hz : z ≠ 0) (hxlt : v x < 1)
    (hu : ∀ j k, v (u j k) ≤ 1)
    (hc : ∀ j < d, ∀ k, c j k = z⁻¹ ^ (d-j) * (x ^ k * u j k)) :
    GeometricBound v c d := by
  refine ⟨1, v x, Nat.one_pos, zero_lt_iff.mpr (v.ne_zero_iff.mpr hx), hxlt, ?_⟩
  intro j hj
  refine ⟨v (z⁻¹ ^ (d-j)), zero_lt_iff.mpr
    (v.ne_zero_iff.mpr (pow_ne_zero _ (inv_ne_zero hz))), ?_⟩
  intro k
  rw [hc j hj k, pow_one, map_mul, map_mul, map_pow v x k]
  apply mul_le_mul_of_nonneg_left _ zero_le
  exact (mul_le_mul_of_nonneg_left (hu j k) zero_le).trans_eq (mul_one _)

/-- Substitute T = U^b and shift each row by a nonnegative amount.
An unsupported exponent contributes zero. The statement only bounds
coefficients, so exact divisibility for a transformed root is handled separately. -/
theorem GeometricBound.reindex {b : ℕ} (h : GeometricBound v c d)
    (hb : 1 ≤ b) (t : ℕ → ℕ) {c' : ℕ → ℕ → K}
    (heq : ∀ j < d, ∀ k, c' j k =
      if b ∣ k + t j then c j ((k + t j) / b) else 0) :
    GeometricBound v c' d := by
  obtain ⟨e, r, he, hr, hlt, hrows⟩ := h
  refine ⟨e*b, r, Nat.mul_pos he hb, hr, hlt, ?_⟩
  intro j hj
  obtain ⟨B, hB, hbound⟩ := hrows j hj
  refine ⟨B ^ b, pow_pos hB _, ?_⟩
  intro k
  rw [heq j hj k]
  split
  · rename_i hdiv
    rw [pow_mul]
    refine le_trans (pow_le_pow_left' (hbound _) b) ?_
    rw [mul_pow, ← pow_mul, mul_comm ((k + t j) / b) b,
      Nat.mul_div_cancel' hdiv, pow_add]
    apply mul_le_mul_of_nonneg_left _ zero_le
    exact (mul_le_mul_of_nonneg_left (pow_le_one' hlt.le (t j)) zero_le).trans_eq (mul_one _)
  · rw [map_zero, zero_pow (Nat.mul_pos he hb).ne']
    exact zero_le

end Smale5
