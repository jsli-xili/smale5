/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.MinimumCorner
import Smale5.Series.Transformations

/-!
# Making the upper slope an integer while splitting the constant fiber

If the old upper and lower slopes are A/B and a/b, respectively, ramify
by e = bB, then divide Y by the parameter to order t = aB. The new upper
slope is the positive integer A b - a B. A lower-face unit becomes a
constant unit. All statements in this file use the original number field.
-/

namespace Smale5.ResidueNewton

variable {d : ℕ}

def SplitCorner (M : StrictUnitLeadingCornerModel d) : Prop :=
  M.b = 1 ∧ ∃ j < d, M.w.valuation M.L (M.c₁ j 0) = 1

/-- A dilated discriminant followed by removal of a known power of the
variable preserves strict dominance, including at all skipped indices. -/
lemma strict_dilate_shift {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {D E : ℕ → K} {ν e r : ℕ}
    (h : StrictUnitLeading v D ν) (he : 1 ≤ e) (hr : r ≤ e*ν)
    (heq : ∀ k, E k = if e ∣ k+r then D ((k+r)/e) else 0) :
    StrictUnitLeading v E (e*ν-r) := by
  have htop : E (e*ν-r) = D ν := by
    rw [heq, Nat.sub_add_cancel hr, ite_eq_left (dvd_mul_right _ _),
      Nat.mul_div_cancel_left ν he]
  refine ⟨htop ▸ h.1, ?_, ?_⟩
  · intro k hk
    rw [heq]
    split
    · rename_i hdiv
      apply h.2.1
      exact Nat.lt_of_mul_lt_mul_left (by rw [Nat.mul_div_cancel' hdiv]; omega : e*((k+r)/e) < e*ν)
    · rfl
  · intro k hk
    rw [htop, heq]
    split
    · rename_i hdiv
      apply h.2.2
      exact Nat.lt_of_mul_lt_mul_left (by rw [Nat.mul_div_cancel' hdiv]; omega : e*ν < e*((k+r)/e))
    · rw [map_zero]
      exact zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr h.1)

def reweighted (M : StrictUnitLeadingCornerModel d) (a b : ℕ) :=
  seriesBlowupY (a*M.b) d (seriesRamifyT (b*M.b) M.c₁)

lemma reweighted_coeff (M : StrictUnitLeadingCornerModel d) (a b : ℕ)
    {j : ℕ} (hj : j < d) (k : ℕ) :
    reweighted M a b j k =
      if b*M.b ∣ k + (d-j)*(a*M.b) then M.c₁ j ((k + (d-j)*(a*M.b))/(b*M.b)) else 0 := by
  simp only [reweighted, seriesBlowupY, seriesRamifyT, ite_eq_left hj.le]

lemma reweighted_constant (M : StrictUnitLeadingCornerModel d)
    {a b : ℕ} (hb : 1 ≤ b)
    (hface : ∃ j < d, ∃ k, b*k = (d-j)*a ∧ M.w.valuation M.L (M.c₁ j k) = 1) :
    ∃ j < d, M.w.valuation M.L (reweighted M a b j 0) = 1 := by
  obtain ⟨j, hj, k, hk, hu⟩ := hface
  have he : (d-j)*(a*M.b) = b*M.b*k := by rw [← mul_assoc, ← hk]; ring
  refine ⟨j, hj, ?_⟩
  rw [reweighted_coeff M a b hj, zero_add, he, ite_eq_left (dvd_mul_right _ _),
    Nat.mul_div_cancel_left k (Nat.mul_pos hb M.hb)]
  exact hu

lemma reweighted_above (M : StrictUnitLeadingCornerModel d)
    {a b : ℕ} (hs : a*M.b < M.a*b) :
    ∀ j < d, ∀ k, (d-j)*(M.a*b-a*M.b) < 1*k →
      M.w.valuation M.L (reweighted M a b j k) < 1 := by
  intro j hj k hk
  rw [reweighted_coeff M a b hj]
  split
  · rename_i hdiv
    apply M.habove_lt j hj
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le b)
    rw [← mul_assoc b M.b, Nat.mul_div_cancel' hdiv]
    rw [one_mul] at hk
    have hsum : (d-j)*(M.a*b-a*M.b) + (d-j)*(a*M.b) = b*((d-j)*M.a) := by
      rw [← mul_add, Nat.sub_add_cancel hs.le]
      ring
    omega
  · rw [map_zero]; exact zero_lt_one

lemma reweighted_top (M : StrictUnitLeadingCornerModel d)
    {a b : ℕ} (hb : 1 ≤ b) (hs : a*M.b < M.a*b) :
    ∃ j < d, ∃ k, 1*k = (d-j)*(M.a*b-a*M.b) ∧
      M.w.valuation M.L (reweighted M a b j k) = 1 := by
  obtain ⟨j, hj, k, hk, hu⟩ := M.htop_unit
  have he : (d-j)*(M.a*b-a*M.b) + (d-j)*(a*M.b) = b*M.b*k := by
    rw [← mul_add, Nat.sub_add_cancel hs.le, mul_assoc b, hk]
    ring
  refine ⟨j, hj, (d-j)*(M.a*b-a*M.b), one_mul _, ?_⟩
  rw [reweighted_coeff M a b hj, he, ite_eq_left (dvd_mul_right _ _),
    Nat.mul_div_cancel_left k (Nat.mul_pos hb M.hb)]
  exact hu

lemma reweighted_trace (M : StrictUnitLeadingCornerModel d) (a b : ℕ) :
    ∀ k, reweighted M a b (d-1) k = 0 := by
  intro k
  simp only [reweighted, seriesBlowupY, seriesRamifyT, M.hc₁_tr, ite_self]

lemma ramified_clean (M : StrictUnitLeadingCornerModel d) {a b : ℕ}
    (hzero : ∀ j < d, ∀ k, b*k < (d-j)*a → M.c₁ j k = 0) :
    ∀ j < d, ∀ k < (d-j)*(a*M.b), seriesRamifyT (b*M.b) M.c₁ j k = 0 := by
  intro j hj k hk
  unfold seriesRamifyT
  split
  · rename_i hdiv
    apply hzero j hj
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le M.b)
    rw [mul_right_comm, Nat.mul_div_cancel' hdiv, mul_assoc]
    exact hk
  · rfl

end Smale5.ResidueNewton
