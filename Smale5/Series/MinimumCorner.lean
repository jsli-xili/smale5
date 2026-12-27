/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.CornerNewton

/-!
# A minimum-slope corner

The denominator of a corner slope lies between 1 and d. Multiplication by
d! makes all possible slopes natural numbers, even across different fields
and valuations. Thus a nonempty collection has a least slope. No reduction
from the residue field to a number field is used in this argument.
-/
namespace Smale5.ResidueNewton

variable {d : ℕ}

def cornerRank (M : StrictUnitLeadingCornerModel d) : ℕ := M.a * (d.factorial / M.b)

theorem cornerRank_lt (M N : StrictUnitLeadingCornerModel d)
    (h : N.a * M.b < M.a * N.b) : cornerRank N < cornerRank M := by
  have hn : N.b * (d.factorial / N.b) = d.factorial :=
    Nat.mul_div_cancel' (Nat.dvd_factorial N.hb N.hbd)
  have hm : M.b * (d.factorial / M.b) = d.factorial :=
    Nat.mul_div_cancel' (Nat.dvd_factorial M.hb M.hbd)
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (N.b*M.b))
  calc
    N.b * M.b * cornerRank N = N.a * M.b * (N.b * (d.factorial / N.b)) := by
      unfold cornerRank
      ring
    _ = N.a * M.b * d.factorial := by rw [hn]
    _ < M.a * N.b * d.factorial := Nat.mul_lt_mul_of_pos_right h (Nat.factorial_pos d)
    _ = M.a * N.b * (M.b * (d.factorial / M.b)) := by rw [hm]
    _ = N.b * M.b * cornerRank M := by unfold cornerRank; ring

theorem exists_minimum_corner (M : StrictUnitLeadingCornerModel d) :
    ∃ N : StrictUnitLeadingCornerModel d,
      ∀ P : StrictUnitLeadingCornerModel d, ¬ P.a*N.b < N.a*P.b := by
  classical
  let Q : ℕ → Prop := fun n => ∃ P : StrictUnitLeadingCornerModel d, cornerRank P = n
  have h : ∃ n, Q n := ⟨cornerRank M, M, rfl⟩
  obtain ⟨N, he⟩ := Nat.find_spec h
  refine ⟨N, fun P hp => ?_⟩
  exact (not_lt_of_ge (Nat.find_min' h (show Q (cornerRank P) from ⟨P, rfl⟩)))
    ((cornerRank_lt N P hp).trans_eq he)

/-- A corner whose lower Newton face can be used over the number field itself.
The quantifier over k includes all terms, not only terms surviving reduction. -/
def CleanCorner (M : StrictUnitLeadingCornerModel d) : Prop :=
  ∃ a b : ℕ, 1 ≤ b ∧ b ≤ d ∧ Nat.Coprime a b ∧ a*M.b < M.a*b ∧
    (∀ j < d, ∀ k, b*k < (d-j)*a → M.c₁ j k = 0) ∧
    (∃ j < d, ∃ k, b*k = (d-j)*a ∧ M.w.valuation M.L (M.c₁ j k) = 1)

/-- Every corner has a lower slope with only small coefficients below it.
This statement uses the actual coefficient family of M. -/
theorem lower_face_data (M : StrictUnitLeadingCornerModel d) :
    ∃ a b : ℕ, 1 ≤ b ∧ b ≤ d ∧ Nat.Coprime a b ∧ a*M.b < M.a*b ∧
    (∀ j < d, ∀ k, b*k < (d-j)*a → M.w.valuation M.L (M.c₁ j k) < 1) ∧
    (∃ j < d, ∃ k, b*k = (d-j)*a ∧ M.w.valuation M.L (M.c₁ j k) = 1) := by
  obtain ⟨G, hg, _⟩ := exists_residueBivPolynomial_seriesDiscCoeff_of_fixed_tail
    (d := d) (M.w.valuation M.L) (d*M.a) M.hc₁_val
    (cornerModel_all_coeffs_eventuallyValLt_one_explicit M)
  obtain ⟨a, b, hb, hbd, hcop, hlt, _, hbelow, j, hj, k, he, hn⟩ :=
    exists_corner_face M hg
  refine ⟨a, b, hb, hbd, hcop, hlt, ?_, j, hj, k, he,
    (coeff_nonzero_iff_unit M hg hj k).mp hn⟩
  intro i hi l hl
  exact lt_of_le_of_ne (M.hc₁_val i l) (fun hu =>
    (coeff_nonzero_iff_unit M hg hi l).mpr hu (hbelow i hi l hl))

end Smale5.ResidueNewton
