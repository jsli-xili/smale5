/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Cubic.Local
import Smale5.Series.Cubic.Reduction
import Smale5.Series.ResultantPrecision

/-!
# From a geometrically decaying cubic to a finite polynomial obstruction

A fixed congruence modulo the maximal ideal would not suffice. The cutoff
is chosen *after* the positive size of the first discriminant term is known.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.CubicDisk
open Polynomial
section PolynomialBounds
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) {P Q : K[X]} {ε : Γ} {m n : ℕ}

def SmallTail (P : K[X]) (m : ℕ) (ε : Γ) : Prop :=
  ∀ i > m, v (P.coeff i) < ε

lemma mul_tail (he : 0 < ε) (hp : Bounded v P) (hq : Bounded v Q)
    (htp : SmallTail v P m ε) (htq : SmallTail v Q n ε) :
    SmallTail v (P * Q) (m + n) ε := by
  intro i hi
  rw [coeff_mul]
  have aux : ∀ s : Finset (ℕ × ℕ), (∀ a ∈ s, a.1 + a.2 = i) →
      v (∑ a ∈ s, P.coeff a.1 * Q.coeff a.2) < ε := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using he
    | @insert a s ha ih =>
      intro hall
      rw [Finset.sum_insert ha]
      refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ (ih (fun x hx =>
        hall x (Finset.mem_insert_of_mem hx))))
      have := hall a (Finset.mem_insert_self a s)
      rw [map_mul]
      by_cases h : m < a.1
      · exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (hq a.2) zero_le).trans_eq
          (mul_one _)) (htp a.1 h)
      · exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_right (hp a.1) zero_le).trans_eq
          (one_mul _)) (htq a.2 (by omega))
  exact aux _ (fun _ hx => by simpa using hx)

theorem disc_tail (he : 0 < ε) (hp : Bounded v P) (hq : Bounded v Q)
    (htp : SmallTail v P m ε) (htq : SmallTail v Q m ε) :
    SmallTail v (disc P Q) (3*m) ε := by
  intro i hi
  have hp2 := mul_tail v he hp hp htp htp
  have hp3 := mul_tail v he (P := P*P) (val_poly_mul_le_one v hp hp) hp hp2 htp
  have hq2 := mul_tail v he hq hq htq htq
  have h4 : v 4 ≤ 1 := by simpa using val_natCast_le_one v 4
  have h27 : v 27 ≤ 1 := by simpa using val_natCast_le_one v 27
  rw [disc, coeff_add, coeff_C_mul, coeff_C_mul, pow_succ P 2, sq, sq]
  refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_right h4 zero_le).trans_eq (one_mul _))
      (hp3 i (by omega))
  · rw [map_mul]
    exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_right h27 zero_le).trans_eq (one_mul _))
      (hq2 i (by omega))

lemma trunc_bounded {f : ℕ → K} (h : ∀ k, v (f k) ≤ 1) (N : ℕ) :
    Bounded v (seqTrunc f N) := by
  intro i
  rw [seqTrunc_coeff]
  split
  · exact h i
  · simp

lemma trunc_tail {f : ℕ → K} (he : 0 < ε) (h : ∀ k > m, v (f k) < ε) (N : ℕ) :
    SmallTail v (seqTrunc f N) m ε := by
  intro i hi
  rw [seqTrunc_coeff]
  split
  · exact h i hi
  · rwa [map_zero]

end PolynomialBounds

end Smale5.CubicDisk
