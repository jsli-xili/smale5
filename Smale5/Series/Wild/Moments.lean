/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! # Integral power sums with denominators control the individual roots -/
set_option autoImplicit false
noncomputable section
namespace Smale5.WildBranches
open Polynomial
variable {A E ι : Type*} [CommRing A] [Field E] [CharZero E] [Algebra A E] [Fintype ι]

def moments (A : Type*) [CommRing A] [Algebra A E] (f : ι → E) : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ Fintype.card ι →
    ∀ j : ℕ, 0 < j → j ≤ Fintype.card ι →
      IsIntegral A ((∑ i, f i ^ m) / (j : E))

theorem integral_esymm {f : ι → E} (h : moments A f) (j : ℕ)
    (hj : j ≤ Fintype.card ι) :
    IsIntegral A (MvPolynomial.eval f (MvPolynomial.esymm ι E j)) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hz : j = 0
    · subst j
      rw [MvPolynomial.esymm_zero,map_one]; exact isIntegral_one
    have hn : (j : E) ≠ 0 := Nat.cast_ne_zero.mpr hz
    have he := congrArg (MvPolynomial.eval f) (MvPolynomial.mul_esymm_eq_sum ι E j)
    simp only [map_mul,map_natCast,map_sum,map_pow,map_neg,map_one,
      MvPolynomial.psum,MvPolynomial.eval_X] at he
    rw [mul_comm] at he
    rw [(eq_div_iff hn).mpr he,mul_div_assoc,div_eq_mul_inv,Finset.sum_mul]
    refine IsIntegral.mul (IsIntegral.pow (IsIntegral.neg isIntegral_one) _) ?_
    apply IsIntegral.sum
    intro a ha
    obtain ⟨ha',halt⟩ := Finset.mem_filter.mp ha
    have haeq : a.1 + a.2 = j := by simpa using ha'
    rw [← div_eq_mul_inv,mul_div_assoc]
    exact ((IsIntegral.pow (IsIntegral.neg isIntegral_one) _).mul
      (ih a.1 halt (by omega))).mul (h a.2 (by omega) (by omega) j (by omega) hj)

theorem integral_of_moments {f : ι → E} (h : moments A f) (i : ι) :
    IsIntegral A (f i) := by
  classical
  let B := integralClosure A E
  let g : B →+* E := algebraMap B E
  let P := ∏ j, (X + C (f j))
  have hm : P.Monic := monic_prod_of_monic _ _ (fun j _ => monic_X_add_C _)
  have he := congrArg (Polynomial.map (MvPolynomial.eval f))
    (MvPolynomial.prod_C_add_X_eq_sum_esymm E ι)
  simp only [Polynomial.map_prod,Polynomial.map_add,map_X,map_C,MvPolynomial.eval_X,
    Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow] at he
  have hl : P ∈ lifts g := by
    unfold P
    rw [he]
    apply Subsemiring.sum_mem
    intro j hj
    refine Subsemiring.mul_mem _ ?_ (X_pow_mem_lifts _ _)
    apply C'_mem_lifts
    exact ⟨⟨_,integral_esymm h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))⟩,rfl⟩
  obtain ⟨Q,hQ,_,hmon⟩ := lifts_and_degree_eq_and_monic hl hm
  have hz : P.eval (-f i) = 0 := by
    unfold P
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hi : IsIntegral B (-f i) := by
    refine ⟨Q,hmon,?_⟩
    change eval₂ g (-f i) Q = 0
    rw [eval₂_eq_eval_map,hQ,hz]
  have hv : IsIntegral A (-f i) := isIntegral_trans _ hi
  simpa only [neg_neg] using hv.neg

end Smale5.WildBranches
