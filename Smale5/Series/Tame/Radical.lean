/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Tame.Puiseux
import Smale5.Series.RootImage
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Separable

/-! # Removing repeated factors without changing the root set -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
variable {k : Type*} [Field k] {d : ℕ}

theorem tame_derivative_degree {F : k[X]} (hm : F.Monic) (hd : F.natDegree = d)
    (hp : 0 < d) (hk : (d : k) ≠ 0) :
    F.derivative.natDegree = d-1 ∧ F.derivative ≠ 0 := by
  have hc : F.derivative.coeff (d-1) ≠ 0 := by
    have ht := hm.coeff_natDegree
    rw [hd] at ht
    rw [coeff_derivative,Nat.sub_add_cancel hp,ht,one_mul,← Nat.cast_succ, show (d-1).succ = d by omega]
    exact hk
  exact ⟨natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_derivative_le F).trans_eq
    (by rw [hd])) hc,fun he => hc (by rw [he,coeff_zero])⟩

theorem separable_part_field {F : k[X]} (hm : F.Monic)
    (hk : (F.natDegree.factorial : k) ≠ 0) :
    ∃ P : k[X], P.Monic ∧ P.Separable ∧ P ∣ F ∧ ∃ N : ℕ, F ∣ P ^ N := by
  generalize he : F.natDegree = n
  induction n using Nat.strong_induction_on generalizing F with
  | h d ih =>
    by_cases hz : d = 0
    · have h1 := hm.degree_le_zero_iff_eq_one.mp
        (natDegree_eq_zero_iff_degree_le_zero.mp (he.trans hz))
      subst F
      exact ⟨1,monic_one,separable_one,dvd_refl _,0,one_dvd _⟩
    have hnu : ¬ IsUnit F := fun h => hz (he.symm.trans (by
      rw [hm.eq_one_of_isUnit h,natDegree_one]))
    obtain ⟨A,ha,hdiv⟩ := WfDvdMonoid.exists_irreducible_factor hnu hm.ne_zero
    let B := A * C A.leadingCoeff⁻¹
    have hb : B.Monic := monic_mul_leadingCoeff_inv ha.ne_zero
    have hi : Irreducible B := irreducible_mul_leadingCoeff_inv.mpr ha
    have hbf : B ∣ F := by
      have hu : IsUnit (C A.leadingCoeff⁻¹) :=
        isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr ha.ne_zero)))
      exact (mul_dvd_mul hdiv (hu.dvd : C A.leadingCoeff⁻¹ ∣ (1 : k[X]))).trans (by rw [mul_one])
    have hs : B.Separable := (separable_iff_derivative_ne_zero hi).mpr
      (tame_derivative_degree hb rfl hi.natDegree_pos
        (tame_cast hk hi.natDegree_pos (natDegree_le_of_dvd hbf hm.ne_zero))).2
    obtain ⟨Q,hq⟩ := hbf
    have hqm : Q.Monic := hb.of_mul_monic_left (hq ▸ hm)
    have hdeg := hb.natDegree_mul hqm
    rw [← hq] at hdeg
    have hp := hi.natDegree_pos
    obtain ⟨P,hpm,hps,hpd,N,hN⟩ := ih Q.natDegree (by omega) hqm
      (tame_lower hk (by omega)) rfl
    by_cases h : B ∣ P
    · refine ⟨P,hpm,hps,hpd.trans (by rw [hq]; exact dvd_mul_left _ _),N+1,?_⟩
      rw [hq,pow_succ']
      exact mul_dvd_mul h hN
    · refine ⟨B*P,hb.mul hpm,hs.mul hps (hi.coprime_iff_not_dvd.mpr h),?_,N+1,?_⟩
      · rw [hq]; exact mul_dvd_mul (dvd_refl B) hpd
      · rw [hq,mul_pow]
        exact mul_dvd_mul (dvd_pow_self _ (Nat.succ_ne_zero N))
          (hN.trans (pow_dvd_pow _ (Nat.le_succ N)))

end Smale5.TameBranches
