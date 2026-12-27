/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.GaussIntegrality
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Polynomial changes of disk for the cubic argument

A polynomial with integral coefficients and a nonconstant reduction has
a root in the closed unit disk over an algebraically closed valued field.
A simultaneous change of radius for two polynomials puts every coefficient
in the valuation ring and at least one nonconstant coefficient on its boundary.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.CubicDisk
open Polynomial
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) {P : K[X]}

def Bounded (P : K[X]) : Prop := ∀ i, v (P.coeff i) ≤ 1

def HasUnit (P : K[X]) : Prop := ∃ i : ℕ, 0 < i ∧ v (P.coeff i) = 1

theorem eval_le {B : Γ} (h : ∀ i, v (P.coeff i) ≤ B) {x : K} (hx : v x ≤ 1) :
    v (P.eval x) ≤ B := by
  rw [eval_eq_sum_range]
  refine val_finset_sum_le v _ _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact (mul_le_mul' (h i) (pow_le_one' hx i)).trans_eq (mul_one B)

/-- A polynomial all of whose roots are outside the unit disk has a
strictly dominant constant term. -/
theorem dominant_zero [IsAlgClosed K] (hroot : ∀ x : K, P.eval x = 0 → 1 < v x) :
    ∀ i : ℕ, 0 < i → v (P.coeff i) < v (P.coeff 0) := by
  classical
  have hn : P.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    intro h
    simpa using hroot 0 h
  have hn' : P ≠ 0 := by intro h; exact hn (by rw [h, coeff_zero])
  induction P using Polynomial.degree_lt_wf.induction with
  | h P ih =>
    intro i hi
    by_cases hz : P.natDegree = 0
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i), map_zero]
      exact zero_lt_iff.mpr (v.ne_zero_iff.mpr hn)
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root P (degree_ne_of_natDegree_ne hz)
    have hv := hroot x hx
    obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hx
    have hQne : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hn')
    have hQlt : Q.degree < P.degree := by
      apply degree_lt_degree
      rw [hQ, natDegree_mul (monic_X_sub_C x).ne_zero hQne, natDegree_X_sub_C]
      omega
    have hqr : ∀ u, Q.eval u = 0 → 1 < v u := by
      intro u hu
      exact hroot u (by rw [hQ, eval_mul, hu, mul_zero])
    have hqn : Q.coeff 0 ≠ 0 := by
      rw [coeff_zero_eq_eval_zero]
      intro h
      simpa using hqr 0 h
    have hsmall := ih Q hQlt hqr hqn hQne
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [hQ, sub_mul, coeff_sub, coeff_sub, coeff_X_mul, coeff_C_mul, coeff_C_mul,
      coeff_X_mul_zero, zero_sub, Valuation.map_neg, map_mul]
    refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_)
    · have hle : v (Q.coeff j) ≤ v (Q.coeff 0) := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · exact le_rfl
        · exact (hsmall j hj).le
      exact hle.trans_lt (by
        simpa using mul_lt_mul_of_pos_right hv (zero_lt_iff.mpr (v.ne_zero_iff.mpr hqn)))
    · rw [map_mul]
      exact mul_lt_mul_of_pos_left (hsmall _ (Nat.succ_pos j)) (zero_lt_one.trans hv)

theorem disk_root [IsAlgClosed K] (hp : Bounded v P) (hu : HasUnit v P) :
    ∃ x : K, P.eval x = 0 ∧ v x ≤ 1 := by
  by_contra! h
  obtain ⟨i, hi, he⟩ := hu
  exact (dominant_zero v h i hi).not_ge ((hp 0).trans_eq he.symm)

theorem small_input_strict {x : K} (hp : Bounded v P) (hx : v x < 1) :
    v (P.eval x - P.eval 0) < 1 := by
  have hd : P.eval x - P.eval 0 = ∑ i ∈ Finset.range P.natDegree,
      P.coeff (i+1) * x^(i+1) := by
    rw [eval_eq_sum_range, Finset.sum_range_succ', ← coeff_zero_eq_eval_zero,
      pow_zero, mul_one, add_sub_cancel_right]
  rw [hd]
  apply lt_of_le_of_lt _ hx
  refine val_finset_sum_le v _ _ fun i _ => ?_
  rw [map_mul, map_pow, pow_succ, ← mul_assoc]
  have h := mul_le_mul' (hp (i+1)) (pow_le_one' hx.le i)
  simpa using mul_le_mul_of_nonneg_right h (zero_le : 0 ≤ v x)

theorem disk_root_unit [IsAlgClosed K] (hp : Bounded v P) (hu : HasUnit v P)
    (h0 : v (P.eval 0) = 1) : ∃ x : K, P.eval x = 0 ∧ v x = 1 := by
  obtain ⟨x, hx, hle⟩ := disk_root v hp hu
  refine ⟨x, hx, hle.antisymm (le_of_not_gt fun h => ?_)⟩
  have hsmall := small_input_strict v hp h
  rw [hx, zero_sub, Valuation.map_neg, h0] at hsmall
  exact lt_irrefl _ hsmall

theorem simultaneous_scale [IsAlgClosed K] (F : Bool → K[X])
    (h0 : ∀ j, v ((F j).coeff 0) ≤ 1) (hlarge : ∃ j i, 1 < v ((F j).coeff i)) :
    ∃ z : K, v z < 1 ∧ z ≠ 0 ∧ (∀ j, Bounded v (polyScaleX z (F j))) ∧
      ∃ j, HasUnit v (polyScaleX z (F j)) := by
  classical
  let S := (Finset.univ.sigma fun j : Bool => (F j).support).filter
    (fun p => 1 < v ((F p.1).coeff p.2))
  have hmem : ∀ j i, 1 < v ((F j).coeff i) → (⟨j,i⟩ : Σ _ : Bool, ℕ) ∈ S := by
    intro j i hi
    have hn : (F j).coeff i ≠ 0 := fun h => (by simpa [h] using hi)
    exact Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
      ⟨Finset.mem_univ _, mem_support_iff.mpr hn⟩, hi⟩
  have hS : S.Nonempty := by
    obtain ⟨j,i,hi⟩ := hlarge
    exact ⟨_, hmem j i hi⟩
  have chooseScale : ∀ p : (Σ _ : Bool, ℕ), p ∈ S →
      ∃ x : K, 0 < p.2 ∧ v x < 1 ∧ x ≠ 0 ∧ v x ^ p.2 * v ((F p.1).coeff p.2) = 1 := by
    rintro ⟨j,i⟩ hi
    have hv : 1 < v ((F j).coeff i) := (Finset.mem_filter.mp hi).2
    have hi0 : 0 < i := Nat.pos_of_ne_zero (fun e => by subst i; exact hv.not_ge (h0 _))
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq ((F j).coeff i)⁻¹ hi0
    have hval : v x ^ i * v ((F j).coeff i) = 1 := by
      rw [← map_pow, hx, map_inv₀, inv_mul_cancel₀ (zero_lt_one.trans hv).ne']
    refine ⟨x,hi0,?_,?_,hval⟩
    · by_contra! h
      have hh := mul_le_mul' (one_le_pow₀ h (n := i)) (le_refl (v ((F j).coeff i)))
      rw [one_mul, hval] at hh
      exact hv.not_ge hh
    · intro h
      simp [h, zero_pow hi0.ne'] at hval
  choose! z hz using chooseScale
  obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image S (fun p => v (z p)) hS
  obtain ⟨hi,hlt,hne,he⟩ := hz p hp
  refine ⟨z p, hlt, hne, ?_, p.1, p.2, hi, ?_⟩
  · intro j i
    rw [polyScaleX_coeff, map_mul, map_pow]
    by_cases h : 1 < v ((F j).coeff i)
    · have hm := hmem j i h
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left' (hmin _ hm) i) zero_le).trans_eq
        (hz _ hm).2.2.2
    · exact (mul_le_mul' (pow_le_one' hlt.le i) (le_of_not_gt h)).trans_eq (one_mul _)
  · rw [polyScaleX_coeff, map_mul, map_pow, he]

end Smale5.CubicDisk
