/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.CollisionDrop
import Smale5.Series.MinimizeDiameter
import Smale5.Series.Cubic.Finite

/-! # A common contraction and the change of coordinates at a unit center -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial CubicDisk
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) {d : ℕ}

theorem joint_scale {ι : Type*} [Fintype ι] [IsAlgClosed K] (F : ι → K[X])
    (h0 : ∀ j, v ((F j).coeff 0) ≤ 1) (hlarge : ∃ j i, 1 < v ((F j).coeff i)) :
    ∃ z : K, v z < 1 ∧ z ≠ 0 ∧ (∀ j, Bounded v (polyScaleX z (F j))) ∧
      ∃ j, HasUnit v (polyScaleX z (F j)) := by
  classical
  let S := (Finset.univ.sigma fun j : ι => (F j).support).filter
    (fun p => 1 < v ((F p.1).coeff p.2))
  have hmem : ∀ j i, 1 < v ((F j).coeff i) → (⟨j,i⟩ : Σ _ : ι, ℕ) ∈ S := by
    intro j i hi
    have hn : (F j).coeff i ≠ 0 := fun h => (by simp [h] at hi)
    exact Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
      ⟨Finset.mem_univ _, mem_support_iff.mpr hn⟩, hi⟩
  have hS : S.Nonempty := by
    obtain ⟨j,i,hi⟩ := hlarge
    exact ⟨_, hmem j i hi⟩
  have chooseScale : ∀ p : (Σ _ : ι, ℕ), p ∈ S →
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

def diskMap (x z : K) : K[X] →+* K[X] :=
  (polyScaleX z).comp (taylorAlgHom x).toRingHom

lemma diskMap_apply (x z : K) (P : K[X]) :
    diskMap x z P = polyScaleX z (taylor x P) := rfl

lemma diskMap_eval (x z : K) (P : K[X]) (y : K) :
    (diskMap x z P).eval y = P.eval (x + z*y) := by
  change ((aeval (C z * X)) (taylor x P)).eval y = _
  change ((taylor x P).comp (C z * X)).eval y = _
  rw [eval_comp,eval_mul,eval_C,eval_X,taylor_eval,add_comm]

lemma translate_bound {P : K[X]} {M : Γ} (hp : ∀ i, v (P.coeff i) ≤ M)
    {x : K} (hx : v x ≤ 1) (j : ℕ) :
    v ((taylor x P).coeff j) ≤ M := by
  have hb : ∀ i, v (((X : K[X]) + C x).coeff i) ≤ 1 := by
    intro i
    rw [coeff_add, coeff_X, coeff_C]
    exact (v.map_add _ _).trans (max_le
      (by split <;> simp) (by split; exact hx; simp))
  rw [taylor_apply,comp,eval₂_eq_sum_range,finsetSum_coeff]
  refine val_finset_sum_le v _ _ fun i _ => ?_
  rw [coeff_C_mul,map_mul]
  exact (mul_le_mul' (hp i) (val_poly_pow_le_one v hb i j)).trans_eq (mul_one M)

def GoodBoundary (F : Polynomial (Polynomial K)) (d : ℕ) : Prop :=
  ∀ x : K, v x = 1 → (discrRes F d).eval x ≠ 0 ∧
    ∀ n : ℕ, v ((discrRes F d).coeff n) ≤ v ((discrRes F d).eval x)

lemma GoodBoundary.uniform {F : Polynomial (Polynomial K)} (h : GoodBoundary v F d)
    {x y : K} (hx : v x = 1) (hy : v y = 1) :
    v ((discrRes F d).eval x) = v ((discrRes F d).eval y) :=
  le_antisymm (eval_le v (h y hy).2 hx.le) (eval_le v (h x hx).2 hy.le)

lemma same_unit {x z y : K} (hx : v x = 1) (hz : v z < 1) (hy : v y ≤ 1) :
    v (x+z*y) = 1 := by
  have h : v (z*y) < v x := by
    rw [map_mul,hx]
    exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left hy zero_le).trans_eq (mul_one _)) hz
  exact (v.map_add_eq_of_lt_left h).trans hx

end Smale5.TameBranches
