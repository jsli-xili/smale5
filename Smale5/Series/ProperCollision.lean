/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.BoundaryNormalize

/-! # Every visible boundary problem produces a proper collision -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial CubicDisk
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) {d : ℕ} {F : Polynomial (Polynomial K)}

def HasLowerUnit (F : Polynomial (Polynomial K)) (d : ℕ) (x : K) :=
  ∃ j < d, v ((F.coeff j).eval x) = 1

lemma normalize_eval_bounds (hd : F.natDegree = d) {x z s y : K}
    (hs : s ≠ 0) (h : ∀ j < d, ∀ n : ℕ, v (((normalizeDisk F x s z).coeff j).coeff n) ≤ 1)
    (hy : v y ≤ 1)
    (hm : ∃ j : Fin d, v s ^ (d-j.val) ≤ v ((F.coeff j.val).eval (x+z*y))) :
    HasLowerUnit v (normalizeDisk F x s z) d y := by
  obtain ⟨j,hj⟩ := hm
  refine ⟨j,j.isLt,(eval_le v (h j j.isLt) hy).antisymm ?_⟩
  rw [normalizeDisk_eval hd,map_mul,map_pow,map_inv₀,inv_pow]
  exact (mul_inv_cancel₀ (pow_ne_zero _ (v.ne_zero_iff.mpr hs))).symm.trans_le
    (mul_le_mul_of_nonneg_right hj zero_le)

variable [CharZero K] [IsAlgClosed K]

theorem remove_total_collision (hd : 2 ≤ d) (hf : Visible v F d)
    (hb : GoodBoundary v F d) {t : K} (ht : v t = 1)
    (hpure : ¬ HasLowerUnit v F d t) :
    ∃ G : Polynomial (Polynomial K), Visible v G d ∧ GoodBoundary v G d ∧
      ∀ y, v y ≤ 1 → HasLowerUnit v G d y := by
  obtain ⟨x,s,hx,hupper,hmin⟩ := minimum_diameter v (by omega : 0 < d)
    (fun j => F.coeff j.val)
  have hs : s ≠ 0 := nonzero_scale v hd hf hb hx hupper
  have hsp := zero_lt_iff.mpr (v.ne_zero_iff.mpr hs)
  have hlt : v s < 1 := by
    by_contra! hge
    obtain ⟨j,hj⟩ := hmin t ht
    exact hpure ⟨j,j.isLt,(eval_le v (hf.integral j) ht.le).antisymm
      ((one_le_pow₀ hge).trans hj)⟩
  let R : Fin d → K[X] := fun j => normalizedRow F d x s j.val
  have h0 (j : Fin d) : v ((R j).coeff 0) ≤ 1 := by
    unfold R
    rw [coeff_zero_eq_eval_zero,normalizedRow_eval,zero_add,map_mul,map_pow,map_inv₀,inv_pow]
    exact (mul_le_mul_of_nonneg_right (hupper j) zero_le).trans_eq
      (mul_inv_cancel₀ (pow_ne_zero _ hsp.ne'))
  have hlarge : ∃ j n, 1 < v ((R j).coeff n) := by
    obtain ⟨i,hi,hu⟩ := hf.bottom
    by_contra! h
    have hh := eval_le v (h ⟨i,hi⟩) (show v (-x) ≤ 1 by rw [Valuation.map_neg,hx])
    unfold R at hh
    rw [normalizedRow_eval,neg_add_cancel,← coeff_zero_eq_eval_zero, map_mul,hu,
      one_mul,map_pow,map_inv₀] at hh
    exact (one_lt_pow₀ ((one_lt_inv₀ hsp).mpr hlt) (Nat.sub_pos_of_lt hi).ne').not_ge hh
  obtain ⟨z,hz,_,hzbd,i,n,hn,hunit⟩ := joint_scale v R h0 hlarge
  let G := normalizeDisk F x s z
  have hGm : G.Monic := ((monic_scaleRoots_iff (C s⁻¹)).mpr hf.monic).map _
  have hGd : G.natDegree = d :=
    (((monic_scaleRoots_iff (C s⁻¹)).mpr hf.monic).natDegree_map _).trans
      ((natDegree_scaleRoots _ _).trans hf.degree)
  have hbi (j : ℕ) (hj : j < d) (u : ℕ) : v ((G.coeff j).coeff u) ≤ 1 := by
    unfold G
    rw [normalizeDisk_coeff hf.degree]
    exact hzbd ⟨j,hj⟩ u
  have hunitall (y : K) (hy : v y ≤ 1) : HasLowerUnit v G d y :=
    normalize_eval_bounds v hf.degree hs hbi hy (hmin _ (same_unit v hx hz hy))
  refine ⟨G,⟨hGm,hGd,eval_upper_bound v G hGm hGd hbi,?_,?_,i,i.isLt,n,hn,?_⟩,
    normalize_boundary v hf.degree hb hx hs hz,hunitall⟩
  · unfold G
    rw [normalizeDisk,coeff_map,coeff_scaleRoots,hf.traceZero,zero_mul,map_zero]
  · simpa only [HasLowerUnit,coeff_zero_eq_eval_zero] using hunitall 0 (by simp)
  · unfold G
    rw [normalizeDisk_coeff hf.degree]
    exact hunit

theorem proper_collision (hd : 2 ≤ d) (hf : Visible v F d)
    (hw : v (d.factorial : K) = 1) (hb : GoodBoundary v F d) :
    ∃ (G : Polynomial (Polynomial K)) (x : K), Visible v G d ∧ GoodBoundary v G d ∧
      v x = 1 ∧ HasLowerUnit v G d x ∧ DropsAt v G d x := by
  obtain ⟨t,ht,ht'⟩ := exists_drop v hf hw
  by_cases h : HasLowerUnit v F d t
  · exact ⟨F,t,hf,hb,ht,h,ht'⟩
  obtain ⟨G,hG,hG',hgood⟩ := remove_total_collision v hd hf hb ht h
  obtain ⟨x,hx,hx'⟩ := exists_drop v hG hw
  exact ⟨G,x,hG,hG',hx,hgood x hx.le,hx'⟩

end Smale5.TameBranches
