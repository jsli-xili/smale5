/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.BoundaryScale
import Smale5.Series.ScaleDiscriminant

/-! # A rescaled disk above a totally collapsed unit fiber -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial CubicDisk
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) {d : ℕ} {F : Polynomial (Polynomial K)}

def normalizeDisk (F : Polynomial (Polynomial K)) (x s z : K) :=
  (F.scaleRoots (C s⁻¹)).map (diskMap x z)

def normalizedRow (F : Polynomial (Polynomial K)) (d : ℕ) (x s : K) (j : ℕ) :=
  taylor x (F.coeff j * C s⁻¹ ^ (d-j))

lemma normalizeDisk_coeff (hd : F.natDegree = d) (x s z : K) (j : ℕ) :
    (normalizeDisk F x s z).coeff j = polyScaleX z (normalizedRow F d x s j) := by
  rw [normalizeDisk,coeff_map,coeff_scaleRoots,hd]; rfl

lemma normalizedRow_eval (F : Polynomial (Polynomial K)) (d : ℕ) (x s y : K) (j : ℕ) :
    (normalizedRow F d x s j).eval y = (F.coeff j).eval (y+x) * s⁻¹ ^ (d-j) := by
  rw [normalizedRow,taylor_eval,eval_mul,eval_pow,eval_C]

lemma normalizeDisk_eval (hd : F.natDegree = d) (x s z y : K) (j : ℕ) :
    ((normalizeDisk F x s z).coeff j).eval y =
      (F.coeff j).eval (x+z*y) * s⁻¹ ^ (d-j) := by
  rw [normalizeDisk,coeff_map,coeff_scaleRoots,hd,diskMap_eval,eval_mul,eval_pow,eval_C]

lemma eval_upper_bound (G : Polynomial (Polynomial K))
    (hmon : G.Monic) (hd : G.natDegree = d)
    (h : ∀ j < d, ∀ n : ℕ, v ((G.coeff j).coeff n) ≤ 1) :
    ∀ j n, v ((G.coeff j).coeff n) ≤ 1 := by
  intro j n
  rcases lt_trichotomy j d with hj | rfl | hj
  · exact h j hj n
  · rw [← hd,hmon.coeff_natDegree,coeff_one]
    split <;> simp
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hj),coeff_zero,map_zero]
    exact zero_le

lemma normalize_boundary [CharZero K] (hd : F.natDegree = d) (hb : GoodBoundary v F d)
    {x s z : K} (hx : v x = 1) (hs : s ≠ 0) (hz : v z < 1) :
    GoodBoundary v (normalizeDisk F x s z) d := by
  intro y hy
  let c := (s⁻¹)^(d*(d-1))
  have hc : c ≠ 0 := pow_ne_zero _ (inv_ne_zero hs)
  have he : discrRes (normalizeDisk F x s z) d =
      diskMap x z (C c * discrRes F d) := by
    rw [normalizeDisk,← discrRes_map,discrRes_scaleRoots hd,← map_pow]
  have hw := same_unit v hx hz hy.le
  rw [he,diskMap_eval,eval_mul,eval_C]
  refine ⟨mul_ne_zero hc (hb _ hw).1,fun j => ?_⟩
  rw [diskMap_apply,polyScaleX_coeff,map_mul v,map_mul v,map_pow v]
  refine (mul_le_mul' (pow_le_one' hz.le _) (translate_bound v
    (P := C c * discrRes F d) (M := v c * v ((discrRes F d).eval (x+z*y))) ?_ hx.le j)).trans_eq
    (one_mul _)
  intro i
  rw [coeff_C_mul,map_mul]
  exact mul_le_mul_of_nonneg_left ((hb _ hw).2 i) zero_le

lemma nonzero_scale [CharZero K] (hd : 2 ≤ d) (hf : Visible v F d) (hb : GoodBoundary v F d)
    {x s : K} (hx : v x = 1)
    (hm : ∀ j : Fin d, v ((F.coeff j.val).eval x) ≤ v s ^ (d-j.val)) : s ≠ 0 := by
  intro hs
  have he : F.map (evalRingHom x) = X^d := by
    ext j
    rw [coeff_map,coeff_X_pow]
    rcases lt_trichotomy j d with hj | rfl | hj
    · rw [ite_eq_right (by omega)]
      have hh := hm ⟨j,hj⟩
      rw [hs,map_zero,zero_pow (Nat.sub_pos_of_lt hj).ne'] at hh
      exact v.zero_iff.mp (le_antisymm hh zero_le)
    · rw [← hf.degree,hf.monic.coeff_natDegree,map_one,ite_eq_left rfl]
    · rw [coeff_eq_zero_of_natDegree_lt (hf.degree.trans_lt hj),map_zero,ite_eq_right (by omega)]
  apply (hb x hx).1
  change (evalRingHom x) _ = _
  rw [discrRes_map,he,discrRes_X_power hd]

end Smale5.TameBranches
