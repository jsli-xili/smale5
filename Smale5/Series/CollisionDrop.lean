/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.CollisionLift

/-! # The collision forces a drop in a specific integral coefficient -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {d : ℕ}

lemma residue_zero_iff (y : v.valuationSubring) :
    IsLocalRing.residue _ y = 0 ↔ v (v.valuationSubring.subtype y) < 1 :=
  (IsLocalRing.residue_eq_zero_iff y).trans (Valuation.mem_maximalIdeal_iff _ v)

lemma residue_unit_iff (y : v.valuationSubring) :
    IsLocalRing.residue _ y ≠ 0 ↔ v (v.valuationSubring.subtype y) = 1 := by
  rw [Ne,residue_zero_iff v,not_lt]
  exact ⟨fun h => ((Valuation.mem_valuationSubring_iff v _).mp y.property).antisymm h,fun h => h.ge⟩

lemma shift_nonzero {k : Type*} [Field k] [IsAlgClosed k]
    {F : Polynomial (Polynomial k)} (hf : F.Monic) (hd : F.natDegree = d)
    (hk : (d.factorial : k) ≠ 0) : shiftRes F d ≠ 0 := by
  obtain ⟨e,he,_,r,hs⟩ := split_after_ramification (hf.map coeToPowerSeries.ringHom)
    ((hf.natDegree_map _).trans hd) hk
  have hs' : F.map (toDisk k he) = branchPoly r := by
    rw [toDisk,← Polynomial.map_map]; exact hs
  intro hz
  have h := congrArg (Polynomial.map (toDisk k he)) hz
  rw [shiftRes_map,Polynomial.map_zero,hs'] at h
  have hh := shiftRes_lead r
  rw [h,coeff_zero] at hh
  exact reducedProduct_ne r hh.symm

theorem exists_drop [IsAlgClosed K] {F : Polynomial (Polynomial K)}
    (hf : Visible v F d) (hw : v (d.factorial : K) = 1) :
    ∃ x : K, v x = 1 ∧ DropsAt v F d x := by
  obtain ⟨H,hH,z,hz,hzero⟩ := shift_reduction v hf hw
  let A := v.valuationSubring
  let q := IsLocalRing.residue A
  let S := shiftRes H d
  let R := shiftRes (mapBivPoly q H) d
  let b := R.natTrailingDegree
  have hq : S.map (mapRingHom q) = R := shiftRes_map _ _
  have hK : S.map (mapRingHom A.subtype) = shiftRes F d := by
    rw [← hH]; exact shiftRes_map _ _
  have hR : R ≠ 0 := by
    have hmap : H.map (mapRingHom A.subtype) = F := hH
    have hm : H.Monic := monic_of_injective (Polynomial.map_injective _ Subtype.val_injective)
      (by rw [hmap]; exact hf.monic)
    have hd : H.natDegree = d := by rw [← hm.natDegree_map (mapRingHom A.subtype),hmap,hf.degree]
    let _ := residue_closed v
    have hk : (d.factorial : ResField v) ≠ 0 := by
      intro hz'
      exact tame_residue v hw (by rw [← map_natCast (algebraMap (ResField v) (ResClosure v)),
        hz',map_zero])
    exact shift_nonzero (hm.map (mapRingHom q)) ((hm.natDegree_map _).trans hd) hk
  have he (j : ℕ) : (S.coeff j).map q = R.coeff j := by rw [← hq,coeff_map]; rfl
  have he' (j : ℕ) : (S.coeff j).map A.subtype = (shiftRes F d).coeff j := by
    rw [← hK,coeff_map]; rfl
  obtain ⟨y,hy⟩ := IsLocalRing.residue_surjective z
  refine ⟨A.subtype y,(residue_unit_iff v y).mp (hy.trans_ne hz),b,?_,?_,?_⟩
  · intro j hj n
    rw [← he',coeff_map,← residue_zero_iff v]
    change q _ = _
    rw [← coeff_map,he,coeff_eq_zero_of_lt_natTrailingDegree hj,coeff_zero]
  · have hn : R.coeff b ≠ 0 := coeff_natTrailingDegree_ne_zero.mpr hR
    refine ⟨(R.coeff b).natDegree,?_⟩
    rw [← he',coeff_map,← residue_unit_iff v]
    change q _ ≠ _
    rw [← coeff_map,he]; exact leadingCoeff_ne_zero.mpr hn
  · rw [← he',eval_map_apply,← residue_zero_iff v]
    change q _ = _
    rw [← eval_map_apply,he]
    change ((R.coeff b).eval (IsLocalRing.residue A y)) = 0
    rw [hy]
    exact hzero

end Smale5.TameBranches
