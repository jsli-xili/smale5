/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.FiniteResidue
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # One finite extension contains the equation and every root of its special fiber -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial NumberField
variable {K E : Type*} [Field K] [NumberField K] [Field E] [Algebra K E]

omit [NumberField K] in
theorem finite_realization [Algebra.IsAlgebraic K E] [IsAlgClosed E]
    (G : Polynomial (Polynomial E)) :
    ∃ L : IntermediateField K E, FiniteDimensional K L ∧
      ∃ F : Polynomial (Polynomial L), mapBivPoly L.val.toRingHom F = G ∧
        (F.map (evalRingHom 0)).Splits := by
  classical
  let R := (G.map (evalRingHom 0)).roots.toFinset
  let S := R ∪ G.support.biUnion (fun j => (G.coeff j).support.image (G.coeff j).coeff)
  let L := IntermediateField.adjoin K (↑S : Set E)
  have hL : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral)
  let f := L.val.toRingHom
  have mem (x : E) (hx : x ∈ S) : x ∈ f.range :=
    ⟨⟨x, IntermediateField.subset_adjoin K (↑S : Set E) hx⟩,rfl⟩
  have hc (j i : ℕ) : (G.coeff j).coeff i ∈ f.range := by
    by_cases hz : (G.coeff j).coeff i = 0
    · rw [hz]; exact f.range.zero_mem
    have hj : G.coeff j ≠ 0 := by intro h; exact hz (by rw [h,coeff_zero])
    exact mem _ (Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
      ⟨j,mem_support_iff.mpr hj,Finset.mem_image.mpr ⟨i,mem_support_iff.mpr hz,rfl⟩⟩)))
  have hb : G ∈ lifts (mapRingHom f) := by
    rw [lifts_iff_coeff_lifts]
    intro j
    apply (mem_lifts (f := f) (G.coeff j)).mp
    rw [lifts_iff_coeff_lifts]
    exact hc j
  obtain ⟨F,hF⟩ := (mem_lifts _).mp hb
  refine ⟨L,hL,F,hF,?_⟩
  have he : (F.map (evalRingHom 0)).map f = G.map (evalRingHom 0) := by
    rw [← hF]
    ext1 j
    rw [coeff_map,coeff_map,coeff_map,coeff_map]
    change f ((F.coeff j).eval 0) = ((F.coeff j).map f).eval 0
    rw [← eval_map_apply,map_zero]
  apply Splits.of_splits_map f (IsAlgClosed.splits _)
  rw [he]
  intro x hx
  exact mem _ (Finset.mem_union.mpr (Or.inl (Multiset.mem_toFinset.mpr hx)))

end Smale5.TameBranches
