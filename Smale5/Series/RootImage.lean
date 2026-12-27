/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.GapDiscriminant

/-! # The polynomial of the images of all roots, with multiplicity -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
variable {A : Type*} [CommRing A] {d : ℕ}

def rootImage (F V : A[X]) (d n : ℕ) : A[X] :=
  (F.map C).resultant (C X - V.map C) d n

theorem rootImage_map {L : Type*} [CommRing L] (φ : A →+* L)
    (F V : A[X]) (d n : ℕ) :
    (rootImage F V d n).map φ = rootImage (F.map φ) (V.map φ) d n := by
  have he (P : A[X]) : (P.map C).map (Polynomial.mapRingHom φ) = (P.map φ).map C := by
    ext1 j
    simp
  unfold rootImage
  change Polynomial.mapRingHom φ _ = _
  have hx : (mapRingHom φ) X = X := by exact Polynomial.map_X (f := φ)
  rw [← resultant_map_map,he,Polynomial.map_sub,map_C,hx,he]

theorem rootImage_split [IsDomain A] (r : Fin d → A) (V : A[X]) {n : ℕ}
    (hn : V.natDegree ≤ n) :
    rootImage (branchPoly r) V d n = branchPoly (fun i => V.eval (r i)) := by
  let f : Fin d → Polynomial (Polynomial A) := fun i => X - C (C (r i))
  have hm : (branchPoly r).map C = ∏ i, f i := by
    simp [branchPoly,Polynomial.map_prod,f]
  have hdeg : (∏ i, f i).natDegree = d := by simp [f]
  let g : Polynomial (Polynomial A) := C X - V.map C
  have hg : g.natDegree ≤ n := natDegree_sub_le _ _ |>.trans
    (max_le (by simp) (natDegree_map_le.trans hn))
  have hne : ∏ i, (f i).leadingCoeff ≠ 0 := by simp [f]
  have he := resultant_prod_left Finset.univ f g n hne hg
  rw [hdeg] at he
  rw [rootImage,hm,he]
  refine Finset.prod_congr rfl ?_
  intro i _
  unfold f
  rw [natDegree_X_sub_C,resultant_X_sub_C_left _ _ _ hg]
  unfold g
  rw [eval_sub,eval_C,eval_map_apply]

def discrRes (F : A[X]) (d : ℕ) := F.resultant F.derivative d (d-1)

theorem discrRes_map {L : Type*} [CommRing L] (φ : A →+* L) (F : A[X]) :
    φ (discrRes F d) = discrRes (F.map φ) d := by
  rw [discrRes,discrRes,derivative_map,resultant_map_map]

theorem discrRes_scale [IsDomain A] (r : Fin d → A) (z : A) :
    discrRes (branchPoly (fun i => z * r i)) d =
      z ^ (d*(d-1)) * discrRes (branchPoly r) d := by
  simp only [discrRes,resultant_branch,← mul_sub]
  simp only [Finset.prod_mul_distrib,Finset.prod_const, Finset.card_erase_of_mem
    (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,← pow_mul]
  rw [Nat.mul_comm (d-1) d]

end Smale5.TameBranches
