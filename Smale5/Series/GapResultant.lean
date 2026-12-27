/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.HasseProduct
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Polynomial.Taylor

/-!
# The first surviving coefficient of the translated resultant

The shift is a separate indeterminate. Equal ordered pairs contribute
a power of the shift. The other pairs contribute the product of their
differences, counted with their original multiplicities.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
open scoped PowerSeries
variable {A : Type*} [CommRing A] {d : ℕ}

def shiftRes (F : A[X]) (d : ℕ) : A[X] :=
  (F.map C).resultant (taylor X (F.map C)) d d

theorem shiftRes_map {S : Type*} [CommRing S] (f : A →+* S) (F : A[X]) :
    (shiftRes F d).map f = shiftRes (F.map f) d := by
  have he : (F.map C).map (Polynomial.mapRingHom f) = (F.map f).map C := by
    ext1 n
    simp
  unfold shiftRes
  change Polynomial.mapRingHom f _ = _
  rw [← resultant_map_map,map_taylor,he]
  have hx : (mapRingHom f) X = X := by exact Polynomial.map_X (f := f)
  rw [hx]

def branchPoly (r : Fin d → A) := ∏ i, (X - C (r i))

theorem shiftRes_split [IsDomain A] (r : Fin d → A) :
    shiftRes (branchPoly r) d =
      ∏ p : Fin d × Fin d, (X + C (r p.1 - r p.2)) := by
  let f : Fin d → Polynomial (Polynomial A) := fun i => X - C (C (r i))
  have hm : (branchPoly r).map C = ∏ i, f i := by
    simp [branchPoly,Polynomial.map_prod,f]
  have hdeg : (∏ i, f i).natDegree = d := by simp [f]
  let g := taylor X (∏ i, f i)
  have hg : g.natDegree ≤ d := by unfold g; rw [natDegree_taylor,hdeg]
  have hne : ∏ i, (f i).leadingCoeff ≠ 0 := by simp [f]
  have he := resultant_prod_left Finset.univ f g d hne hg
  rw [hdeg] at he
  rw [shiftRes,hm,he,Fintype.prod_prod_type]
  refine Finset.prod_congr rfl ?_
  intro i _
  unfold f
  rw [natDegree_X_sub_C,resultant_X_sub_C_left _ _ _ hg]
  unfold g
  rw [taylor_eval,eval_prod]
  refine Finset.prod_congr rfl ?_
  intro j _
  simp only [f,eval_sub,eval_X,eval_C,map_sub]
  abel

variable {k : Type*} [Field k]

def eqCount (r : Fin d → PowerSeries k) : ℕ := ((differentPairs r)ᶜ).card

theorem shiftRes_factor (r s : Fin d → PowerSeries k)
    (h : ∀ i j, r i = r j → s i = s j) :
    shiftRes (branchPoly s) d = X ^ eqCount r *
      ∏ p ∈ differentPairs r, (X + C (gap s p)) := by
  classical
  rw [shiftRes_split,← Finset.prod_sdiff (Finset.subset_univ (differentPairs r))]
  congr 1
  change (∏ p ∈ (differentPairs r)ᶜ, (X + C (gap s p))) = _
  calc
    _ = ∏ _p ∈ (differentPairs r)ᶜ, (X : Polynomial (PowerSeries k)) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hh : r p.1 = r p.2 := by simpa [differentPairs] using hp
      rw [gap,h _ _ hh,sub_self,map_zero,add_zero]
    _ = _ := by rw [Finset.prod_const]; rfl

theorem shiftRes_coeff (r s : Fin d → PowerSeries k)
    (h : ∀ i j, r i = r j → s i = s j) :
    (shiftRes (branchPoly s) d).coeff (eqCount r) = ∏ p ∈ differentPairs r, gap s p := by
  rw [shiftRes_factor r s h,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_prod]
  simp

theorem shiftRes_lead (r : Fin d → PowerSeries k) :
    (shiftRes (branchPoly r) d).coeff (eqCount r) = reducedProduct r :=
  shiftRes_coeff r r (fun _ _ h => h)

theorem shiftRes_perturb (r : Fin d → PowerSeries k) (m : ℕ) (c : k) :
    (shiftRes (branchPoly (perturb r m c)) d).coeff (eqCount r) = changedProduct r m c :=
  shiftRes_coeff r _ (fun _ _ h => by simp [perturb,h])

end Smale5.TameBranches
