/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Wild.Numerator
import Smale5.Series.InfinitySplit
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-! # Denominators of the polynomial formed from the filtered roots -/
set_option autoImplicit false
noncomputable section
namespace Smale5.WildBranches
open Polynomial TameBranches
variable {A E : Type*} [CommRing A] [Field E] (g : A →+* E)
  (D : E →+ E) (hD : ∀ a c, D (a * c) = D a * c + a * D c)
  (hA : ∀ a : A, ∃ a' : A, D (g a) = g a')
  {d : ℕ} {P : A[X]} (hd : P.natDegree = d) (hd0 : 0 < d)

include hD hA hd hd0 in
theorem symmetric_filtered {r : Fin d → E} (hr : P.map g = branchPoly r)
    (n s : ℕ) {z : Fin d → E} (t : E)
    (hz : ∀ i, t * z i = (s : E) * filterEuler D n (r i) d) :
    ∃ Q : A[X], ∀ j, g (Q.coeff j) =
      (branchPoly z).coeff j * (g (discrRes P d) ^ cost d n * t)^(d-j) := by
  obtain ⟨V,hV⟩ := numerator_filter g D hD hA hd hd0 n d
  let W := C (s : A) * V
  have he (i : Fin d) : (W.map g).eval (r i) =
      z i * (g (discrRes P d)^cost d n * t) := by
    have hroot : (P.map g).eval (r i) = 0 := by
      rw [hr,branchPoly,eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [show W = C (s : A) * V from rfl,Polynomial.map_mul,map_C,eval_mul,eval_C,
      map_natCast,hV _ hroot,← mul_assoc,mul_comm (s : E),mul_assoc,← hz]
    ring
  refine ⟨rootImage P W d W.natDegree,fun j => ?_⟩
  have hdeg : (branchPoly z).natDegree = d := by simp [branchPoly]
  rw [← coeff_map,rootImage_map,hr,rootImage_split r _ natDegree_map_le,funext he,
    ← branchPoly_scale,coeff_scaleRoots,hdeg]

theorem symmetric_integral [Algebra A E] {z : Fin d → E} (hz : ∀ i, IsIntegral A (z i))
    (j : ℕ) : IsIntegral A ((branchPoly z).coeff j) := by
  let B := integralClosure A E
  let w : Fin d → B := fun i => ⟨z i,hz i⟩
  have h : (branchPoly w).map (algebraMap B E) = branchPoly z :=
    branchPoly_map (algebraMap B E) w
  rw [← h,coeff_map]
  exact ((branchPoly w).coeff j).property

end Smale5.WildBranches
