/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.RootImage
import Smale5.Series.EulerTransform

/-! # A single numerator for all logarithmic tangent products -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
universe u
variable {k : Type u} [Field k] {d : ℕ}

def velocity {L : Type u} [Field L] [Algebra k L] (c l : k) (D : Derivation k L L)
    (x : L) := algebraMap k L c * x - algebraMap k L l * D x

def velocityDegree (d : ℕ) := d*(d-1)+1

theorem velocity_numerator {F : Polynomial (Polynomial k)} (hd : F.natDegree = d)
    (hd0 : 0 < d) (c l : k) :
    ∃ J : k[X], ∀ (L : Type u) [Field L] [Algebra k L] (D : Derivation k L L)
      (t : L), D t = t → ∀ r : Fin d → L, F.map (atPoint t) = branchPoly r →
      atPoint t J = atPoint t (discrRes F d) ^ (d*(d-1)) *
        discrRes (branchPoly (fun i => velocity c l D (r i))) d := by
  obtain ⟨V,hV⟩ := polynomial_velocity hd hd0 (0 : k)
  let Δ := discrRes F d
  let W := C (Δ * C c) * X + C (C l) * V
  refine ⟨discrRes (rootImage F W d W.natDegree) d,?_⟩
  intro L _ _ D t ht r hr
  have he (i : Fin d) : (W.map (atPoint t)).eval (r i) =
      atPoint t Δ * velocity c l D (r i) := by
    have hroot : (F.map (atPoint t)).eval (r i) = 0 := by
      rw [hr,branchPoly,eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have h := hV L D t ht (r i) hroot
    have hC (a : k) : atPoint (k := k) t (C a) = algebraMap k L a := aeval_C _ _
    unfold W velocity Δ discrRes
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,map_C,map_C,map_X,
      eval_add,eval_mul,eval_mul,eval_X,eval_C,eval_C,h,map_mul,hC,hC,map_zero]
    ring
  rw [discrRes_map,rootImage_map,hr,rootImage_split r _ natDegree_map_le,funext he,discrRes_scale]

theorem velocity_ratio {L : Type u} [Field L] [Algebra k L] (c l : k)
    (D : Derivation k L L) (r : Fin d → L) (Q : Fin d → Fin d → L)
    (h : ∀ i j, velocity c l D (r i) - velocity c l D (r j) =
      (r i - r j)*Q i j) :
    discrRes (branchPoly (fun i => velocity c l D (r i))) d =
      discrRes (branchPoly r) d * ∏ i, ∏ j ∈ Finset.univ.erase i, Q i j := by
  simp only [discrRes,resultant_branch,h,Finset.prod_mul_distrib]

end Smale5.TameBranches
