/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Tactic.Ring

/-! # A polynomial tangent field on the complement of the discriminant -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
universe u
variable {k : Type u} [Field k] {d : ℕ}

def atPoint {L : Type u} [Field L] [Algebra k L] (t : L) : k[X] →+* L :=
  (aeval t).toRingHom

theorem implicit_chain (F : Polynomial (Polynomial k)) :
    ∃ B : Polynomial (Polynomial k),
      ∀ (L : Type u) [Field L] [Algebra k L] (D : Derivation k L L) (t : L),
        D t = t → ∀ y : L,
        D ((F.map (atPoint t)).eval y) =
          (B.map (atPoint t)).eval y + ((F.derivative.map (atPoint t)).eval y) * D y := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨A,hA⟩ := hp
    obtain ⟨B,hB⟩ := hq
    refine ⟨A+B,fun L _ _ D t ht y => ?_⟩
    rw [Polynomial.map_add,eval_add,map_add,hA L D t ht,hB L D t ht,
      derivative_add,Polynomial.map_add,Polynomial.map_add,eval_add,eval_add]
    ring
  | monomial n a =>
    refine ⟨monomial n (X * a.derivative),fun L _ _ D t ht y => ?_⟩
    have hda : D (atPoint t a) = atPoint t a.derivative * t := by
      change D (aeval t a) = aeval t a.derivative * t
      rw [Derivation.comp_aeval_eq,ht,smul_eq_mul]
    have hx : atPoint (k := k) t X = t := aeval_X t
    simp only [derivative_monomial,map_monomial,eval_monomial,D.leibniz,
      D.leibniz_pow,hda,smul_eq_mul,nsmul_eq_mul,map_mul,hx,map_natCast]
    ring

/-- A single V, independent of the disk, interpolates the scaled Euler
derivative on all simple roots. There are no divisions in V. -/
theorem polynomial_velocity {F : Polynomial (Polynomial k)}
    (hd : F.natDegree = d) (hd0 : 0 < d) (c : k) :
    let Δ := F.resultant F.derivative d (d-1)
    ∃ V : Polynomial (Polynomial k),
      ∀ (L : Type u) [Field L] [Algebra k L] (D : Derivation k L L) (t : L),
        D t = t → ∀ y : L, (F.map (atPoint t)).eval y = 0 →
          (V.map (atPoint t)).eval y = atPoint t Δ * (algebraMap k L c * y - D y) := by
  intro Δ
  obtain ⟨B,hB⟩ := implicit_chain F
  obtain ⟨p,q,_,_,hp⟩ := exists_mul_add_mul_eq_C_resultant F F.derivative hd.le
    (by simpa [hd] using natDegree_derivative_le F : F.derivative.natDegree ≤ d-1)
    (Or.inl hd0.ne')
  refine ⟨C (Δ * C c) * X + B*q,fun L _ _ D t ht y hy => ?_⟩
  have he := hB L D t ht y
  rw [hy,map_zero] at he
  have hq := congrArg (fun z : Polynomial (Polynomial k) => (z.map (atPoint t)).eval y) hp
  simp only [Polynomial.map_add,Polynomial.map_mul,map_C,eval_add,eval_mul,eval_C,hy,
    zero_mul,zero_add] at hq
  change _ = atPoint t Δ at hq
  have hc : atPoint (k := k) t (C c) = algebraMap k L c := aeval_C _ _
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,map_C,map_X,eval_add,
    eval_mul,eval_mul,eval_C,eval_X,map_mul,hc,← hq,eq_neg_of_add_eq_zero_left he.symm]
  ring

end Smale5.TameBranches
