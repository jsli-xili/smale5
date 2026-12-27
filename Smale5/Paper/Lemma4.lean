/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Parametrization.BirationalNonsingularSurj
import Smale5.Complexity.Theorem12

/-! # Rational points and the forms in Lemma 4

The starting point is rational and nonsingular. The three forms must have no common
projective zero and give a birational map. The degree and height bounds depend only on
the input curve.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.Paper
open Polynomial

def SmoothRat (g : IntBivPoly) (x y : ℚ) : Prop :=
  MvPolynomial.eval ![x,y] (toQ g) = 0 ∧
  (MvPolynomial.eval ![x,y] (MvPolynomial.pderiv 0 (toQ g)) ≠ 0 ∨
   MvPolynomial.eval ![x,y] (MvPolynomial.pderiv 1 (toQ g)) ≠ 0)

theorem smoothRat_int_iff (g : IntBivPoly) (x y : ℤ) :
    SmoothRat g (x : ℚ) (y : ℚ) ↔ IsNonsingularIntZero g x y := by
  rw [SmoothRat,eval_toQ_pair,isNonsingularIntZero_iff_toQ]
  simp only [Int.cast_eq_zero]

/-- The three alternatives in Lemma 4. The sign of D distinguishes
the two possible real structures on a conjugate pair. -/
def Denominator (C : IntBivPoly) (m r budget : ℕ) : Prop :=
  ∃ c : ℤ, c ≠ 0 ∧
    ((r = 1 ∧ C = MvPolynomial.C c * varY ^ m) ∨
     (r = 2 ∧ ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a+b=m ∧
       C = MvPolynomial.C c * varX ^ a * varY ^ b) ∨
     (r = 2 ∧ ∃ (e : ℕ) (D : ℤ), 1 ≤ e ∧ 2*e=m ∧ ¬ IsSquare D ∧
       D.natAbs.size ≤ budget ∧
       C = MvPolynomial.C c * (varX^2 - MvPolynomial.C D * varY^2)^e))

/-- The denominator is nonzero on the generic point. The equality of
function fields is the birationality test over the algebraic closure.
Projective roots include [1:0]. -/
structure Forms (g : IntBivPoly) (m H : ℕ) where
  A : IntBivPoly
  B : IntBivPoly
  C : IntBivPoly
  positive : 1 ≤ m
  homA : A.IsHomogeneous m
  homB : B.IsHomogeneous m
  homC : C.IsHomogeneous m
  generic : dehomog C ≠ 0
  heightA : maxCoeff2 A ≤ H
  heightB : maxCoeff2 B ≤ H
  heightC : maxCoeff2 C ≤ H
  free : ∀ pt ∈ projRoots C, pt ∉ projRoots A ∨ pt ∉ projRoots B
  onCurve : pullback3 (homogBiv g g.totalDegree) A B C = 0
  birational : IntermediateField.adjoin AlgebraicNumbers
    ({toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C),
      toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C)} :
      Set (RatFunc AlgebraicNumbers)) = ⊤

def Lemma4 : Prop :=
  ∃ c e : ℕ, ∀ (g : IntBivPoly) (r : ℕ),
    HasCurveType g 0 r → 1 ≤ r → r ≤ 2 →
    (∃ x y : ℚ, SmoothRat g x y) →
    let budget := c * ((encodeDense g).length + 1)^e
    ∃ (m H : ℕ) (p : Forms g m H),
      m ≤ budget ∧ H.size ≤ budget ∧ Denominator p.C m r budget

theorem affine_eval {P : IntBivPoly} {m : ℕ} (h : P.IsHomogeneous m) (t : ℤ) :
    evalInt P t 1 = (dehomog P).eval t := by
  rw [evalInt_eq_sum_dehomog h,Polynomial.eval_eq_sum_range'
    (Nat.lt_succ_of_le (dehomog_natDegree_le h))]
  simp

private theorem varying {P Q : ℤ[X]} (hq : Q ≠ 0)
    (ht : Transcendental AlgebraicNumbers (toRatFuncQbar P / toRatFuncQbar Q)) :
    ∃ s t : ℤ, Q.eval s ≠ 0 ∧ Q.eval t ≠ 0 ∧
      P.eval s * Q.eval t ≠ P.eval t * Q.eval s := by
  obtain ⟨s,hs⟩ : ∃ s : ℤ, Q.eval s ≠ 0 := by
    by_contra! h
    exact hq (Polynomial.funext (fun t => (h t).trans (eval_zero).symm))
  by_contra! h
  have he : (C (P.eval s) * Q - P * C (Q.eval s)) * Q = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_mul,eval_sub,eval_mul,eval_mul,eval_C,eval_C,eval_zero]
    by_cases hz : Q.eval t = 0
    · rw [hz,mul_zero]
    · rw [h s t hs hz,sub_self,zero_mul]
  have hrel := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hq)
  let K := AlgebraicNumbers
  let L := RatFunc K
  let ι := (algebraMap (Polynomial K) L).comp (Polynomial.mapRingHom (Int.castRingHom K))
  have lift (z : ℤ) : ι (C z) = algebraMap K L (z : K) := by
    have hC : (C z : ℤ[X]) = (z : ℤ[X]) := by simp
    rw [hC,map_intCast,map_intCast]
  have hr := congrArg ι hrel
  rw [map_mul,map_mul,lift,lift] at hr
  have hu : ι Q ≠ 0 := by
    intro hz
    change Transcendental K (ι P / ι Q) at ht
    rw [hz,div_zero] at ht
    exact ht isAlgebraic_zero
  have hs' : algebraMap K L ((Q.eval s : ℤ) : K) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K L).injective).mpr (Int.cast_ne_zero.mpr hs)
  have hc : toRatFuncQbar P / toRatFuncQbar Q =
      algebraMap K L (((P.eval s : ℤ) : K) / ((Q.eval s : ℤ) : K)) := by
    change ι P / ι Q = _
    rw [map_div₀,div_eq_div_iff hu hs']
    exact hr.symm
  rw [hc] at ht
  exact ht (isAlgebraic_algebraMap _)

theorem nonconstant_of_birational {A B C : IntBivPoly} {m : ℕ}
    (hA : A.IsHomogeneous m) (hB : B.IsHomogeneous m) (hC : C.IsHomogeneous m)
    (hc : dehomog C ≠ 0)
    (hb : IntermediateField.adjoin AlgebraicNumbers
      ({toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C),
        toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C)} :
        Set (RatFunc AlgebraicNumbers)) = ⊤) :
    ∃ u v u' v' : ℤ, evalInt C u v ≠ 0 ∧ evalInt C u' v' ≠ 0 ∧
      (evalInt A u v * evalInt C u' v' ≠ evalInt A u' v' * evalInt C u v ∨
       evalInt B u v * evalInt C u' v' ≠ evalInt B u' v' * evalInt C u v) := by
  rcases transcendental_or_of_adjoin_eq_top hb with ha|hb
  · obtain ⟨s,t,hs,ht,hne⟩ := varying hc ha
    refine ⟨s,1,t,1,?_,?_,Or.inl ?_⟩ <;> simp only [affine_eval hA,affine_eval hC] <;> assumption
  · obtain ⟨s,t,hs,ht,hne⟩ := varying hc hb
    refine ⟨s,1,t,1,?_,?_,Or.inr ?_⟩ <;> simp only [affine_eval hB,affine_eval hC] <;> assumption

theorem Forms.nonconstant {g : IntBivPoly} {m H : ℕ} (p : Forms g m H) :
    ∃ u v u' v' : ℤ, evalInt p.C u v ≠ 0 ∧ evalInt p.C u' v' ≠ 0 ∧
      (evalInt p.A u v * evalInt p.C u' v' ≠ evalInt p.A u' v' * evalInt p.C u v ∨
       evalInt p.B u v * evalInt p.C u' v' ≠ evalInt p.B u' v' * evalInt p.C u v) :=
  nonconstant_of_birational p.homA p.homB p.homC p.generic p.birational

end Smale5.Paper
