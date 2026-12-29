/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Paper.AffineReduction
import Smale5.Paper.Recovery
import Smale5.Paper.Sections3And4

/-! # Coordinate relations in Section 2

The equations here may be reducible. They need no a priori control on
the rational point or on the heights of the two rational functions. -/
set_option autoImplicit false
namespace Smale5.Paper
open Smale5.Machine

def HigherRelations : Prop :=
  ∃ c e : ℕ, ∀ g : IntBivPoly, 3 ≤ g.totalDegree → IsNonhyperbolic g →
    (∃ x y : ℚ, SmoothRat g x y) →
    let n := c*((encodeDense g).length+1)^e
    ∃ x y : RatFunc AlgebraicNumbers, ShortRelation x n ∧ ShortRelation y n ∧
      MvPolynomial.aeval ![x,y] (toAlgClosure g) = 0 ∧
      IntermediateField.adjoin AlgebraicNumbers ({x,y} : Set (RatFunc AlgebraicNumbers)) = ⊤

theorem ShortFraction.mono {x : RatFunc AlgebraicNumbers} {n m : ℕ}
    (h : ShortFraction x n) (hle : n ≤ m) : ShortFraction x m := by
  obtain ⟨P,Q,hQ,hp,hq,hP,hQ',hx⟩ := h
  exact ⟨P,Q,hQ,hp.trans hle,hq.trans hle,hP.trans hle,hQ'.trans hle,hx⟩

theorem lemma4_iff_relations : Lemma4 ↔ HigherRelations := by
  rw [lemma4_iff_affine]
  constructor
  · rintro ⟨c,e,h⟩
    refine ⟨c,e,fun g hd hn hs => ?_⟩
    obtain ⟨x,y,hx,hy,hon,hgen⟩ := h g hd hn hs
    exact ⟨x,y,hx.relation,hy.relation,hon,hgen⟩
  · rintro ⟨c,e,h⟩
    refine ⟨8*(c+1)^2,e*2,fun g hd hn hs => ?_⟩
    obtain ⟨x,y,hx,hy,hon,hgen⟩ := h g hd hn hs
    let N := (encodeDense g).length+1
    have hp : 1 ≤ N^e := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hbound : 8*(c*N^e+1)^2 ≤ 8*(c+1)^2*N^(e*2) := by
      rw [pow_mul,mul_assoc,← mul_pow,add_mul,one_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    exact ⟨x,y,hx.recover.mono hbound,hy.recover.mono hbound,hon,hgen⟩

theorem promise_of_relations (h : HigherRelations) :
    InPromiseNP NonhyperbolicPromise FeasibilityLang :=
  section4_promise (lemma4_iff_relations.mpr h)

end Smale5.Paper
