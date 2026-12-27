/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Paper.Substitution
import Smale5.Paper.Relations
import Smale5.Machine.PointAffineVerifier

/-! # It suffices to bound just one nonconstant coordinate

The other coordinate need only be rational over ℚ. Its size follows by
substitution in the original equation. Either order of the variables works.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.Paper
open Polynomial
private abbrev K := AlgebraicNumbers
private abbrev L := RatFunc K

private theorem eq_eval (g : IntBivPoly) (x z : L) :
    (bivEquivZ g).eval₂ (eval₂RingHom (Int.castRingHom L) z) x =
      MvPolynomial.aeval ![x,z] (toAlgClosure g) := by
  let i := Int.castRingHom L
  have h : (eval₂RingHom (eval₂RingHom i z) x).comp bivEquivZ.toRingHom =
      MvPolynomial.eval₂Hom i ![x,z] := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro j
      fin_cases j <;> simp [bivEquivZ_X0,bivEquivZ_X1]
  have hc : (algebraMap K L).comp (Int.castRingHom K) = i := by ext; simp [i]
  rw [MvPolynomial.aeval_def,toAlgClosure,MvPolynomial.eval₂_map,hc]
  exact RingHom.congr_fun h g

theorem aeval_swap_coordinates (g : IntBivPoly) (x y : L) :
    MvPolynomial.aeval ![y,x] (toAlgClosure (swapXY g)) =
      MvPolynomial.aeval ![x,y] (toAlgClosure g) := by
  let σ := MvPolynomial.renameEquiv K (Equiv.swap (0:Fin 2) 1)
  have he : toAlgClosure (swapXY g) = σ (toAlgClosure g) := by
    unfold toAlgClosure swapXY σ
    rw [MvPolynomial.renameEquiv_apply,MvPolynomial.renameEquiv_apply]
    exact MvPolynomial.map_rename (Int.castRingHom K) (Equiv.swap (0:Fin 2) 1) g
  have h : (MvPolynomial.aeval ![y,x] : MvPolynomial (Fin 2) K →ₐ[K] L).toRingHom.comp
      σ.toRingHom = (MvPolynomial.aeval ![x,y] : MvPolynomial (Fin 2) K →ₐ[K] L).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [σ]
    · intro j; fin_cases j <;> simp [σ]
  rw [he]
  exact RingHom.congr_fun h (toAlgClosure g)

/-- Applies both to I₁(X,z₁) and, after swapping the variables, to F₀(x,Y). -/
theorem coordinate_relation {g : IntBivPoly} {x z : L} {n : ℕ}
    (hne : g ≠ 0) (hd : g.totalDegree ≤ n) (hh : (maxCoeff2 g).size ≤ n)
    (hx : ∃ t, x = extendRat t) (ht : Transcendental K z) (hz : ShortFraction z n)
    (hon : MvPolynomial.aeval ![x,z] (toAlgClosure g) = 0) :
    ShortRelation x (10*(n+1)^2) := by
  refine relation_after_substitution (F := bivEquivZ g) hx ht hz
    ((map_ne_zero_iff _ bivEquivZ.injective).mpr hne) ?_ (fun i => ?_) ((eq_eval g x z).trans hon)
  · rw [natDegree_bivEquivZ]
    exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans hd
  · exact ⟨(natDegree_coeff_bivEquivZ_le g i).trans hd,
      (Nat.size_le_size (maxCoeff1_coeff_bivEquivZ_le g i)).trans hh⟩

def HigherOne : Prop :=
  ∃ c e : ℕ, ∀ g : IntBivPoly, 3 ≤ g.totalDegree → IsNonhyperbolic g →
    (∃ x y : ℚ, SmoothRat g x y) →
    let n := c*((encodeDense g).length+1)^e
    ∃ x y : RatFunc AlgebraicNumbers,
      MvPolynomial.aeval ![x,y] (toAlgClosure g) = 0 ∧
      IntermediateField.adjoin AlgebraicNumbers ({x,y} : Set (RatFunc AlgebraicNumbers)) = ⊤ ∧
      ((Transcendental AlgebraicNumbers x ∧ ShortFraction x n ∧ (∃ t, y = extendRat t)) ∨
       (Transcendental AlgebraicNumbers y ∧ ShortFraction y n ∧ (∃ t, x = extendRat t)))

theorem ShortRelation.mono {x : L} {n m : ℕ} (h : ShortRelation x n) (hle : n ≤ m) :
    ShortRelation x m := by
  obtain ⟨t,F,ht,hF,ha,hd,hc⟩ := h
  exact ⟨t,F,ht,hF,ha,hd.trans (by omega),fun i =>
    ⟨(hc i).1.trans hle,(hc i).2.trans hle⟩⟩

theorem lemma4_iff_one : Lemma4 ↔ HigherOne := by
  constructor
  · intro h4
    obtain ⟨c,e,h⟩ := lemma4_iff_affine.mp h4
    refine ⟨c,e,fun g hd hn hs => ?_⟩
    obtain ⟨x,y,hx,hy,hon,hgen⟩ := h g hd hn hs
    refine ⟨x,y,hon,hgen,?_⟩
    rcases transcendental_or_of_adjoin_eq_top hgen with ht|ht
    · obtain ⟨t,F,he,_⟩ := hy.relation
      exact Or.inl ⟨ht,hx,t,he⟩
    · obtain ⟨t,F,he,_⟩ := hx.relation
      exact Or.inr ⟨ht,hy,t,he⟩
  · rintro ⟨c,e,h⟩
    apply lemma4_iff_relations.mpr
    refine ⟨10*(c+2)^2,(e+1)*2,fun g hd hn hs => ?_⟩
    obtain ⟨x,y,hon,hgen,hxy⟩ := h g hd hn hs
    let N := (encodeDense g).length+1
    let n := (c+1)*N^(e+1)
    have hN : 1 ≤ N := Nat.succ_pos _
    have hp : 1 ≤ N^(e+1) := Nat.one_le_pow _ _ hN
    have hc : c*N^e ≤ n := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hN (by omega))
    have hle : N ≤ n := (show N ≤ N^(e+1) by
      simpa using Nat.pow_le_pow_right hN (show 1 ≤ e+1 by omega)).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hb : 10*(n+1)^2 ≤ 10*(c+2)^2*N^((e+1)*2) := by
      rw [pow_mul,mul_assoc,← mul_pow,show c+2 = c+1+1 from rfl,add_mul,one_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold n; omega) _)
    have hn' : n ≤ 10*(n+1)^2 := by nlinarith only
    have gh : (maxCoeff2 g).size ≤ n :=
      (maxCoeff2_size_le_encodeDense_length g).trans ((Nat.le_succ _).trans hle)
    have gd : g.totalDegree ≤ n :=
      (Machine.totalDegree_le_encodeDense_length g).trans ((Nat.le_succ _).trans hle)
    have gn : g ≠ 0 := by
      rintro rfl
      simp at hd
    refine ⟨x,y,?_,?_,hon,hgen⟩
    · rcases hxy with ⟨_,hx,_⟩ | ⟨ht,hy,hx⟩
      · exact hx.relation.mono (hc.trans (hn'.trans hb))
      · exact (coordinate_relation gn gd gh hx ht (hy.mono hc) hon).mono hb
    · rcases hxy with ⟨ht,hx,hy⟩ | ⟨_,hy,_⟩
      · exact (coordinate_relation ((map_ne_zero_iff _ swapXY.injective).mpr gn)
          ((totalDegree_swapXY g).le.trans gd)
          ((Nat.size_le_size (maxCoeff2_swapXY g)).trans gh) hy ht (hx.mono hc)
          ((aeval_swap_coordinates g x y).trans hon)).mono hb
      · exact hy.relation.mono (hc.trans (hn'.trans hb))

end Smale5.Paper
