/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Paper.Lemma4
import Smale5.Parametrization.ExactParamDegree
import Smale5.Geometry.AdjointStep34Auto

/-! # Clearing the generic equation and deleting common factors in Section 2 -/
set_option autoImplicit false
noncomputable section
namespace Smale5.Paper
open Polynomial
private abbrev K := AlgebraicNumbers
private abbrev L := RatFunc K

theorem rat_ne {C : ℤ[X]} (hc : C ≠ 0) : toRatFuncQbar C ≠ 0 :=
  (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr
    ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr hc)

theorem pullback_of_generic {g A B C : IntBivPoly} {m : ℕ}
    (hA : A.IsHomogeneous m) (hB : B.IsHomogeneous m) (hC : C.IsHomogeneous m)
    (hc : dehomog C ≠ 0)
    (h : MvPolynomial.aeval
      ![toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C),
        toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C)] (toAlgClosure g) = 0) :
    pullback3 (homogBiv g g.totalDegree) A B C = 0 := by
  let a := toRatFuncQbar (dehomog A)
  let b := toRatFuncQbar (dehomog B)
  let c := toRatFuncQbar (dehomog C)
  let ι := (algebraMap (Polynomial K) L).comp (Polynomial.mapRingHom (Int.castRingHom K))
  let δ := ι.comp (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, (1 : ℤ[X])])
  have ev (P : IntBivPoly) : δ P = toRatFuncQbar (dehomog P) := rfl
  have comp : δ.comp (MvPolynomial.aeval ![A,B,C]).toRingHom =
      MvPolynomial.eval₂Hom (Int.castRingHom L) ![a,b,c] := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp
    · intro i
      fin_cases i <;> simp [ev,a,b,c]
  have he := RingHom.congr_fun comp (homogBiv g g.totalDegree)
  change toRatFuncQbar (dehomog (pullback3 (homogBiv g g.totalDegree) A B C)) =
    MvPolynomial.eval₂ (Int.castRingHom L) ![a,b,c] (homogBiv g g.totalDegree) at he
  have hcast : (algebraMap K L).comp (Int.castRingHom K) = Int.castRingHom L := by
    ext z
    simp
  change MvPolynomial.aeval ![a/c,b/c] (toAlgClosure g) = 0 at h
  rw [MvPolynomial.aeval_def,toAlgClosure,MvPolynomial.eval₂_map,hcast] at h
  rw [← MvPolynomial.eval_map,eval_homogBiv_map_eq g le_rfl a b c (rat_ne hc),
    MvPolynomial.eval_map,h,mul_zero] at he
  apply (dehomog_eq_zero_iff_eq_zero_of_isHomogeneous
    (isHomogeneous_pullback3 (isHomogeneous_homogBiv le_rfl) hA hB hC)).mp
  by_contra hn
  exact rat_ne hn he

theorem cancel_size {m H n : ℕ} (hm : m ≤ n) (hh : H.size ≤ n) :
    ((m+1)^2 * (2*m+2)^(2*m) * H).size ≤ 8*(n+1)^2 := by
  refine (nat_size_mul_le _ _).trans (Nat.add_le_add (nat_size_mul_le _ _) hh |>.trans ?_)
  have ha := (nat_size_pow_le (m+1) 2).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (nat_size_le_self _)) 1)
  have hb := (nat_size_pow_le (2*m+2) (2*m)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left (2*m) (nat_size_le_self _)) 1)
  have hl := Nat.mul_le_mul (show 2*m ≤ 2*n by omega) (show 2*m+2 ≤ 2*n+2 by omega)
  nlinarith

/-- Neither a primitivity assumption nor a nonvanishing resultant is required
of the input triple. The height bound covers the cancellation at infinity. -/
theorem forms_of_triple {g A B C : IntBivPoly} {m H n : ℕ}
    (hA : A.IsHomogeneous m) (hB : B.IsHomogeneous m) (hC : C.IsHomogeneous m)
    (hc : dehomog C ≠ 0)
    (ha : maxCoeff2 A ≤ H) (hb : maxCoeff2 B ≤ H) (hh : maxCoeff2 C ≤ H)
    (hm : m ≤ n) (hH : H.size ≤ n)
    (hon : MvPolynomial.aeval
      ![toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C),
        toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C)] (toAlgClosure g) = 0)
    (hgen : IntermediateField.adjoin K
      ({toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C),
        toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C)} : Set L) = ⊤) :
    ∃ (j T : ℕ) (_ : Forms g j T), j ≤ m ∧ T.size ≤ 8*(n+1)^2 := by
  have hc0 : C ≠ 0 := mt (dehomog_eq_zero_iff_eq_zero_of_isHomogeneous hC).mpr hc
  obtain ⟨j,G,U,V,W,hj,hjm,_,hG,hu,hv,hw,hw0,hU,hV,hW,h1,h2,h3,hfree,hx,hy,_⟩ :=
    remove_basepoints_homog hA hB hC hc0 ha hb hh
      (nonconstant_of_birational hA hB hC hc hgen)
  have hw' : dehomog W ≠ 0 := mt (dehomog_eq_zero_iff_eq_zero_of_isHomogeneous hw).mp hw0
  have hpoly := pullback_of_generic hA hB hC hc hon
  refine ⟨j,_,⟨U,V,W,hj,hu,hv,hw,hw',h1,h2,h3,hfree,
    (onCurve_of_remove_basepoints le_rfl hG hU hV hW hpoly).1,?_⟩,hjm,cancel_size hm hH⟩
  rw [hx,hy]
  exact hgen

end Smale5.Paper
