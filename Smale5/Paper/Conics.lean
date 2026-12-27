/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Paper.ConicChart
import Smale5.Paper.Normalization
import Smale5.Parametrization.ExactParamDegree

/-! # Lemma 4 for absolutely irreducible conics with a rational point -/
set_option autoImplicit false
noncomputable section
namespace Smale5.Paper

private theorem conic_eval_rat {g : IntBivPoly} (hd : g.totalDegree = 2) (x y : ℚ) :
    MvPolynomial.eval ![x,y] (toQ g) =
      ternaryQuadR (coeffIJ g 2 0 : ℚ) (coeffIJ g 1 1) (coeffIJ g 0 2)
        (coeffIJ g 1 0) (coeffIJ g 0 1) (coeffIJ g 0 0) (x,y,1) := by
  unfold toQ
  conv_lhs => rw [eq_quad_of_totalDegree_le_two hd.le]
  simp [ternaryQuadR,coeffIJ]

private theorem at_affine_zero {g : IntBivPoly} (hd : g.totalDegree = 2)
    (x y z : ℤ) (hz : z ≠ 0)
    (h : ternaryQuad (coeffIJ g 2 0) (coeffIJ g 1 1) (coeffIJ g 0 2)
      (coeffIJ g 1 0) (coeffIJ g 0 1) (coeffIJ g 0 0) (x,y,z) = 0) :
    evalInt3 (homogBiv g g.totalDegree) x y z = 0 := by
  have he : (Int.castRingHom ℚ).comp (MvPolynomial.eval ![x,y,z]) =
      (MvPolynomial.eval ![(x:ℚ),(y:ℚ),(z:ℚ)]).comp
        (MvPolynomial.map (Int.castRingHom ℚ)) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro i; fin_cases i <;> simp
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_zero]
  have hcast : (z:ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
  have he' : (evalInt3 (homogBiv g 2) x y z : ℚ) =
      MvPolynomial.eval ![(x:ℚ),(y:ℚ),(z:ℚ)] ((homogBiv g 2).map (Int.castRingHom ℚ)) :=
    RingHom.congr_fun he _
  rw [hd,he',eval_homogBiv_map_eq g hd.le _ _ _ hcast]
  change (z : ℚ)^2 * MvPolynomial.eval ![(x:ℚ)/z,(y:ℚ)/z] (toQ g) = 0
  rw [conic_eval_rat hd]
  have h' := congrArg (Int.castRingHom ℚ) h
  unfold ternaryQuad at h'
  simp only [Int.coe_castRingHom] at h'
  push_cast at h'
  unfold ternaryQuadR
  dsimp only
  field_simp
  linear_combination h'

private theorem conic_pullback {g A B C : IntBivPoly} (hd : g.totalDegree = 2)
    (hc : dehomog C ≠ 0)
    (h : ∀ u v : ℤ, ternaryQuad (coeffIJ g 2 0) (coeffIJ g 1 1) (coeffIJ g 0 2)
      (coeffIJ g 1 0) (coeffIJ g 0 1) (coeffIJ g 0 0)
      (evalInt A u v,evalInt B u v,evalInt C u v) = 0) :
    pullback3 (homogBiv g g.totalDegree) A B C = 0 := by
  have hne : C ≠ 0 := fun h0 => hc (by rw [h0];simp [dehomog])
  refine (mul_eq_zero.mp (show pullback3 (homogBiv g g.totalDegree) A B C * C = 0 from ?_)).resolve_right hne
  apply eq_zero_of_evalInt_eq_zero
  intro u v
  rw [show ∀ F G, evalInt (F*G) u v = evalInt F u v * evalInt G u v from
    fun _ _ => map_mul (MvPolynomial.eval ![u,v]) _ _,evalInt_pullback3]
  by_cases hz : evalInt C u v = 0
  · rw [hz,mul_zero]
  · rw [at_affine_zero hd _ _ _ hz (h u v),zero_mul]

theorem conic_forms {g : IntBivPoly} (hd : g.totalDegree = 2) (hg : IsAbsIrreducible g)
    {x y : ℚ} (h : MvPolynomial.eval ![x,y] (toQ g) = 0) :
    ∃ (H : ℕ) (_ : Forms g 2 H), H.size ≤ 3*(encodeDense g).length + 16 := by
  rw [conic_eval_rat hd] at h
  have hdet := hessDet_ne_zero_of_absIrred hd hg
  let a := coeffIJ g 2 0
  let b := coeffIJ g 1 1
  let c := coeffIJ g 0 2
  let d := coeffIJ g 1 0
  let e := coeffIJ g 0 1
  let f := coeffIJ g 0 0
  obtain ⟨p,hp,_,hq,_,hproj⟩ :=
    small_projection a b c d e f hdet (x := x) (y := y) (z := 1) (by simp) h
  have hc := affine_chart hdet hp hq
  let H := quadFormHeight a b c d e f
  have hH : H ≤ maxCoeff2 g := by
    unfold H quadFormHeight a b c d e f coeffIJ
    repeat' first | apply max_le | apply natAbs_coeff_le_maxCoeff2
  obtain ⟨ha,hb,hc',hA,hB,hC,hon,hfree,hinv⟩ := hproj
  refine ⟨conicHeight H,⟨_,_,_,by decide,ha,hb,hc',hc,hA,hB,hC,?_,
    conic_pullback hd hc hon,hinv.generates hc⟩,?_⟩
  · intro pt hpt
    cases pt with
    | none =>
      rcases hfree 1 0 (Or.inl one_ne_zero) with hA|hB|hC
      · exact Or.inl hA
      · exact Or.inr hB
      · exact False.elim (hC hpt)
    | some t =>
      rcases hfree t 1 (Or.inr one_ne_zero) with hA|hB|hC
      · exact Or.inl hA
      · exact Or.inr hB
      · exact False.elim (hC hpt)
  · exact (conicHeight_size H).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left 3 ((Nat.size_le_size hH).trans (maxCoeff2_size_le_encodeDense_length g))) _)

theorem conic_degrees {g : IntBivPoly} (hd : g.totalDegree = 2) (hg : IsAbsIrreducible g) :
    1 ≤ g.degreeOf 0 ∧ 1 ≤ g.degreeOf 1 := by
  have hdet := hessDet_ne_zero_of_absIrred hd hg
  have h (i j : ℕ) (k : Fin 2) (ht : g.degreeOf k < monomialExp i j k) : coeffIJ g i j = 0 := by
    by_contra hn
    exact ht.not_ge (MvPolynomial.le_degreeOf_of_mem_support k (MvPolynomial.mem_support_iff.mpr hn))
  constructor
  · by_contra! h0
    simp [hessDet,h 2 0 0 (by simp [monomialExp]; omega),h 1 1 0 (by simp [monomialExp]; omega),
      h 1 0 0 (by simp [monomialExp]; omega)] at hdet
  · by_contra! h1
    simp [hessDet,h 0 2 1 (by simp [monomialExp]; omega),h 1 1 1 (by simp [monomialExp]; omega),
      h 0 1 1 (by simp [monomialExp]; omega)] at hdet

theorem lemma4_conic {g : IntBivPoly} {r : ℕ} (hd : g.totalDegree = 2)
    (ht : HasCurveType g 0 r) (hr : 1 ≤ r) (hr' : r ≤ 2)
    (hs : ∃ x y : ℚ, SmoothRat g x y) :
    let n := 1100 * (3*(encodeDense g).length+16)^4
    ∃ (H : ℕ) (P : Forms g 2 H), H.size ≤ n ∧ Denominator P.C 2 r n := by
  obtain ⟨x,y,h⟩ := hs
  obtain ⟨hx,hy⟩ := conic_degrees hd ht.1
  obtain ⟨H,P,hH⟩ := conic_forms hd ht.1 h.1
  exact normalized_forms P hx hy ht hr hr' (by omega) hH

end Smale5.Paper
