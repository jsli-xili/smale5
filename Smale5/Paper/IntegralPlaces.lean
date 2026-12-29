/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Paper.Classification
import Smale5.Paper.Sections3And4

/-! # Places at infinity on curves with infinitely many integer points -/
set_option autoImplicit false
noncomputable section
namespace Smale5.Paper.Places

variable {F : IntBivPoly} {m H : ℕ}

/-- Integer points obtained from primitive parameter pairs. -/
def integralImage (p : Forms F m H) : Set (ℤ × ℤ) :=
  {z | ∃ u v : ℤ, IsCoprime u v ∧ evalInt p.C u v ≠ 0 ∧
    evalInt p.C u v ∣ evalInt p.A u v ∧ evalInt p.C u v ∣ evalInt p.B u v ∧
    z.1 = evalInt p.A u v / evalInt p.C u v ∧ z.2 = evalInt p.B u v / evalInt p.C u v}

theorem infinite_image (p : Forms F m H) (hf : IsAbsIrreducible F)
    (hx : 1 ≤ F.degreeOf 0) (hy : 1 ≤ F.degreeOf 1)
    (hi : HasInfinitelyManyIntZeros F) : (integralImage p).Infinite := by
  have hfin := finite_singular_intZeros F (irreducible_toQ_of_isAbsIrreducible hf).1 hx
  apply (hi.sdiff hfin).mono
  intro z hz
  have hs : IsNonsingularIntZero F z.1 z.2 := by
    rw [isNonsingularIntZero_iff_toQ]
    refine ⟨hz.1, ?_⟩
    by_contra h
    push Not at h
    exact hz.2 ⟨hz.1,h.1,h.2⟩
  obtain ⟨u,v,hcop,hc,ha,hb⟩ := p.lift hf hx hy hs
  exact ⟨u,v,hcop,hc,⟨z.1,ha.trans (mul_comm _ _)⟩,⟨z.2,hb.trans (mul_comm _ _)⟩,
    by rw [ha,Int.mul_ediv_cancel _ hc], by rw [hb,Int.mul_ediv_cancel _ hc]⟩

private theorem numerator (p : Forms F m H) {q : Option K} (h : q ∈ projRoots p.C) :
    ∃ P : IntBivPoly, P.IsHomogeneous m ∧ q ∉ projRoots P ∧ (P = p.A ∨ P = p.B) := by
  rcases p.free q h with hA | hB
  · exact ⟨_,p.homA,hA,Or.inl rfl⟩
  · exact ⟨_,p.homB,hB,Or.inr rfl⟩

private theorem div_num {A B P : IntBivPoly} (hp : P = A ∨ P = B)
    {u v d : ℤ} (ha : d ∣ evalInt A u v) (hb : d ∣ evalInt B u v) : d ∣ evalInt P u v := by
  rcases hp with rfl | rfl
  · exact ha
  · exact hb

theorem finite_split (p : Forms F m H) (hs : SplitShape p.C m) :
    (integralImage p).Finite := by
  obtain ⟨c,i,j,hc,hi,hj,_,he⟩ := hs
  have hr := roots2 hc hi hj
  rw [← he] at hr
  obtain ⟨U,hu,nu,su⟩ := numerator p (q:=some 0) (by rw [hr]; simp)
  obtain ⟨V,hv,nv,sv⟩ := numerator p (q:=none) (by rw [hr]; simp)
  have gu : evalInt U 0 1 ≠ 0 := by
    intro h
    apply nu
    change evalQbar U 0 1 = 0
    simpa [h] using evalQbar_int_eq U 0 1
  have gv : evalInt V 1 0 ≠ 0 := by
    intro h
    apply nv
    change evalQbar V 1 0 = 0
    simpa [h] using evalQbar_int_eq V 1 0
  apply finite_intPoints_of_splitLinear gu gv
  intro u v hcop ha hb
  have ec : evalInt p.C u v = c * u^i * v^j := by rw [he]; simp [evalInt,varX,varY]
  have du : u ∣ evalInt p.C u v := by
    rw [ec]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : i ≠ 0)) _) _
  have dv : v ∣ evalInt p.C u v := by
    rw [ec]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : j ≠ 0)) _
  exact ⟨dvd_eval_zero_one_of_homog hu hcop (du.trans (div_num su ha hb)),
    dvd_eval_one_zero_of_homog hv hcop (dv.trans (div_num sv ha hb))⟩

/-- The norm of one nonvanishing numerator controls the quadratic parameter. -/
theorem quadratic_divisor (p : Forms F m H) {c D : ℤ} {j : ℕ} (hc : c ≠ 0)
    (hj : 1 ≤ j) (hd : ¬ IsSquare D)
    (he : p.C = MvPolynomial.C c * (varX^2 - MvPolynomial.C D * varY^2)^j) :
    ∃ P : IntBivPoly, (P = p.A ∨ P = p.B) ∧ quadNormK P m D ≠ 0 ∧
      ∀ u v : ℤ, IsCoprime u v → evalInt p.C u v ∣ evalInt p.A u v →
        evalInt p.C u v ∣ evalInt p.B u v → u^2 - D*v^2 ∣ quadNormK P m D := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (D:K) (by decide : 0 < 2)
  obtain ⟨P,hP,hq,hs⟩ := numerator p (q:=some t) (by rw [he,rootsQ hc hj ht]; simp)
  refine ⟨P,hs,quadNormK_ne_zero_of_nonsquare hd ?_,?_⟩
  · by_contra! h
    apply hq
    change evalQbar P t 1 = 0
    rw [evalQbar_eq_quadEven_add_quadOdd hP ht,h.1,h.2]
    simp
  · intro u v hcop ha hb
    have d : (u^2 - D*v^2) ∣ evalInt p.C u v := by
      have ec : evalInt p.C u v = c * (u^2 - D*v^2)^j := by
        rw [he]; simp [evalInt,varX,varY]
      rw [ec]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : j ≠ 0)) _
    exact dvd_quadNormK_of_homog hP p.positive D u v hcop (d.trans (div_num hs ha hb))

theorem finite_imaginary (p : Forms F m H) {c D : ℤ} {j : ℕ} (hc : c ≠ 0)
    (hj : 1 ≤ j) (hd : ¬ IsSquare D) (hn : D < 0)
    (he : p.C = MvPolynomial.C c * (varX^2 - MvPolynomial.C D * varY^2)^j) :
    (integralImage p).Finite := by
  obtain ⟨_,_,hne,hdiv⟩ := quadratic_divisor p hc hj hd he
  exact finite_intPoints_of_imagQuad hn hne hdiv

def OneOrRealPair (F : IntBivPoly) : Prop :=
  (HasCurveType F 0 1 ∧ OnModels F (fun x y => OneRat x y)) ∨
  (HasCurveType F 0 2 ∧ OnModels F (fun x y =>
    Pair x y ∧ ∀ ι : K →+* ℂ, AllReal x y ι))

theorem line_case (hd : F.totalDegree ≤ 1) (hf : IsAbsIrreducible F) :
    OneOrRealPair F := by
  obtain ⟨H,p,_,hden⟩ := line_forms hd hf
  have one : OnModels F (fun x y => OneRat x y) := by
    obtain ⟨_,_,⟨_,_,hs⟩ | ⟨he,_⟩ | ⟨he,_⟩⟩ := classify p hf hden
    · exact hs
    · omega
    · omega
  let x := coord p.A p.C
  let y := coord p.B p.C
  have h : Model F x y :=
    ⟨transcendental_or_of_adjoin_eq_top p.birational,p.birational,
      aeval_toAlgClosure_eq_zero_of_pullback3 le_rfl p.generic p.onCurve⟩
  obtain ⟨v,hv,_⟩ := one x y h
  refine Or.inl ⟨⟨hf,R,inferInstance,inferInstance,x,y,h.trans,h.gen,h.eqn,
    functionFieldGenus_ratFunc_zero,?_⟩,one⟩
  change (infinity x y).encard = _
  rw [hv,Set.encard_singleton]; simp

theorem infinite_places (hg : InfinitudeGeometry) (h4 : Lemma4WithPlaces)
    (hf : IsAbsIrreducible F) (hi : HasInfinitelyManyIntZeros F) : OneOrRealPair F := by
  by_cases hd : F.totalDegree ≤ 1
  · exact line_case hd hf
  obtain ⟨hx,hy⟩ := degrees_pos hf (by omega)
  obtain ⟨_,_,hq,r,hr,ht⟩ :=
    infinite_component hg (irreducible_toQ_of_isAbsIrreducible hf).1 hx hy hi
  obtain ⟨_,_,h⟩ := h4
  obtain ⟨m,H,p,_,_,⟨c,hc,s⟩,_⟩ := h F r ht (by omega) (by omega) hq
  have hin := infinite_image p hf hx hy hi
  rcases s with ⟨rfl,_,hs⟩ | ⟨rfl,i,j,hi,hj,hm,he,_⟩ | ⟨rfl,j,D,hj,_,hD,_,he,hs⟩
  · exact Or.inl ⟨ht,hs⟩
  · exact (hin (finite_split p ⟨c,i,j,hc,hi,hj,hm,he⟩)).elim
  · have hd0 : D ≠ 0 := fun hz => hD ⟨0,by rw [hz,mul_zero]⟩
    have hp : 0 < D := by
      by_contra hn
      exact hin (finite_imaginary p hc hj hD (by omega) he)
    refine Or.inr ⟨ht,?_⟩
    intro Ω _ _ x y hxy
    obtain ⟨pair,sign⟩ := hs x y hxy
    exact ⟨pair,fun ι => ((sign ι).1).mpr hp⟩

end Smale5.Paper.Places
