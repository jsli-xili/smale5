/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Paper.LinePlace

/-! # Lemma 4 for affine lines -/
set_option autoImplicit false
noncomputable section
namespace Smale5.Paper
open Polynomial
private abbrev K := AlgebraicNumbers
private abbrev L := RatFunc K

private def linear (a b : ℤ) := MvPolynomial.C a * varX + MvPolynomial.C b * varY

private theorem lin_hom (a b : ℤ) : (linear a b).IsHomogeneous 1 := by
  have hx := (MvPolynomial.isHomogeneous_C (Fin 2) a).mul (MvPolynomial.isHomogeneous_X ℤ (0 : Fin 2))
  have hy := (MvPolynomial.isHomogeneous_C (Fin 2) b).mul (MvPolynomial.isHomogeneous_X ℤ (1 : Fin 2))
  simpa [linear,varX,varY] using hx.add hy

private theorem lin_bound (a b : ℤ) : maxCoeff2 (linear a b) ≤ a.natAbs + b.natAbs := by
  unfold maxCoeff2
  apply Finset.sup_le
  intro i _
  unfold linear varX varY
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_C_mul]
  refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ?_)
  · simp only [MvPolynomial.coeff_X]; split <;> simp
  · simp only [MvPolynomial.coeff_X]; split <;> simp

private theorem lin_rat (a b : ℤ) :
    toRatFuncQbar (dehomog (linear a b)) = a * ratFuncX + b := by
  have hcast (z : ℤ) : MvPolynomial.eval₂ Polynomial.C ![X,(1 : ℤ[X])] (z : IntBivPoly) = (z:ℤ[X]) :=
    map_intCast (MvPolynomial.eval₂Hom Polynomial.C ![X,(1 : ℤ[X])]) z
  simp [linear,varX,varY,hcast,toRatFuncQbar,dehomog,ratFuncX]

private theorem line_pullback {g : IntBivPoly} (hd : g.totalDegree = 1)
    (a b c : ℤ) (ha : coeffIJ g 1 0 = a) (hb : coeffIJ g 0 1 = b)
    (hc : coeffIJ g 0 0 = c) (hn : a^2+b^2 ≠ 0) :
    pullback3 (homogBiv g g.totalDegree) (linear b (-(a*c)))
      (linear (-a) (-(b*c))) (linear 0 (a^2+b^2)) = 0 := by
  let A := linear b (-(a*c))
  let B := linear (-a) (-(b*c))
  let C := linear 0 (a^2+b^2)
  have he (u v : ℤ) :
      c * evalInt C u v + a * evalInt A u v + b * evalInt B u v = 0 := by
    simp [A,B,C,linear,evalInt,varX,varY]
    ring
  have hnC : C ≠ 0 := by
    intro hz
    have hh := congrArg (fun F => evalInt F 0 1) hz
    simp [C,linear,varX,varY,evalInt,hn] at hh
  refine (mul_eq_zero.mp (show pullback3 (homogBiv g g.totalDegree) A B C * C = 0 from ?_)).resolve_right hnC
  apply eq_zero_of_evalInt_eq_zero
  intro u v
  rw [show ∀ F G, evalInt (F*G) u v = evalInt F u v * evalInt G u v from
    fun _ _ => map_mul (MvPolynomial.eval ![u,v]) _ _,evalInt_pullback3]
  by_cases hz : evalInt C u v = 0
  · rw [hz,mul_zero]
  let x := evalInt A u v
  let y := evalInt B u v
  let z := evalInt C u v
  have heval : (Int.castRingHom ℚ).comp (MvPolynomial.eval ![x,y,z]) =
      (MvPolynomial.eval ![(x:ℚ),(y:ℚ),(z:ℚ)]).comp
        (MvPolynomial.map (Int.castRingHom ℚ)) := by
    apply MvPolynomial.ringHom_ext
    · intro t; simp
    · intro i; fin_cases i <;> simp
  apply mul_eq_zero_of_left
  apply Int.cast_injective (α := ℚ)
  have he' : (evalInt3 (homogBiv g 1) x y z : ℚ) =
      MvPolynomial.eval ![(x:ℚ),(y:ℚ),(z:ℚ)] ((homogBiv g 1).map (Int.castRingHom ℚ)) :=
    RingHom.congr_fun heval _
  have hnz : (z:ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
  change (evalInt3 (homogBiv g g.totalDegree) x y z : ℚ) = _
  rw [Int.cast_zero,hd,he',eval_homogBiv_map_eq g hd.le _ _ _ hnz,line_eq hd.le,ha,hb,hc]
  have hs : (c:ℚ)*z + a*x + b*y = 0 := by exact_mod_cast he u v
  simp [varX,varY]
  field_simp
  exact Or.inr (hs.trans (mul_zero _).symm)

theorem line_forms {g : IntBivPoly} (hd : g.totalDegree ≤ 1)
    (hg : IsAbsIrreducible g) :
    let n := 2*(encodeDense g).length+4
    ∃ (H : ℕ) (P : Forms g 1 H), H.size ≤ n ∧ Denominator P.C 1 1 n := by
  intro n
  let a := coeffIJ g 1 0
  let b := coeffIJ g 0 1
  let c := coeffIJ g 0 0
  let D := a^2+b^2
  let A := linear b (-(a*c))
  let B := linear (-a) (-(b*c))
  let C := linear 0 D
  let H := maxCoeff2 g
  have ha : a.natAbs ≤ H := natAbs_coeff_le_maxCoeff2 g _
  have hb : b.natAbs ≤ H := natAbs_coeff_le_maxCoeff2 g _
  have hc : c.natAbs ≤ H := natAbs_coeff_le_maxCoeff2 g _
  have hab : a ≠ 0 ∨ b ≠ 0 := line_coeff hd hg
  have hn : D ≠ 0 := sumsq_ne hab
  have hd1 : g.totalDegree = 1 := by
    rcases hab with h|h
    · have h' := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h)
      change (monomialExp 1 0).sum _ ≤ g.totalDegree at h'
      rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at h'
      simp [monomialExp] at h'
      omega
    · have h' := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h)
      change (monomialExp 0 1).sum _ ≤ g.totalDegree at h'
      rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at h'
      simp [monomialExp] at h'
      omega
  have hD : D.natAbs ≤ H*H+H*H := by
    unfold D
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_pow,Int.natAbs_pow,sq,sq]
    exact Nat.add_le_add (Nat.mul_le_mul ha ha) (Nat.mul_le_mul hb hb)
  have hC : C = MvPolynomial.C D * varY^1 := by simp [C,linear]
  have hc0 : dehomog C ≠ 0 := by
    intro h0
    have hh := lin_rat 0 D
    change toRatFuncQbar (dehomog C) = _ at hh
    simp [h0,toRatFuncQbar] at hh
    exact (Int.cast_ne_zero.mpr hn : (D:L) ≠ 0) hh.symm
  have hfree : ∀ pt ∈ projRoots C, pt ∉ projRoots A ∨ pt ∉ projRoots B := by
    intro pt
    cases pt with
    | none =>
      intro _
      change evalQbar A 1 0 ≠ 0 ∨ evalQbar B 1 0 ≠ 0
      simpa [A,B,linear,evalQbar,toAlgClosure,varX,varY,or_comm] using hab.symm
    | some t =>
      intro h
      change evalQbar C t 1 = 0 at h
      simp [C,linear,evalQbar,toAlgClosure,varX,varY,hn] at h
  have hinv : InverseParameter A B C := by
    refine ⟨b,-a,0,0,0,1,?_,?_⟩
    · simp [C,lin_rat,hn]
    · have hD' : (D:L) ≠ 0 := Int.cast_ne_zero.mpr hn
      simp only [A,B,C,lin_rat,Int.cast_zero,Int.cast_one,zero_mul,add_zero,zero_add,one_mul]
      apply (div_eq_iff hD').mpr
      unfold D
      push_cast
      ring
  let bound := H + H*H + H*H
  have hA : maxCoeff2 A ≤ bound := by
    refine (lin_bound _ _).trans ?_
    rw [Int.natAbs_neg,Int.natAbs_mul]
    exact (Nat.add_le_add hb (Nat.mul_le_mul ha hc)).trans (Nat.le_add_right _ _)
  have hB : maxCoeff2 B ≤ bound := by
    refine (lin_bound _ _).trans ?_
    rw [Int.natAbs_neg,Int.natAbs_neg,Int.natAbs_mul]
    exact (Nat.add_le_add ha (Nat.mul_le_mul hb hc)).trans (Nat.le_add_right _ _)
  have hbound : maxCoeff2 C ≤ bound := by
    refine (lin_bound _ _).trans ?_
    unfold bound
    rw [Int.natAbs_zero]
    omega
  refine ⟨bound,⟨A,B,C,le_rfl,lin_hom _ _,lin_hom _ _,lin_hom _ _,hc0,hA,hB,hbound,hfree,
    line_pullback hd1 a b c rfl rfl rfl hn,hinv.generates hc0⟩,?_,D,hn,Or.inl ⟨rfl,hC⟩⟩
  have h1 := nat_size_mul_le H H
  have h2 := nat_size_add_le H (H*H)
  have h3 := nat_size_add_le (H+H*H) (H*H)
  have hs : H.size ≤ (encodeDense g).length := maxCoeff2_size_le_encodeDense_length g
  unfold bound n
  omega

theorem lemma4_line {g : IntBivPoly} {r : ℕ} (hd : g.totalDegree ≤ 1)
    (ht : HasCurveType g 0 r) (hr : 1 ≤ r) :
    let n := 2*(encodeDense g).length+4
    ∃ (H : ℕ) (P : Forms g 1 H), H.size ≤ n ∧ Denominator P.C 1 r n := by
  have hr1 := line_places hd ht hr
  subst r
  exact line_forms hd ht.1

end Smale5.Paper
