/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Paper.Affine
import Smale5.Parametrization.ShearFullDegree

/-! # Change of affine coordinates over the rationals
The two partial derivative identities hold as polynomial identities.
Inverting the coordinate change preserves smoothness and the function field.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.Paper
open Polynomial


private abbrev K := AlgebraicNumbers
private abbrev L := RatFunc K

private theorem eval_shear {R : Type} [CommRing R] (k : ℤ) (g : IntBivPoly) (u v : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![u,v] (shearPoly k g) =
    MvPolynomial.eval₂ (Int.castRingHom R) ![u+(k:R)*v,u+((k+1:ℤ):R)*v] g := by
  have hh : (MvPolynomial.eval₂Hom (Int.castRingHom R) ![u,v]).comp
      (MvPolynomial.aeval ![varX + MvPolynomial.C k * varY,
        varX + MvPolynomial.C (k+1) * varY]).toRingHom =
      MvPolynomial.eval₂Hom (Int.castRingHom R) ![u+(k:R)*v,u+((k+1:ℤ):R)*v] := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · have hcast (z : ℤ) :
          MvPolynomial.eval₂ (Int.castRingHom R) ![u,v] (z : IntBivPoly) = (z : R) :=
        map_intCast (MvPolynomial.eval₂Hom (Int.castRingHom R) ![u,v]) z
      intro i; fin_cases i <;> simp [varX,varY,hcast]
  exact RingHom.congr_fun hh g

private theorem shear_derivatives (k : ℤ) (g : IntBivPoly) :
    MvPolynomial.pderiv 0 (shearPoly k g) =
      shearPoly k (MvPolynomial.pderiv 0 g) + shearPoly k (MvPolynomial.pderiv 1 g) ∧
    MvPolynomial.pderiv 1 (shearPoly k g) =
      MvPolynomial.C k * shearPoly k (MvPolynomial.pderiv 0 g) +
      MvPolynomial.C (k+1) * shearPoly k (MvPolynomial.pderiv 1 g) := by
  constructor
  · apply sub_eq_zero.mp
    apply eq_zero_of_evalInt_eq_zero
    intro u v
    unfold evalInt
    rw [map_sub,map_add]
    have e := (evalInt_pderiv_shearPoly k g u v).1
    rw [← evalInt_shearPoly,← evalInt_shearPoly] at e
    exact sub_eq_zero.mpr e
  · apply sub_eq_zero.mp
    apply eq_zero_of_evalInt_eq_zero
    intro u v
    have e := (evalInt_pderiv_shearPoly k g u v).2
    rw [← evalInt_shearPoly,← evalInt_shearPoly] at e
    unfold evalInt at e ⊢
    rw [map_sub,map_add,map_mul,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_C]
    exact sub_eq_zero.mpr e

theorem smooth_shear {g : IntBivPoly} (k : ℤ) {x y : ℚ} (h : SmoothRat g x y) :
    SmoothRat (shearPoly k g) (((k+1:ℤ):ℚ)*x-k*y) (y-x) := by
  let u := ((k+1:ℤ):ℚ)*x-k*y
  let v := y-x
  let E := MvPolynomial.eval₂Hom (Int.castRingHom ℚ) ![u,v]
  have eval (F : IntBivPoly) : E (shearPoly k F) = MvPolynomial.eval ![x,y] (toQ F) := by
    have ex : u+(k:ℚ)*v=x := by unfold u v; push_cast; ring
    have ey : u+((k+1:ℤ):ℚ)*v=y := by unfold u v; push_cast; ring
    unfold toQ
    rw [MvPolynomial.eval_map]
    exact (eval_shear k F u v).trans (by rw [ex,ey])
  let gx := MvPolynomial.eval ![x,y] (toQ (MvPolynomial.pderiv 0 g))
  let gy := MvPolynomial.eval ![x,y] (toQ (MvPolynomial.pderiv 1 g))
  have hs : gx ≠ 0 ∨ gy ≠ 0 := by
    have d := h.2
    unfold toQ at d
    rw [MvPolynomial.pderiv_map,MvPolynomial.pderiv_map] at d
    exact d
  constructor
  · unfold toQ
    rw [MvPolynomial.eval_map]
    exact (eval g).trans h.1
  · unfold toQ
    rw [MvPolynomial.pderiv_map,MvPolynomial.pderiv_map,MvPolynomial.eval_map,
      MvPolynomial.eval_map]
    change E (MvPolynomial.pderiv 0 (shearPoly k g)) ≠ 0 ∨ E (MvPolynomial.pderiv 1 (shearPoly k g)) ≠ 0
    have cz (z : ℤ) : E (MvPolynomial.C z) = (z : ℚ) := by simp [E]
    rw [(shear_derivatives k g).1,(shear_derivatives k g).2,map_add,map_add,map_mul,map_mul,
      cz,cz,eval,eval]
    change gx + gy ≠ 0 ∨ (k:ℚ)*gx+((k+1:ℤ):ℚ)*gy ≠ 0
    push_cast
    by_contra! hz
    rcases hs with hx|hy
    · apply hx
      linear_combination ((k:ℚ)+1)*hz.1 - hz.2
    · apply hy
      linear_combination hz.2 - (k:ℚ)*hz.1

theorem recover_shear {g : IntBivPoly} {m H n : ℕ} (k : ℕ)
    (p : Forms (shearPoly k g) m H) (hm : m ≤ n) (hh : H.size ≤ n) :
    AffineParam g (n+k+3) := by
  let A := dehomog p.A
  let B := dehomog p.B
  let D := dehomog p.C
  let u := toRatFuncQbar A / toRatFuncQbar D
  let v := toRatFuncQbar B / toRatFuncQbar D
  let x := u+((k:ℤ):L)*v
  let y := u+(((k:ℤ)+1:ℤ):L)*v
  have short (a : ℤ) (ha : a.natAbs ≤ k+1) : ShortFraction (u+(a:L)*v) (n+k+3) := by
    have hd : D.natDegree ≤ n := (dehomog_natDegree_le p.homC).trans hm
    have hD : (maxCoeff1 D).size ≤ n :=
      (Nat.size_le_size ((maxCoeff1_dehomog_le p.homC).trans p.heightC)).trans hh
    refine ⟨A + Polynomial.C a * B,D,p.generic,?_,by omega,?_,by omega,?_⟩
    · refine natDegree_add_le _ _ |>.trans (max_le ?_ ?_)
      · exact (dehomog_natDegree_le p.homA).trans (by omega)
      · exact (natDegree_C_mul_le _ _).trans ((dehomog_natDegree_le p.homB).trans (by omega))
    · have hA : (maxCoeff1 A).size ≤ n :=
        (Nat.size_le_size ((maxCoeff1_dehomog_le p.homA).trans p.heightA)).trans hh
      have hB : (maxCoeff1 B).size ≤ n :=
        (Nat.size_le_size ((maxCoeff1_dehomog_le p.homB).trans p.heightB)).trans hh
      have h₁ := (Nat.size_le_size (maxCoeff1_C_mul_le a B)).trans (nat_size_mul_le _ _)
      have h₂ := (Nat.size_le_size (maxCoeff1_add_le A (Polynomial.C a * B))).trans
        (nat_size_add_le _ _)
      have h₃ := nat_size_le_self a.natAbs
      omega
    · have e : toRatFuncQbar (A + Polynomial.C a * B) =
          toRatFuncQbar A + (a:L) * toRatFuncQbar B := by
        rw [show (Polynomial.C a : ℤ[X]) = (a:ℤ[X]) by simp]
        unfold toRatFuncQbar
        simp
      rw [e,add_div,mul_div_assoc]
  refine ⟨x,y,short _ (by simp),short _ (by omega),?_,?_⟩
  · have hon : MvPolynomial.aeval ![u,v] (toAlgClosure (shearPoly k g)) = 0 :=
      aeval_toAlgClosure_eq_zero_of_pullback3 le_rfl p.generic p.onCurve
    have hc : (algebraMap K L).comp (Int.castRingHom K) = Int.castRingHom L := by ext; simp
    rw [MvPolynomial.aeval_def,toAlgClosure,MvPolynomial.eval₂_map,hc,eval_shear] at hon
    rw [MvPolynomial.aeval_def,toAlgClosure,MvPolynomial.eval₂_map,hc]
    exact hon
  · have gen : IntermediateField.adjoin K ({u,v} : Set L) = ⊤ := p.birational
    let F := IntermediateField.adjoin K ({x,y} : Set L)
    have hX : x ∈ F := IntermediateField.subset_adjoin _ _ (by simp)
    have hY : y ∈ F := IntermediateField.subset_adjoin _ _ (by simp)
    have hv : v ∈ F := by
      have eq : v = y-x := by unfold x y; push_cast; ring
      rw [eq]; exact sub_mem hY hX
    have hu : u ∈ F := by
      have eq : u = x-((k:ℤ):L)*v := by unfold x; ring
      rw [eq]
      exact sub_mem hX (mul_mem (intCast_mem _ _) hv)
    rw [eq_top_iff,← gen,IntermediateField.adjoin_le_iff]
    intro z hz
    rcases hz with rfl|rfl
    · exact hu
    · exact hv

end Smale5.Paper
