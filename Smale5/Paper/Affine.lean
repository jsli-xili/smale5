/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Paper.Clearing
import Smale5.Complexity.SingularCompleteness

/-! # The two rational functions immediately before homogenization in Lemma 4 -/
set_option autoImplicit false
noncomputable section
namespace Smale5.Paper
open Polynomial
private abbrev K := AlgebraicNumbers
private abbrev L := RatFunc K

/-- Each coordinate may have its own denominator. No coprimality is required. -/
def ShortFraction (x : RatFunc AlgebraicNumbers) (n : ℕ) : Prop :=
  ∃ P Q : ℤ[X], Q ≠ 0 ∧ P.natDegree ≤ n ∧ Q.natDegree ≤ n ∧
    (maxCoeff1 P).size ≤ n ∧ (maxCoeff1 Q).size ≤ n ∧
    x = toRatFuncQbar P / toRatFuncQbar Q

def AffineParam (g : IntBivPoly) (n : ℕ) : Prop :=
  ∃ x y : RatFunc AlgebraicNumbers, ShortFraction x n ∧ ShortFraction y n ∧
    MvPolynomial.aeval ![x,y] (toAlgClosure g) = 0 ∧
    IntermediateField.adjoin AlgebraicNumbers ({x,y} : Set (RatFunc AlgebraicNumbers)) = ⊤

private lemma product_size {P Q : ℤ[X]} {n : ℕ}
    (hd : P.natDegree ≤ n) (hp : (maxCoeff1 P).size ≤ n) (hq : (maxCoeff1 Q).size ≤ n) :
    (maxCoeff1 (P*Q)).size ≤ 3*n+1 := by
  refine (Nat.size_le_size (maxCoeff1_mul_le P Q)).trans ?_
  have h₁ := nat_size_mul_le (P.natDegree + 1) (maxCoeff1 P)
  have h₂ := nat_size_mul_le ((P.natDegree + 1) * maxCoeff1 P) (maxCoeff1 Q)
  have h₃ := nat_size_le_self (P.natDegree + 1)
  omega

private lemma rat_mul (P Q : ℤ[X]) :
    toRatFuncQbar (P*Q) = toRatFuncQbar P * toRatFuncQbar Q := by
  simp [toRatFuncQbar,Polynomial.map_mul]

theorem AffineParam.to_forms {g : IntBivPoly} {n : ℕ} (h : AffineParam g n) :
    ∃ (m H : ℕ) (_ : Forms g m H), m ≤ 2*n ∧ H.size ≤ 128*(n+1)^2 := by
  obtain ⟨x,y,⟨P,Q,hQ,hP₁,hQ₁,hP₂,hQ₂,rfl⟩,
    ⟨R,S,hS,hR₁,hS₁,hR₂,hS₂,rfl⟩,hon,hgen⟩ := h
  let A := homogUniv (P*S) (2*n)
  let B := homogUniv (R*Q) (2*n)
  let C := homogUniv (Q*S) (2*n)
  have deg {U V : ℤ[X]} (hu : U.natDegree ≤ n) (hv : V.natDegree ≤ n) :
      dehomog (homogUniv (U*V) (2*n)) = U*V :=
    dehomog_homogUniv (natDegree_mul_le.trans (by omega))
  have hA : dehomog A = P*S := deg hP₁ hS₁
  have hB : dehomog B = R*Q := deg hR₁ hQ₁
  have hC : dehomog C = Q*S := deg hQ₁ hS₁
  have hc : dehomog C ≠ 0 := by rw [hC]; exact mul_ne_zero hQ hS
  have hx : toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C) =
      toRatFuncQbar P / toRatFuncQbar Q := by
    rw [hA,hC,rat_mul,rat_mul,mul_div_mul_right _ _ (rat_ne hS)]
  have hy : toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C) =
      toRatFuncQbar R / toRatFuncQbar S := by
    rw [hB,hC,mul_comm Q S,rat_mul,rat_mul,mul_div_mul_right _ _ (rat_ne hQ)]
  let H := max (maxCoeff1 (P*S)) (max (maxCoeff1 (R*Q)) (maxCoeff1 (Q*S)))
  have hH : H.size ≤ 3*n+1 := by
    have hm (u v : ℕ) (hu : u.size ≤ 3*n+1) (hv : v.size ≤ 3*n+1) :
        (max u v).size ≤ 3*n+1 := by
      rcases le_total u v with h|h
      · rwa [max_eq_right h]
      · rwa [max_eq_left h]
    exact hm _ _ (product_size hP₁ hP₂ hS₂)
      (hm _ _ (product_size hR₁ hR₂ hQ₂) (product_size hQ₁ hQ₂ hS₂))
  have ha : maxCoeff2 A ≤ H := (maxCoeff2_homogUniv_le _ _).trans (le_max_left _ _)
  have hb : maxCoeff2 B ≤ H := (maxCoeff2_homogUniv_le _ _).trans
    ((le_max_left _ _).trans (le_max_right _ _))
  have hd : maxCoeff2 C ≤ H := (maxCoeff2_homogUniv_le _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  rw [← hx,← hy] at hon hgen
  obtain ⟨m,T,p,hm,hT⟩ := forms_of_triple (isHomogeneous_homogUniv _ _)
    (isHomogeneous_homogUniv _ _) (isHomogeneous_homogUniv _ _)
    hc ha hb hd (by omega : 2*n ≤ 3*n+1) hH hon hgen
  have limit (k : ℕ) : 8*(3*k+1+1)^2 ≤ 128*(k+1)^2 := by
    calc
      _ ≤ 8*(4*(k+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by ring
  exact ⟨m,T,p,hm,hT.trans (limit n)⟩

theorem Forms.to_affine {g : IntBivPoly} {m H n : ℕ} (p : Forms g m H)
    (hm : m ≤ n) (hh : H.size ≤ n) : AffineParam g n := by
  have short {U : IntBivPoly} (hu : U.IsHomogeneous m) (hb : maxCoeff2 U ≤ H) :
      ShortFraction (toRatFuncQbar (dehomog U) / toRatFuncQbar (dehomog p.C)) n :=
    ⟨dehomog U,dehomog p.C,p.generic,(dehomog_natDegree_le hu).trans hm,
      (dehomog_natDegree_le p.homC).trans hm,
      (Nat.size_le_size ((maxCoeff1_dehomog_le hu).trans hb)).trans hh,
      (Nat.size_le_size ((maxCoeff1_dehomog_le p.homC).trans p.heightC)).trans hh,rfl⟩
  exact ⟨_,_,short p.homA p.heightA,short p.homB p.heightB,
    aeval_toAlgClosure_eq_zero_of_pullback3 le_rfl p.generic p.onCurve,p.birational⟩

end Smale5.Paper
