/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Paper.ParameterChange
import Smale5.Geometry.AdjointToCanonicalParam

/-! # Transport of all three forms through a nonsingular integer substitution -/
set_option autoImplicit false
noncomputable section
namespace Smale5.Paper
open Polynomial
private abbrev K := AlgebraicNumbers
private abbrev L := RatFunc K

private theorem lin_eval {R : Type} [CommRing R] (p q r s : ℤ)
    (x y : R) (F : IntBivPoly) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![x,y] (linSubst p q r s F) =
      MvPolynomial.eval₂ (Int.castRingHom R) ![p*x+q*y,r*x+s*y] F := by
  have he : (MvPolynomial.eval₂Hom (Int.castRingHom R) ![x,y]).comp
      (MvPolynomial.aeval ![MvPolynomial.C p * varX + MvPolynomial.C q * varY,
        MvPolynomial.C r * varX + MvPolynomial.C s * varY]).toRingHom =
      MvPolynomial.eval₂Hom (Int.castRingHom R) ![p*x+q*y,r*x+s*y] := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · have hcast (z : ℤ) :
          MvPolynomial.eval₂ (Int.castRingHom R) ![x,y] (z : IntBivPoly) = (z : R) :=
        map_intCast (MvPolynomial.eval₂Hom (Int.castRingHom R) ![x,y]) z
      intro i; fin_cases i <;> simp [varX,varY,hcast]
  exact RingHom.congr_fun he F

private theorem scale_eval {R : Type} [CommRing R] (t x y : R) {F : IntBivPoly}
    {m : ℕ} (hm : F.IsHomogeneous m) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![t*x,t*y] F =
      t^m * MvPolynomial.eval₂ (Int.castRingHom R) ![x,y] F := by
  rw [MvPolynomial.eval₂_eq',MvPolynomial.eval₂_eq',Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Fin.prod_univ_two,Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,mul_pow]
  have hw : e 0 + e 1 = m := by
    simpa [Finsupp.weight_apply,Finsupp.sum_fintype,Fin.sum_univ_two] using
      hm (MvPolynomial.mem_support_iff.mp he)
  rw [← hw,pow_add]
  ring

private theorem chart_eval (F : IntBivPoly) :
    toRatFuncQbar (dehomog F) = MvPolynomial.eval₂ (Int.castRingHom L) ![ratFuncX,1] F := by
  have h : (algebraMap (Polynomial K) L).comp
      ((Polynomial.mapRingHom (Int.castRingHom K)).comp
        (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, (1 : ℤ[X])])) =
      MvPolynomial.eval₂Hom (Int.castRingHom L) ![ratFuncX,1] := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [Int.castRingHom]
    · intro i; fin_cases i <;> simp [ratFuncX]
  exact RingHom.congr_fun h F

private theorem lin_generic (p q r s : ℤ) {φ : L →ₐ[K] L}
    (hb : (r:L)*ratFuncX+s ≠ 0) (hφ : φ ratFuncX = ((p:L)*ratFuncX+q)/(r*ratFuncX+s))
    {m : ℕ} {F : IntBivPoly} (hm : F.IsHomogeneous m) :
    toRatFuncQbar (dehomog (linSubst p q r s F)) =
      ((r:L)*ratFuncX+s)^m * φ (toRatFuncQbar (dehomog F)) := by
  have he : φ.toRingHom.comp (MvPolynomial.eval₂Hom (Int.castRingHom L) ![ratFuncX,1]) =
      MvPolynomial.eval₂Hom (Int.castRingHom L) ![φ ratFuncX,1] := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro i; fin_cases i <;> simp
  have he' : φ (MvPolynomial.eval₂ (Int.castRingHom L) ![ratFuncX,1] F) =
      MvPolynomial.eval₂ (Int.castRingHom L) ![φ ratFuncX,1] F := RingHom.congr_fun he F
  rw [chart_eval,chart_eval,lin_eval,he',← scale_eval _ _ _ hm,hφ,mul_div_cancel₀ _ hb,
    mul_one,mul_one,mul_one]

theorem Forms.no_common {g : IntBivPoly} {m H : ℕ} (P : Forms g m H)
    (u v : K) (hn : u ≠ 0 ∨ v ≠ 0) :
    evalQbar P.C u v = 0 → evalQbar P.A u v ≠ 0 ∨ evalQbar P.B u v ≠ 0 := by
  by_cases hv : v = 0
  · subst v
    have hu := hn.resolve_right (not_not.mpr rfl)
    have h (F : IntBivPoly) (hf : F.IsHomogeneous m) :
        evalQbar F u 0 = 0 ↔ none ∈ projRoots F := by
      change _ ↔ evalQbar F 1 0 = 0
      have hh := evalQbar_smul_of_isHomogeneous hf u 1 0
      rw [mul_one,mul_zero] at hh
      rw [hh,mul_eq_zero,or_iff_right (pow_ne_zero _ hu)]
    rw [h _ P.homC,ne_eq,h _ P.homA,ne_eq,h _ P.homB]
    exact P.free none
  · have h (F : IntBivPoly) (hf : F.IsHomogeneous m) :
        evalQbar F u v = 0 ↔ some (u/v) ∈ projRoots F := by
      change _ ↔ evalQbar F (u/v) 1 = 0
      have hh := evalQbar_smul_of_isHomogeneous hf v (u/v) 1
      rw [mul_div_cancel₀ _ hv,mul_one] at hh
      rw [hh,mul_eq_zero,or_iff_right (pow_ne_zero _ hv)]
    rw [h _ P.homC,ne_eq,h _ P.homA,ne_eq,h _ P.homB]
    exact P.free (some (u/v))

theorem Forms.free_after {g : IntBivPoly} {m H : ℕ} (P : Forms g m H)
    (p q r s : ℤ) (hd : p*s-q*r ≠ 0) :
    ∀ pt ∈ projRoots (linSubst p q r s P.C),
      pt ∉ projRoots (linSubst p q r s P.A) ∨ pt ∉ projRoots (linSubst p q r s P.B) := by
  have aux (u v : K) (huv : u ≠ 0 ∨ v ≠ 0) :
      evalQbar (linSubst p q r s P.C) u v = 0 →
      evalQbar (linSubst p q r s P.A) u v ≠ 0 ∨ evalQbar (linSubst p q r s P.B) u v ≠ 0 := by
    have hmap (F : IntBivPoly) : evalQbar (linSubst p q r s F) u v =
        evalQbar F (p*u+q*v) (r*u+s*v) := by
      unfold evalQbar toAlgClosure
      rw [MvPolynomial.aeval_eq_eval,MvPolynomial.aeval_eq_eval,
        MvPolynomial.eval_map,MvPolynomial.eval_map]
      exact lin_eval p q r s u v F
    rw [hmap,hmap,hmap]
    apply P.no_common
    have ht : (p:K)*s-(q:K)*r ≠ 0 := by exact_mod_cast hd
    by_contra! h
    rcases huv with hu | hv
    · apply hu
      apply mul_left_cancel₀ ht
      linear_combination (s:K)*h.1 - (q:K)*h.2
    · apply hv
      apply mul_left_cancel₀ ht
      linear_combination (p:K)*h.2 - (r:K)*h.1
  intro pt
  cases pt with
  | none => exact aux 1 0 (Or.inl one_ne_zero)
  | some t => exact aux t 1 (Or.inr one_ne_zero)

def changeHeight (m H B : ℕ) := (m+1)^2 * H * (4*B+1)^m

/-- All the geometric conditions survive a linear substitution.
The coefficient height is controlled uniformly by its entries. -/
theorem Forms.change {g : IntBivPoly} {m H : ℕ} (P : Forms g m H)
    (p q r s : ℤ) (hd : p*s-q*r ≠ 0) {B : ℕ}
    (hp : p.natAbs ≤ B) (hq : q.natAbs ≤ B) (hr : r.natAbs ≤ B) (hs : s.natAbs ≤ B) :
    ∃ Q : Forms g m (changeHeight m H B),
      Q.A = linSubst p q r s P.A ∧ Q.B = linSubst p q r s P.B ∧
        Q.C = linSubst p q r s P.C := by
  obtain ⟨hb,φ,hφ,hgen⟩ := change_parameter p q r s hd
  have hlin {F : IntBivPoly} (hf : F.IsHomogeneous m) := lin_generic p q r s hb hφ hf
  have hne : toRatFuncQbar (dehomog P.C) ≠ 0 := by
    unfold toRatFuncQbar
    exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr
      ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr P.generic)
  have hc : dehomog (linSubst p q r s P.C) ≠ 0 := by
    intro hz
    have hh := hlin P.homC
    rw [hz] at hh
    exact mul_ne_zero (pow_ne_zero _ hb) ((map_ne_zero_iff φ φ.injective).mpr hne)
      (hh.symm.trans (by simp [toRatFuncQbar]))
  have hpoly : pullback3 (homogBiv g g.totalDegree)
      (linSubst p q r s P.A) (linSubst p q r s P.B) (linSubst p q r s P.C) = 0 := by
    apply eq_zero_of_evalInt_eq_zero
    intro u v
    rw [evalInt_pullback3,evalInt_linSubst,evalInt_linSubst,evalInt_linSubst,
      ← evalInt_pullback3,P.onCurve]
    simp [evalInt]
  refine ⟨⟨_,_,_,P.positive,isHomogeneous_linSubst P.homA p q r s,
    isHomogeneous_linSubst P.homB p q r s,isHomogeneous_linSubst P.homC p q r s,hc,
    maxCoeff2_linSubst_homog_le P.homA P.heightA hp hq hr hs,
    maxCoeff2_linSubst_homog_le P.homB P.heightB hp hq hr hs,
    maxCoeff2_linSubst_homog_le P.homC P.heightC hp hq hr hs,
    P.free_after p q r s hd,hpoly,?_⟩,rfl,rfl,rfl⟩
  rw [hlin P.homA,hlin P.homB,hlin P.homC,mul_div_mul_left _ _ (pow_ne_zero _ hb),
    mul_div_mul_left _ _ (pow_ne_zero _ hb),← map_div₀,← map_div₀]
  exact hgen _ _ P.birational

end Smale5.Paper
