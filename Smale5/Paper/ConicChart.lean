/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Paper.ConicModel

/-! # The standard conic projection reaches the affine chart -/
set_option autoImplicit false
noncomputable section
namespace Smale5.Paper
open Polynomial
private abbrev K := AlgebraicNumbers
private abbrev L := RatFunc K

private def pencil (l r : Triple) (u v : ℤ) : Triple :=
  (u*l.1+v*r.1,u*l.2.1+v*r.2.1,u*l.2.2+v*r.2.2)

private theorem polar_pencil (a b c d e f : ℤ) (p l r : Triple) (u v : ℤ) :
    ternaryQuadPolar a b c d e f p (pencil l r u v) =
      u * ternaryQuadPolar a b c d e f p l + v * ternaryQuadPolar a b c d e f p r := by
  rw [← ternaryQuadPolarR_int,← ternaryQuadPolarR_int,← ternaryQuadPolarR_int]
  unfold ternaryQuadPolarR pencil
  dsimp only
  ring

theorem affine_chart {a b c d e f : ℤ} {p : Triple}
    (hd : hessDet a b c d e f ≠ 0) (hn : p ≠ (0,0,0))
    (hp : ternaryQuad a b c d e f p = 0) :
    let (l,r) := conicDirectionBasis p
    let (_,_,C) := conicProjectPoly a b c d e f p l r
    dehomog C ≠ 0 := by
  let l := (conicDirectionBasis p).1
  let r := (conicDirectionBasis p).2
  let T := conicProjectPoly a b c d e f p l r
  let i := ternaryQuadPolar a b c d e f p l
  let j := ternaryQuadPolar a b c d e f p r
  have hnij : i ≠ 0 ∨ j ≠ 0 := conicPolar_ne_zero_of_nonsingular a b c d e f p hn
    (smooth_of_det hd hn hp)
  have he (u v : ℤ) :
      (evalInt T.1 u v,evalInt T.2.1 u v,evalInt T.2.2 u v) =
        conicProject a b c d e f p (pencil l r u v) :=
    evalInt_conicProjectPoly a b c d e f p l r u v
  have hl (u v : ℤ) : ternaryQuadPolar a b c d e f p (pencil l r u v) = u*i+v*j :=
    polar_pencil _ _ _ _ _ _ _ _ _ _ _
  have hom : T.2.2.IsHomogeneous 2 := (isHomogeneous_conicProjectPoly a b c d e f p l r).2.2
  apply dehomog_ne_zero hom
  intro hc
  have hz (u v : ℤ) : ternaryQuad a b c d e f (pencil l r u v)*p.2.2 -
      (u*i+v*j)*(pencil l r u v).2.2 = 0 := by
    have hh := congrArg (fun t : Triple => t.2.2) (he u v)
    change evalInt T.2.2 u v = ternaryQuad a b c d e f (pencil l r u v)*p.2.2 -
      ternaryQuadPolar a b c d e f p (pencil l r u v)*(pencil l r u v).2.2 at hh
    rw [hl,hc] at hh
    exact hh.symm.trans (by simp [evalInt])
  by_cases h : p.2.2 = 0
  · have hr : r.2.2 = 1 ∧ l.2.2 = 0 := by
      unfold r l conicDirectionBasis
      split_ifs with h₁ h₂
      · simp
      · simp
      · exact False.elim (hn (Prod.ext (not_ne_iff.mp h₁) (Prod.ext (not_ne_iff.mp h₂) h)))
    have h₁ := hz 0 1
    have h₂ := hz 1 1
    simp [pencil,h,hr.1,hr.2] at h₁ h₂
    exact hnij.elim (fun hi => hi (by omega)) (fun hj => hj h₁)
  · have hpol : j*i+(-i)*j = 0 := by ring
    have hq := hz j (-i)
    rw [hpol,zero_mul,sub_zero] at hq
    have hw := (mul_eq_zero.mp hq).resolve_right h
    have hzero := he j (-i)
    simp only [conicProject,hl,hpol,hw,zero_mul,sub_zero,Prod.mk.injEq] at hzero
    have hh : (j:K) ≠ 0 ∨ ((-i:ℤ):K) ≠ 0 :=
      hnij.elim (fun hi => Or.inr (Int.cast_ne_zero.mpr (neg_ne_zero.mpr hi)))
        (fun hj => Or.inl (Int.cast_ne_zero.mpr hj))
    have hfree : evalQbar T.1 (j:K) ((-i:ℤ):K) ≠ 0 ∨
        evalQbar T.2.1 (j:K) ((-i:ℤ):K) ≠ 0 ∨ evalQbar T.2.2 (j:K) ((-i:ℤ):K) ≠ 0 :=
      projection_free hd hn hp _ _ hh
    simp only [evalQbar_int_eq,hzero.1,hzero.2.1,hzero.2.2,Int.cast_zero,ne_eq,
      not_true_eq_false,or_self] at hfree

theorem InverseParameter.generates {A B C : IntBivPoly}
    (hi : InverseParameter A B C) (hc : dehomog C ≠ 0) :
    IntermediateField.adjoin K
      ({toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C),
        toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C)} : Set L) = ⊤ := by
  let u := toRatFuncQbar (dehomog A)
  let v := toRatFuncQbar (dehomog B)
  let w := toRatFuncQbar (dehomog C)
  let S := IntermediateField.adjoin K ({u/w,v/w} : Set L)
  have hw : w ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr
    ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr hc)
  have hlin (i j k : ℤ) : ((i:L)*u+j*v+k*w)/w ∈ S := by
    rw [add_div,add_div,mul_div_assoc,mul_div_assoc,mul_div_cancel_right₀ _ hw]
    exact add_mem (add_mem (mul_mem (intCast_mem S i)
      (IntermediateField.mem_adjoin_pair_left K (u/w) (v/w)))
      (mul_mem (intCast_mem S j) (IntermediateField.mem_adjoin_pair_right K (u/w) (v/w))))
      (intCast_mem S k)
  obtain ⟨l,m,n,i,j,k,_,he⟩ := hi
  apply adjoin_eq_top_of_ratFunc_X_mem
  change ratFuncX ∈ S
  have hm := div_mem (hlin l m n) (hlin i j k)
  rw [div_div_div_cancel_right₀ hw] at hm
  change algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) X ∈ S
  rw [← he]
  exact hm

end Smale5.Paper
