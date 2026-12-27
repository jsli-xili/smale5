/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Paper.Denominator

/-! # The number of points at infinity is the same before and after normalization -/
set_option autoImplicit false
noncomputable section
namespace Smale5.Paper
open Polynomial
private abbrev K := AlgebraicNumbers
private abbrev L := RatFunc K

def poles (P Q R : IntBivPoly) : Set (CurvePlace L) :=
  {v | 1 < v.1 (toRatFuncQbar (dehomog P) / toRatFuncQbar (dehomog R)) ∨
    1 < v.1 (toRatFuncQbar (dehomog Q) / toRatFuncQbar (dehomog R))}

theorem Forms.count {g : IntBivPoly} {m H r : ℕ} (p : Forms g m H)
    (hx : 1 ≤ g.degreeOf 0) (hy : 1 ≤ g.degreeOf 1) (ht : HasCurveType g 0 r) :
    (poles p.A p.B p.C).encard = r := by
  obtain ⟨hg,Ω,_,_,x,y,htrans,hadj,hon,_,hcard⟩ := ht
  obtain ⟨e,he₁,he₂⟩ := algEquiv_of_birational_param hg hx hy htrans hadj hon
    (transcendental_or_of_adjoin_eq_top p.birational) p.birational
    (aeval_toAlgClosure_eq_zero_of_pullback3 le_rfl p.generic p.onCurve)
  unfold poles
  rw [← he₁,← he₂]
  exact (placesAtInf_encard_eq_of_algEquiv e x y).trans hcard

theorem Forms.few_roots {g : IntBivPoly} {m H : ℕ} (p : Forms g m H) :
    (projRoots p.C).encard ≤ (poles p.A p.B p.C).encard := by
  have hn : p.C ≠ 0 := by
    intro he
    exact p.generic (by rw [he]; simp [dehomog])
  exact projRoots_encard_le_placesAtInf p.homA p.homB p.homC hn p.free

private theorem finite_value (P : IntBivPoly) (t : K) :
    (ratFuncPlaceFin t).1 (toRatFuncQbar (dehomog P)) ≤ 1 := by
  unfold toRatFuncQbar
  by_cases h : (dehomog P).map (Int.castRingHom K) = 0
  · rw [h,map_zero,map_zero]; exact zero_le
  rw [ratFuncPlaceFin_toRat t _ h,← WithZero.exp_zero,WithZero.exp_le_exp]
  omega

theorem single_pole {A B C : IntBivPoly} {c : ℤ} {m : ℕ} (hc : c ≠ 0)
    (he : C = MvPolynomial.C c * varY ^ m) :
    (poles A B C).encard ≤ 1 := by
  have hC : toRatFuncQbar (dehomog C) = algebraMap K L (c:K) := by
    rw [he]
    have hcast : MvPolynomial.eval₂ Polynomial.C ![X,(1 : ℤ[X])] (c : IntBivPoly) = (c:ℤ[X]) :=
      map_intCast (MvPolynomial.eval₂Hom Polynomial.C ![X,(1 : ℤ[X])]) c
    simp [varY,dehomog,toRatFuncQbar,hcast]
  have sub : poles A B C ⊆ {ratFuncPlaceInf} := by
    intro v hv
    rcases ratFunc_place_eq_inf_or_fin v with h|⟨t,rfl⟩
    · exact h
    · have hsmall (F : IntBivPoly) :
          (ratFuncPlaceFin t).1 (toRatFuncQbar (dehomog F) / toRatFuncQbar (dehomog C)) ≤ 1 := by
        rw [map_div₀,hC,(ratFuncPlaceFin t).2.2 _ (Int.cast_ne_zero.mpr hc),div_one]
        exact finite_value F t
      rcases hv with h|h
      · exact False.elim ((hsmall A).not_gt h)
      · exact False.elim ((hsmall B).not_gt h)
  exact (Set.encard_le_encard sub).trans_eq (Set.encard_singleton _)

private theorem pair_le {C : IntBivPoly} (x y : Option K)
    (hne : x ≠ y) (hx : x ∈ projRoots C) (hy : y ∈ projRoots C) :
    2 ≤ (projRoots C).encard := by
  have hs : ({x,y} : Set (Option K)) ⊆ projRoots C := by
    intro a ha
    rcases Set.mem_insert_iff.mp ha with h|h
    · exact h.symm ▸ hx
    · exact (Set.mem_singleton_iff.mp h).symm ▸ hy
  have h := Set.encard_le_encard hs
  rw [Set.encard_insert_of_notMem (by simpa using hne),Set.encard_singleton] at h
  exact h

theorem double_pole {C : IntBivPoly} {m b : ℕ} (hd : Denominator C m 2 b) :
    2 ≤ (projRoots C).encard := by
  obtain ⟨c,_,⟨h,_⟩ | ⟨_,i,j,hi,hj,_,rfl⟩ | ⟨_,e,D,he,_,hD,_,rfl⟩⟩ := hd
  · omega
  · apply pair_le none (some 0) (by simp)
    · change evalQbar _ 1 0 = 0
      simp [evalQbar,toAlgClosure,varX,varY,zero_pow (by omega : j ≠ 0)]
    · change evalQbar _ 0 1 = 0
      simp [evalQbar,toAlgClosure,varX,varY,zero_pow (by omega : i ≠ 0)]
  · obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (D:K) (by decide : 0 < 2)
    have ht' : t ≠ 0 := by
      intro hz
      have h0 : D = 0 := Int.cast_eq_zero.mp (by simpa [hz] using ht.symm : (D:K) = 0)
      exact hD ⟨0,by rw [h0,mul_zero]⟩
    have hne : t ≠ -t := by
      intro h
      apply ht'
      exact (mul_eq_zero.mp (show 2*t = 0 by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp h)).resolve_left (by norm_num)
    apply pair_le (some t) (some (-t)) (by simpa using hne)
    · change evalQbar _ t 1 = 0
      simp [evalQbar,toAlgClosure,varX,varY,ht,zero_pow (by omega : e ≠ 0)]
    · change evalQbar _ (-t) 1 = 0
      simp [evalQbar,toAlgClosure,varX,varY,ht,zero_pow (by omega : e ≠ 0)]

end Smale5.Paper
