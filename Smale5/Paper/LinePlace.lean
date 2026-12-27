/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Paper.PoleCount
import Smale5.Paper.Conics

/-! # A degree-one affine curve has one place at infinity, including an axis-parallel line -/
set_option autoImplicit false
noncomputable section
namespace Smale5.Paper
open Polynomial
private abbrev K := AlgebraicNumbers
private abbrev L := RatFunc K

theorem line_eq {g : IntBivPoly} (hd : g.totalDegree ≤ 1) :
    g = MvPolynomial.C (coeffIJ g 0 0) +
      MvPolynomial.C (coeffIJ g 1 0) * varX + MvPolynomial.C (coeffIJ g 0 1) * varY := by
  apply sub_eq_zero.mp
  apply eq_zero_of_evalInt_eq_zero
  intro u v
  change MvPolynomial.eval ![u,v] _ = _
  rw [map_sub]
  apply sub_eq_zero.mpr
  simpa [evalInt,varX,varY] using evalInt_of_totalDegree_le_one hd u v

theorem line_coeff {g : IntBivPoly} (hd : g.totalDegree ≤ 1)
    (hg : IsAbsIrreducible g) :
    coeffIJ g 1 0 ≠ 0 ∨ coeffIJ g 0 1 ≠ 0 := by
  by_contra! h
  have he := line_eq hd
  rw [h.1,h.2,map_zero,zero_mul,zero_mul,add_zero,add_zero] at he
  have hc : toAlgClosure g = MvPolynomial.C ((coeffIJ g 0 0 : ℤ) : K) := by
    conv_lhs => rw [he]
    simp [toAlgClosure]
  by_cases hz : coeffIJ g 0 0 = 0
  · exact hg.ne_zero (by rw [hc,hz];simp)
  · exact hg.not_isUnit (hc.symm ▸ (isUnit_iff_ne_zero.mpr
      (Int.cast_ne_zero.mpr hz : ((coeffIJ g 0 0 : ℤ):K) ≠ 0)).map MvPolynomial.C)

theorem sumsq_ne {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) : a^2+b^2 ≠ 0 := by
  rcases h with ha|hb
  · nlinarith [sq_pos_of_ne_zero ha]
  · nlinarith [sq_pos_of_ne_zero hb]

private theorem field_from_line {Ω : Type} [Field Ω] [Algebra K Ω] [CharZero Ω]
    (x y : Ω) (a b c : ℤ) (hd : a^2+b^2 ≠ 0)
    (he : (c:Ω) + a*x + b*y = 0)
    (ht : Transcendental K x ∨ Transcendental K y)
    (hadj : IntermediateField.adjoin K ({x,y} : Set Ω) = ⊤) :
    ∃ φ : L ≃ₐ[K] Ω, φ ratFuncX = b*x-a*y := by
  let t := b*x-a*y
  let D := a^2+b^2
  have hn : (D:Ω) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hx : x = (b*t - ↑(a*c:ℤ))/(D:Ω) := by
    apply (eq_div_iff hn).mpr
    unfold D t
    push_cast
    linear_combination (a:Ω)*he
  have hy : y = (-a*t - ↑(b*c:ℤ))/(D:Ω) := by
    apply (eq_div_iff hn).mpr
    unfold D t
    push_cast
    linear_combination (b:Ω)*he
  have ha (z : ℤ) : IsAlgebraic K (z:Ω) := by
    rw [← map_intCast (algebraMap K Ω) z]
    exact isAlgebraic_algebraMap _
  have htr : Transcendental K t := by
    intro halg
    rcases ht with h|h
    · apply h
      rw [hx,div_eq_mul_inv]
      exact (((ha b).mul halg).sub (ha (a*c))).mul (ha D).inv
    · apply h
      rw [hy,div_eq_mul_inv]
      exact (((ha a).neg.mul halg).sub (ha (b*c))).mul (ha D).inv
  have hj : Function.Injective (aeval t : K[X] →ₐ[K] Ω) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hh
    exact htr ⟨p,hh,hp⟩
  let ψ : L →ₐ[K] Ω := IsFractionRing.liftAlgHom (g := (aeval t : K[X] →ₐ[K] Ω)) hj
  have hψ : ψ ratFuncX = t :=
    (show ψ ratFuncX = aeval t X from IsLocalization.lift_eq _ X).trans (aeval_X _)
  have ht' : t ∈ ψ.fieldRange := ⟨ratFuncX,hψ⟩
  have hs : ψ.fieldRange = ⊤ := by
    rw [eq_top_iff,← hadj,IntermediateField.adjoin_le_iff]
    intro u hu
    rcases Set.mem_insert_iff.mp hu with h|h
    · rw [h,hx]
      exact div_mem (sub_mem (mul_mem (intCast_mem _ _) ht') (intCast_mem _ _)) (intCast_mem _ _)
    · rw [Set.mem_singleton_iff.mp h,hy]
      exact div_mem (sub_mem (mul_mem (neg_mem (intCast_mem _ _)) ht') (intCast_mem _ _))
        (intCast_mem _ _)
  exact ⟨AlgEquiv.ofBijective ψ ⟨ψ.injective,AlgHom.fieldRange_eq_top.mp hs⟩,hψ⟩

theorem line_places {g : IntBivPoly} {r : ℕ} (hd : g.totalDegree ≤ 1)
    (ht : HasCurveType g 0 r) (hr : 1 ≤ r) : r = 1 := by
  obtain ⟨hg,Ω,_,_,x,y,htrans,hadj,hon,_,hcard⟩ := ht
  have : CharZero Ω := by
    refine ⟨fun m n h => Nat.cast_injective (R := K) ?_⟩
    apply (algebraMap K Ω).injective
    rw [map_natCast,map_natCast,h]
  let a := coeffIJ g 1 0
  let b := coeffIJ g 0 1
  let c := coeffIJ g 0 0
  have he : (c:Ω) + a*x + b*y = 0 := by
    rw [line_eq hd] at hon
    simpa [toAlgClosure,varX,varY,a,b,c] using hon
  have hD : a^2+b^2 ≠ 0 := sumsq_ne (line_coeff hd hg)
  obtain ⟨φ,hφ⟩ := field_from_line x y a b c hD he htrans hadj
  let A := MvPolynomial.C b * varX - MvPolynomial.C (a*c) * varY
  let B := MvPolynomial.C (-a) * varX - MvPolynomial.C (b*c) * varY
  let C := MvPolynomial.C (a^2+b^2) * varY
  have hsingle : (poles A B C).encard ≤ 1 :=
    single_pole (m := 1) hD (by rw [pow_one])
  have hcast (z : ℤ) : MvPolynomial.eval₂ Polynomial.C ![X,(1 : ℤ[X])] (z : IntBivPoly) = (z:ℤ[X]) :=
    map_intCast (MvPolynomial.eval₂Hom Polynomial.C ![X,(1 : ℤ[X])]) z
  have hx : φ (toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C)) = x := by
    rw [map_div₀]
    have hn : (a:Ω)^2+b^2 ≠ 0 := by exact_mod_cast hD
    simp [A,C,dehomog,toRatFuncQbar,varX,varY,hcast,show φ (algebraMap (Polynomial K) L X) = b*x-a*y from hφ]
    apply (div_eq_iff hn).mpr
    linear_combination -(a:Ω)*he
  have hy : φ (toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C)) = y := by
    rw [map_div₀]
    have hn : (a:Ω)^2+b^2 ≠ 0 := by exact_mod_cast hD
    simp [B,C,dehomog,toRatFuncQbar,varX,varY,hcast,show φ (algebraMap (Polynomial K) L X) = b*x-a*y from hφ]
    apply (div_eq_iff hn).mpr
    linear_combination -(b:Ω)*he
  rw [← hx,← hy,placesAtInf_encard_eq_of_algEquiv] at hcard
  have hh : (r:ENat) ≤ 1 := hcard.symm.trans_le hsingle
  exact Nat.le_antisymm (by exact_mod_cast hh) hr

end Smale5.Paper
