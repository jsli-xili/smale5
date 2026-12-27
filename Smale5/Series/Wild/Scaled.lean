/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Wild.Constant

/-! # A monic integral equation for each scaled coefficient of a formal root -/
set_option autoImplicit false
noncomputable section
namespace Smale5.WildBranches
open Polynomial TameBranches
open scoped PowerSeries
variable {O k : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field k] [CharZero k] [IsAlgClosed k] (φ : O →+* k) (hφ : Function.Injective φ)
    {d : ℕ}

include hφ in
theorem scaled_monic (hw : ¬ IsUnit (d.factorial : O))
    {P : O⟦X⟧[X]} (hm : P.Monic) (hd : P.natDegree = d) (hd0 : 0 < d)
    {ν : ℕ} {a : O} (ha : a ≠ 0) (hΔ : discrRes P d ∣ PowerSeries.C a * PowerSeries.X ^ ν)
    {y : k⟦X⟧} (hy : (P.map (PowerSeries.map φ)).eval y = 0) (n : ℕ) :
    ∃ Q : O[X], Q.Monic ∧ (Q.map φ).eval
      ((d.factorial : k)^(d * cost d n) *
        ((diagonal d n : k) * PowerSeries.coeff n y)) = 0 := by
  let ψ := PowerSeries.map φ
  have hf : (P.map ψ).natDegree = d := (hm.natDegree_map ψ).trans hd
  obtain ⟨e,he,hek,r,hr⟩ := split_after_ramification (hm.map ψ) hf
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
  have hs : ∃ i, ram k he y = r i := by
    have hh := congrArg (ram k he) hy
    rw [← eval_map_apply,map_zero,hr,eval_prod,Finset.prod_eq_zero_iff] at hh
    obtain ⟨i,_,hi⟩ := hh
    exact ⟨i,sub_eq_zero.mp (by simpa only [eval_sub,eval_X,eval_C] using hi)⟩
  obtain ⟨i,hi⟩ := hs
  have hz (j : Fin d) : ∃ w : k⟦X⟧, PowerSeries.X^(e*n) * w =
      (d.factorial : k⟦X⟧)^(d * cost d n) * filterEuler (theta e) n (r j) d := by
    obtain ⟨w,hw⟩ := filtered_divisible hek hr j n
    exact ⟨(d.factorial : k⟦X⟧)^(d * cost d n)*w,by rw [hw,mul_left_comm]⟩
  choose w hw' using hz
  obtain ⟨Q,hQ,hroot⟩ := constant_equation φ hφ he hw hm hd hd0 hr ha hΔ n hw'
  refine ⟨Q,hQ,?_⟩
  have hc := congrArg (PowerSeries.coeff (e*n)) (hw' i)
  have hc0 : PowerSeries.coeff (e*n) (PowerSeries.X^(e*n)*w i) =
      PowerSeries.constantCoeff (w i) := by
    simpa only [zero_add,PowerSeries.coeff_zero_eq_constantCoeff_apply] using
      PowerSeries.coeff_X_pow_mul (w i) (e*n) 0
  rw [hc0,← hi,← Nat.cast_pow,coeff_nat_mul,Nat.cast_pow,coeff_target he hek] at hc
  rw [← hc]
  exact hroot i

end Smale5.WildBranches
