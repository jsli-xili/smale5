/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.BadFiber

/-! # Transport of a valuation and descent of the finite obstruction -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
variable {K E Γ Γ' : Type*} [Field K] [Field E]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Γ']
    {d : ℕ}

theorem extend_place (v : Valuation K Γ) (f : K →+* E) :
    ∃ W : ValuationSubring E, v.IsEquiv (W.valuation.comap f) := by
  let g := f.comp v.valuationSubring.subtype
  obtain ⟨W,hw,hl⟩ := IsLocalRing.exists_factor_valuationRing g
  let i := g.codRestrict W.toSubring hw
  let _ : IsLocalHom i := hl
  have hle (x : K) (hx : v x ≤ 1) : W.valuation (f x) ≤ 1 :=
    (W.valuation_le_one_iff _).mpr (hw ⟨x,hx⟩)
  have hlt (x : K) (hx : v x < 1) : W.valuation (f x) < 1 := by
    let a : v.valuationSubring := ⟨x,hx.le⟩
    have hm : a ∈ IsLocalRing.maximalIdeal v.valuationSubring :=
      (Valuation.mem_maximalIdeal_iff _ v).mpr hx
    apply (W.valuation_lt_one_iff (i a)).mp
    intro hu
    exact hm (isUnit_of_map_unit i a hu)
  refine ⟨W,Valuation.isEquiv_iff_val_le_one.mpr ?_⟩
  intro x
  refine ⟨hle x,fun hx => le_of_not_gt fun h => ?_⟩
  have hn : x ≠ 0 := by intro hz; rw [hz,map_zero] at h; exact h.not_ge zero_le
  have hi := hlt _ ((v.one_lt_val_iff hn).mp h)
  rw [map_inv₀] at hi
  exact ((W.valuation.one_lt_val_iff ((_root_.map_ne_zero f).mpr hn)).mpr hi).not_ge hx

theorem badFiber_of_map {v : Valuation K Γ} {w : Valuation E Γ'}
    {f : K →+* E} (hv : v.IsEquiv (w.comap f))
    {F : Polynomial (Polynomial K)} (hf : BadFiber w (mapBivPoly f F) d) :
    BadFiber v F d := by
  have hmi : Function.Injective (mapRingHom f) := Polynomial.map_injective _ f.injective
  have hm := monic_of_injective hmi hf.monic
  have hcoef (j n : ℕ) : v ((F.coeff j).coeff n) ≤ 1 := by
    apply hv.le_one_iff_le_one.mpr
    have hh := hf.integral j n
    rwa [mapBivPoly_coeff] at hh
  have hc (n : ℕ) : f ((discrRes F d).coeff n) =
      (discrRes (mapBivPoly f F) d).coeff n := by
    change _ = (discrRes (F.map (mapRingHom f)) d).coeff n
    rw [← discrRes_map]
    change _ = ((discrRes F d).map f).coeff n
    rw [coeff_map]
  have hs (i n : ℕ) :
      v (((shiftRes F d).coeff i).coeff n) < 1 ↔
      w (((shiftRes (mapBivPoly f F) d).coeff i).coeff n) < 1 := by
    rw [hv.lt_one_iff_lt_one]
    change w (f _) < 1 ↔ w ((((shiftRes (F.map (mapRingHom f)) d).coeff i).coeff n)) < 1
    rw [← shiftRes_map,coeff_map]
    change _ ↔ w ((((shiftRes F d).coeff i).map f).coeff n) < 1
    rw [coeff_map]
  refine ⟨hm,(hm.natDegree_map (mapRingHom f)).symm.trans hf.degree,hcoef,?_,?_,?_,?_,?_⟩
  · apply hmi
    rw [map_zero,← coeff_map]
    exact hf.traceZero
  · obtain ⟨i,hi,hu⟩ := hf.bottom
    rw [mapBivPoly_coeff] at hu
    exact ⟨i,hi,hv.eq_one_iff_eq_one.mpr hu⟩
  · exact fun hz => hf.nonzero ((hc 0).symm.trans (by rw [hz,map_zero]))
  · intro n
    apply (hv _ _).mpr
    change w (f _) ≤ w (f _)
    rw [hc,hc]
    exact hf.bound n
  · obtain ⟨b,hlo,hu,hz⟩ := hf.drop
    exact ⟨b,fun i hi n => (hs i n).mpr (hlo i hi n),
      fun h => hu (fun n => (hs b n).mp (h n)),(hs b 0).mpr hz⟩

end Smale5.TameBranches
