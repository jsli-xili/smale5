/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Wild.DVR
import Smale5.Series.Wild.Cubic
import Mathlib.RingTheory.Valuation.Discrete.Basic

/-! # Cubic wild coefficient estimate for a monic polynomial over a formal disk -/
set_option autoImplicit false
noncomputable section
namespace Smale5.WildBranches
open TameBranches Polynomial
open scoped PowerSeries
variable {K Γ : Type*} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) [IsDiscreteValuationRing v.valuationSubring] {d ν p : ℕ}

theorem wild_formal (hw : v (d.factorial : K) < 1)
    (hp : p.Prime) (hpv : v (p : K) < 1) (hpd : p ≤ d)
    {P : K⟦X⟧[X]} (hm : P.Monic) (hd : P.natDegree = d)
    (hint : ∀ j i, v (PowerSeries.coeff i (P.coeff j)) ≤ 1)
    (hn : PowerSeries.coeff ν (discrRes P d) ≠ 0)
    (hl : ∀ i < ν, PowerSeries.coeff i (discrRes P d) = 0)
    (hmax : ∀ i, v (PowerSeries.coeff i (discrRes P d)) ≤
      v (PowerSeries.coeff ν (discrRes P d)))
    {y : K⟦X⟧} (hy : P.eval y = 0) (n : ℕ) :
    v (PowerSeries.coeff n y) * (v ((d.factorial : K)^((d+ν+1)^3)))^n ≤ 1 := by
  let O := v.valuationSubring
  let φ := algebraMap O K
  let ψ := PowerSeries.map φ
  have ho : v.Integers O := Valuation.valuationSubring.integers v
  have hw' : ¬ IsUnit (d.factorial : O) := by
    rw [ho.isUnit_iff_valuation_eq_one,map_natCast]
    exact hw.ne
  have hlift : P ∈ lifts ψ := by
    rw [lifts_iff_coeff_lifts]
    intro j
    refine ⟨PowerSeries.mk (fun i => (⟨PowerSeries.coeff i (P.coeff j),hint j i⟩ : O)),?_⟩
    ext i
    unfold ψ
    rw [PowerSeries.coeff_map,PowerSeries.coeff_mk]
    rfl
  obtain ⟨Q,hQ,_,hmon⟩ := lifts_and_degree_eq_and_monic hlift hm
  have hdeg : Q.natDegree = d := by rw [← hmon.natDegree_map ψ,hQ,hd]
  have hc (i : ℕ) : φ (PowerSeries.coeff i (discrRes Q d)) =
      PowerSeries.coeff i (discrRes P d) := by
    rw [← hQ,← discrRes_map]
    exact (PowerSeries.coeff_map φ _ _).symm
  have hn' : PowerSeries.coeff ν (discrRes Q d) ≠ 0 :=
    fun h => hn ((hc ν).symm.trans (by rw [h,map_zero]))
  have hl' (i : ℕ) (hi : i < ν) : PowerSeries.coeff i (discrRes Q d) = 0 := by
    apply (show Function.Injective φ from IsFractionRing.injective _ _)
    rw [hc,hl i hi,map_zero]
  have hm' (i : ℕ) : PowerSeries.coeff ν (discrRes Q d) ∣ PowerSeries.coeff i (discrRes Q d) := by
    apply ho.dvd_of_le
    change v (φ _) ≤ v (φ _)
    rw [hc,hc]
    exact hmax i
  have hy' : (Q.map ψ).eval y = 0 := by rw [hQ,hy]
  obtain ⟨b,hb⟩ := scaled_coefficient hw' hmon hdeg (hp.pos.trans_le hpd) hn' hl' hm' hy' n
  apply wild_cubic_of_scaled v hp hpv hpd
  rw [← hb]
  exact ho.map_le_one b

end Smale5.WildBranches
