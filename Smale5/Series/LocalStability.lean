/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.GapGauss

/-! # An integral split above a simple fiber precludes a shift drop -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
open scoped PowerSeries
variable {K : Type*} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ)))
    {d : ℕ} {F : Polynomial (Polynomial K)}

def ConstantPeak (D : K[X]) : Prop :=
  D.coeff 0 ≠ 0 ∧ ∀ n : ℕ, v (D.coeff n) ≤ v (D.coeff 0)

def IntegralAtUnit (d : ℕ) : Prop :=
  ∀ F : Polynomial (Polynomial K), F.Monic → F.natDegree = d →
    (∀ j n, v ((F.coeff j).coeff n) ≤ 1) → F.coeff (d-1) = 0 →
    (∃ j < d, v ((F.coeff j).coeff 0) = 1) → ConstantPeak v (discrRes F d) →
    ∀ r : PowerSeries K, (F.map coeToPowerSeries.ringHom).eval r = 0 →
    ∀ n, v (PowerSeries.coeff n r) ≤ 1

theorem stability_origin [CharZero K] (hroot : IntegralAtUnit v d)
    (hf : F.Monic) (hd : F.natDegree = d)
    (hint : ∀ j n, v ((F.coeff j).coeff n) ≤ 1) (ht : F.coeff (d-1) = 0)
    (hunit : ∃ j < d, v ((F.coeff j).coeff 0) = 1) (hp : ConstantPeak v (discrRes F d))
    (hsp : (F.map (evalRingHom 0)).Splits)
    {b : ℕ} (hlo : ∀ i < b, ∀ n, v (((shiftRes F d).coeff i).coeff n) < 1)
    (hu : ¬ ∀ n, v (((shiftRes F d).coeff b).coeff n) < 1) :
    ¬ v (((shiftRes F d).coeff b).coeff 0) < 1 := by
  let A := v.valuationSubring
  let q := IsLocalRing.residue A
  obtain ⟨r,hr⟩ := formal_split hf hd hsp (by rw [← coeff_zero_eq_eval_zero]; exact hp.1)
  have hi (i : Fin d) : ∀ n, v (PowerSeries.coeff n (r i)) ≤ 1 := by
    refine hroot F hf hd hint ht hunit hp (r i) ?_
    rw [hr,branchPoly,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  let a := fun i : Fin d => PowerSeries.mk (fun n =>
    (⟨PowerSeries.coeff n (r i),(Valuation.mem_valuationSubring_iff v _).mpr (hi i n)⟩ : A))
  let s := fun i => PowerSeries.map q (a i)
  have ha (i : Fin d) : PowerSeries.map A.subtype (a i) = r i := by
    ext n
    unfold a
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    rfl
  have he : (branchPoly a).map (PowerSeries.map A.subtype) =
      F.map coeToPowerSeries.ringHom := by
    rw [hr,branchPoly_map,funext ha]
  have hD : DominantOrigin v (PowerSeries.map A.subtype (discrRes (branchPoly a) d)) := by
    rw [discrRes_map,he,← discrRes_map]
    simpa only [DominantOrigin,ConstantPeak,coeToPowerSeries.ringHom_apply,coeff_coe] using hp
  have sep : ∀ i j, s i ≠ s j → PowerSeries.constantCoeff (s i) ≠ PowerSeries.constantCoeff (s j) :=
    reduction_separated v a hD
  have hc (j n : ℕ) : PowerSeries.coeff n ((shiftRes (branchPoly s) d).coeff j) = 0 ↔
      v (((shiftRes F d).coeff j).coeff n) < 1 := by
    have h1 := shiftRes_map (d := d) (PowerSeries.map A.subtype) (branchPoly a)
    rw [he,← shiftRes_map] at h1
    have h2 := shiftRes_map (d := d) (PowerSeries.map q) (branchPoly a)
    rw [branchPoly_map] at h2
    have h3 := congrArg (fun P => PowerSeries.coeff n (Polynomial.coeff P j)) h1
    simp only [coeff_map,PowerSeries.coeff_map,coeToPowerSeries.ringHom_apply,coeff_coe] at h3
    unfold s
    rw [← h2,coeff_map,PowerSeries.coeff_map,← h3]
    exact residue_zero_iff v _
  have hlow (i : ℕ) (hi : i < b) : (shiftRes (branchPoly s) d).coeff i = 0 := by
    ext n
    rw [map_zero]
    exact (hc i n).mpr (hlo i hi n)
  have hn : (shiftRes (branchPoly s) d).coeff b ≠ 0 := by
    intro hz
    exact hu (fun n => (hc b n).mp (by rw [hz,map_zero]))
  exact fun h => constant_visible s sep hlow hn ((hc b 0).mpr h)

end Smale5.TameBranches
