/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.ProperCollision
import Smale5.Series.SimpleBranches
import Smale5.Local.PowerSeriesGaussLemma

/-! # The constant-term size of the discriminant controls each gap -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
open scoped PowerSeries
variable {K : Type*} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) {d : ℕ}

def DominantOrigin (D : PowerSeries K) : Prop :=
  PowerSeries.coeff 0 D ≠ 0 ∧
  ∀ n : ℕ, v (PowerSeries.coeff n D) ≤ v (PowerSeries.coeff 0 D)

theorem dominant_factor (a D : PowerSeries v.valuationSubring) (ha : a ∣ D)
    (hD : DominantOrigin v (PowerSeries.map v.valuationSubring.subtype D)) :
    DominantOrigin v (PowerSeries.map v.valuationSubring.subtype a) := by
  obtain ⟨b,rfl⟩ := ha
  let f := PowerSeries.map v.valuationSubring.subtype
  let w := fun p : PowerSeries v.valuationSubring => fun n => PowerSeries.coeff n (f p)
  have he : cauchyMul (w a) (w b) = w (a*b) := by
    funext n
    unfold w
    rw [map_mul,PowerSeries.coeff_mul,cauchyMul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (f a) * PowerSeries.coeff j (f b)) n]
  have hi (p : PowerSeries v.valuationSubring) (n : ℕ) : v (w p n) ≤ 1 := by
    unfold w f
    rw [PowerSeries.coeff_map]
    exact (Valuation.mem_valuationSubring_iff v _).mp (Subtype.property _)
  obtain ⟨i,j,hij,hi0,_,_,_,ha',_⟩ := unitDisc_preserved_by_two_series_product v
    (hi a) (hi b) he (ν := 0) hD.1 (by intro n hn; omega) hD.2
  have hh : i = 0 := by omega
  subst i
  exact ⟨hi0,ha'⟩

theorem reduction_separated (r : Fin d → PowerSeries v.valuationSubring)
    (hD : DominantOrigin v (PowerSeries.map v.valuationSubring.subtype
      (discrRes (branchPoly r) d))) :
    let s := fun i => PowerSeries.map (IsLocalRing.residue v.valuationSubring) (r i)
    ∀ i j, s i ≠ s j → PowerSeries.constantCoeff (s i) ≠ PowerSeries.constantCoeff (s j) := by
  intro s i j hne he
  have hij : i ≠ j := by rintro rfl; exact hne rfl
  have hdiv : r i - r j ∣ discrRes (branchPoly r) d := by
    rw [discrRes,resultant_branch]
    exact dvd_trans (Finset.dvd_prod_of_mem (fun l => r i - r l)
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩))
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have hg := (dominant_factor v _ _ hdiv hD).2
  have hz : PowerSeries.coeff 0
      (PowerSeries.map (IsLocalRing.residue v.valuationSubring) (r i - r j)) = 0 := by
    rw [map_sub,PowerSeries.coeff_zero_eq_constantCoeff,map_sub]
    exact sub_eq_zero.mpr he
  rw [PowerSeries.coeff_map,residue_zero_iff v] at hz
  apply hne
  apply sub_eq_zero.mp
  unfold s
  rw [← map_sub]
  ext n
  specialize hg n
  rw [PowerSeries.coeff_map,PowerSeries.coeff_map] at hg
  rw [PowerSeries.coeff_map,map_zero,residue_zero_iff v]
  exact hg.trans_lt hz

theorem constant_visible {k : Type*} [Field k] (s : Fin d → PowerSeries k)
    (h : ∀ i j, s i ≠ s j → PowerSeries.constantCoeff (s i) ≠ PowerSeries.constantCoeff (s j))
    {b : ℕ} (hlo : ∀ i < b, (shiftRes (branchPoly s) d).coeff i = 0)
    (hu : (shiftRes (branchPoly s) d).coeff b ≠ 0) :
    PowerSeries.coeff 0 ((shiftRes (branchPoly s) d).coeff b) ≠ 0 := by
  classical
  have hb : b = eqCount s := by
    rcases lt_trichotomy b (eqCount s) with hlt | h' | hgt
    · exact (hu (eqCount_first s b hlt)).elim
    · exact h'
    · exact (reducedProduct_ne s ((shiftRes_lead s).symm.trans (hlo _ hgt))).elim
  rw [hb,shiftRes_lead,PowerSeries.coeff_zero_eq_constantCoeff,reducedProduct,map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  rw [gap,map_sub]
  exact sub_ne_zero.mpr (h _ _ (Finset.mem_filter.mp hp).2)

end Smale5.TameBranches
