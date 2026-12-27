/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.CornerBranches
import Smale5.Series.GapDiscriminant
import Smale5.Series.OppositeDisks

/-! # Exact first nonzero translated resultant for a finite corner -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial ResultantPrecision
open scoped PowerSeries
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {G : Polynomial (Polynomial K)} {d ν a : ℕ}

namespace BranchChart
variable (b : BranchChart v G d)

def residuePoly := mapBivPoly (reduce v) b.H

def denominator := (shiftRes b.residuePoly d).coeff (eqCount b.r)

theorem split_disk : b.residuePoly.map (toDisk _ b.he) = branchPoly b.r := by
  rw [toDisk,← Polynomial.map_map]
  exact b.split

theorem shift_coeff (j : ℕ) :
    toDisk _ b.he ((shiftRes b.residuePoly d).coeff j) =
      (shiftRes (branchPoly b.r) d).coeff j := by
  rw [← coeff_map,shiftRes_map,b.split_disk]

theorem denominator_disk :
    toDisk _ b.he b.denominator = reducedProduct b.r :=
  (b.shift_coeff _).trans (shiftRes_lead b.r)

theorem denominator_ne : b.denominator ≠ 0 := by
  intro h
  have he := b.denominator_disk
  rw [h,map_zero] at he
  exact reducedProduct_ne b.r he.symm

theorem lower_zero (n : ℕ) (hn : n < eqCount b.r) :
    (shiftRes b.residuePoly d).coeff n = 0 := by
  apply toDisk_injective b.he
  rw [b.shift_coeff,map_zero,eqCount_first b.r n hn]

theorem shift_degree : (shiftRes b.residuePoly d).coeff d = res b.residuePoly d := by
  apply toDisk_injective b.he
  rw [b.shift_coeff,res,← resultant_map_map,← derivative_map,b.split_disk,
    shiftRes_at_degree]

theorem res_unit_iff (hf : FiniteSplitCorner v G d ν a) :
    res b.residuePoly d ≠ 0 ↔ v ((res G d).coeff ν) = 1 := by
  have ht (i : ℕ) : (res b.residuePoly d).coeff i ≠ 0 ↔ v ((res G d).coeff i) = 1 := by
    unfold residuePoly
    rw [← map_res, reduce_ne_zero]
    have he := map_res (d := d) v.valuationSubring.subtype b.H i
    rw [b.lift] at he
    rw [← he]
    rfl
  have hv : v ((res G d).coeff ν) ≤ 1 := by
    have he := map_res (d := d) v.valuationSubring.subtype b.H ν
    rw [b.lift] at he
    rw [← he]
    exact (Valuation.mem_valuationSubring_iff v _).mp (Subtype.property _)
  constructor
  · intro hn
    by_contra he
    apply hn
    ext i
    rw [coeff_zero]
    by_contra hne
    have hu := (ht i).mp hne
    rcases lt_trichotomy i ν with h | rfl | h
    · rw [hf.strict.2.1 i h,map_zero] at hu
      exact zero_ne_one hu
    · exact he hu
    · exact (hf.strict.2.2 i h).not_ge (hv.trans_eq hu.symm)
  · intro h
    exact fun hz => (ht ν).mpr h (by rw [hz,coeff_zero])

theorem eqCount_unit_iff (hf : FiniteSplitCorner v G d ν a) :
    eqCount b.r = d ↔ v ((res G d).coeff ν) = 1 := by
  rw [← b.res_unit_iff hf,← b.shift_degree]
  constructor
  · intro he
    have hh := b.denominator_ne
    unfold denominator at hh
    rwa [he] at hh
  · intro hh
    exact le_antisymm (le_of_not_gt (fun h => hh (b.lower_zero d h))) (degree_le_eqCount _)

end BranchChart
end Smale5.TameBranches
