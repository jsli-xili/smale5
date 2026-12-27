/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.CornerJets
import Smale5.Series.FiniteResidue
import Smale5.Series.PuiseuxJets

/-!
# Realizing the finite-order obstruction for every finite tame corner

The same residue map and the same family of formal branches work at
every truncation order. The support statement does not require distinct roots.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial SeparatedJets
open scoped PowerSeries
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {G : Polynomial (Polynomial K)} {d ν a : ℕ}

structure BranchChart (v : Valuation K Γ) (G : Polynomial (Polynomial K)) (d : ℕ) where
  H : Polynomial (Polynomial v.valuationSubring)
  lift : mapBivPoly v.valuationSubring.subtype H = G
  e : ℕ
  he : e ≠ 0
  tame : (e : ResClosure v) ≠ 0
  r : Fin d → PowerSeries (ResClosure v)
  split : ((mapBivPoly (reduce v) H).map coeToPowerSeries.ringHom).map (ram _ he) =
    ∏ i, (X - C (r i))

theorem chart_exists (hw : v (d.factorial : K) = 1) (hf : FiniteSplitCorner v G d ν a) :
    Nonempty (BranchChart v G d) := by
  obtain ⟨H,hH,hm,hd,_⟩ := finite_residue v hf
  let P := mapBivPoly (reduce v) H
  have hp : P.Monic := hm.map (mapRingHom (reduce v))
  have hpd : P.natDegree = d := (hm.natDegree_map (mapRingHom (reduce v))).trans hd
  obtain ⟨e,he,hk,r,hs⟩ := split_after_ramification (hp.map coeToPowerSeries.ringHom)
    ((hp.natDegree_map _).trans hpd) (tame_residue v hw)
  exact ⟨H,hH,e,he,hk,r,hs⟩

variable (b : BranchChart v G d)

theorem BranchChart.support (B : ℕ) : MatchesSupport v G (jets b.r B) b.e B := by
  intro j _ n hn
  rw [jets_coeff b.r b.split B j n hn]
  by_cases hd : b.e ∣ n
  · have hh := mapBivPoly_coeff v.valuationSubring.subtype b.H j (n/b.e)
    rw [b.lift] at hh
    rw [ite_eq_left hd,mapBivPoly_coeff,reduce_ne_zero]
    change v (v.valuationSubring.subtype ((b.H.coeff j).coeff (n/b.e))) = 1 ↔ _
    rw [← hh]
    constructor
    · exact fun h => ⟨n/b.e, (Nat.div_mul_cancel hd).symm,h⟩
    · rintro ⟨t,rfl,ht⟩
      rwa [Nat.mul_div_cancel _ (Nat.pos_of_ne_zero b.he)]
  · rw [ite_eq_right hd]
    exact iff_of_false (not_not.mpr rfl) (by
      rintro ⟨t,ht,_⟩
      exact hd (ht ▸ dvd_mul_left _ _))

theorem BranchChart.varying (hw : v (d.factorial : K) = 1)
    (hf : FiniteSplitCorner v G d ν a) :
    ∃ i j, PowerSeries.constantCoeff (b.r i - b.r j) ≠ 0 ∧
      ∃ m, 0 < m ∧ m ≤ d*a*b.e ∧ PowerSeries.coeff m (b.r i - b.r j) ≠ 0 := by
  obtain ⟨l,hl,_⟩ := hf.bottom
  have hd : (d : ResClosure v) ≠ 0 := tame_cast (tame_residue v hw) (by omega) le_rfl
  obtain ⟨i,j,h0,m,hm,hb,hc,_⟩ := corner_witness hf hd (Nat.pos_of_ne_zero b.he)
    _ (jets_degree _ _) (b.support _)
  refine ⟨i,j,?_,m,hm,hb,?_⟩
  · simpa only [jets,coeff_sub,PowerSeries.coeff_trunc,ite_eq_left (Nat.zero_lt_succ _),
      PowerSeries.coeff_zero_eq_constantCoeff,map_sub] using h0
  · simpa only [jets,coeff_sub,PowerSeries.coeff_trunc,ite_eq_left (Nat.lt_succ_of_le hb),
      map_sub] using hc

end Smale5.TameBranches
