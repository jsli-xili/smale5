/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.CornerResultant
import Smale5.Series.HasseRatio

/-! # Comparing the two expansions

The ratio estimate applies to tame integral monic polynomials with a strictly dominant
resultant. It does not require the additional hypotheses at a corner.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial ResultantPrecision NumberField IsDedekindDomain
open scoped PowerSeries
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {G : Polynomial (Polynomial K)} {d ν a : ℕ}

theorem BranchChart.ratio_obstruction (b : BranchChart v G d)
    (hw : v (d.factorial : K) = 1) (hf : FiniteSplitCorner v G d ν a) :
    ∃ m, 0 < m ∧ m ≤ d*a*b.e ∧ ∃ c : ResClosure v,
      ¬ RegularAtBoth b.he (ratio b.r m c) := by
  obtain ⟨i,j,h0,m,hm,hb,hn⟩ := b.varying hw hf
  obtain ⟨c,hc⟩ := changedProduct_varies b.r hm h0 hn
  refine ⟨m,hm,hb,c,fun h => ?_⟩
  obtain ⟨z,hz⟩ := h.constant
  apply hc z
  rw [changedProduct_eq]
  exact congrArg (reducedProduct b.r * ·) hz

theorem BranchChart.resultant_obstruction (b : BranchChart v G d)
    (hw : v (d.factorial : K) = 1) (hf : FiniteSplitCorner v G d ν a) :
    ∃ m, 0 < m ∧ m ≤ d*a*b.e ∧ ∃ c : ResClosure v,
      ∀ q : PowerSeries (ResClosure v), RegularAtBoth b.he q →
      (shiftRes (branchPoly (perturb b.r m c)) d).coeff (eqCount b.r) ≠
        toDisk _ b.he b.denominator * q := by
  obtain ⟨m,hm,hb,c,hc⟩ := b.ratio_obstruction hw hf
  refine ⟨m,hm,hb,c,fun q hq he => ?_⟩
  rw [ratio_identity,shiftRes_lead,b.denominator_disk] at he
  exact hc ((mul_left_cancel₀ (reducedProduct_ne b.r) he).symm ▸ hq)

/-- Open sufficient criterion. All arithmetic enters through the original
integral polynomial and its strict resultant before reduction. -/
def TameRatioRegularity (d : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)),
    w.valuation L (d.factorial : L) = 1 →
    ∀ (F : Polynomial (Polynomial L)) (n : ℕ),
      F.Monic → F.natDegree = d → (∀ j i, w.valuation L ((F.coeff j).coeff i) ≤ 1) →
      StrictUnitLeading (w.valuation L) (res F d).coeff n →
      ∀ (b : BranchChart (w.valuation L) F d) (m : ℕ), 0 < m →
        ∀ c : ResClosure (w.valuation L), RegularAtBoth b.he (ratio b.r m c)

theorem finite_exclusion_of_ratio (h : TameRatioRegularity d) :
    FiniteSplitExclusion d := by
  intro L _ _ w hw F n a hf
  obtain ⟨b⟩ := chart_exists hw hf
  obtain ⟨m,hm,_,c,hc⟩ := b.ratio_obstruction hw hf
  exact hc (h L w hw F n hf.monic hf.degree hf.integral hf.strict b m hm c)

end Smale5.TameBranches
