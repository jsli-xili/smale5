/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.ResultantPrecision

/-!
# An all-degree finite polynomial target for the tame argument

A cut may be taken beyond any prescribed initial block. It preserves
the exact order of the resultant and strict dominance even above the cut.
The finite target has no hypotheses on a formal root.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5
open IsDedekindDomain NumberField Polynomial
open ResultantPrecision

structure FiniteSplitCorner {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (G : Polynomial (Polynomial K)) (d ν a : ℕ) : Prop where
  pos : 1 ≤ a
  monic : G.Monic
  degree : G.natDegree = d
  integral : ∀ j k, v ((G.coeff j).coeff k) ≤ 1
  traceZero : G.coeff (d-1) = 0
  above : ∀ j < d, ∀ k : ℕ, (d-j)*a < k → v ((G.coeff j).coeff k) < 1
  top : ∃ j < d, v ((G.coeff j).coeff ((d-j)*a)) = 1
  bottom : ∃ j < d, v ((G.coeff j).coeff 0) = 1
  strict : StrictUnitLeading v (res G d).coeff ν

/-- Sufficient finite target. This definition makes no assertion of its truth. -/
def FiniteSplitExclusion (d : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)),
    w.valuation K (d.factorial : K) = 1 →
    ∀ (G : Polynomial (Polynomial K)) (ν a : ℕ),
      FiniteSplitCorner (w.valuation K) G d ν a → False

namespace ResidueNewton
variable {d : ℕ} (M : StrictUnitLeadingCornerModel d)

theorem strict_cutoff (hg : Decaying M) (B : ℕ) :
    ∃ N : ℕ, B < N ∧ M.ν < N ∧
      StrictUnitLeading (M.w.valuation M.L) (res (bivTrunc M.c₁ N d) d).coeff M.ν := by
  let v := M.w.valuation M.L
  let ε := v (seriesDiscCoeff M.c₁ d M.ν)
  have he : 0 < ε := zero_lt_iff.mpr (v.ne_zero_iff.mpr M.hΔ₁_str.1)
  choose m hm using (fun j : Fin d => geometric_tail hg j.isLt he)
  let N := B + M.ν + Finset.univ.sup m + 1
  have hn : M.ν < N := by unfold N; omega
  refine ⟨N, by unfold N; omega, hn, strict_trunc v M.hc₁_val M.hΔ₁_str hn ?_⟩
  intro j hj k hk
  rcases hj.eq_or_lt with rfl | hj'
  · rw [M.hc₁_mon.1 k, ite_eq_right (by omega), map_zero]
    exact he
  · have hle : m ⟨j,hj'⟩ ≤ Finset.univ.sup m := Finset.le_sup (f := m) (Finset.mem_univ _)
    exact hm ⟨j,hj'⟩ k (by unfold N at hk; omega)

theorem to_finite_split_corner (hg : Decaying M) (hs : SplitCorner M) :
    ∃ G : Polynomial (Polynomial M.L),
      FiniteSplitCorner (M.w.valuation M.L) G d M.ν M.a := by
  obtain ⟨j, hj, k, hk, hu⟩ := M.htop_unit
  rw [hs.1, one_mul] at hk
  subst k
  obtain ⟨N, hN, _, hres⟩ := strict_cutoff M hg ((d-j)*M.a)
  have hn : 1 ≤ N := by omega
  refine ⟨bivTrunc M.c₁ N d, M.ha, bivTrunc_monic M.hc₁_mon hn,
    bivTrunc_natDegree M.hc₁_mon hn, bivTrunc_val_le_one _ M.hc₁_val _ _,
    ?_, ?_, ⟨j, hj, ?_⟩, ?_, hres⟩
  · ext i
    simp [bivTrunc_coeff_coeff, M.hc₁_tr]
  · intro l hl i hi
    rw [bivTrunc_coeff_coeff]
    split
    · exact M.habove_lt l hl i (by rwa [hs.1, one_mul])
    · rw [map_zero]; exact zero_lt_one
  · rw [bivTrunc_coeff_coeff, ite_eq_left ⟨hj.le,hN⟩]
    exact hu
  · obtain ⟨l, hl, h0⟩ := hs.2
    refine ⟨l,hl,?_⟩
    rw [bivTrunc_coeff_coeff, ite_eq_left ⟨hl.le,hn⟩]
    exact h0

theorem no_decaying_split_of_finite (hf : FiniteSplitExclusion d)
    (hg : Decaying M) (hs : SplitCorner M) : False := by
  obtain ⟨G,hG⟩ := to_finite_split_corner M hg hs
  exact hf M.L M.w M.hwfac G M.ν M.a hG

end ResidueNewton
end Smale5
