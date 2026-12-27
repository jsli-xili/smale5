/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.RescaleCorner

/-! # A strictly dominant leading coefficient

A Gauss lemma for a strictly dominant leading coefficient supplies a degree-two estimate
and the reduction to a corner of the Newton polygon.
-/

open scoped BigOperators Classical
open NumberField IsDedekindDomain

namespace Smale5

/-! ### 1. Tail-Bounded Gauss Lemma for `StrictUnitLeading` -/

section StrictUnitLeadingGauss

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- `f : ℕ → K` eventually has valuation strictly below `M`. -/
def EventuallyValLt (v : Valuation K Γ₀) (f : ℕ → K) (M : Γ₀) : Prop :=
  ∃ N : ℕ, ∀ k : ℕ, N < k → v (f k) < M

/-- A strict valuation drop in one factor survives multiplication by an integral factor. -/
private lemma mul_lt_mul_of_lt_of_le_tail
    {a b c d : Γ₀} (hab : a < b) (hcd : c ≤ d) (hd : 0 < d) :
    a * c < b * d := by
  have h1 : a * c ≤ a * d := mul_le_mul_of_nonneg_left hcd zero_le
  have h2 : a * d ≤ b * d := mul_le_mul_of_nonneg_right (le_of_lt hab) zero_le
  have hne : a * d ≠ b * d := fun h =>
    ne_of_lt hab (mul_right_cancel₀ (ne_of_gt hd) h)
  exact lt_of_le_of_lt h1 (lt_of_le_of_ne h2 hne)

/-- If both coefficient sequences are integral and eventually enter the maximal ideal,
then their Cauchy product also has only finitely many unit coefficients. -/
theorem eventuallyValLt_cauchyMul
    {v : Valuation K Γ₀} {f g : ℕ → K}
    (hf_int : ∀ k, v (f k) ≤ 1) (hg_int : ∀ k, v (g k) ≤ 1)
    (hf_tail : EventuallyValLt v f 1) (hg_tail : EventuallyValLt v g 1) :
    EventuallyValLt v (cauchyMul f g) 1 := by
  obtain ⟨Nf, hNf⟩ := hf_tail
  obtain ⟨Ng, hNg⟩ := hg_tail
  refine ⟨Nf + Ng, ?_⟩
  intro k hk
  unfold cauchyMul
  refine Valuation.map_sum_lt v one_ne_zero (fun i hi => ?_)
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_mul]
  by_cases hfi : Nf < i
  · simpa only [one_mul] using
      mul_lt_mul_of_lt_of_le_tail (hNf i hfi) (hg_int (k - i)) zero_lt_one
  · have hgi : Ng < k - i := by omega
    have hprod := mul_lt_mul_of_lt_of_le_tail (hNg (k - i) hgi) (hf_int i) zero_lt_one
    simpa [mul_comm] using hprod

/-- In a strict unit-leading corner model, every non-leading coefficient sequence is
polynomial modulo the maximal ideal: its coefficients are eventually non-units. -/
theorem cornerModel_coeff_eventuallyValLt_one
    {d : ℕ} (M : StrictUnitLeadingCornerModel d) {j : ℕ} (hj : j < d) :
    EventuallyValLt (M.w.valuation M.L) (M.c₁ j) 1 := by
  refine ⟨(d - j) * M.a, ?_⟩
  intro k hk
  apply M.habove_lt j hj k
  calc
    (d - j) * M.a < k := hk
    _ = 1 * k := by simp
    _ ≤ M.b * k := Nat.mul_le_mul_right k M.hb

/-- **Tail-Bounded Gauss Lemma for `StrictUnitLeading`**:
if `f` and `g` satisfy `IsUnitLeading` at `ν_f` and `ν_g`, eventually drop strictly below their
leading valuations `v (f ν_f)` and `v (g ν_g)`, and their Cauchy product `cauchyMul f g` satisfies
`StrictUnitLeading` at `ν_f + ν_g`, then both `f` and `g` satisfy `StrictUnitLeading`. -/
theorem strictUnitLeading_of_cauchyMul_max
    (v : Valuation K Γ₀) {f g : ℕ → K} {ν_f ν_g : ℕ}
    (hf_ul : IsUnitLeading v f ν_f)
    (hg_ul : IsUnitLeading v g ν_g)
    (hf_tail : EventuallyValLt v f (v (f ν_f)))
    (hg_tail : EventuallyValLt v g (v (g ν_g)))
    (hprod_str : StrictUnitLeading v (cauchyMul f g) (ν_f + ν_g)) :
    StrictUnitLeading v f ν_f ∧ StrictUnitLeading v g ν_g := by
  obtain ⟨N_f, hNf⟩ := hf_tail
  obtain ⟨N_g, hNg⟩ := hg_tail
  let Sf : Finset ℕ := (Finset.range (max N_f ν_f + 1)).filter (fun i => v (f i) = v (f ν_f))
  let Sg : Finset ℕ := (Finset.range (max N_g ν_g + 1)).filter (fun j => v (g j) = v (g ν_g))
  have hνf_mem : ν_f ∈ Sf :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), rfl⟩
  have hνg_mem : ν_g ∈ Sg :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), rfl⟩
  let i_max : ℕ := Sf.max' ⟨ν_f, hνf_mem⟩
  let j_max : ℕ := Sg.max' ⟨ν_g, hνg_mem⟩
  have hi_ge : ν_f ≤ i_max := Finset.le_max' Sf ν_f hνf_mem
  have hj_ge : ν_g ≤ j_max := Finset.le_max' Sg ν_g hνg_mem
  have hi_eq : v (f i_max) = v (f ν_f) :=
    (Finset.mem_filter.mp (Finset.max'_mem Sf ⟨ν_f, hνf_mem⟩)).2
  have hj_eq : v (g j_max) = v (g ν_g) :=
    (Finset.mem_filter.mp (Finset.max'_mem Sg ⟨ν_g, hνg_mem⟩)).2
  have hi_gt_lt : ∀ i : ℕ, i_max < i → v (f i) < v (f ν_f) := by
    intro i hi
    by_cases hle : i ≤ max N_f ν_f
    · refine lt_of_le_of_ne (hf_ul.2.2 i) fun heq => ?_
      have hmem : i ∈ Sf := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩
      exact not_le_of_gt hi (Finset.le_max' Sf i hmem)
    · exact hNf i (by omega)
  have hj_gt_lt : ∀ j : ℕ, j_max < j → v (g j) < v (g ν_g) := by
    intro j hj
    by_cases hle : j ≤ max N_g ν_g
    · refine lt_of_le_of_ne (hg_ul.2.2 j) fun heq => ?_
      have hmem : j ∈ Sg := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩
      exact not_le_of_gt hj (Finset.le_max' Sg j hmem)
    · exact hNg j (by omega)
  have hvf_pos : (0 : Γ₀) < v (f ν_f) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hf_ul.1)
  have hvg_pos : (0 : Γ₀) < v (g ν_g) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hg_ul.1)
  -- At index `i_max + j_max`, the term `i = i_max` strictly dominates all other terms.
  have hstrict : ∀ i ∈ Finset.range (i_max + j_max + 1), i ≠ i_max →
      v (f i * g (i_max + j_max - i)) < v (f i_max * g (i_max + j_max - i_max)) := by
    intro i _ hne
    rw [Nat.add_sub_cancel_left, map_mul, map_mul, hi_eq, hj_eq]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hgj : v (g (i_max + j_max - i)) < v (g ν_g) := hj_gt_lt _ (by omega)
      calc v (f i) * v (g (i_max + j_max - i))
          ≤ v (f ν_f) * v (g (i_max + j_max - i)) :=
            mul_le_mul_of_nonneg_right (hf_ul.2.2 i) zero_le
        _ < v (f ν_f) * v (g ν_g) := mul_lt_mul_of_pos_left hgj hvf_pos
    · have hfi : v (f i) < v (f ν_f) := hi_gt_lt i hgt
      calc v (f i) * v (g (i_max + j_max - i))
          ≤ v (f i) * v (g ν_g) :=
            mul_le_mul_of_nonneg_left (hg_ul.2.2 _) zero_le
        _ < v (f ν_f) * v (g ν_g) := mul_lt_mul_of_pos_right hfi hvg_pos
  have hval_max : v (cauchyMul f g (i_max + j_max)) = v (f ν_f) * v (g ν_g) := by
    unfold cauchyMul
    rw [val_finsetSum_eq_of_strict_max v (Finset.range (i_max + j_max + 1))
      (fun i => f i * g (i_max + j_max - i)) (Finset.mem_range.mpr (by omega)) hstrict]
    rw [Nat.add_sub_cancel_left, map_mul, hi_eq, hj_eq]
  have hval_lead : v (cauchyMul f g (ν_f + ν_g)) = v (f ν_f) * v (g ν_g) := by
    have h0 : cauchyMul f g (ν_f + ν_g) = f ν_f * g ν_g := by
      have hshift := cauchyMul_coeff_shift f g hf_ul.2.1 hg_ul.2.1 0
      simpa [cauchyMul_zero] using hshift
    rw [h0, map_mul]
  have hsum_le : i_max + j_max ≤ ν_f + ν_g := by
    by_contra hgt
    push Not at hgt
    have hlt := hprod_str.2.2 (i_max + j_max) hgt
    rw [hval_max, hval_lead] at hlt
    exact lt_irrefl _ hlt
  have hi_eq_νf : i_max = ν_f := by omega
  have hj_eq_νg : j_max = ν_g := by omega
  refine ⟨⟨hf_ul.1, hf_ul.2.1, fun k hk => hi_gt_lt k (by omega)⟩,
          ⟨hg_ul.1, hg_ul.2.1, fun k hk => hj_gt_lt k (by omega)⟩⟩

/-- **Unit-Leading Specialization of the Tail-Bounded Gauss Lemma**:
for `v`-integral series `Δ_F, Δ_H : ℕ → K` with `EventuallyValLt v Δ_F 1` and
`EventuallyValLt v Δ_H 1`, if `cauchyMul Δ_F Δ_H = Δ_G` satisfies `StrictUnitLeading v Δ_G ν`
with `v (Δ_G ν) = 1`, then `Δ_F` and `Δ_H` inherit exact orders `ν_F + ν_H = ν`, unit leading
coefficients `v (Δ_F ν_F) = 1`, `v (Δ_H ν_H) = 1`, and `StrictUnitLeading`. -/
theorem strictUnitLeading_of_cauchyMul_unit
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {Δ_F Δ_H Δ_G : ℕ → K} {ν : ℕ}
    (hF_int : ∀ k, v (Δ_F k) ≤ 1) (hH_int : ∀ k, v (Δ_H k) ≤ 1)
    (hF_tail : EventuallyValLt v Δ_F 1) (hH_tail : EventuallyValLt v Δ_H 1)
    (hmul : cauchyMul Δ_F Δ_H = Δ_G)
    (hG_str : StrictUnitLeading v Δ_G ν)
    (hG_unit1 : v (Δ_G ν) = 1) :
    ∃ ν_F ν_H : ℕ,
      ν_F + ν_H = ν ∧
      v (Δ_F ν_F) = 1 ∧ v (Δ_H ν_H) = 1 ∧
      StrictUnitLeading v Δ_F ν_F ∧
      StrictUnitLeading v Δ_H ν_H := by
  have hG_ul := hG_str.isUnitLeading
  obtain ⟨ν_F, ν_H, hsum, hF_ne, hF_lt, hH_ne, hH_lt, hF_unit, hH_unit⟩ :=
    unitDisc_preserved_by_two_series_product v hF_int hH_int hmul hG_ul.1 hG_ul.2.1 hG_ul.2.2
  have hlead_eq : Δ_G ν = Δ_F ν_F * Δ_H ν_H := by
    rw [← hmul, ← hsum]
    have hshift := cauchyMul_coeff_shift Δ_F Δ_H hF_lt hH_lt 0
    simpa [cauchyMul_zero] using hshift
  have hprod_one : v (Δ_F ν_F) * v (Δ_H ν_H) = 1 := by
    rw [← map_mul, ← hlead_eq, hG_unit1]
  have hF_one : v (Δ_F ν_F) = 1 := by
    refine le_antisymm (hF_int ν_F) ?_
    calc (1 : WithZero (Multiplicative ℤ))
        = v (Δ_F ν_F) * v (Δ_H ν_H) := hprod_one.symm
      _ ≤ v (Δ_F ν_F) * 1 := mul_le_mul_of_nonneg_left (hH_int ν_H) zero_le
      _ = v (Δ_F ν_F) := mul_one _
  have hH_one : v (Δ_H ν_H) = 1 := by
    refine le_antisymm (hH_int ν_H) ?_
    calc (1 : WithZero (Multiplicative ℤ))
        = v (Δ_F ν_F) * v (Δ_H ν_H) := hprod_one.symm
      _ ≤ 1 * v (Δ_H ν_H) := mul_le_mul_of_nonneg_right (hF_int ν_F) zero_le
      _ = v (Δ_H ν_H) := one_mul _
  have hG_str' : StrictUnitLeading v (cauchyMul Δ_F Δ_H) (ν_F + ν_H) := by
    rw [hmul, hsum]; exact hG_str
  have hF_tail' : EventuallyValLt v Δ_F (v (Δ_F ν_F)) := by rw [hF_one]; exact hF_tail
  have hH_tail' : EventuallyValLt v Δ_H (v (Δ_H ν_H)) := by rw [hH_one]; exact hH_tail
  obtain ⟨hF_str, hH_str⟩ := strictUnitLeading_of_cauchyMul_max v
    ⟨hF_ne, hF_lt, hF_unit⟩ ⟨hH_ne, hH_lt, hH_unit⟩ hF_tail' hH_tail' hG_str'
  exact ⟨ν_F, ν_H, hsum, hF_one, hH_one, hF_str, hH_str⟩

end StrictUnitLeadingGauss

/-! ### 2. Exact Degree-2 Identity and Base-Case Closure -/

section DegreeTwoClosure

variable {K : Type*} [Field K]

/-- Exact discriminant identity for any depressed monic quadratic power series
(`IsMonicSeries c 2`, `∀ k, c 1 k = 0`): `seriesDiscCoeff c 2 k = 4 * c 0 k`. -/
theorem seriesDiscCoeff_depressed_quad {c : ℕ → ℕ → K}
    (hc_mon : IsMonicSeries c 2) (htr : ∀ k, c 1 k = 0) (k : ℕ) :
    seriesDiscCoeff c 2 k = 4 * c 0 k := by
  unfold seriesDiscCoeff
  dsimp only
  set G := bivTrunc c (k + 1) 2
  have hG_c0 : G.coeff 0 = seqTrunc (c 0) (k + 1) := by
    ext t
    rw [bivTrunc_coeff_coeff, seqTrunc_coeff]
    by_cases ht : t < k + 1 <;> simp [ht]
  have hG_c1 : G.coeff 1 = 0 := by
    ext t
    rw [bivTrunc_coeff_coeff, Polynomial.coeff_zero]
    split_ifs
    · exact htr t
    · rfl
  have hG_c2 : G.coeff 2 = 1 := by
    ext t
    rw [bivTrunc_coeff_coeff, Polynomial.coeff_one]
    by_cases ht : t = 0
    · subst ht; simp [hc_mon.1 0]
    · simp [hc_mon.1 t, ht]
  have hG'_c0 : G.derivative.coeff 0 = 0 := by
    simp [Polynomial.coeff_derivative, hG_c1]
  have hG'_c1 : G.derivative.coeff 1 = 2 := by
    rw [Polynomial.coeff_derivative, show (1 : ℕ) + 1 = 2 by rfl, hG_c2, one_mul]
    norm_num
  have hres : G.resultant G.derivative 2 1 = 4 * G.coeff 0 := by
    rw [Polynomial.resultant]
    change (G.sylvester G.derivative 2 1).det = 4 * G.coeff 0
    rw [Matrix.det_fin_three]
    have e00 : G.sylvester G.derivative 2 1 0 0 = 0 := by
      simp [Polynomial.sylvester, Fin.addCases, hG'_c0]
    have e01 : G.sylvester G.derivative 2 1 0 1 = 0 := by
      simp [Polynomial.sylvester, Fin.addCases]
    have e02 : G.sylvester G.derivative 2 1 0 2 = G.coeff 0 := by
      simp [Polynomial.sylvester, Fin.addCases]
    have e10 : G.sylvester G.derivative 2 1 1 0 = 2 := by
      simp [Polynomial.sylvester, Fin.addCases, hG'_c1]
    have e11 : G.sylvester G.derivative 2 1 1 1 = 0 := by
      simp [Polynomial.sylvester, Fin.addCases, hG'_c0]
    have e12 : G.sylvester G.derivative 2 1 1 2 = 0 := by
      simp [Polynomial.sylvester, Fin.addCases, hG_c1]
    have e20 : G.sylvester G.derivative 2 1 2 0 = 0 := by
      simp [Polynomial.sylvester, Fin.addCases]
    have e21 : G.sylvester G.derivative 2 1 2 1 = 2 := by
      simp [Polynomial.sylvester, Fin.addCases, hG'_c1]
    have e22 : G.sylvester G.derivative 2 1 2 2 = 1 := by
      simp [Polynomial.sylvester, Fin.addCases, hG_c2]
    rw [e00, e01, e02, e10, e11, e12, e20, e21, e22]
    ring
  rw [hres, hG_c0]
  have h4 : (4 : Polynomial K) = Polynomial.C (4 : K) := (map_ofNat Polynomial.C 4).symm
  rw [h4, Polynomial.coeff_C_mul, seqTrunc_coeff, ite_eq_left (Nat.lt_succ_self k)]

/-- For any tame (`v 2 = 1`) depressed monic quadratic satisfying `StrictUnitLeading` of order `ν`,
the constant-term series `c 0` itself satisfies `StrictUnitLeading v (c 0) ν`. -/
theorem strictUnitLeading_deg_two_monomial
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {ν : ℕ} {c : ℕ → ℕ → K}
    (hv2 : v (2 : K) = 1)
    (hc_mon : IsMonicSeries c 2)
    (htr : ∀ k, c 1 k = 0)
    (hΔ_str : StrictUnitLeading v (seriesDiscCoeff c 2) ν) :
    StrictUnitLeading v (c 0) ν := by
  have hv4 : v (4 : K) = 1 := by
    have h4 : (4 : K) = 2 * 2 := by norm_num
    rw [h4, map_mul, hv2, mul_one]
  have h4_ne : (4 : K) ≠ 0 := (Valuation.ne_zero_iff v).mp (by rw [hv4]; exact one_ne_zero)
  refine ⟨?_, ?_, ?_⟩
  · have h := hΔ_str.1
    rw [seriesDiscCoeff_depressed_quad hc_mon htr ν] at h
    exact right_ne_zero_of_mul h
  · intro k hk
    have h := hΔ_str.2.1 k hk
    rw [seriesDiscCoeff_depressed_quad hc_mon htr k] at h
    exact (mul_eq_zero.mp h).resolve_left h4_ne
  · intro k hk
    have h := hΔ_str.2.2 k hk
    rw [seriesDiscCoeff_depressed_quad hc_mon htr k,
        seriesDiscCoeff_depressed_quad hc_mon htr ν,
        map_mul, map_mul, hv4, one_mul, one_mul] at h
    exact h

/-- **Degree-2 Base Case**: no `StrictUnitLeadingCornerModel 2` exists. -/
theorem no_strictUnitLeadingCornerModel_deg_two :
    ¬ Nonempty (StrictUnitLeadingCornerModel 2) := by
  rintro ⟨M⟩
  have hw2 : M.w.valuation M.L (2 : M.L) = 1 := by
    simpa [Nat.factorial] using M.hwfac
  have hc0_str : StrictUnitLeading (M.w.valuation M.L) (M.c₁ 0) M.ν :=
    strictUnitLeading_deg_two_monomial (M.w.valuation M.L) hw2 M.hc₁_mon M.hc₁_tr M.hΔ₁_str
  obtain ⟨j₁, hj₁, k₁, hbk₁, hval₁⟩ := M.htop_unit
  obtain ⟨j₀, hj₀, k₀, hbk₀, hval₀⟩ := M.hlow_unit
  have hj₁_eq : j₁ = 0 := by
    by_contra hne
    have hj₁_1 : j₁ = 1 := by omega
    subst hj₁_1
    have h0 := M.hc₁_tr k₁
    rw [h0, map_zero] at hval₁
    exact zero_ne_one hval₁
  have hj₀_eq : j₀ = 0 := by
    by_contra hne
    have hj₀_1 : j₀ = 1 := by omega
    subst hj₀_1
    have h0 := M.hc₁_tr k₀
    rw [h0, map_zero] at hval₀
    exact zero_ne_one hval₀
  subst hj₁_eq
  subst hj₀_eq
  have hk_ne : k₀ ≠ k₁ := by
    intro heq; subst heq; omega
  have hle_ν : M.w.valuation M.L (M.c₁ 0 M.ν) ≤ 1 := M.hc₁_val 0 M.ν
  have hk_eq_ν : ∀ k, M.w.valuation M.L (M.c₁ 0 k) = 1 → k = M.ν := by
    intro k hk
    rcases lt_trichotomy k M.ν with hlt | heq | hgt
    · rw [hc0_str.2.1 k hlt, map_zero] at hk
      exact False.elim (zero_ne_one hk)
    · exact heq
    · have hlt := hc0_str.2.2 k hgt
      rw [hk] at hlt
      exact False.elim (not_lt_of_ge hle_ν hlt)
  exact hk_ne ((hk_eq_ν k₀ hval₀).trans (hk_eq_ν k₁ hval₁).symm)

end DegreeTwoClosure

/-! ### 3. General-Degree Reduction of `TameSingleClusterCoreHyp` and `TameIntegralityForDeg` -/

section GeneralReduction

/-- Absence of any `StrictUnitLeading` non-homogeneous corner model of degree `d`. -/
def NoStrictUnitLeadingCornerModel (d : ℕ) : Prop :=
  ¬ Nonempty (StrictUnitLeadingCornerModel d)

/-- **Per-Degree Closure of `TameSingleClusterCoreHyp d`**:
for any `d ≥ 3`, ruling out `StrictUnitLeadingCornerModel d` immediately discharges
`TameSingleClusterCoreHyp d`. -/
theorem tameSingleClusterCore_of_no_corner_model {d : ℕ} (hd : 3 ≤ d)
    (hno : NoStrictUnitLeadingCornerModel d) :
    TameSingleClusterCoreHyp d := by
  intro hIH K _ _ v ν c y hvfac hc_mon hc_val htr hlt0 hunit hΔ_ul hroot
  rcases tameSingleClusterCore_dichotomy hd hIH v hvfac hc_mon hc_val htr hlt0 hunit hΔ_ul hroot
    with hint | ⟨a, b, ha, hb, hbd, hcop, _, hface_unit, ρ_star, hρ_pos, hρ_lt, hρ_le, hρ_eq⟩
  · exact hint
  · exact False.elim (hno (exists_corner_rescale_of_subpolygon (by omega) v ha hb hbd hcop
      hvfac hc_mon hc_val htr hface_unit hρ_pos hρ_lt hρ_le hρ_eq hΔ_ul hroot))

/-- **Global Tame Integrality Reduction (`∀ d ≥ 1`)**:
ruling out `StrictUnitLeadingCornerModel d` for every `d ≥ 3` unconditionally proves
`TameIntegralityForDeg d` for every `d ≥ 1` (all tame finite places `v (d!) = 1`, all `ν`). -/
theorem tameIntegralityForDeg_all_of_no_corner_model
    (hno : ∀ d : ℕ, 3 ≤ d → NoStrictUnitLeadingCornerModel d) :
    ∀ d : ℕ, 1 ≤ d → TameIntegralityForDeg d :=
  tameIntegralityForDeg_all_of_core fun d hd =>
    tameSingleClusterCore_of_no_corner_model hd (hno d hd)

end GeneralReduction

end Smale5
