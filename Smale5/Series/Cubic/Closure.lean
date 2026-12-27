/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Cubic.Truncation
import Smale5.Series.Cubic.Extend

/-! # A geometrically decaying split cubic corner cannot occur -/
set_option autoImplicit false
noncomputable section
namespace Smale5.ResidueNewton
open CubicDisk Polynomial ResultantPrecision
variable (M : StrictUnitLeadingCornerModel 3)

lemma cubic_trunc_coeff {i N : ℕ} (hi : i < N) :
    (disc (seqTrunc (M.c₁ 1) N) (seqTrunc (M.c₁ 0) N)).coeff i =
      seriesDiscCoeff M.c₁ 3 i := by
  rw [disc, coeff_add, coeff_C_mul, coeff_C_mul, coeff_pow_seqTrunc_eq _ _ hi,
    coeff_pow_seqTrunc_eq _ _ hi, seriesDiscCoeff_depressed_cubic M.hc₁_mon M.hc₁_tr]

/-- Geometric decay permits truncation without losing strict dominance,
including coefficients above the truncation order. -/
theorem finite_cubic_obstruction (hg : Decaying M) (hs : SplitCorner M) :
    ∃ P Q : Polynomial M.L,
      Bounded (M.w.valuation M.L) P ∧ HasUnit (M.w.valuation M.L) P ∧
      M.w.valuation M.L (P.eval 0) = 1 ∧ Peak (M.w.valuation M.L) (disc P Q) M.ν := by
  let v := M.w.valuation M.L
  let ε := v (seriesDiscCoeff M.c₁ 3 M.ν)
  have he : 0 < ε := zero_lt_iff.mpr (v.ne_zero_iff.mpr M.hΔ₁_str.1)
  obtain ⟨hp0, j, hj, hu⟩ := cubic_linear_units M hs
  obtain ⟨a, ha⟩ := geometric_tail hg (by decide : 1 < 3) he
  obtain ⟨b, hb⟩ := geometric_tail hg (by decide : 0 < 3) he
  let m := a+b
  let N := 3*m + M.ν + j + 1
  let P := seqTrunc (M.c₁ 1) N
  let Q := seqTrunc (M.c₁ 0) N
  have hp : Bounded v P := trunc_bounded v (M.hc₁_val 1) N
  have hq : Bounded v Q := trunc_bounded v (M.hc₁_val 0) N
  have htp : SmallTail v P m ε :=
    trunc_tail v he (fun k hk => ha k (by unfold m at hk; omega)) N
  have htq : SmallTail v Q m ε :=
    trunc_tail v he (fun k hk => hb k (by unfold m at hk; omega)) N
  have htop : (disc P Q).coeff M.ν = seriesDiscCoeff M.c₁ 3 M.ν :=
    cubic_trunc_coeff M (N := N) (by unfold N; omega)
  refine ⟨P, Q, hp, ⟨j, hj, ?_⟩, ?_, ?_⟩
  · unfold P
    rw [seqTrunc_coeff, ite_eq_left (by unfold N; omega)]
    exact hu
  · unfold P
    rw [← coeff_zero_eq_eval_zero, seqTrunc_coeff, ite_eq_left (by unfold N; omega)]
    exact hp0
  · unfold Peak
    rw [htop]
    refine ⟨he, cubic_discriminant_nonunit M hs, ?_⟩
    intro i hi
    by_cases h : i < N
    · rw [cubic_trunc_coeff M h]
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · rw [M.hΔ₁_str.2.1 i hlt, map_zero]
        exact he
      · exact M.hΔ₁_str.2.2 i hgt
    · exact disc_tail v he hp hq htp htq i (by unfold N at h; omega)

theorem no_decaying_split_cubic (hg : Decaying M) (hs : SplitCorner M) : False := by
  obtain ⟨P, Q, hp, hu, hp0, hpeak⟩ := finite_cubic_obstruction M hg hs
  have h2 : M.w.valuation M.L 2 = 1 := by
    simpa using val_natCast_eq_one_of_dvd (M.w.valuation M.L)
      (by decide : 2 ∣ Nat.factorial 3) M.hwfac
  have h3 : M.w.valuation M.L 3 = 1 := by
    simpa using val_natCast_eq_one_of_dvd (M.w.valuation M.L)
      (by decide : 3 ∣ Nat.factorial 3) M.hwfac
  exact no_peak (M.w.valuation M.L) h2 h3 hp hu hp0 hpeak

end Smale5.ResidueNewton
