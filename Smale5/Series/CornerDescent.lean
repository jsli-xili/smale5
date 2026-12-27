/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.CornerDecay
import Smale5.Series.StrictUnitLeading

/-!
# Reducing strict-corner exclusion to exact lower-face vanishing

If a nonzero coefficient lies strictly below the minimum unit slope, one
can rescale again at the subpolygon radius. The new corner has the same
degree and strictly smaller rational slope, contradicting minimality.
The argument does not infer that a coefficient with zero residue is zero.
-/
namespace Smale5.ResidueNewton
variable {d : ℕ}

theorem clean_of_no_smaller_decaying_corner (M : StrictUnitLeadingCornerModel d)
    (hmin : ∀ P : StrictUnitLeadingCornerModel d, Decaying P → ¬ P.a*M.b < M.a*P.b) :
    CleanCorner M := by
  obtain ⟨a, b, hb, hbd, hcop, hs, hbelow, hface⟩ := lower_face_data M
  refine ⟨a, b, hb, hbd, hcop, hs, ?_, hface⟩
  by_contra hbad
  push Not at hbad
  have ha : 1 ≤ a := by
    by_contra ha
    have hz : a = 0 := by omega
    obtain ⟨j, _, k, hlt, _⟩ := hbad
    simp [hz] at hlt
  obtain ⟨ρ, hpos, hlt, hle, heq⟩ :=
    exists_subpolygon_corner_radius (M.w.valuation M.L) ha hb hbelow hbad
  obtain ⟨N, hna, hnb, hdec⟩ := exists_geometric_corner_rescale
    (M.hb.trans M.hbd) M.w ha hb hbd hcop M.hwfac M.hc₁_mon M.hc₁_val M.hc₁_tr
    hface hpos hlt hle heq M.hΔ₁_str.isUnitLeading M.hroot₁
  exact hmin N hdec (by rw [hna, hnb]; exact hs)

theorem clean_of_minimum_corner (M : StrictUnitLeadingCornerModel d)
    (hmin : ∀ P : StrictUnitLeadingCornerModel d, ¬ P.a*M.b < M.a*P.b) :
    CleanCorner M :=
  clean_of_no_smaller_decaying_corner M (fun P _ => hmin P)

theorem exists_clean_corner (M : StrictUnitLeadingCornerModel d) :
    ∃ N : StrictUnitLeadingCornerModel d, CleanCorner N := by
  obtain ⟨N, hmin⟩ := exists_minimum_corner M
  exact ⟨N, clean_of_minimum_corner N hmin⟩

theorem no_corner_iff_exclude_clean :
    NoStrictUnitLeadingCornerModel d ↔
      ∀ M : StrictUnitLeadingCornerModel d, ¬ CleanCorner M := by
  constructor
  · exact fun h M _ => h ⟨M⟩
  · rintro h ⟨M⟩
    obtain ⟨N, hc⟩ := exists_clean_corner M
    exact h N hc

/-- The existing characteristic-zero blowup and splitting apply at the
minimum corner. Integrality here concerns that corner alone. -/
theorem clean_corner_integral (hd : 3 ≤ d)
    (hIH : ∀ n : ℕ, 1 ≤ n → n < d → TameIntegralityForDeg n)
    (M : StrictUnitLeadingCornerModel d) (hc : CleanCorner M) :
    ∀ n, M.w.valuation M.L (M.y₁ n) ≤ 1 := by
  obtain ⟨a, b, hb, _, _, _, hzero, hunit⟩ := hc
  exact tameIntegralityForDeg_of_no_subpolygon_terms hd hIH M.w M.hwfac
    M.hc₁_mon M.hc₁_val M.hc₁_tr M.hΔ₁_str.isUnitLeading M.hroot₁ hb hzero hunit

/-- Replace the clean corner by one with upper denominator one and a
unit lower constant coefficient. This step changes the actual series and
its degree of ramification, but keeps the number field and the degree in Y. -/
theorem split_corner_of_clean_with_decay (M : StrictUnitLeadingCornerModel d) (hc : CleanCorner M) :
    ∃ N : StrictUnitLeadingCornerModel d, SplitCorner N ∧ (Decaying M → Decaying N) := by
  obtain ⟨a, b, hb, _, _, hs, hzero, hface⟩ := hc
  let e := b*M.b
  let t := a*M.b
  let r := d*(d-1)*t
  let u := M.a*b-a*M.b
  have he : 1 ≤ e := Nat.mul_pos hb M.hb
  have hd : 1 ≤ d := M.hb.trans M.hbd
  have hu : 1 ≤ u := Nat.sub_pos_of_lt hs
  have hΔ := M.hΔ₁_str.isUnitLeading
  obtain ⟨hmon, hval, hram, hne, hlo, hle, hroot⟩ :=
    seriesRamifyT_unitDisc (M.w.valuation M.L) he M.hc₁_mon M.hc₁_val
      hΔ.1 hΔ.2.1 hΔ.2.2 M.hroot₁
  obtain ⟨hr, hmon', hval', hshift, _, _, _, _, hroot'⟩ :=
    seriesBlowupY_unitDisc (a := t) (M.w.valuation M.L) hd hmon hval
      (ramified_clean M hzero) hne hlo hle hroot
  have hstrict : StrictUnitLeading (M.w.valuation M.L)
      (seriesDiscCoeff (reweighted M a b) d) (e*M.ν-r) := by
    apply strict_dilate_shift M.hΔ₁_str he hr
    intro k
    exact (hshift k).trans (hram (k+r))
  obtain ⟨j, hj, hconst⟩ := reweighted_constant M hb hface
  have hlow : 1*0 < (d-j)*u := by
    rw [mul_zero]
    exact Nat.mul_pos (Nat.sub_pos_of_lt hj) hu
  let N : StrictUnitLeadingCornerModel d := {
    L := M.L
    instField := M.instField
    instNF := M.instNF
    w := M.w
    ν := e*M.ν-r
    a := u
    b := 1
    c₁ := reweighted M a b
    y₁ := fun n => if e ∣ n+t then M.y₁ ((n+t)/e) else 0
    ha := hu
    hb := le_rfl
    hbd := hd
    hcop := Nat.coprime_one_right _
    hwfac := M.hwfac
    hc₁_mon := hmon'
    hc₁_val := hval'
    hc₁_tr := reweighted_trace M a b
    hΔ₁_str := hstrict
    habove_lt := reweighted_above M hs
    htop_unit := reweighted_top M hb hs
    hlow_unit := ⟨j, hj, 0, hlow, hconst⟩
    hroot₁ := hroot'
  }
  exact ⟨N, ⟨rfl, j, hj, hconst⟩, fun h => h.reweighted_bound a hb⟩

theorem split_corner_of_clean (M : StrictUnitLeadingCornerModel d) (hc : CleanCorner M) :
    ∃ N : StrictUnitLeadingCornerModel d, SplitCorner N := by
  obtain ⟨N, hs, _⟩ := split_corner_of_clean_with_decay M hc
  exact ⟨N, hs⟩

/-- Minimize only among the models satisfying the analytic bound. -/
theorem exists_decaying_split_corner (M : StrictUnitLeadingCornerModel d)
    (hg : Decaying M) :
    ∃ N : StrictUnitLeadingCornerModel d, Decaying N ∧ SplitCorner N := by
  obtain ⟨P, hp, hmin⟩ := minimum_decaying_corner M hg
  obtain ⟨N, hs, hdec⟩ :=
    split_corner_of_clean_with_decay P (clean_of_no_smaller_decaying_corner P hmin)
  exact ⟨N, hdec hp, hs⟩

/-- Same degree, same logical strength as excluding arbitrary strict corners. -/
theorem no_corner_iff_exclude_split :
    NoStrictUnitLeadingCornerModel d ↔
      ∀ M : StrictUnitLeadingCornerModel d, ¬ SplitCorner M := by
  constructor
  · exact fun h M _ => h ⟨M⟩
  · intro h
    apply no_corner_iff_exclude_clean.mpr
    intro M hc
    obtain ⟨N, hn⟩ := split_corner_of_clean M hc
    exact h N hn

/-- Under the degree induction hypothesis the new root is integral, by
characteristic-zero Hensel splitting. This alone does not exclude the model. -/
theorem split_corner_integral (hd : 2 ≤ d)
    (hIH : ∀ n : ℕ, 1 ≤ n → n < d → TameIntegralityForDeg n)
    (M : StrictUnitLeadingCornerModel d) (hs : SplitCorner M) :
    ∀ n, M.w.valuation M.L (M.y₁ n) ≤ 1 := by
  have ht : M.w.valuation M.L (M.c₁ (d-1) 0) < 1 := by
    rw [M.hc₁_tr, map_zero]
    exact zero_lt_one
  exact tameIntegralityForDeg_of_unit_const hd hIH M.w M.hwfac M.hc₁_mon
    M.hc₁_val ht hs.2 M.hΔ₁_str.isUnitLeading M.hroot₁

/-- Historical reduction. The premise fails already in degree three.
Use tame_core_of_exclude_decaying_integral_split instead. -/
theorem tame_core_of_exclude_integral_split (hd : 3 ≤ d)
    (hexclude : ∀ M : StrictUnitLeadingCornerModel d, SplitCorner M →
      (∀ n, M.w.valuation M.L (M.y₁ n) ≤ 1) → False) :
    TameSingleClusterCoreHyp d := by
  intro hIH
  have hno : NoStrictUnitLeadingCornerModel d := by
    apply no_corner_iff_exclude_split.mpr
    intro M hs
    exact hexclude M hs (split_corner_integral (by omega) hIH M hs)
  exact tameSingleClusterCore_of_no_corner_model hd hno hIH

/-- In the minimum-corner reduction the characteristic-zero split yields
an honest base-field power series and a proper coprime constant cluster. -/
theorem exists_integral_split_reduction (hd : 2 ≤ d)
    (hIH : ∀ n : ℕ, 1 ≤ n → n < d → TameIntegralityForDeg n)
    (M : StrictUnitLeadingCornerModel d) :
    ∃ (N : StrictUnitLeadingCornerModel d) (G : Polynomial (Polynomial (Constants N)))
      (hy : ∀ n, N.w.valuation N.L (N.y₁ n) ≤ 1),
      SplitCorner N ∧ ReducesTo N G ∧
      (G.map Polynomial.coeToPowerSeries.ringHom).eval (baseRoot N hy) = 0 ∧
      let β := PowerSeries.constantCoeff (baseRoot N hy)
      let P := G.map (Polynomial.evalRingHom (0 : Constants N))
      ∃ (m : ℕ) (Q : Polynomial (Constants N)), 0 < m ∧ m < d ∧
        Q.Monic ∧ 0 < Q.natDegree ∧
        P = (Polynomial.X - Polynomial.C β) ^ m * Q ∧ Q.eval β ≠ 0 ∧
        IsCoprime ((Polynomial.X - Polynomial.C β) ^ m) Q ∧
        ((Polynomial.X - Polynomial.C β) ^ m).resultant Q ≠ 0 := by
  obtain ⟨M₀, hclean⟩ := exists_clean_corner M
  obtain ⟨N, hs⟩ := split_corner_of_clean M₀ hclean
  have hy := split_corner_integral hd hIH N hs
  obtain ⟨G, hg, _⟩ := exists_residueBivPolynomial_seriesDiscCoeff_of_fixed_tail
    (d := d) (N.w.valuation N.L) (d*N.a) N.hc₁_val
    (cornerModel_all_coeffs_eventuallyValLt_one_explicit N)
  exact ⟨N, G, hy, hs, hg, baseRoot_eval N hg hy, baseRoot_split N hg hs hy⟩

/-- The actual corner furnished by the dichotomy satisfies geometric decay.
The sole exclusion here is for a decaying, split model with an integral root.
In particular no decay or extra integrality has been assumed of the input. -/
theorem tame_core_of_exclude_decaying_integral_split (hd : 3 ≤ d)
    (hexclude : ∀ M : StrictUnitLeadingCornerModel d, Decaying M → SplitCorner M →
      (∀ n, M.w.valuation M.L (M.y₁ n) ≤ 1) → False) :
    TameSingleClusterCoreHyp d := by
  intro hIH K _ _ v ν c y hvfac hc_mon hc_val htr hlt0 hunit hΔ_ul hroot
  rcases tameSingleClusterCore_dichotomy hd hIH v hvfac hc_mon hc_val htr hlt0 hunit hΔ_ul hroot
    with hint | ⟨a, b, ha, hb, hbd, hcop, _, hface, ρ, hpos, hlt, hle, heq⟩
  · exact hint
  · obtain ⟨M, _, _, hdec⟩ := exists_geometric_corner_rescale (by omega) v
      ha hb hbd hcop hvfac hc_mon hc_val htr hface hpos hlt hle heq hΔ_ul hroot
    obtain ⟨N, hg, hs⟩ := exists_decaying_split_corner M hdec
    exact False.elim (hexclude N hg hs (split_corner_integral (by omega) hIH N hs))

end Smale5.ResidueNewton
