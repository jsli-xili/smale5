/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.GeneralTameBound

/-! # Cancellation in a depressed cubic

In the balanced case, translation to the double residue root distinguishes the two
possible behaviors of the cubic.
-/

namespace Smale5

section DoubleRootAlgebra

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

private lemma val_two_three_of_six_c {v : Valuation K Γ₀} (hv6 : v (6 : K) = 1) :
    v (2 : K) = 1 ∧ v (3 : K) = 1 := by
  have hv2_le : v (2 : K) ≤ 1 := by simpa using val_natCast_le_one v 2
  have hv3_le : v (3 : K) ≤ 1 := by simpa using val_natCast_le_one v 3
  have hmul : v (2 : K) * v (3 : K) = 1 := by
    have h6 : (6 : K) = 2 * 3 := by norm_num
    rw [h6, map_mul] at hv6; exact hv6
  refine ⟨le_antisymm hv2_le ?_, le_antisymm hv3_le ?_⟩
  · by_contra hlt; push Not at hlt
    exact ne_of_lt (lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left hv3_le zero_le) hlt) hmul
  · by_contra hlt; push Not at hlt
    exact ne_of_lt (lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right hv2_le zero_le) hlt) hmul

/-- **Exact Rational Double-Root Identity for Tame Balanced-Cancellation Cubics**:
when `v(6) = 1`, `v(p₀) = 1`, `v(q₀) = 1`, and `v(4 * p₀^3 + 27 * q₀^2) < 1`,
`α := -(3 * q₀) / (2 * p₀) ∈ K` is a `v`-unit double root mod `𝔪_v`, and `-2 * α` is a
simple `v`-unit root mod `𝔪_v` — with no field extension needed. -/
theorem tame_cubic_double_root_unit
    (v : Valuation K Γ₀) {p₀ q₀ : K}
    (hv6 : v (6 : K) = 1)
    (hp₀ : v p₀ = 1) (hq₀ : v q₀ = 1)
    (hΔ : v (4 * p₀ ^ 3 + 27 * q₀ ^ 2) < 1) :
    let α : K := -(3 * q₀) / (2 * p₀)
    v α = 1 ∧
    v (3 * α ^ 2 + p₀) < 1 ∧
    v (α ^ 3 + p₀ * α + q₀) < 1 ∧
    v (3 * α) = 1 ∧
    v ((-2 * α) ^ 3 + p₀ * (-2 * α) + q₀) < 1 ∧
    v (3 * (-2 * α) ^ 2 + p₀) = 1 := by
  obtain ⟨hv2, hv3⟩ := val_two_three_of_six_c hv6
  have h2ne : (2 : K) ≠ 0 := fun h => by rw [h, map_zero] at hv2; exact zero_ne_one hv2
  have hpne : p₀ ≠ 0 := fun h => by rw [h, map_zero] at hp₀; exact zero_ne_one hp₀
  have h2p_ne : (2 : K) * p₀ ≠ 0 := mul_ne_zero h2ne hpne
  have hv2p : v (2 * p₀) = 1 := by rw [map_mul, hv2, hp₀, mul_one]
  intro α
  have hvα : v α = 1 := by
    dsimp [α]
    rw [map_div₀, Valuation.map_neg, map_mul, hv3, hq₀, mul_one, hv2p, div_one]
  have hderiv_id : 3 * α ^ 2 + p₀ = (4 * p₀ ^ 3 + 27 * q₀ ^ 2) / (4 * p₀ ^ 2) := by
    dsimp [α]
    rw [show (4 : K) = 2 ^ 2 by norm_num]
    field_simp [h2ne, hpne]
    ring
  have hderiv_lt : v (3 * α ^ 2 + p₀) < 1 := by
    rw [hderiv_id, map_div₀]
    have hvden : v (4 * p₀ ^ 2) = 1 := by
      have : (4 : K) = 2 ^ 2 := by norm_num
      rw [map_mul, this, map_pow, hv2, map_pow, hp₀]; simp
    rwa [hvden, div_one]
  have hval_id : α ^ 3 + p₀ * α + q₀ = -(q₀ / (2 * p₀) ^ 3) * (4 * p₀ ^ 3 + 27 * q₀ ^ 2) := by
    dsimp [α]
    rw [show (4 : K) = 2 ^ 2 by norm_num]
    field_simp [h2ne, hpne]
    ring
  have hval_lt : v (α ^ 3 + p₀ * α + q₀) < 1 := by
    rw [hval_id, map_mul, Valuation.map_neg, map_div₀, hq₀, map_pow, hv2p, one_pow, div_one, one_mul]
    exact hΔ
  have h3α : v (3 * α) = 1 := by rw [map_mul, hv3, hvα, mul_one]
  have hsimple_val_id : (-2 * α) ^ 3 + p₀ * (-2 * α) + q₀ =
      (q₀ / p₀ ^ 3) * (4 * p₀ ^ 3 + 27 * q₀ ^ 2) := by
    dsimp [α]
    field_simp [h2ne, hpne]
    ring
  have hsimple_val_lt : v ((-2 * α) ^ 3 + p₀ * (-2 * α) + q₀) < 1 := by
    rw [hsimple_val_id, map_mul, map_div₀, hq₀, map_pow, hp₀, one_pow, div_one, one_mul]
    exact hΔ
  have hsimple_deriv_id : 3 * (-2 * α) ^ 2 + p₀ =
      9 * α ^ 2 + (3 * α ^ 2 + p₀) := by ring
  have hsimple_deriv_val : v (3 * (-2 * α) ^ 2 + p₀) = 1 := by
    rw [hsimple_deriv_id, add_comm]
    have hv9 : v (9 * α ^ 2) = 1 := by
      have : (9 : K) = 3 ^ 2 := by norm_num
      rw [map_mul, this, map_pow, hv3, map_pow, hvα]; simp
    rw [v.map_add_eq_of_lt_right (by rwa [hv9]), hv9]
  exact ⟨hvα, hderiv_lt, hval_lt, h3α, hsimple_val_lt, hsimple_deriv_val⟩

/-- **Balanced-Cancellation Shift Theorem**:
shifting a monic `v`-integral depressed cubic with `v(p 0) = 1`, `v(q 0) = 1`, and
`v(4 (p 0)^3 + 27 (q 0)^2) < 1` by the constant series `α = -(3 * q 0) / (2 * p 0)`
produces a monic `v`-integral cubic `W^3 + b₂(T) W^2 + b₁(T) W + b₀(T)` with exact same
`seriesDiscCoeff` and `IsUnitLeading` order `ν`, `v(b₂ 0) = 1`, `v(b₁ 0) < 1`, `v(b₀ 0) < 1`,
and exact `v`-integrality / `r ≤ 1` radius-bound transfer. -/
theorem tame_cubic_balanced_cancel_shift
    (v : Valuation K Γ₀)
    {ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hv6 : v (6 : K) = 1)
    (hc_mon : IsMonicSeries c 3)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hc_dep : ∀ k, c 2 k = 0)
    (hp₀ : v (c 1 0) = 1) (hq₀ : v (c 0 0) = 1)
    (hΔ₀ : v (4 * (c 1 0) ^ 3 + 27 * (c 0 0) ^ 2) < 1)
    (hΔ_ul : IsUnitLeading v (seriesDiscCoeff c 3) ν)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M 3).eval (seqTrunc y M)) :
    let α : K := -(3 * c 0 0) / (2 * c 1 0)
    let a : ℕ → K := fun n => if n = 0 then α else 0
    let c₁ := seriesShiftY a c 3
    let y₁ := fun n => y n - a n
    v α = 1 ∧
    IsMonicSeries c₁ 3 ∧
    (∀ j k, v (c₁ j k) ≤ 1) ∧
    (∀ k, seriesDiscCoeff c₁ 3 k = seriesDiscCoeff c 3 k) ∧
    IsUnitLeading v (seriesDiscCoeff c₁ 3) ν ∧
    v (c₁ 2 0) = 1 ∧
    v (c₁ 1 0) < 1 ∧
    v (c₁ 0 0) < 1 ∧
    (∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c₁ M 3).eval (seqTrunc y₁ M)) ∧
    ((∀ n, v (y₁ n) ≤ 1) → ∀ n, v (y n) ≤ 1) ∧
    (∀ r : Γ₀, r ≤ 1 →
      (∃ B : Γ₀, ∀ n, v (y₁ n) * r ^ n ≤ B) →
      ∃ B : Γ₀, ∀ n, v (y n) * r ^ n ≤ B) := by
  intro α a c₁ y₁
  have hdr := tame_cubic_double_root_unit v hv6 hp₀ hq₀ hΔ₀
  rcases hdr with ⟨hvα, hderiv_lt, hval_lt, h3α, _, _⟩
  have ha_val : ∀ n, v (a n) ≤ 1 := by
    intro n; dsimp [a]; split_ifs
    · exact le_of_eq hvα
    · simp
  have hsh := seriesShiftY_unitDisc v (by omega : 1 ≤ 3) ha_val hc_mon hc_val hΔ_ul hroot
  rcases hsh with ⟨hmon₁, hval₁, hdisc_eq, hΔ₁_ul, hroot₁, hint, hrad⟩
  -- Compute `c₁ 2 0`, `c₁ 1 0`, `c₁ 0 0` from the `X`-constant polynomial evaluation.
  have hb_eq : ∀ j, j ≤ 3 → c₁ j 0 = (((bivTrunc c 1 3).comp (Polynomial.X + Polynomial.C (Polynomial.C α))).coeff j).coeff 0 := by
    intro j hj
    have hcongr := bivTrunc_seriesShiftY_congr a c 3 1 j
    have ha1 : seqTrunc a 1 = Polynomial.C α := by
      ext k; rw [seqTrunc_coeff, Polynomial.coeff_C]
      dsimp [a]
      by_cases hk : k = 0
      · subst hk; simp
      · simp [hk, show ¬ k < 1 by omega]
    rw [ha1] at hcongr
    rw [Polynomial.X_pow_dvd_iff] at hcongr
    have h0 := hcongr 0 (by omega)
    rw [Polynomial.coeff_sub, bivTrunc_coeff_coeff] at h0
    have hsub := sub_eq_zero.mp h0
    simpa [hj] using hsub
  have hpoly0 : (bivTrunc c 1 3).map (Polynomial.evalRingHom 0) =
      Polynomial.X ^ 3 + Polynomial.C (c 1 0) * Polynomial.X + Polynomial.C (c 0 0) := by
    ext j
    rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero,
      bivTrunc_coeff_coeff]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]
    by_cases hj0 : j = 0
    · subst hj0; simp
    · by_cases hj1 : j = 1
      · subst hj1; simp
      · by_cases hj2 : j = 2
        · subst hj2; simp [hc_dep]
        · by_cases hj3 : j = 3
          · subst hj3; simp [hc_mon.1 0]
          · simp [hj0, hj3, Ne.symm hj1, show ¬ j ≤ 3 by omega]
  have hb_eval : ∀ j, j ≤ 3 → c₁ j 0 =
      ((Polynomial.X + Polynomial.C α) ^ 3 +
       Polynomial.C (c 1 0) * (Polynomial.X + Polynomial.C α) +
       Polynomial.C (c 0 0)).coeff j := by
    intro j hj
    rw [hb_eq j hj, Polynomial.coeff_zero_eq_eval_zero]
    change (Polynomial.evalRingHom 0)
      (((bivTrunc c 1 3).comp (Polynomial.X + Polynomial.C (Polynomial.C α))).coeff j) = _
    rw [← Polynomial.coeff_map, Polynomial.map_comp, hpoly0]
    simp [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
  have hexp : (Polynomial.X + Polynomial.C α) ^ 3 +
      Polynomial.C (c 1 0) * (Polynomial.X + Polynomial.C α) + Polynomial.C (c 0 0) =
      Polynomial.X ^ 3 + Polynomial.C (3 * α) * Polynomial.X ^ 2 +
      Polynomial.C (3 * α ^ 2 + c 1 0) * Polynomial.X +
      Polynomial.C (α ^ 3 + c 1 0 * α + c 0 0) := by
    simp only [map_add, map_mul, map_pow, map_ofNat]; ring
  have hc₁_2 : c₁ 2 0 = 3 * α := by
    rw [hb_eval 2 (by omega), hexp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hc₁_1 : c₁ 1 0 = 3 * α ^ 2 + c 1 0 := by
    rw [hb_eval 1 (by omega), hexp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hc₁_0 : c₁ 0 0 = α ^ 3 + c 1 0 * α + c 0 0 := by
    rw [hb_eval 0 (by omega), hexp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hrad' : ∀ r : Γ₀, r ≤ 1 →
      (∃ B : Γ₀, ∀ n, v (y₁ n) * r ^ n ≤ B) →
      ∃ B : Γ₀, ∀ n, v (y n) * r ^ n ≤ B := fun r hr hz =>
    radius_bound_of_seriesShiftY v (fun n => by dsimp [y₁]; ring)
      ⟨1, fun n => mul_le_one' (ha_val n) (pow_le_one' hr n)⟩ hz
  exact ⟨hvα, hmon₁, hval₁, hdisc_eq, hΔ₁_ul,
    by rwa [hc₁_2], by rwa [hc₁_1], by rwa [hc₁_0], hroot₁, hint.mp, hrad'⟩

/-- **Balanced-Cancellation Simple-Root Branch Integrality**:
if `y 0` is congruent modulo `𝔪_v` to the simple root `-2 * α`, then `y` is
unconditionally `v`-integral (for all `ν`, without needing `v(Δ_ν) = 1`). -/
theorem tame_cubic_balanced_cancel_simple_root_integral
    (v : Valuation K Γ₀)
    {c : ℕ → ℕ → K} {y : ℕ → K}
    (hv6 : v (6 : K) = 1)
    (hc_mon : IsMonicSeries c 3)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hc_dep : ∀ k, c 2 k = 0)
    (hp₀ : v (c 1 0) = 1) (hq₀ : v (c 0 0) = 1)
    (hΔ₀ : v (4 * (c 1 0) ^ 3 + 27 * (c 0 0) ^ 2) < 1)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M 3).eval (seqTrunc y M))
    (hy0_int : v (y 0) ≤ 1)
    (hy0_simple : v (y 0 - (-2 * (-(3 * c 0 0) / (2 * c 1 0)))) < 1) :
    ∀ n : ℕ, v (y n) ≤ 1 := by
  set α : K := -(3 * c 0 0) / (2 * c 1 0)
  obtain ⟨hv2, _⟩ := val_two_three_of_six_c hv6
  have hdr := tame_cubic_double_root_unit v hv6 hp₀ hq₀ hΔ₀
  rcases hdr with ⟨hvα, _, _, _, _, hsimple_deriv⟩
  have h2α_le : v (-2 * α) ≤ 1 := by
    rw [show (-2 : K) * α = -(2 * α) by ring, Valuation.map_neg, map_mul, hv2, hvα, mul_one]
  have hsub := val_seriesDerivEval_zero_sub_lt_one v (c := c) (y := y) (d := 3) (α := -2 * α)
    hc_val hy0_int h2α_le hy0_simple
  have hpoly0 : (((bivTrunc c 1 3).map (Polynomial.evalRingHom 0)).derivative).eval (-2 * α) =
      3 * (-2 * α) ^ 2 + c 1 0 := by
    have hP : (bivTrunc c 1 3).map (Polynomial.evalRingHom 0) =
        Polynomial.X ^ 3 + Polynomial.C (c 1 0) * Polynomial.X + Polynomial.C (c 0 0) := by
      ext j
      rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero,
        bivTrunc_coeff_coeff]
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · by_cases hj1 : j = 1
        · subst hj1; simp
        · by_cases hj2 : j = 2
          · subst hj2; simp [hc_dep]
          · by_cases hj3 : j = 3
            · subst hj3; simp [hc_mon.1 0]
            · simp [hj0, hj3, Ne.symm hj1, show ¬ j ≤ 3 by omega]
    rw [hP]
    simp only [Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_C_mul,
      Polynomial.derivative_X, Polynomial.derivative_C, mul_one, add_zero,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    norm_num
  rw [hpoly0] at hsub
  have hderiv_unit : v (seriesDerivEval c y 3 0) = 1 := by
    have heq : seriesDerivEval c y 3 0 =
        (3 * (-2 * α) ^ 2 + c 1 0) + (seriesDerivEval c y 3 0 - (3 * (-2 * α) ^ 2 + c 1 0)) := by ring
    rw [heq, add_comm, v.map_add_eq_of_lt_right (by rwa [hsimple_deriv]), hsimple_deriv]
  exact hensel_simple_root_integral v hc_val hroot ⟨hy0_int, hderiv_unit⟩

/-- **Balanced-Cancellation Root Dichotomy**:
for any `v`-integral root `y` of a tame balanced-cancellation depressed cubic,
either `y 0 ≡ -2 * α (mod 𝔪_v)` (in which case `y` is unconditionally `v`-integral)
or `y 0 ≡ α (mod 𝔪_v)` (in which case `y - α` lies in the unit-`b₂(0)` double-root branch). -/
theorem tame_cubic_balanced_cancel_dichotomy
    (v : Valuation K Γ₀)
    {c : ℕ → ℕ → K} {y : ℕ → K}
    (hv6 : v (6 : K) = 1)
    (hc_mon : IsMonicSeries c 3)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hc_dep : ∀ k, c 2 k = 0)
    (hp₀ : v (c 1 0) = 1) (hq₀ : v (c 0 0) = 1)
    (hΔ₀ : v (4 * (c 1 0) ^ 3 + 27 * (c 0 0) ^ 2) < 1)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M 3).eval (seqTrunc y M))
    (hy0_int : v (y 0) ≤ 1) :
    let α : K := -(3 * c 0 0) / (2 * c 1 0)
    (v (y 0 - (-2 * α)) < 1 ∧ ∀ n : ℕ, v (y n) ≤ 1) ∨
    v (y 0 - α) < 1 := by
  intro α
  have hdr := tame_cubic_double_root_unit v hv6 hp₀ hq₀ hΔ₀
  rcases hdr with ⟨hvα, hderiv_lt, hval_lt, _, _, _⟩
  -- At `T = 0`, `y(0)^3 + p₀ * y(0) + q₀ = 0`.
  have hy0_eq : (y 0) ^ 3 + c 1 0 * y 0 + c 0 0 = 0 := by
    have h1 := hroot 1
    rw [Polynomial.X_pow_dvd_iff] at h1
    have h0 := h1 0 (by omega)
    rw [Polynomial.coeff_zero_eq_eval_zero] at h0
    have hs1 : seqTrunc y 1 = Polynomial.C (y 0) := by
      ext k; rw [seqTrunc_coeff, Polynomial.coeff_C]
      by_cases hk : k = 0
      · subst hk; simp
      · simp [hk, show ¬ k < 1 by omega]
    have hP : (bivTrunc c 1 3).map (Polynomial.evalRingHom 0) =
        Polynomial.X ^ 3 + Polynomial.C (c 1 0) * Polynomial.X + Polynomial.C (c 0 0) := by
      ext j
      rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero,
        bivTrunc_coeff_coeff]
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · by_cases hj1 : j = 1
        · subst hj1; simp
        · by_cases hj2 : j = 2
          · subst hj2; simp [hc_dep]
          · by_cases hj3 : j = 3
            · subst hj3; simp [hc_mon.1 0]
            · simp [hj0, hj3, Ne.symm hj1, show ¬ j ≤ 3 by omega]
    rw [hs1] at h0
    have hmap : (Polynomial.evalRingHom 0)
        (Polynomial.eval₂ (RingHom.id _) (Polynomial.C (y 0)) (bivTrunc c 1 3)) =
        ((bivTrunc c 1 3).map (Polynomial.evalRingHom 0)).eval (y 0) := by
      rw [Polynomial.hom_eval₂]; simp [Polynomial.eval_map]
    change (Polynomial.evalRingHom 0)
      (Polynomial.eval₂ (RingHom.id _) (Polynomial.C (y 0)) (bivTrunc c 1 3)) = 0 at h0
    rw [hmap, hP] at h0
    simpa [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C] using h0
  -- Factor `f(y 0) = (y 0 - α)^2 * (y 0 - (-2 * α)) + (3α^2 + p₀)*(y 0 - α) + f(α) = 0`.
  have hfac : (y 0 - α) ^ 2 * (y 0 - (-2 * α)) =
      -((3 * α ^ 2 + c 1 0) * (y 0 - α) + (α ^ 3 + c 1 0 * α + c 0 0)) := by
    linear_combination hy0_eq
  have hv_prod_lt : v ((y 0 - α) ^ 2) * v (y 0 - (-2 * α)) < 1 := by
    have hwa : v (y 0 - α) ≤ 1 :=
      le_trans (Valuation.map_sub v _ _) (max_le hy0_int (le_of_eq hvα))
    rw [← map_mul, hfac, Valuation.map_neg]
    refine lt_of_le_of_lt (Valuation.map_add v _ _) (max_lt ?_ hval_lt)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hwa zero_le) (by simpa using hderiv_lt)
  by_cases h1 : v (y 0 - α) < 1
  · exact Or.inr h1
  · push Not at h1
    have hsq : 1 ≤ v ((y 0 - α) ^ 2) := by
      rw [map_pow]; exact one_le_pow₀ h1
    have hsimple : v (y 0 - (-2 * α)) < 1 :=
      lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right hsq zero_le) hv_prod_lt
    exact Or.inl ⟨hsimple, tame_cubic_balanced_cancel_simple_root_integral v hv6 hc_mon hc_val hc_dep
      hp₀ hq₀ hΔ₀ hroot hy0_int hsimple⟩

end DoubleRootAlgebra

end Smale5
