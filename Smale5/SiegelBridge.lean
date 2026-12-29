/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Definitions

/-! # Heights and bit lengths of integer points

The quantitative Siegel theorem of Alpöge, his anonymous collaborator and Claude bounds the
absolute logarithmic heights of both coordinates. These bounds control the height used in
Section 4 and the number of bits needed to write an integer point.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Smale5

/-- Absolute logarithmic height of an integer `a : ℤ`, matching
`EffectiveMordellSharp.AbcStatement.absoluteLogHeight` on `ℚ` for integers:
`h_abs(a) = log(max(1, |a|))`. -/
noncomputable def intAbsLogHeight (a : ℤ) : ℝ :=
  Real.log (max 1 (a.natAbs : ℝ))

/-- The quantitative Siegel bound for rational points with integral coordinates.
Smale5.quantitativeSiegel_proved supplies this bound from the bundled proof. -/
def QuantitativeSiegelHyp : Prop :=
  ∀ (f : IntBivPoly) (H : ℝ),
    IsHyperbolic f →
    (∀ e : Fin 2 →₀ ℕ, intAbsLogHeight (f.coeff e) ≤ H) →
    ∀ x y : ℤ, evalInt f x y = 0 →
      intAbsLogHeight x ≤ (f.totalDegree : ℝ) ^ (2 ^ 420) * (H + 1) ∧
      intAbsLogHeight y ≤ (f.totalDegree : ℝ) ^ (2 ^ 420) * (H + 1)

/-- If both absolute logarithmic heights are at most `B`, then the paper's height
`log(2 + max(|x|, |y|))` is at most `log 3 + B`. -/
theorem logHeight_le_of_intAbsLogHeight_le {x y : ℤ} {B : ℝ}
    (hx : intAbsLogHeight x ≤ B) (hy : intAbsLogHeight y ≤ B) :
    logHeight x y ≤ Real.log 3 + B := by
  unfold logHeight intAbsLogHeight at *
  set M : ℝ := max (max 1 (x.natAbs : ℝ)) (max 1 (y.natAbs : ℝ))
  have hM1 : 1 ≤ M := le_trans (le_max_left 1 (x.natAbs : ℝ)) (le_max_left _ _)
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hmax_le : (max (x.natAbs : ℝ) (y.natAbs : ℝ)) ≤ M :=
    max_le_max (le_max_right 1 (x.natAbs : ℝ)) (le_max_right 1 (y.natAbs : ℝ))
  have h2_le : 2 + (max x.natAbs y.natAbs : ℝ) ≤ 3 * M := by linarith
  have hpos2 : 0 < 2 + (max x.natAbs y.natAbs : ℝ) := by positivity
  have hlogM : Real.log M ≤ B := by
    have hlog_max : Real.log M = max (Real.log (max 1 (x.natAbs : ℝ))) (Real.log (max 1 (y.natAbs : ℝ))) := by
      rcases le_total (max 1 (x.natAbs : ℝ)) (max 1 (y.natAbs : ℝ)) with hle | hle
      · have h1 : 0 < max 1 (x.natAbs : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        simp only [M, max_eq_right hle, max_eq_right (Real.log_le_log h1 hle)]
      · have h1 : 0 < max 1 (y.natAbs : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        simp only [M, max_eq_left hle, max_eq_left (Real.log_le_log h1 hle)]
    rw [hlog_max]
    exact max_le hx hy
  calc
    Real.log (2 + (max x.natAbs y.natAbs : ℝ))
      ≤ Real.log (3 * M) := Real.log_le_log hpos2 h2_le
    _ = Real.log 3 + Real.log M := Real.log_mul (by norm_num) (ne_of_gt hMpos)
    _ ≤ Real.log 3 + B := by linarith

/-- The quantitative Siegel bound gives `logHeight x y ≤ log 3 + d^(2^420) * (H + 1)` on a
hyperbolic curve of degree `d` and coefficient height at most `H`. -/
theorem hyperbolic_logHeight_bound (hSiegel : QuantitativeSiegelHyp)
    (f : IntBivPoly) (H : ℝ) (hhyp : IsHyperbolic f)
    (hcoeff : ∀ e : Fin 2 →₀ ℕ, intAbsLogHeight (f.coeff e) ≤ H)
    (x y : ℤ) (hzero : evalInt f x y = 0) :
    logHeight x y ≤ Real.log 3 + (f.totalDegree : ℝ) ^ (2 ^ 420) * (H + 1) := by
  rcases hSiegel f H hhyp hcoeff x y hzero with ⟨hx, hy⟩
  exact logHeight_le_of_intAbsLogHeight_le hx hy

/-- Bit-length bound from `intAbsLogHeight`: if `log(max(1, |a|)) ≤ B`, then
`a.natAbs.size ≤ ⌈B / log 2⌉₊ + 1`. -/
theorem natAbs_size_le_of_intAbsLogHeight_le {a : ℤ} {B : ℝ}
    (hB : intAbsLogHeight a ≤ B) :
    a.natAbs.size ≤ Nat.ceil (B / Real.log 2) + 1 := by
  by_cases ha : a.natAbs = 0
  · simp [ha]
  · set k : ℕ := Nat.ceil (B / Real.log 2) + 1
    rw [Nat.size_le]
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv : B / Real.log 2 ≤ (Nat.ceil (B / Real.log 2) : ℝ) := Nat.le_ceil _
    have hB_lt : B < (k : ℝ) * Real.log 2 := by
      have h1 : B ≤ (Nat.ceil (B / Real.log 2) : ℝ) * Real.log 2 :=
        (div_le_iff₀ hlog2pos).mp hdiv
      have hk : (k : ℝ) = (Nat.ceil (B / Real.log 2) : ℝ) + 1 := by
        simp [k]
      rw [hk]
      linarith
    have hpos_a : (0 : ℝ) < (a.natAbs : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero ha
    have h1_le_a : (1 : ℝ) ≤ (a.natAbs : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero ha)
    have hlog_a : Real.log (a.natAbs : ℝ) ≤ B := by
      unfold intAbsLogHeight at hB
      rwa [max_eq_right h1_le_a] at hB
    have hlog_lt : Real.log (a.natAbs : ℝ) < Real.log ((2 ^ k : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      linarith
    have hlt_real : (a.natAbs : ℝ) < ((2 ^ k : ℕ) : ℝ) :=
      (Real.log_lt_log_iff hpos_a (by positivity)).mp hlog_lt
    exact_mod_cast hlt_real

end Smale5
