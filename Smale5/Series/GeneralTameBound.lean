/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Wild.RadiusTransfer

/-! # Simple roots and tame descent

Hensel lifting gives the integrality estimate for a simple root. A change of scale
treats the case of a multiple residue root.
-/

namespace Smale5

section HenselSimpleRoot

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- Predicate asserting that `y 0` is a `v`-integral simple root of `P(0, Y)` modulo `𝔪_v`. -/
def HasSimpleModMRoot (v : Valuation K Γ₀) (c : ℕ → ℕ → K) (d : ℕ) (y : ℕ → K) : Prop :=
  v (y 0) ≤ 1 ∧ v (seriesDerivEval c y d 0) = 1

/-- Exact evaluation of `seriesDerivEval c y d 0` using `Polynomial.map (evalRingHom 0)`. -/
lemma seriesDerivEval_zero_eq_eval_map (c : ℕ → ℕ → K) (y : ℕ → K) (d : ℕ) :
    seriesDerivEval c y d 0 =
      (((bivTrunc c 1 d).map (Polynomial.evalRingHom 0)).derivative).eval (y 0) := by
  unfold seriesDerivEval
  have h1 : seqTrunc y 1 = Polynomial.C (y 0) := by
    ext k; rw [seqTrunc_coeff, Polynomial.coeff_C]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk, show ¬ k < 1 by omega]
  rw [h1, Polynomial.coeff_zero_eq_eval_zero, Polynomial.derivative_map]
  change (Polynomial.evalRingHom 0) (Polynomial.eval₂ (RingHom.id _) (Polynomial.C (y 0)) (bivTrunc c 1 d).derivative) = _
  rw [Polynomial.hom_eval₂]
  simp [Polynomial.eval_map]

/-- Congruence of `seriesDerivEval c y d 0` modulo `𝔪_v`: if `v (y 0 - α) < 1` and
`c` is `v`-integral, then `v (seriesDerivEval c y d 0 - P₀'(α)) < 1`. -/
lemma val_seriesDerivEval_zero_sub_lt_one (v : Valuation K Γ₀)
    {c : ℕ → ℕ → K} {y : ℕ → K} {d : ℕ} {α : K}
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hy0 : v (y 0) ≤ 1) (hα : v α ≤ 1) (hdiff : v (y 0 - α) < 1) :
    v (seriesDerivEval c y d 0 -
      (((bivTrunc c 1 d).map (Polynomial.evalRingHom 0)).derivative).eval α) < 1 := by
  rw [seriesDerivEval_zero_eq_eval_map]
  set P₀ := ((bivTrunc c 1 d).map (Polynomial.evalRingHom 0)).derivative
  have hP₀_coeff : ∀ j, v (P₀.coeff j) ≤ 1 := by
    intro j
    change v ((((bivTrunc c 1 d).map (Polynomial.evalRingHom 0)).derivative).coeff j) ≤ 1
    rw [Polynomial.coeff_derivative, Polynomial.coeff_map, Polynomial.coe_evalRingHom,
      ← Polynomial.coeff_zero_eq_eval_zero, bivTrunc_coeff_coeff]
    split_ifs
    · rw [map_mul]
      exact mul_le_one' (hc_val (j + 1) 0) (by simpa using val_natCast_le_one v (j + 1))
    · simp
  have hdvd : (y 0 - α) ∣ (P₀.eval (y 0) - P₀.eval α) := Polynomial.sub_dvd_eval_sub (y 0) α P₀
  -- Factor each difference of powers by the difference of the arguments.
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt v one_ne_zero (fun j _ => ?_)
  rw [← mul_sub, map_mul]
  have hpow : ∀ m : ℕ, v ((y 0) ^ m - α ^ m) < 1 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : (y 0) ^ (m + 1) - α ^ (m + 1) =
          (y 0) * ((y 0) ^ m - α ^ m) + (y 0 - α) * α ^ m := by ring
      rw [hsplit]
      refine lt_of_le_of_lt (Valuation.map_add v _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hy0 zero_le) (by simpa using ih)
      · rw [map_mul]
        have hαm : v (α ^ m) ≤ 1 := by rw [map_pow]; exact pow_le_one' hα m
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hαm zero_le) (by simpa using hdiff)
  have hpow_j := hpow j
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hP₀_coeff j) zero_le) (by simpa using hpow_j)

/-- **General-Degree Hensel Simple-Root Integrality**:
For any degree `d ≥ 1`, any `v`-integral series `c`, and any formal root `y` of `c`:
if `v (y 0) ≤ 1` and `v (seriesDerivEval c y d 0) = 1`, then `∀ n, v (y n) ≤ 1`.
Holds unconditionally for all `d`, all `ν`, and all places (including wild primes `p ∣ d!`). -/
theorem hensel_simple_root_integral (v : Valuation K Γ₀)
    {c : ℕ → ℕ → K} {d : ℕ} {y : ℕ → K}
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M))
    (hsimple : HasSimpleModMRoot v c d y) :
    ∀ n : ℕ, v (y n) ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · exact hsimple.1
    · -- Let `y₀ := seqTrunc y (n + 1)` (the prefix of length `n + 1`, all `v`-integral by `ih`).
      -- Let `G := bivTrunc c (n + 2) d` (all coefficients `v`-integral).
      -- Then `seqTrunc y (n + 2) = y₀ + C (y (n + 1)) * X^(n + 1)`.
      -- By Taylor expansion modulo `X^(n + 2)`:
      -- `0 ≡ G(y₀) + G'(y₀) * y(n + 1) * X^(n + 1) (mod X^(n + 2))`.
      -- Hence `G'(y₀).coeff 0 * y (n + 1) = -(G.eval y₀).coeff (n + 1)`.
      set y₀ : Polynomial K := seqTrunc y (n + 1)
      set G : Polynomial (Polynomial K) := bivTrunc c (n + 2) d
      -- Keep the constant and linear terms of the Taylor expansion. The square of the
      -- increment divides the remainder.
      have htaylor : ∀ (P : Polynomial (Polynomial K)) (a b : Polynomial K),
          b ^ 2 ∣ P.eval (a + b) - (P.eval a + P.derivative.eval a * b) := by
        intro P a b
        induction P using Polynomial.induction_on' with
        | add p q ihp ihq =>
          have hrew : (p + q).eval (a + b) - ((p + q).eval a + (p + q).derivative.eval a * b) =
              (p.eval (a + b) - (p.eval a + p.derivative.eval a * b)) +
              (q.eval (a + b) - (q.eval a + q.derivative.eval a * b)) := by
            simp [map_add]; ring
          rw [hrew]; exact dvd_add ihp ihq
        | monomial m r =>
          have hpow : ∀ k : ℕ, b ^ 2 ∣ (a + b) ^ k - (a ^ k + (k : Polynomial K) * a ^ (k - 1) * b) := by
            intro k; induction k with
            | zero => simp
            | succ k ihk =>
              rcases k with _ | k
              · simp
              · have hrew : (a + b) ^ (k + 2) - (a ^ (k + 2) + ((k + 2 : ℕ) : Polynomial K) * a ^ (k + 1) * b) =
                    (a + b) * ((a + b) ^ (k + 1) - (a ^ (k + 1) + ((k + 1 : ℕ) : Polynomial K) * a ^ k * b)) +
                    ((k + 1 : ℕ) : Polynomial K) * a ^ k * b ^ 2 := by
                  push_cast; ring
                have hrew' : (a + b) ^ (k + 1 + 1) - (a ^ (k + 1 + 1) + ((k + 1 + 1 : ℕ) : Polynomial K) * a ^ (k + 1 + 1 - 1) * b) =
                    (a + b) * ((a + b) ^ (k + 1) - (a ^ (k + 1) + ((k + 1 : ℕ) : Polynomial K) * a ^ (k + 1 - 1) * b)) +
                    ((k + 1 : ℕ) : Polynomial K) * a ^ k * b ^ 2 := by
                  push_cast; ring
                rw [hrew']
                exact dvd_add (dvd_mul_of_dvd_right ihk _) (dvd_mul_left _ _)
          have hrew : (Polynomial.monomial m r).eval (a + b) -
              ((Polynomial.monomial m r).eval a + (Polynomial.monomial m r).derivative.eval a * b) =
              r * ((a + b) ^ m - (a ^ m + (m : Polynomial K) * a ^ (m - 1) * b)) := by
            simp [Polynomial.eval_monomial, Polynomial.derivative_monomial]
            ring
          rw [hrew]; exact dvd_mul_of_dvd_right (hpow m) r
      set δ : Polynomial K := Polynomial.C (y (n + 1)) * Polynomial.X ^ (n + 1)
      have hδ2 : (Polynomial.X : Polynomial K) ^ (n + 2) ∣ δ ^ 2 := by
        rw [show δ ^ 2 = Polynomial.C (y (n + 1)) ^ 2 * Polynomial.X ^ (2 * (n + 1)) by
          dsimp [δ]; ring]
        exact dvd_mul_of_dvd_right (pow_dvd_pow Polynomial.X (by omega)) _
      have ht := dvd_trans hδ2 (htaylor G y₀ δ)
      have hzero : (Polynomial.X : Polynomial K) ^ (n + 2) ∣ G.eval (y₀ + δ) := by
        have := hroot (n + 2)
        -- `hdecomp` has an extra `C`; use `seqTrunc y (n+2) = y₀ + δ` directly
        have hd : seqTrunc y (n + 2) = y₀ + δ := by
          ext k
          rw [Polynomial.coeff_add, seqTrunc_coeff, seqTrunc_coeff, Polynomial.coeff_C_mul_X_pow]
          by_cases hk : k < n + 1
          · simp [hk, show k < n + 2 by omega, show k ≠ n + 1 by omega]
          · by_cases hkeq : k = n + 1
            · subst hkeq; simp
            · simp [hk, hkeq, show ¬ k < n + 2 by omega]
        rwa [← hd]
      have hdvd_lin : (Polynomial.X : Polynomial K) ^ (n + 2) ∣ G.eval y₀ + G.derivative.eval y₀ * δ := by
        have hrew : G.eval y₀ + G.derivative.eval y₀ * δ =
            G.eval (y₀ + δ) - (G.eval (y₀ + δ) - (G.eval y₀ + G.derivative.eval y₀ * δ)) := by ring
        rw [hrew]; exact dvd_sub hzero ht
      have hcoeff : (G.eval y₀).coeff (n + 1) + (G.derivative.eval y₀ * δ).coeff (n + 1) = 0 := by
        rw [Polynomial.X_pow_dvd_iff] at hdvd_lin
        simpa [Polynomial.coeff_add] using hdvd_lin (n + 1) (Nat.lt_succ_self (n + 1))
      have hlin_coeff : (G.derivative.eval y₀ * δ).coeff (n + 1) =
          (G.derivative.eval y₀).coeff 0 * y (n + 1) := by
        dsimp [δ]
        rw [show G.derivative.eval y₀ * (Polynomial.C (y (n + 1)) * Polynomial.X ^ (n + 1)) =
            (G.derivative.eval y₀ * Polynomial.C (y (n + 1))) * Polynomial.X ^ (n + 1) by ring]
        simpa using (Polynomial.coeff_mul_X_pow (G.derivative.eval y₀ * Polynomial.C (y (n + 1))) (n + 1) 0)
      have hderiv0 : (G.derivative.eval y₀).coeff 0 = seriesDerivEval c y d 0 := by
        have h := seriesDerivEval_eq_trunc c y (d := d) (M := n + 2) (k := 0) (by omega)
        have heq_y : ((bivTrunc c (n + 2) d).derivative.eval (seqTrunc y (n + 2))).coeff 0 =
            (G.derivative.eval y₀).coeff 0 := by
          have hd : seqTrunc y (n + 2) = y₀ + δ := by
            ext k
            rw [Polynomial.coeff_add, seqTrunc_coeff, seqTrunc_coeff, Polynomial.coeff_C_mul_X_pow]
            by_cases hk : k < n + 1
            · simp [hk, show k < n + 2 by omega, show k ≠ n + 1 by omega]
            · by_cases hkeq : k = n + 1
              · subst hkeq; simp
              · simp [hk, hkeq, show ¬ k < n + 2 by omega]
          rw [hd]
          have hdvd_y : (Polynomial.X : Polynomial K) ∣ G.derivative.eval (y₀ + δ) - G.derivative.eval y₀ := by
            have := Polynomial.sub_dvd_eval_sub (y₀ + δ) y₀ G.derivative
            simp only [add_sub_cancel_left] at this
            have hXδ : (Polynomial.X : Polynomial K) ∣ δ :=
              dvd_mul_of_dvd_right (dvd_pow_self Polynomial.X (by omega)) _
            exact dvd_trans hXδ this
          rw [Polynomial.X_dvd_iff] at hdvd_y
          have := hdvd_y
          rw [Polynomial.coeff_sub] at this
          exact sub_eq_zero.mp this
        rw [← heq_y, h]
      rw [hlin_coeff, hderiv0] at hcoeff
      have hy_val_eq : v (seriesDerivEval c y d 0 * y (n + 1)) = v ((G.eval y₀).coeff (n + 1)) := by
        have : seriesDerivEval c y d 0 * y (n + 1) = -(G.eval y₀).coeff (n + 1) :=
          eq_neg_of_add_eq_zero_right hcoeff
        rw [this, Valuation.map_neg]
      rw [map_mul, hsimple.2, one_mul] at hy_val_eq
      rw [hy_val_eq]
      -- Bound `v ((G.eval y₀).coeff (n + 1)) ≤ 1` since `G` and `y₀` have `v`-integral coefficients.
      have hpoly_int : ∀ (p q : Polynomial K),
          (∀ k, v (p.coeff k) ≤ 1) → (∀ k, v (q.coeff k) ≤ 1) →
          ∀ k, v ((p * q).coeff k) ≤ 1 := by
        intro p q hp hq k
        rw [Polynomial.coeff_mul]
        exact Valuation.map_sum_le v (fun x _ => by rw [map_mul]; exact mul_le_one' (hp x.1) (hq x.2))
      have hpow_int : ∀ (p : Polynomial K) (m : ℕ),
          (∀ k, v (p.coeff k) ≤ 1) → ∀ k, v ((p ^ m).coeff k) ≤ 1 := by
        intro p m hp; induction m with
        | zero => intro k; simp [Polynomial.coeff_one]; split_ifs <;> simp
        | succ m ihm => rw [pow_succ]; exact hpoly_int _ _ ihm hp
      have hy₀_int : ∀ k, v (y₀.coeff k) ≤ 1 := by
        intro k; rw [seqTrunc_coeff]
        split_ifs with hk
        · exact ih k hk
        · simp
      have hG_int : ∀ j k, v ((G.coeff j).coeff k) ≤ 1 := by
        intro j k; rw [bivTrunc_coeff_coeff]
        split_ifs
        · exact hc_val j k
        · simp
      rw [Polynomial.eval_eq_sum_range, Polynomial.finsetSum_coeff]
      exact Valuation.map_sum_le v (fun j _ => hpoly_int _ _ (hG_int j) (hpow_int y₀ j hy₀_int) (n + 1))

/-- Every formal root satisfying `HasSimpleModMRoot v c d y` is bounded by `1` on every
disk of radius `r ≤ 1`. -/
theorem general_radius_bound_of_simple_mod_m_root (v : Valuation K Γ₀)
    {c : ℕ → ℕ → K} {d : ℕ} {y : ℕ → K} {r : Γ₀}
    (hr : r ≤ 1)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M))
    (hsimple : HasSimpleModMRoot v c d y) :
    ∃ B : Γ₀, ∀ n : ℕ, v (y n) * r ^ n ≤ B := by
  have hint := hensel_simple_root_integral v hc_val hroot hsimple
  exact ⟨1, fun n => mul_le_one' (hint n) (pow_le_one' hr n)⟩

/-- **General-Degree Balanced Blowup Descent**:
Wraps `seriesBlowupY_unitDisc` for arbitrary `d ≥ 1`, `a ≥ 1`, transferring both exact
`v`-integrality and arbitrary `r ≤ 1` radius bounds from `y₁ = fun n => y (n + a)` back
to `y` while strictly decreasing `ν` to `ν - d * (d - 1) * a`. -/
theorem general_deg_d_balanced_blowup_descent (v : Valuation K Γ₀)
    {d a ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hd : 1 ≤ d)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hvan : ∀ j < d, ∀ k < (d - j) * a, c j k = 0)
    (hΔ_ul : IsUnitLeading v (seriesDiscCoeff c d) ν)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    let c₁ := seriesBlowupY a d c
    let y₁ := fun n => y (n + a)
    d * (d - 1) * a ≤ ν ∧
    IsMonicSeries c₁ d ∧
    (∀ j k, v (c₁ j k) ≤ 1) ∧
    IsUnitLeading v (seriesDiscCoeff c₁ d) (ν - d * (d - 1) * a) ∧
    v (seriesDiscCoeff c₁ d (ν - d * (d - 1) * a)) = v (seriesDiscCoeff c d ν) ∧
    (∀ n < a, y n = 0) ∧
    (∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c₁ M d).eval (seqTrunc y₁ M)) ∧
    ((∀ n, v (y₁ n) ≤ 1) → ∀ n, v (y n) ≤ 1) ∧
    (∀ r : Γ₀, r ≤ 1 →
      (∃ B : Γ₀, ∀ n, v (y₁ n) * r ^ n ≤ B) →
      ∃ B : Γ₀, ∀ n, v (y n) * r ^ n ≤ B) := by
  have hb := seriesBlowupY_unitDisc v hd hc_mon hc_val hvan hΔ_ul.1 hΔ_ul.2.1 hΔ_ul.2.2 hroot
  rcases hb with ⟨hle, hmon₁, hval₁, hdisc_eq, hΔ₁_ne, hΔ₁_lt, hΔ₁_max, hy_van, hroot₁⟩
  have hΔ₁_ul : IsUnitLeading v (seriesDiscCoeff (seriesBlowupY a d c) d) (ν - d * (d - 1) * a) :=
    ⟨hΔ₁_ne, hΔ₁_lt, hΔ₁_max⟩
  have hΔ₁_val : v (seriesDiscCoeff (seriesBlowupY a d c) d (ν - d * (d - 1) * a)) =
      v (seriesDiscCoeff c d ν) := by
    rw [hdisc_eq (ν - d * (d - 1) * a), Nat.sub_add_cancel hle]
  have hint : (∀ n, v (y (n + a)) ≤ 1) → ∀ n, v (y n) ≤ 1 := by
    intro hy₁ n
    by_cases hna : n < a
    · rw [hy_van n hna, map_zero]; exact zero_le_one
    · have : n = (n - a) + a := by omega
      rw [this]; exact hy₁ (n - a)
  have hrad : ∀ r : Γ₀, r ≤ 1 →
      (∃ B : Γ₀, ∀ n, v (y (n + a)) * r ^ n ≤ B) →
      ∃ B : Γ₀, ∀ n, v (y n) * r ^ n ≤ B := fun r hr hz =>
    radius_bound_of_seriesBlowupY v hr hy_van (fun _ => rfl) hz
  exact ⟨hle, hmon₁, hval₁, hΔ₁_ul, hΔ₁_val, hy_van, hroot₁, hint, hrad⟩

/-- **Blowup + Simple Mod-`𝔪_v` Root Integrality**:
if blowing up `Y = T^a Z` lands at a simple mod-`𝔪_v` root `z 0` of the blown-up
polynomial, then `y` is unconditionally `v`-integral. -/
theorem general_simple_mod_m_root_of_blowup (v : Valuation K Γ₀)
    {d a ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hd : 1 ≤ d)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hvan : ∀ j < d, ∀ k < (d - j) * a, c j k = 0)
    (hΔ_ul : IsUnitLeading v (seriesDiscCoeff c d) ν)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M))
    (hsimple : HasSimpleModMRoot v (seriesBlowupY a d c) d (fun n => y (n + a))) :
    ∀ n : ℕ, v (y n) ≤ 1 := by
  have hd_res := general_deg_d_balanced_blowup_descent v hd hc_mon hc_val hvan hΔ_ul hroot
  rcases hd_res with ⟨_, _, hval₁, _, _, _, hroot₁, hint, _⟩
  exact hint (hensel_simple_root_integral v hval₁ hroot₁ hsimple)

end HenselSimpleRoot

end Smale5
