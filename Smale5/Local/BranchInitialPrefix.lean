/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Local.EffectiveEisenstein
import Smale5.Complexity.Theorem2FromClause3

/-! # Initial coefficients of a monic branch

A scaling argument reduces the initial coefficient problem to the monic case. The
low-degree and discriminant-order-zero cases give the starting bounds.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Polynomial

namespace Smale5

private abbrev QbarEis := AlgebraicClosure ℚ

/-! ### 1. Pure Monic Algebraic-Integer Initial-Prefix Statement -/

/-- **Pure Monic Initial-Prefix Hypothesis**:
For a monic bivariate polynomial `Gt ∈ O[T][Y]` of `Y`-degree `d ≥ 1` with algebraic-integer
coefficients, discriminant resultant `Δt = Res_Y(Gt, Gt')` of `T`-order `ν`, an integer
`D_R ≥ 1` inverting `Δt.coeff ν` (`D_R / Δt.coeff ν ∈ O`), and a formal power series root
`yt` of `Gt`, there exists a positive integer `D_μ` of polynomial bit-size in
`d + ν + D_R.size + 1` clearing the denominators of `yt 0, ..., yt ν`. -/
def MonicInitialPrefixHyp : Prop :=
  ∃ C_m e_m : ℕ,
    ∀ (d ν D_R : ℕ) (Gt : Polynomial (Polynomial QbarEis)) (yt : ℕ → QbarEis),
      1 ≤ d → 1 ≤ D_R →
      Gt.Monic → Gt.natDegree = d →
      (∀ j k, IsIntegral ℤ ((Gt.coeff j).coeff k)) →
      (Gt.resultant Gt.derivative d (d - 1)).coeff ν ≠ 0 →
      (∀ k < ν, (Gt.resultant Gt.derivative d (d - 1)).coeff k = 0) →
      IsIntegral ℤ ((D_R : QbarEis) / (Gt.resultant Gt.derivative d (d - 1)).coeff ν) →
      (∀ M, (Polynomial.X : Polynomial QbarEis) ^ M ∣ Gt.eval (seqTrunc yt M)) →
      ∃ D_μ : ℕ, 1 ≤ D_μ ∧
        D_μ.size ≤ C_m * (d + ν + D_R.size + 1) ^ e_m ∧
        ∀ n ≤ ν, IsIntegral ℤ ((D_μ : QbarEis) * yt n)

/-! ### 2. Cases: `d = 1`, `ν = 0`, and `d = 2` (All `ν ≥ 0`) -/

/-- Helper: `X ^ M ∣ p` iff `∀ k < M, p.coeff k = 0`. -/
private lemma pre_X_pow_dvd_iff_coeff_eq_zero {R : Type*} [CommRing R]
    (p : Polynomial R) (M : ℕ) :
    (Polynomial.X : Polynomial R) ^ M ∣ p ↔ ∀ k < M, p.coeff k = 0 := by
  constructor
  · rintro ⟨q, rfl⟩ k hk
    rw [Polynomial.coeff_X_pow_mul']
    exact ite_eq_right (not_le.mpr hk)
  · intro h
    rw [Polynomial.X_pow_dvd_iff]
    exact h

/-- **`d = 1` Case**: Every coefficient `yt n` of a formal root of a monic
linear polynomial `Y + c_0(T) ∈ O[T][Y]` is already an algebraic integer (`D_μ = 1`). -/
theorem monicInitialPrefix_deg_one
    {Gt : Polynomial (Polynomial QbarEis)} {yt : ℕ → QbarEis}
    (hmon : Gt.Monic) (hdeg : Gt.natDegree = 1)
    (hint : ∀ j k, IsIntegral ℤ ((Gt.coeff j).coeff k))
    (hroot : ∀ M, (Polynomial.X : Polynomial QbarEis) ^ M ∣ Gt.eval (seqTrunc yt M)) :
    ∀ n : ℕ, IsIntegral ℤ (yt n) := by
  have hGt_eq : Gt = Polynomial.X + Polynomial.C (Gt.coeff 0) := by
    ext j
    rcases j with _ | j
    · simp
    · rcases j with _ | j
      · have h1 : Gt.coeff 1 = 1 := by
          rw [← hdeg]; exact hmon.leadingCoeff
        simp [h1]
      · have hgt : Gt.natDegree < j + 2 := by omega
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_X]
  intro n
  have hdiv := (pre_X_pow_dvd_iff_coeff_eq_zero _ (n + 1)).mp (hroot (n + 1)) n (Nat.lt_succ_self n)
  rw [hGt_eq, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.coeff_add, seqTrunc_coeff, ite_eq_left (Nat.lt_succ_self n)] at hdiv
  have hy : yt n = -((Gt.coeff 0).coeff n) := eq_neg_of_add_eq_zero_left hdiv
  rw [hy]
  exact (hint 0 n).neg

/-- **`ν = 0` Case**: For any `d ≥ 1` and `ν = 0`, `yt 0` is already an
algebraic integer (`D_μ = 1`). -/
theorem monicInitialPrefix_nu_zero
    {Gt : Polynomial (Polynomial QbarEis)} {yt : ℕ → QbarEis}
    (hmon : Gt.Monic)
    (hint : ∀ j k, IsIntegral ℤ ((Gt.coeff j).coeff k))
    (hroot : ∀ M, (Polynomial.X : Polynomial QbarEis) ^ M ∣ Gt.eval (seqTrunc yt M)) :
    ∀ n ≤ 0, IsIntegral ℤ (yt n) := by
  intro n hn
  obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
  exact monic_formal_root_zero_isIntegral hmon hint (hroot 1)

/-- Explicit formula for the degree-2 discriminant resultant `Res(Y² + bY + c, 2Y + b) = 4c - b²`. -/
private lemma resultant_deg_two {R : Type*} [CommRing R] (b c : R) :
    (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).resultant
      (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).derivative 2 1 =
      4 * c - b ^ 2 := by
  set f : Polynomial R := Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have hf_der : f.derivative = Polynomial.C (2 : R) * Polynomial.X + Polynomial.C b := by
    simp [f, Polynomial.derivative_add, Polynomial.derivative_pow]
  rw [hf_der]
  unfold Polynomial.resultant
  rw [Matrix.det_fin_three]
  have h1 : f.coeff 2 = 1 := by simp [f, Polynomial.coeff_X_pow]
  have h2 : f.coeff 1 = b := by simp [f, Polynomial.coeff_X_pow, Polynomial.coeff_C]
  have h3 : f.coeff 0 = c := by simp [f, Polynomial.coeff_X_pow, Polynomial.coeff_C]
  have hm00 : Polynomial.sylvester f (Polynomial.C 2 * Polynomial.X + Polynomial.C b) 2 1 0 0 = b := by
    simp [Polynomial.sylvester, Fin.addCases]
  have hm01 : Polynomial.sylvester f (Polynomial.C 2 * Polynomial.X + Polynomial.C b) 2 1 0 1 = 0 := by
    simp [Polynomial.sylvester, Fin.addCases]
  have hm02 : Polynomial.sylvester f (Polynomial.C 2 * Polynomial.X + Polynomial.C b) 2 1 0 2 = c := by
    simp [Polynomial.sylvester, Fin.addCases, h3]
  have hm10 : Polynomial.sylvester f (Polynomial.C 2 * Polynomial.X + Polynomial.C b) 2 1 1 0 = 2 := by
    simp [Polynomial.sylvester, Fin.addCases]
  have hm11 : Polynomial.sylvester f (Polynomial.C 2 * Polynomial.X + Polynomial.C b) 2 1 1 1 = b := by
    simp [Polynomial.sylvester, Fin.addCases]
  have hm12 : Polynomial.sylvester f (Polynomial.C 2 * Polynomial.X + Polynomial.C b) 2 1 1 2 = b := by
    simp [Polynomial.sylvester, Fin.addCases, h2]
  have hm20 : Polynomial.sylvester f (Polynomial.C 2 * Polynomial.X + Polynomial.C b) 2 1 2 0 = 0 := by
    simp [Polynomial.sylvester, Fin.addCases]
  have hm21 : Polynomial.sylvester f (Polynomial.C 2 * Polynomial.X + Polynomial.C b) 2 1 2 1 = 2 := by
    simp [Polynomial.sylvester, Fin.addCases]
  have hm22 : Polynomial.sylvester f (Polynomial.C 2 * Polynomial.X + Polynomial.C b) 2 1 2 2 = 1 := by
    simp [Polynomial.sylvester, Fin.addCases, h1]
  rw [hm00, hm01, hm02, hm10, hm11, hm12, hm20, hm21, hm22]
  ring

/-- Helper: Cauchy product coefficient of `(seqTrunc u M) ^ 2` for `m < M`. -/
private lemma coeff_sq_seqTrunc {R : Type*} [CommRing R] (u : ℕ → R) {M m : ℕ} (hm : m < M) :
    ((seqTrunc u M) ^ 2).coeff m = ∑ i ∈ Finset.range (m + 1), u i * u (m - i) := by
  rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [seqTrunc_coeff, seqTrunc_coeff, ite_eq_left (lt_of_le_of_lt hi_le hm),
    ite_eq_left (lt_of_le_of_lt (Nat.sub_le m i) hm)]

private lemma pre_size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  rw [Nat.size_le]
  have h1 : a < 2 ^ a.size := Nat.lt_size_self a
  have h2 : b < 2 ^ b.size := Nat.lt_size_self b
  calc a * b < 2 ^ a.size * 2 ^ b.size := Nat.mul_lt_mul'' h1 h2
    _ = 2 ^ (a.size + b.size) := (Nat.pow_add 2 _ _).symm

private lemma pre_size_pow_le (a k : ℕ) : (a ^ k).size ≤ k * a.size + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h1 := pre_size_mul_le (a ^ k) a
    have h2 : (k + 1) * a.size + 1 = k * a.size + 1 + a.size := by ring
    omega

private lemma pre_size_le_self (a : ℕ) : a.size ≤ a := by
  rcases a with _ | n
  · simp
  · rw [Nat.size_le]
    exact Nat.lt_two_pow_self

/-- **`d = 2` Case (All `ν ≥ 0`)**:
For any monic quadratic `Gt = Y² + b(T)Y + c(T) ∈ O[T][Y]` with `Δt = Res(Gt, Gt')` of
order `ν` and `D_R / Δt.coeff ν ∈ O`, `D_μ = 2 * (2 * D_R) ^ (2 * ν)` clears the denominators
of `yt n` for every `n ≤ ν`. -/
theorem monicInitialPrefix_deg_two
    {ν D_R : ℕ} {Gt : Polynomial (Polynomial QbarEis)} {yt : ℕ → QbarEis}
    (hDR : 1 ≤ D_R)
    (hmon : Gt.Monic) (hdeg : Gt.natDegree = 2)
    (hint : ∀ j k, IsIntegral ℤ ((Gt.coeff j).coeff k))
    (hΔ_ne : (Gt.resultant Gt.derivative 2 1).coeff ν ≠ 0)
    (hΔ_below : ∀ k < ν, (Gt.resultant Gt.derivative 2 1).coeff k = 0)
    (hDR_div : IsIntegral ℤ ((D_R : QbarEis) / (Gt.resultant Gt.derivative 2 1).coeff ν))
    (hroot : ∀ M, (Polynomial.X : Polynomial QbarEis) ^ M ∣ Gt.eval (seqTrunc yt M)) :
    ∃ D_μ : ℕ, 1 ≤ D_μ ∧
      D_μ.size ≤ 10 * (ν + 1) * (D_R.size + 2) ∧
      ∀ n ≤ ν, IsIntegral ℤ ((D_μ : QbarEis) * yt n) := by
  set b : Polynomial QbarEis := Gt.coeff 1
  set c : Polynomial QbarEis := Gt.coeff 0
  have hGt_eq : Gt = Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c := by
    ext j
    rcases j with _ | j
    · simp [c]
    · rcases j with _ | j
      · simp [b]
      · rcases j with _ | j
        · have h2 : Gt.coeff 2 = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
          simp [h2]
        · have hgt : Gt.natDegree < j + 3 := by omega
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  set Δt : Polynomial QbarEis := Gt.resultant Gt.derivative 2 1
  have hΔ_eq : Δt = 4 * c - b ^ 2 := by
    dsimp only [Δt]
    rw [hGt_eq]
    exact resultant_deg_two b c
  -- Set `w n = 2 * yt n + b.coeff n`, so `(seqTrunc w M)^2 ≡ -Δt (mod X^M)`.
  set w : ℕ → QbarEis := fun n => 2 * yt n + b.coeff n
  have hw_sq : ∀ M m, m < M → ((seqTrunc w M) ^ 2).coeff m = -(Δt.coeff m) := by
    intro M m hm
    have hdiv := (pre_X_pow_dvd_iff_coeff_eq_zero _ M).mp (hroot M) m hm
    have heval : Gt.eval (seqTrunc yt M) =
        (seqTrunc yt M) ^ 2 + b * seqTrunc yt M + c := by
      rw [hGt_eq]
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]
    rw [heval] at hdiv
    have hw_mod : (Polynomial.X : Polynomial QbarEis) ^ M ∣
        (seqTrunc w M - (2 * seqTrunc yt M + b)) := by
      rw [pre_X_pow_dvd_iff_coeff_eq_zero]
      intro k hk
      simp [w, seqTrunc_coeff, hk]
    have hsq_mod : (Polynomial.X : Polynomial QbarEis) ^ M ∣
        ((seqTrunc w M) ^ 2 - (2 * seqTrunc yt M + b) ^ 2) := by
      have hfac : (seqTrunc w M) ^ 2 - (2 * seqTrunc yt M + b) ^ 2 =
          (seqTrunc w M - (2 * seqTrunc yt M + b)) * (seqTrunc w M + (2 * seqTrunc yt M + b)) := by
        ring
      rw [hfac]
      exact dvd_mul_of_dvd_left hw_mod _
    have h1 := (pre_X_pow_dvd_iff_coeff_eq_zero _ M).mp hsq_mod m hm
    rw [Polynomial.coeff_sub] at h1
    have h2 : ((seqTrunc w M) ^ 2).coeff m = ((2 * seqTrunc yt M + b) ^ 2).coeff m :=
      sub_eq_zero.mp h1
    have hid : (2 * seqTrunc yt M + b) ^ 2 =
        4 * ((seqTrunc yt M) ^ 2 + b * seqTrunc yt M + c) - Δt := by
      rw [hΔ_eq]; ring
    rw [h2, hid, Polynomial.coeff_sub, show (4 : Polynomial QbarEis) = Polynomial.C 4 from rfl,
      Polynomial.coeff_C_mul, hdiv, mul_zero, zero_sub]
  -- Step 1: `w n = 0` for all `2 * n < ν`, and `ν = 2 * k` is even.
  have hw_zero_below : ∀ n, 2 * n < ν → w n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro h2n
      have hsq := hw_sq (2 * n + 1) (2 * n) (Nat.lt_succ_self _)
      rw [hΔ_below (2 * n) h2n, neg_zero, coeff_sq_seqTrunc w (Nat.lt_succ_self _)] at hsq
      have hsum : ∑ i ∈ Finset.range (2 * n + 1), w i * w (2 * n - i) = w n * w n := by
        rw [Finset.sum_eq_single n]
        · have : 2 * n - n = n := by omega
          rw [this]
        · intro i hi hne
          have hi_le : i ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [ih i hlt (by omega), zero_mul]
          · rw [ih (2 * n - i) (by omega) (by omega), mul_zero]
        · intro hn_mem
          exact False.elim (hn_mem (Finset.mem_range.mpr (by omega)))
      rw [hsum] at hsq
      exact mul_self_eq_zero.mp hsq
  have hν_even : Even ν := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rcases hodd with ⟨k, rfl⟩
    have hsq := hw_sq (2 * k + 2) (2 * k + 1) (Nat.lt_succ_self _)
    rw [coeff_sq_seqTrunc w (Nat.lt_succ_self _)] at hsq
    have hsum0 : ∑ i ∈ Finset.range (2 * k + 2), w i * w (2 * k + 1 - i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi_le : i ≤ 2 * k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hle : i ≤ k
      · rw [hw_zero_below i (by omega), zero_mul]
      · rw [hw_zero_below (2 * k + 1 - i) (by omega), mul_zero]
    rw [hsum0] at hsq
    exact hΔ_ne (neg_eq_zero.mp hsq.symm)
  rcases hν_even with ⟨k, hk_eq⟩
  have hν_eq : ν = 2 * k := by omega
  -- Step 2: Shift `u m = w (m + k)`. Then `(u 0)² = -Δt.coeff ν ≠ 0`.
  set u : ℕ → QbarEis := fun m => w (m + k)
  have hu_sq : ∀ m : ℕ,
      ∑ i ∈ Finset.range (m + 1), u i * u (m - i) = -(Δt.coeff (m + ν)) := by
    intro m
    have hsq := hw_sq (m + ν + 1) (m + ν) (Nat.lt_succ_self _)
    rw [coeff_sq_seqTrunc w (Nat.lt_succ_self _)] at hsq
    rw [← hsq]
    have hsum_eq :
        ∑ i ∈ Finset.range (m + ν + 1), w i * w (m + ν - i) =
        ∑ i ∈ Finset.Ico k (m + k + 1), w i * w (m + ν - i) := by
      symm
      refine Finset.sum_subset (fun i hi => Finset.mem_range.mpr (by
        have := (Finset.mem_Ico.mp hi).2; omega)) fun i hi hnot => ?_
      have hi_le : i ≤ m + ν := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Finset.mem_Ico] at hnot
      by_cases hik : i < k
      · rw [hw_zero_below i (by omega), zero_mul]
      · have hge : m + k + 1 ≤ i := by omega
        rw [hw_zero_below (m + ν - i) (by omega), mul_zero]
    rw [hsum_eq]
    refine Finset.sum_bij (fun i _ => i + k) (fun i hi => Finset.mem_Ico.mpr ⟨by omega, by
      have := Finset.mem_range.mp hi; omega⟩) (fun _ _ _ _ h => by omega)
      (fun j hj => ⟨j - k, Finset.mem_range.mpr (by
        have := Finset.mem_Ico.mp hj; omega), by
        have := (Finset.mem_Ico.mp hj).1; omega⟩) (fun i hi => ?_)
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : m + ν - (i + k) = (m - i) + k := by omega
    simp [u, hsub]
  have hu0_sq : u 0 * u 0 = -(Δt.coeff ν) := by
    have h := hu_sq 0
    simpa using h
  have hu0_ne : u 0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hu0_sq
    exact hΔ_ne (neg_eq_zero.mp hu0_sq.symm)
  have hΔ_int : ∀ m, IsIntegral ℤ (Δt.coeff m) := by
    intro m
    rw [hΔ_eq, Polynomial.coeff_sub, show (4 : Polynomial QbarEis) = Polynomial.C 4 from rfl,
      Polynomial.coeff_C_mul, sq, Polynomial.coeff_mul]
    refine ((isIntegral_natCast (a := 4)).mul (hint 0 m)).sub ?_
    exact IsIntegral.sum _ fun x _ => (hint 1 x.1).mul (hint 1 x.2)
  have hu0_int : IsIntegral ℤ (u 0) :=
    IsIntegral.of_pow (by decide : 0 < 2) (by rw [sq, hu0_sq]; exact (hΔ_int ν).neg)
  have hDR_div_u0 : IsIntegral ℤ ((D_R : QbarEis) / u 0) := by
    have heq : (D_R : QbarEis) / u 0 = -(((D_R : QbarEis) / Δt.coeff ν) * u 0) := by
      rw [div_eq_iff hu0_ne]
      symm
      calc -((D_R : QbarEis) / Δt.coeff ν * u 0) * u 0
          = (D_R : QbarEis) / Δt.coeff ν * (-(u 0 * u 0)) := by ring
        _ = (D_R : QbarEis) / Δt.coeff ν * Δt.coeff ν := by rw [hu0_sq, neg_neg]
        _ = (D_R : QbarEis) := div_mul_cancel₀ _ hΔ_ne
    rw [heq]
    exact (hDR_div.mul hu0_int).neg
  -- Step 3: Exact strong induction on `m ≥ 1`: `(2 * D_R)^(2m - 1) * u m` is integral.
  set A : QbarEis := ((2 * D_R : ℕ) : QbarEis)
  have hA_int : IsIntegral ℤ A := isIntegral_natCast (a := 2 * D_R)
  have hu_int : ∀ m : ℕ, 1 ≤ m → IsIntegral ℤ (A ^ (2 * m - 1) * u m) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm1
      have hrec := hu_sq m
      have hsplit' :
          ∑ i ∈ Finset.range (m + 1), u i * u (m - i) =
            2 * u 0 * u m + ∑ i ∈ Finset.Ico 1 m, u i * u (m - i) := by
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [Finset.sum_range_succ, Nat.sub_self, Finset.sum_range_succ', Nat.sub_zero]
        have hIco : ∑ i ∈ Finset.Ico 1 (m' + 1), u i * u (m' + 1 - i) =
            ∑ x ∈ Finset.range m', u (x + 1) * u (m' + 1 - (x + 1)) := by
          symm
          refine Finset.sum_bij (fun x _ => x + 1)
            (fun x hx => Finset.mem_Ico.mpr ⟨by omega, by
              have := Finset.mem_range.mp hx; omega⟩)
            (fun _ _ _ _ h => by omega)
            (fun j hj => ⟨j - 1, Finset.mem_range.mpr (by
              have := Finset.mem_Ico.mp hj; omega), by
              have := (Finset.mem_Ico.mp hj).1; omega⟩)
            (fun _ _ => rfl)
        rw [hIco]
        ring
      rw [hsplit'] at hrec
      have h2u0_ne : (2 : QbarEis) * u 0 ≠ 0 := mul_ne_zero two_ne_zero hu0_ne
      have hum_eq : u m =
          (-(Δt.coeff (m + ν)) - ∑ i ∈ Finset.Ico 1 m, u i * u (m - i)) / (2 * u 0) := by
        rw [eq_div_iff h2u0_ne]
        linear_combination hrec
      have hA_div : A / (2 * u 0) = (D_R : QbarEis) / u 0 := by
        dsimp only [A]
        rw [Nat.cast_mul, Nat.cast_ofNat]
        field_simp [hu0_ne]
      have hpow_split : A ^ (2 * m - 1) = A * A ^ (2 * m - 2) := by
        have : 2 * m - 1 = (2 * m - 2) + 1 := by omega
        rw [this, pow_succ']
      have hsum_scale :
          A ^ (2 * m - 2) * ∑ i ∈ Finset.Ico 1 m, u i * u (m - i) =
          ∑ i ∈ Finset.Ico 1 m, (A ^ (2 * i - 1) * u i) * (A ^ (2 * (m - i) - 1) * u (m - i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
        have him : i < m := (Finset.mem_Ico.mp hi).2
        have hexp : 2 * m - 2 = (2 * i - 1) + (2 * (m - i) - 1) := by omega
        rw [hexp, pow_add]
        ring
      have hmain :
          A ^ (2 * m - 1) * u m =
            ((D_R : QbarEis) / u 0) *
              (-(A ^ (2 * m - 2) * Δt.coeff (m + ν)) -
                ∑ i ∈ Finset.Ico 1 m,
                  (A ^ (2 * i - 1) * u i) * (A ^ (2 * (m - i) - 1) * u (m - i))) := by
        rw [hum_eq, hpow_split, mul_div_assoc', mul_assoc, mul_div_right_comm, hA_div]
        congr 1
        rw [mul_sub, mul_neg, hsum_scale]
      rw [hmain]
      refine hDR_div_u0.mul (((hA_int.pow _).mul (hΔ_int (m + ν))).neg.sub ?_)
      refine IsIntegral.sum _ fun i hi => ?_
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have him : i < m := (Finset.mem_Ico.mp hi).2
      exact (ih i him hi1).mul (ih (m - i) (by omega) (by omega))
  -- Step 4: Conclude for `D_μ = 2 * (2 * D_R) ^ (2 * ν)`.
  set D_μ : ℕ := 2 * (2 * D_R) ^ (2 * ν)
  have hDμ_pos : 1 ≤ D_μ := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.mul_pos (by decide) hDR))
  refine ⟨D_μ, hDμ_pos, ?_, ?_⟩
  · have h1 := pre_size_mul_le 2 ((2 * D_R) ^ (2 * ν))
    have h2 := pre_size_pow_le (2 * D_R) (2 * ν)
    have h3 := pre_size_mul_le 2 D_R
    have h2sz : (2 : ℕ).size = 2 := by decide
    rw [h2sz] at h1 h3
    have hmul : 2 * ν * (2 * D_R).size ≤ 2 * ν * (D_R.size + 2) :=
      Nat.mul_le_mul_left (2 * ν) (by omega)
    have h2v : 2 * ν * (D_R.size + 2) ≤ 10 * ν * (D_R.size + 2) :=
      Nat.mul_le_mul_right (D_R.size + 2) (by omega)
    have h10 : 2 + (2 * ν * (D_R.size + 2) + 1) ≤ 10 * (ν + 1) * (D_R.size + 2) := by
      have h10eq : 10 * (ν + 1) * (D_R.size + 2) =
          10 * ν * (D_R.size + 2) + 10 * (D_R.size + 2) := by ring
      omega
    dsimp only [D_μ]
    omega
  · intro n hn
    have hyt_eq : (D_μ : QbarEis) * yt n =
        A ^ (2 * ν) * w n - A ^ (2 * ν) * b.coeff n := by
      dsimp only [D_μ, A, w]
      push_cast
      ring
    rw [hyt_eq]
    refine IsIntegral.sub ?_ ((hA_int.pow _).mul (hint 1 n))
    by_cases hnk : n < k
    · rw [hw_zero_below n (by omega), mul_zero]
      exact isIntegral_zero
    · set m : ℕ := n - k
      have hwn : w n = u m := by
        dsimp only [u, m]
        congr 1; omega
      rw [hwn]
      rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
      · rw [hm0]
        exact (hA_int.pow _).mul hu0_int
      · have hle : 2 * m - 1 ≤ 2 * ν := by omega
        have hpow : A ^ (2 * ν) = A ^ (2 * ν - (2 * m - 1)) * A ^ (2 * m - 1) := by
          rw [← pow_add]
          congr 1; omega
        rw [hpow, mul_assoc]
        exact (hA_int.pow _).mul (hu_int m hm_pos)

/-! ### 3. Resultant Degree Bound `ν ≤ (2 * d - 1) * D_s` -/

/-- The Sylvester resultant `Res(G, G')` of a bivariate polynomial `G` of `Y`-degree `d` and
`T`-degree `≤ D_s` has `T`-degree at most `(2 * d - 1) * D_s`. -/
theorem resultant_natDegree_le {d D_s : ℕ} (hd : 1 ≤ d)
    {G : Polynomial (Polynomial QbarEis)}
    (hG_sdeg : ∀ j, (G.coeff j).natDegree ≤ D_s) :
    (G.resultant G.derivative d (d - 1)).natDegree ≤ (2 * d - 1) * D_s := by
  unfold Polynomial.resultant
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  have hsmul : ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin (d + (d - 1)),
      Polynomial.sylvester G G.derivative d (d - 1) (σ i) i).natDegree ≤
      (∏ i : Fin (d + (d - 1)),
        Polynomial.sylvester G G.derivative d (d - 1) (σ i) i).natDegree := by
    rw [zsmul_eq_mul]
    exact le_trans (Polynomial.natDegree_mul_le) (by simp)
  refine le_trans hsmul (le_trans (Polynomial.natDegree_prod_le _ _) ?_)
  have hentry : ∀ i : Fin (d + (d - 1)),
      (Polynomial.sylvester G G.derivative d (d - 1) (σ i) i).natDegree ≤ D_s := by
    intro i
    unfold Polynomial.sylvester
    simp only [Matrix.of_apply]
    refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) i
    · rw [Fin.addCases_left]
      split_ifs
      · rw [Polynomial.coeff_derivative]
        refine le_trans Polynomial.natDegree_mul_le ?_
        have hnat : ((((σ (Fin.castAdd (d - 1) j₁)).1 - j₁.1 : ℕ) : Polynomial QbarEis) + 1).natDegree = 0 := by
          rw [show ((((σ (Fin.castAdd (d - 1) j₁)).1 - j₁.1 : ℕ) : Polynomial QbarEis) + 1) =
              ((((σ (Fin.castAdd (d - 1) j₁)).1 - j₁.1 + 1 : ℕ) : Polynomial QbarEis)) by push_cast; rfl]
          exact Polynomial.natDegree_natCast _
        rw [hnat, add_zero]
        exact hG_sdeg _
      · simp
    · rw [Fin.addCases_right]
      split_ifs
      · exact hG_sdeg _
      · simp
  calc ∑ i : Fin (d + (d - 1)),
        (Polynomial.sylvester G G.derivative d (d - 1) (σ i) i).natDegree
      ≤ ∑ _i : Fin (d + (d - 1)), D_s := Finset.sum_le_sum fun i _ => hentry i
    _ = (d + (d - 1)) * D_s := by simp
    _ = (2 * d - 1) * D_s := by congr 1; omega

/-! ### 4. Reduction `MonicInitialPrefixHyp → BranchInitialPrefixHyp` -/

/-- **Main Reduction**: `MonicInitialPrefixHyp` implies full `BranchInitialPrefixHyp`. -/
theorem branchInitialPrefixHyp_of_monic (hm : MonicInitialPrefixHyp) :
    BranchInitialPrefixHyp := by
  obtain ⟨C_m, e_m, hMon⟩ := hm
  refine ⟨C_m * 100 ^ e_m + 1, 3 * e_m + 1, ?_⟩
  intro d D_s L L_R m_R H ν c_Y G y hd hL hLR hmR hH hcY hG_deg hG_lc hG_sdeg
    hG_int hG_norm hR_ne hR_below hR_int hR_deg hroot
  -- Monicize `G` and rescale `y`
  set Gt : Polynomial (Polynomial QbarEis) := monicizeBivPoly d L c_Y G
  set yt : ℕ → QbarEis := fun n => ((L * c_Y : ℤ) : QbarEis) * y n
  have hGt_mon : Gt.Monic := monicizeBivPoly_monic
  have hGt_deg : Gt.natDegree = d := monicizeBivPoly_natDegree
  have hGt_int : ∀ j k, IsIntegral ℤ ((Gt.coeff j).coeff k) := monicizeBivPoly_isIntegral hG_int
  have hroott : ∀ M, (Polynomial.X : Polynomial QbarEis) ^ M ∣ Gt.eval (seqTrunc yt M) := by
    intro M
    have hseq : seqTrunc yt M = Polynomial.C (((L * c_Y : ℤ) : QbarEis)) * seqTrunc y M := by
      ext k
      rw [seqTrunc_coeff, Polynomial.coeff_C_mul, seqTrunc_coeff]
      split_ifs <;> simp [yt]
    rw [hseq, monicizeBivPoly_eval_scale hd hG_deg hG_lc]
    exact dvd_mul_of_dvd_right (hroot M) _
  -- Discriminant resultant relation between `Gt` and `G`
  set Δ : Polynomial QbarEis := G.resultant G.derivative d (d - 1)
  set Δt : Polynomial QbarEis := Gt.resultant Gt.derivative d (d - 1)
  have hΔ_rel : Polynomial.C ((c_Y : QbarEis) ^ (2 * d - 1)) * Δt =
      Polynomial.C (((L * c_Y : ℤ) : QbarEis) ^ (d * (d - 1))) * Δ :=
    monicizeBivPoly_resultant hd hL hcY hG_deg hG_lc
  have hΔ_coeff : ∀ k, (c_Y : QbarEis) ^ (2 * d - 1) * Δt.coeff k =
      ((L * c_Y : ℤ) : QbarEis) ^ (d * (d - 1)) * Δ.coeff k := by
    intro k
    have h := congrArg (fun p => p.coeff k) hΔ_rel
    simpa only [Polynomial.coeff_C_mul] using h
  have hcY_q : (c_Y : QbarEis) ≠ 0 := Int.cast_ne_zero.mpr hcY
  have hLcY_q : ((L * c_Y : ℤ) : QbarEis) ≠ 0 := by
    push_cast; exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hcY_q
  have hΔt_ne : Δt.coeff ν ≠ 0 := by
    intro h0
    have h := hΔ_coeff ν
    rw [h0, mul_zero] at h
    exact (mul_ne_zero (pow_ne_zero _ hLcY_q) hR_ne) h.symm
  have hΔt_below : ∀ k < ν, Δt.coeff k = 0 := by
    intro k hk
    have h := hΔ_coeff k
    rw [hR_below k hk, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hcY_q)
  -- Bound `ν ≤ (2 * d - 1) * D_s`
  have hν_le : ν ≤ (2 * d - 1) * D_s :=
    le_trans (Polynomial.le_natDegree_of_ne_zero hR_ne) (resultant_natDegree_le hd hG_sdeg)
  -- Construct `D_R ≥ 1` inverting `Δt.coeff ν` via `exists_int_denom_div_algInt`
  set α_R : QbarEis := (L_R : QbarEis) * Δ.coeff ν
  have hαR_ne : α_R ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hR_ne
  set B_R : ℕ := L_R * ((2 * d) * (D_s + 1) * d * H) ^ (2 * d - 1)
  have hBR_pos : 1 ≤ B_R :=
    Nat.mul_pos hLR (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hd) hH))
  have hαR_norm : ∀ σ : QbarEis →+* ℂ, ‖σ α_R‖ ≤ (B_R : ℝ) := by
    intro σ
    dsimp only [α_R, B_R]
    rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    have hΔn : ‖σ (Δ.coeff ν)‖ ≤ ((2 * d * (D_s + 1) * d * H : ℕ) : ℝ) ^ (2 * d - 1) :=
      resultant_coeff_norm_le hd hG_sdeg hG_norm σ ν
    rw [Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left hΔn (Nat.cast_nonneg _)
  obtain ⟨D_0, hD0_pos, hD0_le, hD0_div⟩ :=
    exists_int_denom_div_algInt hmR hBR_pos hαR_ne hR_int hR_deg hαR_norm
  have hcY_le : c_Y.natAbs ≤ H := by
    let hσ : QbarEis →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := QbarEis) (M := ℂ)).toRingHom
    have hnorm := hG_norm hσ d 0
    rw [hG_lc, Polynomial.coeff_C_zero, map_intCast, Complex.norm_intCast] at hnorm
    have h1 : (c_Y.natAbs : ℝ) ≤ (H : ℝ) := by
      have : |(c_Y : ℝ)| = (c_Y.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      linarith
    exact_mod_cast h1
  set D_R : ℕ := D_0 * (L * c_Y.natAbs) ^ (d * (d - 1))
  have hcY_abs_pos : 1 ≤ c_Y.natAbs := Int.natAbs_pos.mpr hcY
  have hDR_pos : 1 ≤ D_R :=
    Nat.mul_pos hD0_pos (Nat.pow_pos (Nat.mul_pos hL hcY_abs_pos))
  have hDR_div : IsIntegral ℤ ((D_R : QbarEis) / Δt.coeff ν) := by
    have hsign : ((L * c_Y.natAbs : ℕ) : QbarEis) ^ (d * (d - 1)) =
        ((L * c_Y : ℤ) : QbarEis) ^ (d * (d - 1)) ∨
        ((L * c_Y.natAbs : ℕ) : QbarEis) ^ (d * (d - 1)) =
        -(((L * c_Y : ℤ) : QbarEis) ^ (d * (d - 1))) := by
      rcases Int.natAbs_eq c_Y with hpos | hneg
      · left
        have hc : (c_Y.natAbs : QbarEis) = (c_Y : QbarEis) := by
          have := congrArg (Int.cast : ℤ → QbarEis) hpos; simpa using this.symm
        push_cast; rw [hc]
      · have hc : (c_Y.natAbs : QbarEis) = -(c_Y : QbarEis) := by
          have := congrArg (Int.cast : ℤ → QbarEis) hneg
          have h2 : (c_Y : QbarEis) = -(c_Y.natAbs : QbarEis) := by simpa using this
          rw [h2, neg_neg]
        rcases Nat.even_or_odd (d * (d - 1)) with ⟨k, hk⟩ | ⟨k, hk⟩
        · left
          push_cast; rw [hc, mul_neg, hk, ← two_mul, pow_mul, neg_sq, ← pow_mul]
        · right
          push_cast; rw [hc, mul_neg, hk, pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
    have hcore : ((D_0 : QbarEis) * ((L * c_Y : ℤ) : QbarEis) ^ (d * (d - 1))) / Δt.coeff ν =
        ((L_R : QbarEis) * (c_Y : QbarEis) ^ (2 * d - 1)) * ((D_0 : QbarEis) / α_R) := by
      rw [div_eq_iff hΔt_ne]
      symm
      calc (L_R : QbarEis) * (c_Y : QbarEis) ^ (2 * d - 1) * ((D_0 : QbarEis) / α_R) * Δt.coeff ν
          = (D_0 : QbarEis) * ((L_R : QbarEis) * ((c_Y : QbarEis) ^ (2 * d - 1) * Δt.coeff ν)) / α_R := by
            ring
        _ = (D_0 : QbarEis) * ((L_R : QbarEis) * (((L * c_Y : ℤ) : QbarEis) ^ (d * (d - 1)) * Δ.coeff ν)) / α_R := by
            rw [hΔ_coeff ν]
        _ = (D_0 : QbarEis) * ((L * c_Y : ℤ) : QbarEis) ^ (d * (d - 1)) * (α_R / α_R) := by
            dsimp only [α_R]; ring
        _ = (D_0 : QbarEis) * ((L * c_Y : ℤ) : QbarEis) ^ (d * (d - 1)) := by
            rw [div_self hαR_ne, mul_one]
    have hcore_int : IsIntegral ℤ (((D_0 : QbarEis) * ((L * c_Y : ℤ) : QbarEis) ^ (d * (d - 1))) / Δt.coeff ν) := by
      rw [hcore]
      exact ((isIntegral_natCast (a := L_R)).mul ((isIntegral_intCast (n := c_Y)).pow _)).mul hD0_div
    rcases hsign with hs | hs
    · have heq : (D_R : QbarEis) = (D_0 : QbarEis) * ((L * c_Y : ℤ) : QbarEis) ^ (d * (d - 1)) := by
        dsimp only [D_R]; rw [Nat.cast_mul, Nat.cast_pow, hs]
      rw [heq]; exact hcore_int
    · have heq : (D_R : QbarEis) = -((D_0 : QbarEis) * ((L * c_Y : ℤ) : QbarEis) ^ (d * (d - 1))) := by
        dsimp only [D_R]; rw [Nat.cast_mul, Nat.cast_pow, hs]; ring
      rw [heq, neg_div]; exact hcore_int.neg
  -- Apply `MonicInitialPrefixHyp` to `(d, ν, D_R, Gt, yt)`
  obtain ⟨D_μ, hDμ_pos, hDμ_sz, hDμ_int⟩ :=
    hMon d ν D_R Gt yt hd hDR_pos hGt_mon hGt_deg hGt_int hΔt_ne hΔt_below hDR_div hroott
  refine ⟨D_μ, hDμ_pos, ?_, hDμ_int⟩
  -- Bound `d + ν + D_R.size + 1 ≤ 100 * S ^ 3` where `S = d + D_s + m_R + L.size + L_R.size + H.size + 1`
  set S : ℕ := d + D_s + m_R + L.size + L_R.size + H.size + 1
  have hS_pos : 1 ≤ S := by omega
  have hBR_size : B_R.size ≤ 10 * d * S := by
    dsimp only [B_R]
    have h1 := pre_size_mul_le L_R (((2 * d) * (D_s + 1) * d * H) ^ (2 * d - 1))
    have h2 := pre_size_pow_le ((2 * d) * (D_s + 1) * d * H) (2 * d - 1)
    have h3 : ((2 * d) * (D_s + 1) * d * H).size ≤ 4 * S := by
      have ha := pre_size_mul_le ((2 * d) * (D_s + 1) * d) H
      have hb := pre_size_mul_le ((2 * d) * (D_s + 1)) d
      have hc := pre_size_mul_le (2 * d) (D_s + 1)
      have hd1 := pre_size_le_self (2 * d)
      have hd2 := pre_size_le_self (D_s + 1)
      have hd3 := pre_size_le_self d
      omega
    have hmul : (2 * d - 1) * ((2 * d) * (D_s + 1) * d * H).size ≤ (2 * d) * (4 * S) :=
      Nat.mul_le_mul (by omega) h3
    have hLR_le : L_R.size + 1 ≤ 2 * d * S := by
      have h1 : L_R.size + 1 ≤ 2 * S := by omega
      calc L_R.size + 1 ≤ 2 * S := h1
        _ = 2 * 1 * S := by ring
        _ ≤ 2 * d * S := Nat.mul_le_mul_right S (Nat.mul_le_mul_left 2 hd)
    calc B_R.size ≤ L_R.size + ((2 * d - 1) * ((2 * d) * (D_s + 1) * d * H).size + 1) :=
          le_trans h1 (Nat.add_le_add_left h2 _)
      _ = (L_R.size + 1) + (2 * d - 1) * ((2 * d) * (D_s + 1) * d * H).size := by ring
      _ ≤ 2 * d * S + (2 * d) * (4 * S) := Nat.add_le_add hLR_le hmul
      _ = 10 * d * S := by ring
  have hD0_size : D_0.size ≤ 11 * d * m_R * S := by
    have hle : D_0.size ≤ (B_R ^ m_R).size := Nat.size_le_size hD0_le
    have hpow := pre_size_pow_le B_R m_R
    have hm1 : m_R * B_R.size ≤ m_R * (10 * d * S) := Nat.mul_le_mul_left m_R hBR_size
    have h1 : 1 ≤ d * m_R * S := Nat.mul_pos (Nat.mul_pos hd hmR) hS_pos
    calc D_0.size ≤ m_R * B_R.size + 1 := le_trans hle hpow
      _ ≤ m_R * (10 * d * S) + d * m_R * S := Nat.add_le_add hm1 h1
      _ = 11 * d * m_R * S := by ring
  have hLcY_size : (L * c_Y.natAbs).size ≤ S := by
    have h1 := pre_size_mul_le L c_Y.natAbs
    have h2 : c_Y.natAbs.size ≤ H.size := Nat.size_le_size hcY_le
    omega
  have hDR_size : D_R.size ≤ 13 * S ^ 3 := by
    dsimp only [D_R]
    have h1 := pre_size_mul_le D_0 ((L * c_Y.natAbs) ^ (d * (d - 1)))
    have h2 := pre_size_pow_le (L * c_Y.natAbs) (d * (d - 1))
    have h3 : d * (d - 1) * (L * c_Y.natAbs).size ≤ S ^ 3 := by
      have hdd : d * (d - 1) ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
      calc d * (d - 1) * (L * c_Y.natAbs).size ≤ (S * S) * S := Nat.mul_le_mul hdd hLcY_size
        _ = S ^ 3 := by ring
    have h4 : 11 * d * m_R * S ≤ 11 * S ^ 3 := by
      have hdm : d * m_R ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
      calc 11 * d * m_R * S = 11 * (d * m_R) * S := by ring
        _ ≤ 11 * (S * S) * S := Nat.mul_le_mul_right S (Nat.mul_le_mul_left 11 hdm)
        _ = 11 * S ^ 3 := by ring
    have h1S3 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hS_pos
    omega
  have hν_S3 : ν ≤ 2 * S ^ 3 := by
    have h1 : (2 * d - 1) * D_s ≤ (2 * S) * S := Nat.mul_le_mul (by omega) (by omega)
    have h2 : 2 * S * S ≤ 2 * S ^ 3 := by
      calc 2 * S * S = 2 * S ^ 2 * 1 := by ring
        _ ≤ 2 * S ^ 2 * S := Nat.mul_le_mul_left _ hS_pos
        _ = 2 * S ^ 3 := by ring
    omega
  have hsum_le : d + ν + D_R.size + 1 ≤ 100 * S ^ 3 := by
    have hS_le : S ≤ S ^ 3 := by
      calc S = S * 1 * 1 := by ring
        _ ≤ S * S * S := Nat.mul_le_mul (Nat.mul_le_mul_left S hS_pos) hS_pos
        _ = S ^ 3 := by ring
    omega
  calc D_μ.size ≤ C_m * (d + ν + D_R.size + 1) ^ e_m := hDμ_sz
    _ ≤ C_m * (100 * S ^ 3) ^ e_m := Nat.mul_le_mul_left C_m (Nat.pow_le_pow_left hsum_le e_m)
    _ = C_m * 100 ^ e_m * S ^ (3 * e_m) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ (C_m * 100 ^ e_m + 1) * S ^ (3 * e_m + 1) := by
        refine Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right hS_pos (by omega))

end Smale5
