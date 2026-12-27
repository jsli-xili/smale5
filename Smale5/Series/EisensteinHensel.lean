/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.DeflationDiskNorm

/-! # Eisenstein and Hensel estimates for the radius

Local estimates for the derivative and higher coefficients control the radius and
integrality of a lifted root.
-/

open scoped BigOperators Classical
open Polynomial

namespace Smale5

/-! ### 1. Exact Hasse-Taylor Decomposition Over Any `CommRing` -/

section TaylorDecomp

/-- Exact polynomial Taylor decomposition over any `CommRing R`:
`G.eval (a + δ) = G.eval a + G.derivative.eval a * δ + ∑_{j} G.coeff j * ∑_{m ∈ Icc 2 j} C(j,m) a^(j-m) δ^m`.
Uses only integer binomial coefficients (valid in all characteristics and at wild places). -/
theorem poly_taylor_decomp {R : Type*} [CommRing R] (G : Polynomial R) (a δ : R) :
    G.eval (a + δ) =
      G.eval a + G.derivative.eval a * δ +
      ∑ j ∈ Finset.range (G.natDegree + 1),
        G.coeff j *
          ∑ m ∈ Finset.Icc 2 j, (j.choose m : R) * a ^ (j - m) * δ ^ m := by
  have hterm : ∀ j : ℕ,
      (a + δ) ^ j =
        a ^ j + (j : R) * a ^ (j - 1) * δ +
        ∑ m ∈ Finset.Icc 2 j, (j.choose m : R) * a ^ (j - m) * δ ^ m := by
    intro j
    rw [add_comm a δ, add_pow]
    cases j with
    | zero =>
      simp
    | succ j =>
      cases j with
      | zero =>
        simp [Finset.sum_range_succ]
      | succ j =>
        have hsplit : Finset.range (j + 3) =
            insert 0 (insert 1 (Finset.Icc 2 (j + 2))) := by
          ext m
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
          omega
        rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        simp only [Nat.choose_zero_right, Nat.choose_one_right, pow_zero, pow_one,
          Nat.sub_zero, Nat.cast_one, one_mul, mul_one, Nat.add_sub_cancel]
        have htail :
            ∑ m ∈ Finset.Icc 2 (j + 2), δ ^ m * a ^ (j + 2 - m) * ((j + 2).choose m : R) =
            ∑ m ∈ Finset.Icc 2 (j + 2), ((j + 2).choose m : R) * a ^ (j + 2 - m) * δ ^ m :=
          Finset.sum_congr rfl fun m _ => by ring
        rw [htail]
        ring
  have hderiv : G.derivative.eval a =
      ∑ j ∈ Finset.range (G.natDegree + 1), G.coeff j * ((j : R) * a ^ (j - 1)) := by
    rw [Polynomial.eval_eq_sum_range' (n := G.natDegree + 1)
      (Nat.lt_succ_of_le (le_trans (Polynomial.natDegree_derivative_le G) (Nat.sub_le _ _)))]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have htop : G.derivative.coeff G.natDegree = 0 := by
      rw [Polynomial.coeff_derivative,
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self G.natDegree), zero_mul]
    rw [htop, zero_mul, add_zero]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_derivative, Nat.add_sub_cancel]
    push_cast
    ring
  rw [Polynomial.eval_eq_sum_range, hderiv, Finset.sum_mul]
  have hsum :
      ∑ j ∈ Finset.range (G.natDegree + 1), G.coeff j * (a + δ) ^ j =
      ∑ j ∈ Finset.range (G.natDegree + 1),
        (G.coeff j * a ^ j + G.coeff j * ((j : R) * a ^ (j - 1)) * δ +
         G.coeff j * ∑ m ∈ Finset.Icc 2 j, (j.choose m : R) * a ^ (j - m) * δ ^ m) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hterm j]
    ring
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, Polynomial.eval_eq_sum_range]

end TaylorDecomp

/-! ### 2. Exact `(N + μ + k)`-th Coefficient Step Identity for Formal Roots -/

section TaylorStep

variable {K : Type*} [Field K]

/-- Tail polynomial of `y` starting at index `N` of length `L`:
`∑_{i < L} C (y (N + i)) * X^i`. -/
noncomputable def seqTail (y : ℕ → K) (N L : ℕ) : Polynomial K :=
  ∑ i ∈ Finset.range L, Polynomial.C (y (N + i)) * Polynomial.X ^ i

lemma seqTail_coeff (y : ℕ → K) (N L i : ℕ) :
    (seqTail y N L).coeff i = if i < L then y (N + i) else 0 := by
  unfold seqTail
  rw [Polynomial.finsetSum_coeff]
  by_cases hi : i < L
  · rw [ite_eq_left hi, Finset.sum_eq_single i]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro j _ hji
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hji]
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr hi))
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hij : i ≠ j := by
      have := Finset.mem_range.mp hj
      omega
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hij]

lemma seqTrunc_eq_add_X_pow_mul_seqTail (y : ℕ → K) {N M : ℕ} (hNM : N ≤ M) :
    seqTrunc y M = seqTrunc y N + Polynomial.X ^ N * seqTail y N (M - N) := by
  ext i
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', seqTrunc_coeff, seqTrunc_coeff]
  by_cases hiN : i < N
  · rw [ite_eq_left (lt_of_lt_of_le hiN hNM), ite_eq_left hiN, ite_eq_right (by omega), add_zero]
  · by_cases hiM : i < M
    · rw [ite_eq_left hiM, ite_eq_right hiN, zero_add, ite_eq_left (by omega),
        seqTail_coeff, ite_eq_left (by omega), Nat.add_sub_cancel' (by omega)]
    · rw [ite_eq_right hiM, ite_eq_right hiN, zero_add, ite_eq_left (by omega),
        seqTail_coeff, ite_eq_right (by omega)]

lemma bivTrunc_deriv_eval_seqTrunc_coeff_eq_seriesDerivEval
    (c : ℕ → ℕ → K) (y : ℕ → K) {d M N i : ℕ} (hiN : i < N) (hNM : N ≤ M) :
    ((bivTrunc c M d).derivative.eval (seqTrunc y N)).coeff i =
      seriesDerivEval c y d i := by
  have h1 : ((bivTrunc c M d).derivative.eval (seqTrunc y M)).coeff i =
      seriesDerivEval c y d i :=
    seriesDerivEval_eq_trunc c y (by omega)
  rw [← h1]
  have hdiff : seqTrunc y M = seqTrunc y N + Polynomial.X ^ N * seqTail y N (M - N) :=
    seqTrunc_eq_add_X_pow_mul_seqTail y hNM
  have hdvd : (Polynomial.X : Polynomial K) ^ N ∣
      (bivTrunc c M d).derivative.eval (seqTrunc y M) -
      (bivTrunc c M d).derivative.eval (seqTrunc y N) := by
    have hsub := Polynomial.sub_dvd_eval_sub (seqTrunc y M) (seqTrunc y N) (bivTrunc c M d).derivative
    have hsub_eq : seqTrunc y M - seqTrunc y N = Polynomial.X ^ N * seqTail y N (M - N) := by
      rw [hdiff, add_sub_cancel_left]
    rw [hsub_eq] at hsub
    exact dvd_trans (dvd_mul_right _ _) hsub
  have h0 := (Polynomial.X_pow_dvd_iff.mp hdvd) i hiN
  rw [Polynomial.coeff_sub] at h0
  exact (sub_eq_zero.mp h0).symm

/-- **Exact `(N + μ + k)`-th Coefficient Taylor Step Identity**:
for any formal root `y` of `c` of degree `d`, any `N > μ`, and any `k : ℕ`, setting
`M := N + μ + k + 1`, `G := bivTrunc c M d`, `P := seqTrunc y N`, `Z := seqTail y N (μ + k + 1)`,
if `∀ i < μ, seriesDerivEval c y d i = 0`, then:
```
seriesDerivEval c y d μ * y (N + k) =
  -((G.eval P).coeff (N + μ + k))
  - ∑ s ∈ Finset.Icc 1 k, (G.derivative.eval P).coeff (μ + s) * y (N + (k - s))
  - ∑ j ∈ Finset.range (G.natDegree + 1),
      ∑ m ∈ Finset.Icc 2 j,
        (G.coeff j * ((j.choose m : Polynomial K) * P ^ (j - m) *
          (Polynomial.X ^ N * Z) ^ m)).coeff (N + μ + k)
``` -/
theorem bivTrunc_taylor_step_eq
    {c : ℕ → ℕ → K} {y : ℕ → K} {d N μ k : ℕ}
    (hN : μ < N)
    (hf_lt : ∀ i < μ, seriesDerivEval c y d i = 0)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    let M := N + μ + k + 1
    let G := bivTrunc c M d
    let P := seqTrunc y N
    let Z := seqTail y N (μ + k + 1)
    seriesDerivEval c y d μ * y (N + k) =
      -((G.eval P).coeff (N + μ + k))
      - ∑ s ∈ Finset.Icc 1 k, (G.derivative.eval P).coeff (μ + s) * y (N + (k - s))
      - ∑ j ∈ Finset.range (G.natDegree + 1),
          ∑ m ∈ Finset.Icc 2 j,
            (G.coeff j * ((j.choose m : Polynomial K) * P ^ (j - m) *
              (Polynomial.X ^ N * Z) ^ m)).coeff (N + μ + k) := by
  intro M G P Z
  have hNM : N ≤ M := by omega
  have hsub : M - N = μ + k + 1 := by omega
  have hy_split : seqTrunc y M = P + Polynomial.X ^ N * Z := by
    have h := seqTrunc_eq_add_X_pow_mul_seqTail y hNM
    rwa [hsub] at h
  have h0 : (G.eval (seqTrunc y M)).coeff (N + μ + k) = 0 :=
    (Polynomial.X_pow_dvd_iff.mp (hroot M)) (N + μ + k) (by omega)
  rw [hy_split, poly_taylor_decomp G P (Polynomial.X ^ N * Z)] at h0
  rw [Polynomial.coeff_add, Polynomial.coeff_add] at h0
  have hlin : (G.derivative.eval P * (Polynomial.X ^ N * Z)).coeff (N + μ + k) =
      seriesDerivEval c y d μ * y (N + k) +
      ∑ s ∈ Finset.Icc 1 k, (G.derivative.eval P).coeff (μ + s) * y (N + (k - s)) := by
    have hmul_comm : G.derivative.eval P * (Polynomial.X ^ N * Z) =
        Polynomial.X ^ N * (G.derivative.eval P * Z) := by ring
    rw [hmul_comm, Polynomial.coeff_X_pow_mul', ite_eq_left (by omega)]
    have hidx : N + μ + k - N = μ + k := by omega
    rw [hidx, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => (G.derivative.eval P).coeff a * Z.coeff b) (μ + k)]
    have hrange_split :
        ∑ a ∈ Finset.range (μ + k + 1), (G.derivative.eval P).coeff a * Z.coeff (μ + k - a) =
        ∑ a ∈ Finset.Icc μ (μ + k), (G.derivative.eval P).coeff a * Z.coeff (μ + k - a) := by
      symm
      refine Finset.sum_subset (fun a ha => Finset.mem_range.mpr (by
        have := (Finset.mem_Icc.mp ha).2; omega)) fun a ha hnot => ?_
      have ha_lt : a < μ := by
        have := Finset.mem_range.mp ha
        simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
        omega
      rw [bivTrunc_deriv_eval_seqTrunc_coeff_eq_seriesDerivEval c y (by omega) hNM,
        hf_lt a ha_lt, zero_mul]
    rw [hrange_split]
    have hIcc_split : Finset.Icc μ (μ + k) = insert μ (Finset.Icc (μ + 1) (μ + k)) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc_split, Finset.sum_insert (by simp)]
    congr 1
    · rw [bivTrunc_deriv_eval_seqTrunc_coeff_eq_seriesDerivEval c y hN hNM,
        Nat.add_sub_cancel_left, seqTail_coeff, ite_eq_left (by omega)]
    · refine Finset.sum_bij (fun a _ => a - μ) ?_ ?_ ?_ ?_
      · intro a ha; simp only [Finset.mem_Icc] at ha ⊢; omega
      · intro a₁ ha₁ a₂ ha₂ heq; simp only [Finset.mem_Icc] at ha₁ ha₂; omega
      · intro s hs; refine ⟨μ + s, ?_, by omega⟩; simp only [Finset.mem_Icc] at hs ⊢; omega
      · intro a ha
        simp only [Finset.mem_Icc] at ha
        have h1 : μ + (a - μ) = a := by omega
        have h2 : μ + k - a = k - (a - μ) := by omega
        rw [h1, h2, seqTail_coeff, ite_eq_left (by omega)]
  have hhigh :
      (∑ j ∈ Finset.range (G.natDegree + 1),
        G.coeff j * ∑ m ∈ Finset.Icc 2 j,
          (j.choose m : Polynomial K) * P ^ (j - m) * (Polynomial.X ^ N * Z) ^ m).coeff (N + μ + k) =
      ∑ j ∈ Finset.range (G.natDegree + 1),
        ∑ m ∈ Finset.Icc 2 j,
          (G.coeff j * ((j.choose m : Polynomial K) * P ^ (j - m) *
            (Polynomial.X ^ N * Z) ^ m)).coeff (N + μ + k) := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
  rw [hlin, hhigh] at h0
  linear_combination h0

end TaylorStep

/-! ### 3. General-Degree Eisenstein–Hensel Effective Radius and Higher-Order Unit-Derivative Integrality -/

section EisensteinHensel

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

private lemma val_finset_sum_mul_le_eh (v : Valuation K Γ₀)
    {ι : Type*} (s : Finset ι) (f : ι → K) (c B : Γ₀)
    (hf : ∀ i ∈ s, v (f i) * c ≤ B) :
    v (∑ i ∈ s, f i) * c ≤ B := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha iht =>
    rw [Finset.sum_cons]
    have hadd := Valuation.map_add v (f a) (∑ i ∈ t, f i)
    rcases le_total (v (f a)) (v (∑ i ∈ t, f i)) with hle | hle
    · rw [max_eq_right hle] at hadd
      exact le_trans (mul_le_mul_of_nonneg_right hadd zero_le)
        (iht fun i hi => hf i (Finset.mem_cons_of_mem hi))
    · rw [max_eq_left hle] at hadd
      exact le_trans (mul_le_mul_of_nonneg_right hadd zero_le)
        (hf a (Finset.mem_cons_self a t))

private lemma val_poly_mul_le_one_eh (v : Valuation K Γ₀) {p q : Polynomial K}
    (hp : ∀ i, v (p.coeff i) ≤ 1) (hq : ∀ i, v (q.coeff i) ≤ 1) :
    ∀ i, v ((p * q).coeff i) ≤ 1 := by
  intro i
  rw [Polynomial.coeff_mul]
  refine Valuation.map_sum_le v fun x _ => ?_
  rw [map_mul]
  exact mul_le_one' (hp x.1) (hq x.2)

private lemma val_poly_pow_le_one_eh (v : Valuation K Γ₀) {p : Polynomial K}
    (hp : ∀ i, v (p.coeff i) ≤ 1) (m : ℕ) :
    ∀ i, v ((p ^ m).coeff i) ≤ 1 := by
  induction m with
  | zero =>
    intro i; rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ]; exact val_poly_mul_le_one_eh v ih hp

private lemma val_bivTrunc_eval_le_one_eh (v : Valuation K Γ₀)
    {c : ℕ → ℕ → K} {M d : ℕ} {P : Polynomial K}
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hP : ∀ i, v (P.coeff i) ≤ 1) :
    ∀ i, v (((bivTrunc c M d).eval P).coeff i) ≤ 1 := by
  intro i
  rw [Polynomial.eval_eq_sum_range, Polynomial.finsetSum_coeff]
  refine Valuation.map_sum_le v fun j _ => ?_
  refine val_poly_mul_le_one_eh v (fun s => ?_) (val_poly_pow_le_one_eh v hP j) i
  rw [bivTrunc_coeff_coeff]
  split_ifs
  · exact hc_val j s
  · simp

private lemma val_bivTrunc_deriv_eval_le_one_eh (v : Valuation K Γ₀)
    {c : ℕ → ℕ → K} {M d : ℕ} {P : Polynomial K}
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hP : ∀ i, v (P.coeff i) ≤ 1) :
    ∀ i, v (((bivTrunc c M d).derivative.eval P).coeff i) ≤ 1 := by
  intro i
  rw [Polynomial.eval_eq_sum_range, Polynomial.finsetSum_coeff]
  refine Valuation.map_sum_le v fun j _ => ?_
  refine val_poly_mul_le_one_eh v (fun s => ?_) (val_poly_pow_le_one_eh v hP j) i
  rw [Polynomial.coeff_derivative, ← Nat.cast_succ, Polynomial.coeff_mul_natCast, map_mul]
  refine mul_le_one' ?_ (val_natCast_le_one v (j + 1))
  rw [bivTrunc_coeff_coeff]
  split_ifs
  · exact hc_val (j + 1) s
  · simp

private lemma val_poly_pow_weighted_le_eh (v : Valuation K Γ₀)
    {r : Γ₀} {Z : Polynomial K} {k : ℕ}
    (hZ : ∀ i < k, v (Z.coeff i) * r ^ (2 * i + 1) ≤ 1) :
    ∀ m : ℕ, ∀ s < k, v ((Z ^ m).coeff s) * r ^ (2 * s + m) ≤ 1 := by
  intro m
  induction m with
  | zero =>
    intro s _
    rw [pow_zero, Polynomial.coeff_one, add_zero]
    split_ifs with hs
    · subst hs; simp
    · simp
  | succ m ih =>
    intro s hs
    rw [pow_succ, Polynomial.coeff_mul]
    refine val_finset_sum_mul_le_eh v (Finset.antidiagonal s)
      (fun x => (Z ^ m).coeff x.1 * Z.coeff x.2) (r ^ (2 * s + (m + 1))) 1 fun x hx => ?_
    have hadd : x.1 + x.2 = s := Finset.mem_antidiagonal.mp hx
    have h1 : x.1 < k := by omega
    have h2 : x.2 < k := by omega
    have hexp : 2 * s + (m + 1) = (2 * x.1 + m) + (2 * x.2 + 1) := by omega
    rw [map_mul, hexp, pow_add, mul_mul_mul_comm]
    exact mul_le_one' (ih x.1 h1) (hZ x.2 h2)

/-- **General-Degree Eisenstein–Hensel Effective Radius Theorem (All `d ≥ 1`, All `μ ≥ 0`, All Places)**:
for any `v`-integral series `c`, any formal root `y`, and `f := seriesDerivEval c y d`:
if `∀ i < μ, f i = 0` and `∀ k ≤ 2 * μ, v (y k) ≤ 1`, then for every `k : ℕ`:
`v (y (2 * μ + 1 + k)) * (v (f μ)) ^ (2 * k + 1) ≤ 1`.
Holds unconditionally over every valuation (both tame and wild places `p ∣ d!`). -/
theorem series_eisenstein_hensel_radius (v : Valuation K Γ₀)
    {c : ℕ → ℕ → K} {y : ℕ → K} {d μ : ℕ}
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hf_lt : ∀ i < μ, seriesDerivEval c y d i = 0)
    (hy_init : ∀ k ≤ 2 * μ, v (y k) ≤ 1)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    ∀ k : ℕ, v (y (2 * μ + 1 + k)) * (v (seriesDerivEval c y d μ)) ^ (2 * k + 1) ≤ 1 := by
  set r : Γ₀ := v (seriesDerivEval c y d μ)
  have hP_int : ∀ i, v ((seqTrunc y (2 * μ + 1)).coeff i) ≤ 1 := by
    intro i; rw [seqTrunc_coeff]; split_ifs with hi
    · exact hy_init i (by omega)
    · simp
  have hr_le : r ≤ 1 := by
    dsimp only [r]
    rw [← bivTrunc_deriv_eval_seqTrunc_coeff_eq_seriesDerivEval c y (d := d) (M := 2 * μ + 1)
      (N := 2 * μ + 1) (by omega) le_rfl]
    exact val_bivTrunc_deriv_eval_le_one_eh v hc_val hP_int μ
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    set N := 2 * μ + 1
    set M := N + μ + k + 1
    set G := bivTrunc c M d
    set P := seqTrunc y N
    set Z := seqTail y N (μ + k + 1)
    have hstep := bivTrunc_taylor_step_eq (c := c) (y := y) (d := d) (N := N) (μ := μ) (k := k)
      (by omega) hf_lt hroot
    dsimp only at hstep
    have hgoal_eq : v (y (N + k)) * r ^ (2 * k + 1) =
        v (seriesDerivEval c y d μ * y (N + k)) * r ^ (2 * k) := by
      rw [map_mul, pow_succ, mul_comm (r ^ (2 * k)) r, ← mul_assoc, mul_comm (v (y (N + k))) r]
    rw [hgoal_eq, hstep]
    have hterm1 : v (-((G.eval P).coeff (N + μ + k))) * r ^ (2 * k) ≤ 1 := by
      rw [Valuation.map_neg]
      exact mul_le_one' (val_bivTrunc_eval_le_one_eh v hc_val hP_int (N + μ + k))
        (pow_le_one' hr_le _)
    have hterm2 :
        v (∑ s ∈ Finset.Icc 1 k, (G.derivative.eval P).coeff (μ + s) * y (N + (k - s))) *
          r ^ (2 * k) ≤ 1 := by
      refine val_finset_sum_mul_le_eh v (Finset.Icc 1 k)
        (fun s => (G.derivative.eval P).coeff (μ + s) * y (N + (k - s))) (r ^ (2 * k)) 1 fun s hs => ?_
      simp only [Finset.mem_Icc] at hs
      have hks_lt : k - s < k := by omega
      have hih := ih (k - s) hks_lt
      have hexp : 2 * (k - s) + 1 ≤ 2 * k := by omega
      have hr_pow : r ^ (2 * k) ≤ r ^ (2 * (k - s) + 1) :=
        pow_le_pow_right_of_le_one' hr_le hexp
      rw [map_mul, mul_assoc]
      refine mul_le_one' (val_bivTrunc_deriv_eval_le_one_eh v hc_val hP_int (μ + s)) ?_
      exact le_trans (mul_le_mul_of_nonneg_left hr_pow zero_le) hih
    have hZ_lt : ∀ i < k, v (Z.coeff i) * r ^ (2 * i + 1) ≤ 1 := by
      intro i hi
      dsimp only [Z]
      rw [seqTail_coeff, ite_eq_left (by omega)]
      exact ih i hi
    have hterm3 :
        v (∑ j ∈ Finset.range (G.natDegree + 1),
          ∑ m ∈ Finset.Icc 2 j,
            (G.coeff j * ((j.choose m : Polynomial K) * P ^ (j - m) *
              (Polynomial.X ^ N * Z) ^ m)).coeff (N + μ + k)) * r ^ (2 * k) ≤ 1 := by
      refine val_finset_sum_mul_le_eh v (Finset.range (G.natDegree + 1)) _ (r ^ (2 * k)) 1 fun j _ => ?_
      refine val_finset_sum_mul_le_eh v (Finset.Icc 2 j) _ (r ^ (2 * k)) 1 fun m hm => ?_
      have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
      set H : Polynomial K := G.coeff j * ((j.choose m : Polynomial K) * P ^ (j - m))
      have hrew : G.coeff j * ((j.choose m : Polynomial K) * P ^ (j - m) *
          (Polynomial.X ^ N * Z) ^ m) = Polynomial.X ^ (m * N) * (H * Z ^ m) := by
        dsimp only [H]; rw [mul_pow, ← pow_mul, mul_comm N m]; ring
      rw [hrew, Polynomial.coeff_X_pow_mul']
      split_ifs with hle_idx
      · set t := N + μ + k - m * N
        have ht_lt : t < k := by
          have h2N : 2 * N ≤ m * N := Nat.mul_le_mul_right N hm2
          omega
        have hH_int : ∀ i, v (H.coeff i) ≤ 1 := by
          dsimp only [H]
          refine val_poly_mul_le_one_eh v (fun s => ?_) (val_poly_mul_le_one_eh v (fun s => ?_)
            (val_poly_pow_le_one_eh v hP_int (j - m)))
          · rw [bivTrunc_coeff_coeff]; split_ifs; exact hc_val j s; simp
          · rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C]; split_ifs
            · exact val_natCast_le_one v (j.choose m)
            · simp
        rw [Polynomial.coeff_mul]
        refine val_finset_sum_mul_le_eh v (Finset.antidiagonal t)
          (fun x => H.coeff x.1 * (Z ^ m).coeff x.2) (r ^ (2 * k)) 1 fun x hx => ?_
        have hx_add : x.1 + x.2 = t := Finset.mem_antidiagonal.mp hx
        have hx2_lt : x.2 < k := by omega
        have hZm := val_poly_pow_weighted_le_eh v hZ_lt m x.2 hx2_lt
        have hexp : 2 * x.2 + m ≤ 2 * k := by
          have hm_sub : m * N ≥ 2 * N + (m - 2) := by
            have h1 : m = 2 + (m - 2) := by omega
            have h2 : (m - 2) * 1 ≤ (m - 2) * N := Nat.mul_le_mul_left (m - 2) (by omega)
            nlinarith
          omega
        have hr_pow : r ^ (2 * k) ≤ r ^ (2 * x.2 + m) :=
          pow_le_pow_right_of_le_one' hr_le hexp
        rw [map_mul, mul_assoc]
        exact mul_le_one' (hH_int x.1) (le_trans (mul_le_mul_of_nonneg_left hr_pow zero_le) hZm)
      · simp
    have hsub12 :
        v (-((G.eval P).coeff (N + μ + k)) -
          ∑ s ∈ Finset.Icc 1 k, (G.derivative.eval P).coeff (μ + s) * y (N + (k - s))) *
          r ^ (2 * k) ≤ 1 := by
      have hadd := Valuation.map_sub v (-((G.eval P).coeff (N + μ + k)))
        (∑ s ∈ Finset.Icc 1 k, (G.derivative.eval P).coeff (μ + s) * y (N + (k - s)))
      rcases le_total (v (-((G.eval P).coeff (N + μ + k))))
          (v (∑ s ∈ Finset.Icc 1 k, (G.derivative.eval P).coeff (μ + s) * y (N + (k - s)))) with hle | hle
      · rw [max_eq_right hle] at hadd
        exact le_trans (mul_le_mul_of_nonneg_right hadd zero_le) hterm2
      · rw [max_eq_left hle] at hadd
        exact le_trans (mul_le_mul_of_nonneg_right hadd zero_le) hterm1
    have hsub123 := Valuation.map_sub v
      (-((G.eval P).coeff (N + μ + k)) -
        ∑ s ∈ Finset.Icc 1 k, (G.derivative.eval P).coeff (μ + s) * y (N + (k - s)))
      (∑ j ∈ Finset.range (G.natDegree + 1),
        ∑ m ∈ Finset.Icc 2 j,
          (G.coeff j * ((j.choose m : Polynomial K) * P ^ (j - m) *
            (Polynomial.X ^ N * Z) ^ m)).coeff (N + μ + k))
    rcases le_total
        (v (-((G.eval P).coeff (N + μ + k)) -
          ∑ s ∈ Finset.Icc 1 k, (G.derivative.eval P).coeff (μ + s) * y (N + (k - s))))
        (v (∑ j ∈ Finset.range (G.natDegree + 1),
          ∑ m ∈ Finset.Icc 2 j,
            (G.coeff j * ((j.choose m : Polynomial K) * P ^ (j - m) *
              (Polynomial.X ^ N * Z) ^ m)).coeff (N + μ + k))) with hle | hle
    · rw [max_eq_right hle] at hsub123
      exact le_trans (mul_le_mul_of_nonneg_right hsub123 zero_le) hterm3
    · rw [max_eq_left hle] at hsub123
      exact le_trans (mul_le_mul_of_nonneg_right hsub123 zero_le) hsub12

/-- **Higher-Order Hensel Unit-Derivative Integrality (All `d ≥ 1`, All `μ ≥ 0`, All Places)**:
generalizing `hensel_simple_root_integral` (`μ = 0`) to arbitrary `μ : ℕ`:
if `∀ k ≤ 2 * μ, v (y k) ≤ 1`, `∀ i < μ, seriesDerivEval c y d i = 0`, and
`v (seriesDerivEval c y d μ) = 1`, then `∀ n, v (y n) ≤ 1`. -/
theorem series_integral_of_deriv_leading_unit (v : Valuation K Γ₀)
    {c : ℕ → ℕ → K} {y : ℕ → K} {d μ : ℕ}
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hf_lt : ∀ i < μ, seriesDerivEval c y d i = 0)
    (hf_unit : v (seriesDerivEval c y d μ) = 1)
    (hy_init : ∀ k ≤ 2 * μ, v (y k) ≤ 1)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    ∀ n : ℕ, v (y n) ≤ 1 := by
  intro n
  by_cases hn : n ≤ 2 * μ
  · exact hy_init n hn
  · have h := series_eisenstein_hensel_radius v hc_val hf_lt hy_init hroot (n - (2 * μ + 1))
    rw [hf_unit, one_pow, mul_one, show 2 * μ + 1 + (n - (2 * μ + 1)) = n by omega] at h
    exact h

/-- **Explicit Eisenstein–Hensel Disk-Boundedness (All `d ≥ 1`, All `μ ≥ 0`, All Places)**:
if `∀ k ≤ 2 * μ, v (y k) ≤ 1`, `∀ i < μ, seriesDerivEval c y d i = 0`, and
`seriesDerivEval c y d μ ≠ 0`, then `y` is disk-bounded at radius `valToRat (v (f μ)) ^ 2`. -/
theorem series_eisenstein_hensel_diskBounded
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {c : ℕ → ℕ → K} {y : ℕ → K} {d μ : ℕ}
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hf_lt : ∀ i < μ, seriesDerivEval c y d i = 0)
    (hy_init : ∀ k ≤ 2 * μ, v (y k) ≤ 1)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    IsDiskBounded v (valToRat (v (seriesDerivEval c y d μ)) ^ 2) y := by
  set r : WithZero (Multiplicative ℤ) := v (seriesDerivEval c y d μ)
  have hP_int : ∀ i, v ((seqTrunc y (2 * μ + 1)).coeff i) ≤ 1 := by
    intro i; rw [seqTrunc_coeff]; split_ifs with hi
    · exact hy_init i (by omega)
    · simp
  have hr_le : r ≤ 1 := by
    dsimp only [r]
    rw [← bivTrunc_deriv_eval_seqTrunc_coeff_eq_seriesDerivEval c y (d := d) (M := 2 * μ + 1)
      (N := 2 * μ + 1) (by omega) le_rfl]
    exact val_bivTrunc_deriv_eval_le_one_eh v hc_val hP_int μ
  have hr_rat_le : valToRat r ≤ 1 := (valToRat_le_one_iff r).mpr hr_le
  refine ⟨1, fun n => ?_⟩
  by_cases hn : n ≤ 2 * μ
  · calc valToRat (v (y n)) * (valToRat r ^ 2) ^ n
        ≤ 1 * 1 := mul_le_mul' ((valToRat_le_one_iff _).mpr (hy_init n hn))
          (pow_le_one' (pow_le_one' hr_rat_le 2) n)
      _ = 1 := mul_one 1
  · set k := n - (2 * μ + 1)
    have hn_eq : n = 2 * μ + 1 + k := by omega
    have hrad := series_eisenstein_hensel_radius v hc_val hf_lt hy_init hroot k
    have hrad_rat : valToRat (v (y n)) * valToRat r ^ (2 * k + 1) ≤ 1 := by
      rw [← hn_eq] at hrad
      have h1 := (valToRat_le_one_iff _).mpr hrad
      rwa [map_mul, map_pow] at h1
    have hexp : 2 * k + 1 ≤ 2 * n := by omega
    calc valToRat (v (y n)) * (valToRat r ^ 2) ^ n
        = valToRat (v (y n)) * valToRat r ^ (2 * n) := by rw [← pow_mul]
      _ ≤ valToRat (v (y n)) * valToRat r ^ (2 * k + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right_of_le_one' hr_rat_le hexp) zero_le
      _ ≤ 1 := hrad_rat

end EisensteinHensel

end Smale5
