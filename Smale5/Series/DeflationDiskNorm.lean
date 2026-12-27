/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.BezoutDiskNorm
import Smale5.Series.TameWildSplit

/-! # Discriminant estimates after deflation

Removing a root from a single cluster relates the Gauss norms of the two discriminants
on a smaller disk.
-/

open scoped BigOperators Classical
open Polynomial

namespace Smale5

/-! ### 1. Strict Uniform Boundary Contraction for Single-Cluster Series on `0 < R₀ < 1` -/

section SingleClusterContraction

variable {K : Type*} [Field K]

private lemma valRat_finset_sum_mul_le
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {ι : Type*} (s : Finset ι) (f : ι → K) (c B : WithZero (Multiplicative ℚ))
    (hf : ∀ i ∈ s, valToRat (v (f i)) * c ≤ B) :
    valToRat (v (∑ i ∈ s, f i)) * c ≤ B := by
  have h1 : valRat v (∑ i ∈ s, f i) * c ≤ B := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      have hadd : valRat v (f a + ∑ i ∈ s, f i) ≤ max (valRat v (f a)) (valRat v (∑ i ∈ s, f i)) :=
        (valRat v).map_add _ _
      rcases le_total (valRat v (f a)) (valRat v (∑ i ∈ s, f i)) with hle | hle
      · rw [max_eq_right hle] at hadd
        exact le_trans (mul_le_mul_of_nonneg_right hadd zero_le)
          (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))
      · rw [max_eq_left hle] at hadd
        exact le_trans (mul_le_mul_of_nonneg_right hadd zero_le)
          (hf a (Finset.mem_cons_self a s))
  simpa only [valRat_apply] using h1

lemma bivTrunc_eval_coeff_eq_cauchy_ddn {K : Type*} [CommRing K] {c : ℕ → ℕ → K} {y : ℕ → K} {d k : ℕ}
    (hc_mon : IsMonicSeries c d) :
    ((bivTrunc c (k + 1) d).eval (seqTrunc y (k + 1))).coeff k =
      cauchyPow y d k + ∑ j ∈ Finset.range d, cauchyMul (c j) (cauchyPow y j) k := by
  have hpow_coeff : ∀ (j n : ℕ), n < k + 1 → ((seqTrunc y (k + 1)) ^ j).coeff n = cauchyPow y j n := by
    intro j
    induction j with
    | zero =>
      intro n _
      by_cases hn : n = 0
      · subst hn; simp [cauchyPow]
      · simp [cauchyPow, hn, Polynomial.coeff_one]
    | succ j ih =>
      intro n hn
      rw [pow_succ, Polynomial.coeff_mul, cauchyPow]
      unfold cauchyMul
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => ((seqTrunc y (k + 1)) ^ j).coeff a * (seqTrunc y (k + 1)).coeff b) n]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [ih i (by omega), seqTrunc_coeff, ite_eq_left (by omega)]
  have hmul_coeff : ∀ j ≤ d,
      ((bivTrunc c (k + 1) d).coeff j * (seqTrunc y (k + 1)) ^ j).coeff k =
        cauchyMul (c j) (cauchyPow y j) k := by
    intro j hj
    rw [Polynomial.coeff_mul]
    unfold cauchyMul
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => ((bivTrunc c (k + 1) d).coeff j).coeff a * ((seqTrunc y (k + 1)) ^ j).coeff b) k]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [bivTrunc_coeff_coeff, ite_eq_left ⟨hj, by omega⟩, hpow_coeff j (k - i) (by omega)]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (bivTrunc_natDegree_le c (k + 1) d)),
    Polynomial.finsetSum_coeff, Finset.sum_range_succ, add_comm]
  congr 1
  · rw [hmul_coeff d le_rfl]
    unfold cauchyMul
    rw [Finset.sum_eq_single 0]
    · rw [hc_mon.1 0, ite_eq_left rfl, one_mul, Nat.sub_zero]
    · intro i _ hi0
      rw [hc_mon.1 i, ite_eq_right hi0, zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (Nat.succ_pos k)))
  · refine Finset.sum_congr rfl fun j hj => hmul_coeff j (le_of_lt (Finset.mem_range.mp hj))

private lemma exists_between_rat_ddn {ρ₁ R₀ : WithZero (Multiplicative ℚ)}
    (hρ₁_pos : 0 < ρ₁) (hρ₁_lt : ρ₁ < R₀) :
    ∃ ρ' : WithZero (Multiplicative ℚ), ρ₁ < ρ' ∧ ρ' < R₀ := by
  cases ρ₁ with
  | zero => exact False.elim (lt_irrefl 0 hρ₁_pos)
  | coe r1 =>
    cases R₀ with
    | zero => exact False.elim (not_lt_of_ge zero_le hρ₁_lt)
    | coe r0 =>
      have hlt : Multiplicative.toAdd r1 < Multiplicative.toAdd r0 := WithZero.coe_lt_coe.mp hρ₁_lt
      let mid : ℚ := (Multiplicative.toAdd r1 + Multiplicative.toAdd r0) / 2
      refine ⟨WithZero.coe (Multiplicative.ofAdd mid),
        WithZero.coe_lt_coe.mpr (by change Multiplicative.toAdd r1 < mid; dsimp [mid]; linarith),
        WithZero.coe_lt_coe.mpr (by change mid < Multiplicative.toAdd r0; dsimp [mid]; linarith)⟩

/-- **Strict Uniform Boundary Contraction for Single-Cluster Series (General `d ≥ 1`, All Places)**:
for any monic `v`-integral series `c` of degree `d ≥ 1` with `∀ j < d, v (c j 0) < 1`, any formal
root `y`, and any `0 < R₀ < 1` such that `y` is disk-bounded on `(0, R₀)`, letting
`θ := max R₀ ((Finset.range d).sup (fun j => valToRat (v (c j 0))))`, we have `θ < 1` and
`∀ k, (valToRat (v (y k)) * R₀ ^ k) ^ d ≤ θ`. -/
theorem single_cluster_open_disk_strict_contraction
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {d : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    {R₀ : WithZero (Multiplicative ℚ)}
    (hd : 1 ≤ d)
    (hR₀_pos : 0 < R₀) (hR₀_lt : R₀ < 1)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hlt0 : ∀ j < d, v (c j 0) < 1)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M))
    (hopen : ∀ ρ : WithZero (Multiplicative ℚ), 0 < ρ → ρ < R₀ → IsDiskBounded v ρ y) :
    let θ : WithZero (Multiplicative ℚ) :=
      max R₀ ((Finset.range d).sup (fun j => valToRat (v (c j 0))))
    θ < 1 ∧ ∀ k : ℕ, (valToRat (v (y k)) * R₀ ^ k) ^ d ≤ θ := by
  intro θ
  have hθ_lt : θ < 1 := by
    refine max_lt hR₀_lt ?_
    rw [Finset.sup_lt_iff zero_lt_one]
    intro j hj
    exact (valToRat_lt_one_iff _).mpr (hlt0 j (Finset.mem_range.mp hj))
  refine ⟨hθ_lt, fun k => ?_⟩
  rw [mul_pow, ← pow_mul, mul_comm k d]
  have hθ_eq : θ = θ * R₀ ^ 0 := by simp
  rw [hθ_eq]
  refine le_at_radius_of_forall_lt hR₀_pos fun ρ hρ_pos hρ_lt => ?_
  rw [pow_zero, mul_one]
  by_cases hy0 : ∀ n, y n = 0
  · rw [hy0 k, map_zero, map_zero, zero_pow (by omega), zero_mul]; exact zero_le
  · push Not at hy0
    obtain ⟨ρ', hρ_lt_ρ', hρ'_lt_R₀⟩ := exists_between_rat_ddn hρ_pos hρ_lt
    have hρ'_pos : 0 < ρ' := lt_trans hρ_pos hρ_lt_ρ'
    obtain ⟨M, a, b, hmax⟩ := exists_isDiskGaussMax v hρ_pos hρ_lt_ρ'
      (hopen ρ' hρ'_pos hρ'_lt_R₀) hy0
    have hM_le : M ≤ 1 := hmax.2.2.2.1 ▸ diskGauss_root_le_one v hd hc_mon hc_val hroot
      hρ_pos hρ_lt_ρ' (le_of_lt (lt_trans hρ'_lt_R₀ hR₀_lt)) (hopen ρ' hρ'_pos hρ'_lt_R₀) a
    have hmax_d := isDiskGaussMax_cauchyPow v hρ_pos hmax d
    have hMd_eq : valToRat (v (cauchyPow y d (d * a))) * ρ ^ (d * a) = M ^ d :=
      hmax_d.2.2.2.1
    -- From the formal root equation at `n = d * a`, bound `M ^ d ≤ θ`.
    have hroot_n : ((bivTrunc c (d * a + 1) d).eval (seqTrunc y (d * a + 1))).coeff (d * a) = 0 :=
      (Polynomial.X_pow_dvd_iff.mp (hroot (d * a + 1))) (d * a) (Nat.lt_succ_self _)
    rw [bivTrunc_eval_coeff_eq_cauchy_ddn hc_mon] at hroot_n
    have hpow_neg : cauchyPow y d (d * a) =
        -(∑ j ∈ Finset.range d, cauchyMul (c j) (cauchyPow y j) (d * a)) :=
      eq_neg_of_add_eq_zero_left hroot_n
    have hMd_le_θ : M ^ d ≤ θ := by
      rw [← hMd_eq, hpow_neg, Valuation.map_neg]
      refine valRat_finset_sum_mul_le v _ _ _ θ fun j hj => ?_
      have hj_lt : j < d := Finset.mem_range.mp hj
      unfold cauchyMul
      refine valRat_finset_sum_mul_le v _ _ _ θ fun i hi => ?_
      have hi_le : i ≤ d * a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow_split : ρ ^ (d * a) = ρ ^ i * ρ ^ (d * a - i) := by
        rw [← pow_add, Nat.add_sub_of_le hi_le]
      rw [map_mul, map_mul, hpow_split, mul_mul_mul_comm]
      have hc_le_θ : valToRat (v (c j i)) * ρ ^ i ≤ θ := by
        by_cases hi0 : i = 0
        · subst hi0
          rw [pow_zero, mul_one]
          exact le_trans (Finset.le_sup (f := fun j => valToRat (v (c j 0))) hj) (le_max_right _ _)
        · have hρi_le : ρ ^ i ≤ R₀ := by
            have : i = (i - 1) + 1 := by omega
            rw [this, pow_succ]
            calc ρ ^ (i - 1) * ρ ≤ 1 * ρ :=
                  mul_le_mul_of_nonneg_right (pow_le_one' (le_of_lt (lt_trans hρ_lt hR₀_lt)) _) zero_le
              _ = ρ := one_mul ρ
              _ ≤ R₀ := le_of_lt hρ_lt
          calc valToRat (v (c j i)) * ρ ^ i
              ≤ 1 * R₀ := mul_le_mul' ((valToRat_le_one_iff _).mpr (hc_val j i)) hρi_le
            _ = R₀ := one_mul R₀
            _ ≤ θ := le_max_left _ _
      have hyj_le_one : valToRat (v (cauchyPow y j (d * a - i))) * ρ ^ (d * a - i) ≤ 1 := by
        have hmax_j := isDiskGaussMax_cauchyPow v hρ_pos hmax j
        exact le_trans (hmax_j.2.2.1 (d * a - i)) (pow_le_one' hM_le j)
      calc (valToRat (v (c j i)) * ρ ^ i) *
            (valToRat (v (cauchyPow y j (d * a - i))) * ρ ^ (d * a - i))
          ≤ θ * 1 := mul_le_mul' hc_le_θ hyj_le_one
        _ = θ := mul_one θ
    calc valToRat (v (y k)) ^ d * ρ ^ (d * k)
        = (valToRat (v (y k)) * ρ ^ k) ^ d := by rw [mul_pow, ← pow_mul, mul_comm k d]
      _ ≤ M ^ d := pow_le_pow_left' (hmax.2.2.1 k) d
      _ ≤ θ := hMd_le_θ

end SingleClusterContraction

/-! ### 2. Disk Gauss-Norm Preservation Under Root Deflation and Discriminant Factorization -/

section DeflationDiskGauss

variable {K : Type*} [Field K]

private lemma valRat_cauchyMul_le_one
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {ρ : WithZero (Multiplicative ℚ)} {f g : ℕ → K}
    (hf : ∀ k, valToRat (v (f k)) * ρ ^ k ≤ 1)
    (hg : ∀ k, valToRat (v (g k)) * ρ ^ k ≤ 1) :
    ∀ k, valToRat (v (cauchyMul f g k)) * ρ ^ k ≤ 1 := by
  intro k
  unfold cauchyMul
  refine valRat_finset_sum_mul_le v _ _ _ 1 fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : ρ ^ k = ρ ^ i * ρ ^ (k - i) := by rw [← pow_add, Nat.add_sub_of_le hik]
  rw [map_mul, map_mul, hpow, mul_mul_mul_comm]
  calc (valToRat (v (f i)) * ρ ^ i) * (valToRat (v (g (k - i))) * ρ ^ (k - i))
      ≤ 1 * 1 := mul_le_mul' (hf i) (hg (k - i))
    _ = 1 := mul_one 1

private lemma valRat_poly_mul_le_one_ddn
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {ρ : WithZero (Multiplicative ℚ)} {p q : Polynomial K}
    (hp : ∀ m, valToRat (v (p.coeff m)) * ρ ^ m ≤ 1)
    (hq : ∀ m, valToRat (v (q.coeff m)) * ρ ^ m ≤ 1) :
    ∀ k, valToRat (v ((p * q).coeff k)) * ρ ^ k ≤ 1 := by
  intro k
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j)]
  refine valRat_finset_sum_mul_le v _ _ _ 1 fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : ρ ^ k = ρ ^ i * ρ ^ (k - i) := by rw [← pow_add, Nat.add_sub_of_le hik]
  rw [map_mul, map_mul, hpow, mul_mul_mul_comm]
  calc (valToRat (v (p.coeff i)) * ρ ^ i) * (valToRat (v (q.coeff (k - i))) * ρ ^ (k - i))
      ≤ 1 * 1 := mul_le_mul' (hp i) (hq (k - i))
    _ = 1 := mul_one 1

private lemma valRat_poly_finset_prod_le_one
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {ρ : WithZero (Multiplicative ℚ)} {ι : Type*} (s : Finset ι) (P : ι → Polynomial K)
    (hP : ∀ i ∈ s, ∀ m, valToRat (v ((P i).coeff m)) * ρ ^ m ≤ 1) :
    ∀ k, valToRat (v ((∏ i ∈ s, P i).coeff k)) * ρ ^ k ≤ 1 := by
  induction s using Finset.cons_induction with
  | empty =>
    intro k
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs with hk
    · subst hk; simp
    · simp
  | cons a s ha ih =>
    intro k
    rw [Finset.prod_cons]
    exact valRat_poly_mul_le_one_ddn v (hP a (Finset.mem_cons_self a s))
      (ih fun i hi => hP i (Finset.mem_cons_of_mem hi)) k

/-- Disk Gauss-norm `≤ 1` preservation for `seriesDeflateRoot`: if `c` is `v`-integral and
`∀ k, valToRat (v (y k)) * ρ ^ k ≤ 1` (`ρ ≤ 1`), then
`∀ j k, valToRat (v (seriesDeflateRoot c y d j k)) * ρ ^ k ≤ 1`. -/
theorem diskGauss_seriesDeflateRoot_le_one
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {d : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    {ρ : WithZero (Multiplicative ℚ)} (hρ_le : ρ ≤ 1)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hy : ∀ k, valToRat (v (y k)) * ρ ^ k ≤ 1) :
    ∀ j k, valToRat (v (seriesDeflateRoot c y d j k)) * ρ ^ k ≤ 1 := by
  have haux : ∀ r k, valToRat (v (seriesDeflateRootAux c y d r k)) * ρ ^ k ≤ 1 := by
    intro r
    induction r with
    | zero =>
      intro k
      simp only [seriesDeflateRootAux]
      split_ifs with hk
      · subst hk; simp
      · simp
    | succ r ih =>
      intro k
      simp only [seriesDeflateRootAux]
      have h1 : valToRat (v (c (d - r) k)) * ρ ^ k ≤ 1 := by
        calc valToRat (v (c (d - r) k)) * ρ ^ k
            ≤ 1 * 1 := mul_le_mul' ((valToRat_le_one_iff _).mpr (hc_val (d - r) k)) (pow_le_one' hρ_le k)
          _ = 1 := mul_one 1
      have h2 : valToRat (v (cauchyMul y (seriesDeflateRootAux c y d r) k)) * ρ ^ k ≤ 1 :=
        valRat_cauchyMul_le_one v hy ih k
      have hadd : valRat v (c (d - r) k + cauchyMul y (seriesDeflateRootAux c y d r) k) ≤
          max (valRat v (c (d - r) k)) (valRat v (cauchyMul y (seriesDeflateRootAux c y d r) k)) :=
        (valRat v).map_add _ _
      rcases le_total (valRat v (c (d - r) k))
          (valRat v (cauchyMul y (seriesDeflateRootAux c y d r) k)) with hle | hle
      · rw [max_eq_right hle] at hadd
        exact le_trans (mul_le_mul_of_nonneg_right hadd zero_le) h2
      · rw [max_eq_left hle] at hadd
        exact le_trans (mul_le_mul_of_nonneg_right hadd zero_le) h1
  intro j k
  unfold seriesDeflateRoot
  split_ifs
  · exact haux (d - j) k
  · simp

/-- Disk Gauss-norm `≤ 1` bound for the discriminant of any series whose coefficients satisfy
`∀ j k, valToRat (v (q j k)) * ρ ^ k ≤ 1`. -/
theorem diskGauss_seriesDiscCoeff_le_one
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {d : ℕ} {q : ℕ → ℕ → K}
    {ρ : WithZero (Multiplicative ℚ)}
    (hq : ∀ j k, valToRat (v (q j k)) * ρ ^ k ≤ 1) :
    ∀ k, valToRat (v (seriesDiscCoeff q d k)) * ρ ^ k ≤ 1 := by
  intro k
  unfold seriesDiscCoeff
  set G := bivTrunc q (k + 1) d
  have hG : ∀ j m, valToRat (v ((G.coeff j).coeff m)) * ρ ^ m ≤ 1 := by
    intro j m
    rw [bivTrunc_coeff_coeff]
    split_ifs
    · exact hq j m
    · simp
  have hGD : ∀ j m, valToRat (v ((G.derivative.coeff j).coeff m)) * ρ ^ m ≤ 1 := by
    intro j m
    rw [Polynomial.coeff_derivative, ← Nat.cast_succ, Polynomial.coeff_mul_natCast, map_mul,
      map_mul, mul_comm (valToRat _), mul_assoc]
    calc valToRat (v ((j + 1 : ℕ) : K)) * (valToRat (v ((G.coeff (j + 1)).coeff m)) * ρ ^ m)
        ≤ 1 * 1 := mul_le_mul' ((valToRat_le_one_iff _).mpr (val_natCast_le_one v (j + 1))) (hG (j + 1) m)
      _ = 1 := mul_one 1
  have hmat : ∀ (i j : Fin (d + (d - 1))) (m : ℕ),
      valToRat (v ((Polynomial.sylvester G G.derivative d (d - 1) i j).coeff m)) * ρ ^ m ≤ 1 := by
    intro i j m
    simp only [Polynomial.sylvester, Matrix.of_apply]
    refine j.addCases (fun j₁ => ?_) (fun j₁ => ?_)
    · simp only [Fin.addCases_left]; split_ifs; exact hGD _ m; simp
    · simp only [Fin.addCases_right]; split_ifs; exact hG _ m; simp
  dsimp only; unfold Polynomial.resultant; rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
  refine valRat_finset_sum_mul_le v _ _ _ 1 fun σ _ => ?_
  have hsign : valToRat (v ((Equiv.Perm.sign σ •
      ∏ i : Fin (d + (d - 1)), Polynomial.sylvester G G.derivative d (d - 1) (σ i) i).coeff k)) =
      valToRat (v ((∏ i : Fin (d + (d - 1)),
        Polynomial.sylvester G G.derivative d (d - 1) (σ i) i).coeff k)) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
    · rw [h1, one_smul]
    · rw [h1, Units.neg_smul, one_smul, Polynomial.coeff_neg, Valuation.map_neg]
  rw [hsign]
  exact valRat_poly_finset_prod_le_one v Finset.univ
    (fun i => Polynomial.sylvester G G.derivative d (d - 1) (σ i) i)
    (fun i _ m => hmat (σ i) i m) k

/-- **Deflated Discriminant & Factor-of-2 Derivative Order Rigidity on `(0, R₀)`
(General `d ≥ 1`, All Places Tame + Wild)**:
for any monic `v`-integral series `c` of degree `d + 1`, any formal root `y` disk-bounded on
`0 < ρ < R₀ ≤ 1`, and `IsUnitLeading v (seriesDiscCoeff c (d + 1)) ν`, letting
`q := seriesDeflateRoot c y d` and `f := seriesDerivEval c y (d + 1)`, there exist `μ` and `ν_q`
such that:
1. `2 * μ + ν_q = ν` (in particular `2 * μ ≤ ν`);
2. `f μ ≠ 0`, `∀ k < μ, f k = 0`, and `∀ ρ ∈ (0, R₀), IsDiskGaussMax v ρ f (valToRat (v (f μ)) * ρ ^ μ) μ μ`;
3. `seriesDiscCoeff q d ν_q ≠ 0`, `∀ k < ν_q, seriesDiscCoeff q d k = 0`, and
   `∀ ρ ∈ (0, R₀), IsDiskGaussMax v ρ (seriesDiscCoeff q d) (valToRat (v (seriesDiscCoeff q d ν_q)) * ρ ^ ν_q) ν_q ν_q`;
4. `v (f μ) ^ 2 * v (seriesDiscCoeff q d ν_q) = v (seriesDiscCoeff c (d + 1) ν)`;
5. `valToRat (v (seriesDiscCoeff c (d + 1) ν)) * R₀ ^ ν_q ≤ valToRat (v (f μ)) ^ 2`. -/
theorem seriesDeflateRoot_diskGaussMax_of_open_disk
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {d ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    {R₀ : WithZero (Multiplicative ℚ)}
    (hR₀_pos : 0 < R₀) (hR₀_le : R₀ ≤ 1)
    (hc_mon : IsMonicSeries c (d + 1))
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hΔ_ul : IsUnitLeading v (seriesDiscCoeff c (d + 1)) ν)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M (d + 1)).eval (seqTrunc y M))
    (hopen : ∀ ρ : WithZero (Multiplicative ℚ), 0 < ρ → ρ < R₀ → IsDiskBounded v ρ y) :
    let q := seriesDeflateRoot c y d
    let f := seriesDerivEval c y (d + 1)
    ∃ μ ν_q : ℕ,
      2 * μ + ν_q = ν ∧
      f μ ≠ 0 ∧ (∀ k < μ, f k = 0) ∧
      (∀ ρ : WithZero (Multiplicative ℚ), 0 < ρ → ρ < R₀ →
        IsDiskGaussMax v ρ f (valToRat (v (f μ)) * ρ ^ μ) μ μ) ∧
      seriesDiscCoeff q d ν_q ≠ 0 ∧ (∀ k < ν_q, seriesDiscCoeff q d k = 0) ∧
      (∀ ρ : WithZero (Multiplicative ℚ), 0 < ρ → ρ < R₀ →
        IsDiskGaussMax v ρ (seriesDiscCoeff q d)
          (valToRat (v (seriesDiscCoeff q d ν_q)) * ρ ^ ν_q) ν_q ν_q) ∧
      v (f μ) ^ 2 * v (seriesDiscCoeff q d ν_q) = v (seriesDiscCoeff c (d + 1) ν) ∧
      valToRat (v (seriesDiscCoeff c (d + 1) ν)) * R₀ ^ ν_q ≤ valToRat (v (f μ)) ^ 2 := by
  intro q f
  -- First obtain `μ` and the constant-slope disk Gauss max of `f` from `SeriesBezoutDiskNorm`.
  obtain ⟨μ, hμ_le, hfμ, hf_lt, hconst_f, _, _⟩ :=
    seriesDerivEval_diskGaussMax_of_open_disk v (by omega) hR₀_pos hR₀_le hc_mon hc_val hΔ_ul hroot hopen
  -- Exact multiplicative discriminant identity: `Δ_c k = (-1)^d * cauchyMul (cauchyPow f 2) Δ_q k`.
  have hdisc_eq : ∀ k, seriesDiscCoeff c (d + 1) k =
      (-1 : K) ^ d * cauchyMul (cauchyPow f 2) (seriesDiscCoeff q d) k :=
    seriesDiscCoeff_seriesDeflateRoot hc_mon hroot
  -- `Δ_q` is bounded by `1` on every circle `0 < ρ < R₀`.
  have hΔq_le_one : ∀ ρ : WithZero (Multiplicative ℚ), 0 < ρ → ρ < R₀ →
      ∀ k, valToRat (v (seriesDiscCoeff q d k)) * ρ ^ k ≤ 1 := by
    intro ρ hρ_pos hρ_lt
    obtain ⟨ρ', hρ_lt_ρ', hρ'_lt_R₀⟩ := exists_between_rat_ddn hρ_pos hρ_lt
    have hy_le := diskGauss_root_le_one v (by omega) hc_mon hc_val hroot hρ_pos hρ_lt_ρ'
      (le_trans (le_of_lt hρ'_lt_R₀) hR₀_le) (hopen ρ' (lt_trans hρ_pos hρ_lt_ρ') hρ'_lt_R₀)
    exact diskGauss_seriesDiscCoeff_le_one v
      (diskGauss_seriesDeflateRoot_le_one v (le_trans (le_of_lt hρ_lt) hR₀_le) hc_val hy_le)
  -- `Δ_q` is nonzero since `Δ_c ν ≠ 0`.
  have hΔq_ne : ∃ k, seriesDiscCoeff q d k ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : cauchyMul (cauchyPow f 2) (seriesDiscCoeff q d) ν = 0 := by
      unfold cauchyMul
      exact Finset.sum_eq_zero fun i _ => by rw [hall (ν - i), mul_zero]
    have hc0 := hdisc_eq ν
    rw [h0, mul_zero] at hc0
    exact hΔ_ul.1 hc0
  -- On every circle `0 < ρ < R₀`, `Δ_q` has a singleton disk Gauss maximizer with index `ν - 2 * μ`.
  have hsing_Δq : ∀ ρ : WithZero (Multiplicative ℚ), 0 < ρ → ρ < R₀ →
      ∃ M_q a_q,
        IsDiskGaussMax v ρ (seriesDiscCoeff q d) M_q a_q a_q ∧
        (valToRat (v (f μ)) * ρ ^ μ) ^ 2 * M_q =
          valToRat (v (seriesDiscCoeff c (d + 1) ν)) * ρ ^ ν ∧
        2 * μ + a_q = ν ∧ M_q ≤ 1 := by
    intro ρ hρ_pos hρ_lt
    obtain ⟨ρ', hρ_lt_ρ', hρ'_lt_R₀⟩ := exists_between_rat_ddn hρ_pos hρ_lt
    have hρ'_pos : 0 < ρ' := lt_trans hρ_pos hρ_lt_ρ'
    obtain ⟨M_q, a_q, b_q, hmax_q⟩ := exists_isDiskGaussMax v hρ_pos hρ_lt_ρ'
      ⟨1, hΔq_le_one ρ' hρ'_pos hρ'_lt_R₀⟩ hΔq_ne
    have hmax_f2 := isDiskGaussMax_cauchyPow v hρ_pos (hconst_f ρ hρ_pos hρ_lt) 2
    have hmax_mul := isDiskGaussMax_cauchyMul v hρ_pos hmax_f2 hmax_q
    -- Compare with `Δ_c` (multiplying by `(-1)^d` preserves valuations identically).
    have hval_eq : ∀ k, v (cauchyMul (cauchyPow f 2) (seriesDiscCoeff q d) k) =
        v (seriesDiscCoeff c (d + 1) k) := by
      intro k
      rw [hdisc_eq k, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul]
    have hmax_Δc_raw := isDiskGaussMax_of_isUnitLeading v hΔ_ul hρ_pos (lt_of_lt_of_le hρ_lt hR₀_le)
    have hmax_Δc : IsDiskGaussMax v ρ (cauchyMul (cauchyPow f 2) (seriesDiscCoeff q d))
        (valToRat (v (seriesDiscCoeff c (d + 1) ν)) * ρ ^ ν) ν ν := by
      refine ⟨hmax_Δc_raw.1, hmax_Δc_raw.2.1,
        fun k => by rw [hval_eq k]; exact hmax_Δc_raw.2.2.1 k,
        by rw [hval_eq ν],
        by rw [hval_eq ν],
        fun k hk => by rw [hval_eq k]; exact hmax_Δc_raw.2.2.2.2.2.1 k hk,
        fun k hk => by rw [hval_eq k]; exact hmax_Δc_raw.2.2.2.2.2.2 k hk⟩
    obtain ⟨hM_eq, ha_eq, hb_eq⟩ := isDiskGaussMax_unique hmax_mul hmax_Δc
    have hab_q : a_q = b_q := by omega
    subst hab_q
    have hMq_le : M_q ≤ 1 := hmax_q.2.2.2.1 ▸ hΔq_le_one ρ hρ_pos hρ_lt a_q
    exact ⟨M_q, a_q, hmax_q, hM_eq, ha_eq, hMq_le⟩
  -- Apply `isDiskGaussMax_const_slope_of_singleton` to `Δ_q`.
  let ν_q : ℕ := Nat.find hΔq_ne
  have hνq_ne : seriesDiscCoeff q d ν_q ≠ 0 := Nat.find_spec hΔq_ne
  have hνq_lt : ∀ k < ν_q, seriesDiscCoeff q d k = 0 :=
    fun k hk => not_not.mp (Nat.find_min hΔq_ne hk)
  have hconst_q : ∀ ρ : WithZero (Multiplicative ℚ), 0 < ρ → ρ < R₀ →
      IsDiskGaussMax v ρ (seriesDiscCoeff q d)
        (valToRat (v (seriesDiscCoeff q d ν_q)) * ρ ^ ν_q) ν_q ν_q :=
    isDiskGaussMax_const_slope_of_singleton v hνq_ne hνq_lt
      (fun ρ hρ_pos hρ_lt => ⟨1, hΔq_le_one ρ hρ_pos hρ_lt⟩)
      (fun ρ hρ_pos hρ_lt => by
        obtain ⟨M_q, a_q, hmax_q, _, _, _⟩ := hsing_Δq ρ hρ_pos hρ_lt
        exact ⟨M_q, a_q, hmax_q⟩)
  -- Pick a sample radius `0 < ρ₀ < R₀` to extract `2 * μ + ν_q = ν` and `v(f μ)^2 * v(Δ_q ν_q) = v(Δ_c ν)`.
  have hsample : ∃ ρ₀ : WithZero (Multiplicative ℚ), 0 < ρ₀ ∧ ρ₀ < R₀ := by
    cases R₀ with
    | zero => exact False.elim (lt_irrefl 0 hR₀_pos)
    | coe r0 =>
      exact ⟨WithZero.coe (Multiplicative.ofAdd (Multiplicative.toAdd r0 - 1)),
        WithZero.zero_lt_coe _,
        WithZero.coe_lt_coe.mpr (by change Multiplicative.toAdd r0 - 1 < Multiplicative.toAdd r0; linarith)⟩
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_lt⟩ := hsample
  obtain ⟨M_q0, a_q0, hmax_q0, hM_eq0, hsum0, _⟩ := hsing_Δq ρ₀ hρ₀_pos hρ₀_lt
  obtain ⟨hMq0_eq, haq0_eq, _⟩ := isDiskGaussMax_unique hmax_q0 (hconst_q ρ₀ hρ₀_pos hρ₀_lt)
  have hsum : 2 * μ + ν_q = ν := by omega
  have hval_prod : v (f μ) ^ 2 * v (seriesDiscCoeff q d ν_q) = v (seriesDiscCoeff c (d + 1) ν) := by
    rw [hMq0_eq] at hM_eq0
    have hpow_split : (valToRat (v (f μ)) * ρ₀ ^ μ) ^ 2 *
        (valToRat (v (seriesDiscCoeff q d ν_q)) * ρ₀ ^ ν_q) =
        (valToRat (v (f μ)) ^ 2 * valToRat (v (seriesDiscCoeff q d ν_q))) * ρ₀ ^ ν := by
      rw [mul_pow, ← pow_mul, mul_comm μ 2, mul_mul_mul_comm, ← pow_add, hsum]
    rw [hpow_split] at hM_eq0
    have hcancel := mul_right_cancel₀ (ne_of_gt (pow_pos hρ₀_pos ν)) hM_eq0
    rw [← map_pow, ← map_mul] at hcancel
    have hle1 := (valToRat_le_iff _ _).mp (le_of_eq hcancel)
    have hle2 := (valToRat_le_iff _ _).mp (le_of_eq hcancel.symm)
    exact le_antisymm hle1 hle2
  have hbd_f2 : valToRat (v (seriesDiscCoeff c (d + 1) ν)) * R₀ ^ ν_q ≤ valToRat (v (f μ)) ^ 2 := by
    have hpow0 : valToRat (v (f μ)) ^ 2 = valToRat (v (f μ)) ^ 2 * R₀ ^ 0 := by simp
    rw [hpow0]
    refine le_at_radius_of_forall_lt hR₀_pos fun ρ hρ_pos hρ_lt => ?_
    rw [pow_zero, mul_one]
    have h1 : valToRat (v (seriesDiscCoeff c (d + 1) ν)) * ρ ^ ν_q =
        valToRat (v (f μ)) ^ 2 * (valToRat (v (seriesDiscCoeff q d ν_q)) * ρ ^ ν_q) := by
      rw [← hval_prod, map_mul, map_pow, mul_assoc]
    rw [h1]
    calc valToRat (v (f μ)) ^ 2 * (valToRat (v (seriesDiscCoeff q d ν_q)) * ρ ^ ν_q)
        ≤ valToRat (v (f μ)) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (hΔq_le_one ρ hρ_pos hρ_lt ν_q) zero_le
      _ = valToRat (v (f μ)) ^ 2 := mul_one _
  exact ⟨μ, ν_q, hsum, hfμ, hf_lt, hconst_f, hνq_ne, hνq_lt, hconst_q, hval_prod, hbd_f2⟩

end DeflationDiskGauss

/-! ### 3. General-Degree `2 * μ ≤ ν` and `ν ≤ 1` Derivative Non-Vanishing -/

section UnconditionalDerivOrder

open IsDedekindDomain NumberField

/-- **Factor-of-2 Derivative Order Bound (`2 * μ ≤ ν`, All `d ≥ 1`, All Places)**:
for every number field `K`, every finite place `v`, every monic `v`-integral series `c` of degree
`d + 1` with `IsUnitLeading (v.valuation K) (seriesDiscCoeff c (d + 1)) ν`, and every formal root
`y`, there exists `μ` with `2 * μ ≤ ν` such that `seriesDerivEval c y (d + 1) μ ≠ 0` and
`∀ k < μ, seriesDerivEval c y (d + 1) k = 0`. -/
theorem series_deriv_ord_two_mul_le_nu_unconditional
    {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {d ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hc_mon : IsMonicSeries c (d + 1))
    (hc_val : ∀ j k, v.valuation K (c j k) ≤ 1)
    (hΔ_ul : IsUnitLeading (v.valuation K) (seriesDiscCoeff c (d + 1)) ν)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M (d + 1)).eval (seqTrunc y M)) :
    ∃ μ : ℕ, 2 * μ ≤ ν ∧
      seriesDerivEval c y (d + 1) μ ≠ 0 ∧
      (∀ k < μ, seriesDerivEval c y (d + 1) k = 0) := by
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_le, B, hB⟩ :=
    series_pos_radius_diskBounded v (by omega) hc_mon hc_val hΔ_ul.1 hΔ_ul.2.1 hroot
  have hopen : ∀ ρ : WithZero (Multiplicative ℚ), 0 < ρ → ρ < ρ₀ →
      IsDiskBounded (v.valuation K) ρ y :=
    fun ρ _ hρ_lt => ⟨B, fun k => le_trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left' (le_of_lt hρ_lt) k) zero_le) (hB k)⟩
  obtain ⟨μ, ν_q, hsum, hfμ, hf_lt, _, _, _, _, _, _⟩ :=
    seriesDeflateRoot_diskGaussMax_of_open_disk (v.valuation K) hρ₀_pos hρ₀_le
      hc_mon hc_val hΔ_ul hroot hopen
  exact ⟨μ, by omega, hfμ, hf_lt⟩

/-- **`ν ≤ 1` Non-Vanishing of `G_Y(0, y(0))` (All `d ≥ 1`, All Places)**:
whenever `ν ≤ 1`, every formal root `y` of a monic `v`-integral unit-leading-discriminant series
`c` of degree `d + 1` satisfies `seriesDerivEval c y (d + 1) 0 ≠ 0`. -/
theorem series_deriv_const_ne_zero_of_nu_le_one
    {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {d ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hν : ν ≤ 1)
    (hc_mon : IsMonicSeries c (d + 1))
    (hc_val : ∀ j k, v.valuation K (c j k) ≤ 1)
    (hΔ_ul : IsUnitLeading (v.valuation K) (seriesDiscCoeff c (d + 1)) ν)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M (d + 1)).eval (seqTrunc y M)) :
    seriesDerivEval c y (d + 1) 0 ≠ 0 := by
  obtain ⟨μ, h2μ, hfμ, _⟩ :=
    series_deriv_ord_two_mul_le_nu_unconditional v hc_mon hc_val hΔ_ul hroot
  have hμ0 : μ = 0 := by omega
  rwa [hμ0] at hfμ

end UnconditionalDerivOrder

end Smale5
