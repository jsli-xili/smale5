import Smale5.Local.UnitDiscriminantReduction
import Smale5.Local.LocalHenselFactor

/-! # Gauss's lemma for bounded power series

The coefficient bounds for products and factors preserve the unit-discriminant condition
under Hensel splitting.
-/

namespace Smale5

open Polynomial

/-! ### 1. Cauchy Product of Formal Power Series -/

section CauchyProduct

variable {R : Type*} [CommRing R]

/-- Cauchy product `(f * g)_n = ∑_{i=0}^n f_i * g_{n-i}` of two formal power series `ℕ → R`. -/
def cauchyMul (f g : ℕ → R) : ℕ → R :=
  fun n => ∑ i ∈ Finset.range (n + 1), f i * g (n - i)

lemma cauchyMul_zero (f g : ℕ → R) : cauchyMul f g 0 = f 0 * g 0 := by
  simp [cauchyMul]

lemma cauchyMul_comm (f g : ℕ → R) : cauchyMul f g = cauchyMul g f := by
  funext n
  unfold cauchyMul
  rw [← Finset.sum_range_reflect (fun i => f i * g (n - i)) (n + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : n + 1 - 1 - i = n - i := by omega
  have h2 : n - (n - i) = i := by omega
  rw [h1, h2, mul_comm]

lemma coeff_mul_seqTrunc_eq (f g : ℕ → R) {M n : ℕ} (hn : n < M) :
    (seqTrunc f M * seqTrunc g M).coeff n = cauchyMul f g n := by
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (seqTrunc f M).coeff i * (seqTrunc g M).coeff j) n]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [seqTrunc_coeff, seqTrunc_coeff, ite_eq_left (by omega : i < M),
    ite_eq_left (by omega : n - i < M)]

lemma cauchyMul_assoc (f g h : ℕ → R) :
    cauchyMul (cauchyMul f g) h = cauchyMul f (cauchyMul g h) := by
  funext n
  have h1 : (seqTrunc f (n + 1) * seqTrunc g (n + 1) * seqTrunc h (n + 1)).coeff n =
      cauchyMul (cauchyMul f g) h n := by
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => (seqTrunc f (n + 1) * seqTrunc g (n + 1)).coeff i * (seqTrunc h (n + 1)).coeff j) n]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [coeff_mul_seqTrunc_eq f g (by omega : i < n + 1),
      seqTrunc_coeff, ite_eq_left (by omega : n - i < n + 1)]
  have h2 : (seqTrunc f (n + 1) * (seqTrunc g (n + 1) * seqTrunc h (n + 1))).coeff n =
      cauchyMul f (cauchyMul g h) n := by
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => (seqTrunc f (n + 1)).coeff i * (seqTrunc g (n + 1) * seqTrunc h (n + 1)).coeff j) n]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [coeff_mul_seqTrunc_eq g h (by omega : n - i < n + 1),
      seqTrunc_coeff, ite_eq_left (by omega : i < n + 1)]
  rw [← h1, ← h2, mul_assoc]

lemma cauchyMul_coeff_shift (f g : ℕ → R) {a b : ℕ}
    (hf : ∀ k < a, f k = 0) (hg : ∀ k < b, g k = 0) (k : ℕ) :
    cauchyMul f g (a + b + k) = cauchyMul (fun i => f (a + i)) (fun j => g (b + j)) k := by
  unfold cauchyMul
  have hlen : a + b + k + 1 = a + (k + 1) + b := by omega
  rw [hlen, Finset.sum_range_add, Finset.sum_range_add]
  have hleft : ∑ i ∈ Finset.range a, f i * g (a + b + k - i) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hf i (Finset.mem_range.mp hi), zero_mul]
  have hright : ∑ i ∈ Finset.range b,
      f (a + (k + 1) + i) * g (a + b + k - (a + (k + 1) + i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have hi_lt : i < b := Finset.mem_range.mp hi
      rw [hg (a + b + k - (a + (k + 1) + i)) (by omega), mul_zero]
  rw [hleft, zero_add, hright, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_lt : i < k + 1 := Finset.mem_range.mp hi
  rw [show a + b + k - (a + i) = b + (k - i) by omega]

lemma cauchyMul_eq_zero_of_lt (f g : ℕ → R) {a b n : ℕ}
    (hf : ∀ k < a, f k = 0) (hg : ∀ k < b, g k = 0) (hn : n < a + b) :
    cauchyMul f g n = 0 := by
  unfold cauchyMul
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  by_cases h1 : i < a
  · rw [hf i h1, zero_mul]
  · rw [hg (n - i) (by omega), mul_zero]

end CauchyProduct

/-! ### 2. Bounded Power Series Gauss's Lemma (Discrete Valuation) -/

section BoundedSeriesGauss

variable {K : Type*} [Field K]

private lemma val_finset_sum_le_const {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {ι : Type*} (s : Finset ι) (f : ι → K) (M : Γ₀)
    (hf : ∀ i ∈ s, v (f i) ≤ M) :
    v (∑ i ∈ s, f i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (v.map_add _ _)
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- A formal power series `f : ℕ → K` is `ρ`-bounded if `v(f k) * ρ^k` has a uniform upper bound. -/
def IsBoundedSeries (v : Valuation K (WithZero (Multiplicative ℤ)))
    (ρ : WithZero (Multiplicative ℤ)) (f : ℕ → K) : Prop :=
  ∃ B : WithZero (Multiplicative ℤ), ∀ k : ℕ, v (f k) * ρ ^ k ≤ B

/-- **Attained Maximum for Discrete Bounded Power Series**:
For a discrete valuation `v : Valuation K (WithZero (Multiplicative ℤ))`, a nonzero radius `ρ`,
and a nonzero `ρ`-bounded series `f : ℕ → K`, there exist a maximum `M > 0` and a least index
`i₀ : ℕ` where `v(f i₀) * ρ^i₀ = M`. -/
theorem exists_max_val_index_of_bounded
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {ρ : WithZero (Multiplicative ℤ)} (hρ : ρ ≠ 0)
    {f : ℕ → K} (hf_ne : ∃ k, f k ≠ 0) (hbdd : IsBoundedSeries v ρ f) :
    ∃ (M : WithZero (Multiplicative ℤ)) (i₀ : ℕ),
      M ≠ 0 ∧
      v (f i₀) * ρ ^ i₀ = M ∧
      (∀ k, v (f k) * ρ ^ k ≤ M) ∧
      (∀ k < i₀, v (f k) * ρ ^ k < M) := by
  classical
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨k₀, hk₀⟩ := hf_ne
  have hk₀_ne : v (f k₀) * ρ ^ k₀ ≠ 0 :=
    mul_ne_zero ((v.ne_zero_iff).mpr hk₀) (pow_ne_zero k₀ hρ)
  have hB_ne : B ≠ 0 := by
    intro h0
    rw [h0] at hB
    exact hk₀_ne (le_antisymm (hB k₀) zero_le)
  cases hB_eq : B with
  | zero => exact False.elim (hB_ne hB_eq)
  | coe bB =>
    let zB : ℤ := Multiplicative.toAdd bB
    have hP_nonempty : ∃ n : ℕ, ∃ k : ℕ,
        v (f k) * ρ ^ k = WithZero.coe (Multiplicative.ofAdd (zB - (n : ℤ))) := by
      cases hk0_eq : v (f k₀) * ρ ^ k₀ with
      | zero => exact False.elim (hk₀_ne hk0_eq)
      | coe a₀ =>
        let z₀ : ℤ := Multiplicative.toAdd a₀
        have hle : z₀ ≤ zB := by
          have h1 := hB k₀
          rw [hk0_eq, hB_eq] at h1
          exact WithZero.coe_le_coe.mp h1
        refine ⟨(zB - z₀).toNat, k₀, ?_⟩
        rw [hk0_eq]
        congr 1
        have hsub : zB - ((zB - z₀).toNat : ℤ) = z₀ := by omega
        rw [hsub]
        simp [z₀]
    let n_min := Nat.find hP_nonempty
    have hn_spec : ∃ k : ℕ,
        v (f k) * ρ ^ k = WithZero.coe (Multiplicative.ofAdd (zB - (n_min : ℤ))) :=
      Nat.find_spec hP_nonempty
    let M : WithZero (Multiplicative ℤ) :=
      WithZero.coe (Multiplicative.ofAdd (zB - (n_min : ℤ)))
    let i₀ := Nat.find hn_spec
    have hi₀_eq : v (f i₀) * ρ ^ i₀ = M := Nat.find_spec hn_spec
    have hle_M : ∀ k, v (f k) * ρ ^ k ≤ M := by
      intro k
      cases hk_eq : v (f k) * ρ ^ k with
      | zero => exact zero_le
      | coe ak =>
        let zk : ℤ := Multiplicative.toAdd ak
        have hzk_le : zk ≤ zB := by
          have h1 := hB k
          rw [hk_eq, hB_eq] at h1
          exact WithZero.coe_le_coe.mp h1
        let nk : ℕ := (zB - zk).toNat
        have hnk_spec : ∃ j : ℕ,
            v (f j) * ρ ^ j = WithZero.coe (Multiplicative.ofAdd (zB - (nk : ℤ))) := by
          refine ⟨k, ?_⟩
          rw [hk_eq]
          congr 1
          have hsub : zB - (nk : ℤ) = zk := by omega
          rw [hsub]
          simp [zk]
        have hmin_le : n_min ≤ nk := Nat.find_min' hP_nonempty hnk_spec
        have hzk_le_M : zk ≤ zB - (n_min : ℤ) := by omega
        change WithZero.coe ak ≤ WithZero.coe (Multiplicative.ofAdd (zB - (n_min : ℤ)))
        exact WithZero.coe_le_coe.mpr hzk_le_M
    have hlt_M : ∀ k < i₀, v (f k) * ρ ^ k < M := by
      intro k hk
      refine lt_of_le_of_ne (hle_M k) ?_
      intro heq
      exact Nat.find_min hn_spec hk heq
    exact ⟨M, i₀, WithZero.coe_ne_zero, hi₀_eq, hle_M, hlt_M⟩

/-- **Bounded Power Series Gauss's Lemma**:
If `P, Q : ℕ → K` have maxima `M_P, M_Q` at radius `ρ ≠ 0` attained at least indices `i₀, j₀`,
then `cauchyMul P Q` has maximum `M_P * M_Q` attained at index `i₀ + j₀`. -/
theorem bounded_series_gauss_mul
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {ρ M_P M_Q : Γ₀} (hρ : ρ ≠ 0) (hMP : M_P ≠ 0) (hMQ : M_Q ≠ 0)
    {P Q : ℕ → K} {i₀ j₀ : ℕ}
    (hP_eq : v (P i₀) * ρ ^ i₀ = M_P) (hP_le : ∀ k, v (P k) * ρ ^ k ≤ M_P)
    (hP_lt : ∀ k < i₀, v (P k) * ρ ^ k < M_P)
    (hQ_eq : v (Q j₀) * ρ ^ j₀ = M_Q) (hQ_le : ∀ k, v (Q k) * ρ ^ k ≤ M_Q)
    (hQ_lt : ∀ k < j₀, v (Q k) * ρ ^ k < M_Q) :
    v (cauchyMul P Q (i₀ + j₀)) * ρ ^ (i₀ + j₀) = M_P * M_Q ∧
    (∀ k, v (cauchyMul P Q k) * ρ ^ k ≤ M_P * M_Q) := by
  have hMP_pos : (0 : Γ₀) < M_P := lt_of_le_of_ne zero_le hMP.symm
  have hMQ_pos : (0 : Γ₀) < M_Q := lt_of_le_of_ne zero_le hMQ.symm
  have hterm_le : ∀ (k i : ℕ), i ≤ k → v (P i * Q (k - i)) * ρ ^ k ≤ M_P * M_Q := by
    intro k i hik
    have hsplit : ρ ^ k = ρ ^ i * ρ ^ (k - i) := by
      rw [← pow_add, Nat.add_sub_of_le hik]
    rw [map_mul, hsplit]
    calc v (P i) * v (Q (k - i)) * (ρ ^ i * ρ ^ (k - i))
        = (v (P i) * ρ ^ i) * (v (Q (k - i)) * ρ ^ (k - i)) := by
            rw [mul_assoc, mul_left_comm (v (Q (k - i))), ← mul_assoc]
      _ ≤ M_P * M_Q := mul_le_mul' (hP_le i) (hQ_le (k - i))
  have hbound : ∀ k, v (cauchyMul P Q k) * ρ ^ k ≤ M_P * M_Q := by
    intro k
    unfold cauchyMul
    have hρk_ne : ρ ^ k ≠ 0 := pow_ne_zero k hρ
    have hsum_le : v (∑ i ∈ Finset.range (k + 1), P i * Q (k - i)) ≤
        (M_P * M_Q) * (ρ ^ k)⁻¹ := by
      refine val_finset_sum_le_const v _ _ _ fun i hi => ?_
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 := mul_le_mul_of_nonneg_right (hterm_le k i hi_le) (zero_le : (0 : Γ₀) ≤ (ρ ^ k)⁻¹)
      rwa [mul_assoc, mul_inv_cancel₀ hρk_ne, mul_one] at h1
    have h2 := mul_le_mul_of_nonneg_right hsum_le (zero_le : (0 : Γ₀) ≤ ρ ^ k)
    rwa [mul_assoc, inv_mul_cancel₀ hρk_ne, mul_one] at h2
  refine ⟨?_, hbound⟩
  unfold cauchyMul
  have hdiag_eq : v (P i₀ * Q (i₀ + j₀ - i₀)) * ρ ^ (i₀ + j₀) = M_P * M_Q := by
    rw [Nat.add_sub_cancel_left, map_mul, pow_add]
    calc v (P i₀) * v (Q j₀) * (ρ ^ i₀ * ρ ^ j₀)
        = (v (P i₀) * ρ ^ i₀) * (v (Q j₀) * ρ ^ j₀) := by
            rw [mul_assoc, mul_left_comm (v (Q j₀)), ← mul_assoc]
      _ = M_P * M_Q := by rw [hP_eq, hQ_eq]
  have hstrict : ∀ i ∈ Finset.range (i₀ + j₀ + 1), i ≠ i₀ →
      v (P i * Q (i₀ + j₀ - i)) < v (P i₀ * Q (i₀ + j₀ - i₀)) := by
    intro i hi hne
    have hi_le : i ≤ i₀ + j₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hlt_mul : v (P i * Q (i₀ + j₀ - i)) * ρ ^ (i₀ + j₀) <
        v (P i₀ * Q (i₀ + j₀ - i₀)) * ρ ^ (i₀ + j₀) := by
      rw [hdiag_eq, map_mul]
      have hsplit : ρ ^ (i₀ + j₀) = ρ ^ i * ρ ^ (i₀ + j₀ - i) := by
        rw [← pow_add, Nat.add_sub_of_le hi_le]
      rw [hsplit]
      have hrearr : v (P i) * v (Q (i₀ + j₀ - i)) * (ρ ^ i * ρ ^ (i₀ + j₀ - i)) =
          (v (P i) * ρ ^ i) * (v (Q (i₀ + j₀ - i)) * ρ ^ (i₀ + j₀ - i)) := by
        rw [mul_assoc, mul_left_comm (v (Q (i₀ + j₀ - i))), ← mul_assoc]
      rw [hrearr]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact mul_lt_mul_of_lt_of_le_of_pos (hP_lt i hlt) (hQ_le (i₀ + j₀ - i)) hMQ_pos
      · exact mul_lt_mul_of_le_of_lt_of_pos (hP_le i) (hQ_lt (i₀ + j₀ - i) (by omega)) hMP_pos
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (mul_le_mul_of_nonneg_right hge zero_le) hlt_mul
  have hval_eq := val_finsetSum_eq_of_strict_max v (Finset.range (i₀ + j₀ + 1))
    (fun i => P i * Q (i₀ + j₀ - i)) (Finset.mem_range.mpr (by omega)) hstrict
  rw [hval_eq, hdiag_eq]

/-- **Unit-Factor Stability for Bounded Power Series**:
If `P, Q : ℕ → K` are bounded at `ρ = 1` with `P 0 = 1`, `Q 0 = 1`, and
`∀ k, v (cauchyMul P Q k) ≤ 1`, then `∀ k, v (P k) ≤ 1` and `∀ k, v (Q k) ≤ 1`. -/
theorem unit_series_factor_of_mul
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {P Q : ℕ → K}
    (hP_bdd : IsBoundedSeries v 1 P) (hQ_bdd : IsBoundedSeries v 1 Q)
    (hP0 : P 0 = 1) (hQ0 : Q 0 = 1)
    (hmul : ∀ k, v (cauchyMul P Q k) ≤ 1) :
    (∀ k, v (P k) ≤ 1) ∧ (∀ k, v (Q k) ≤ 1) := by
  obtain ⟨M_P, i₀, hMP_ne, hP_eq, hP_le, hP_lt⟩ :=
    exists_max_val_index_of_bounded v one_ne_zero ⟨0, by rw [hP0]; exact one_ne_zero⟩ hP_bdd
  obtain ⟨M_Q, j₀, hMQ_ne, hQ_eq, hQ_le, hQ_lt⟩ :=
    exists_max_val_index_of_bounded v one_ne_zero ⟨0, by rw [hQ0]; exact one_ne_zero⟩ hQ_bdd
  have h1_le_MP : 1 ≤ M_P := by
    have h0 := hP_le 0
    rwa [hP0, map_one, pow_zero, mul_one] at h0
  have h1_le_MQ : 1 ≤ M_Q := by
    have h0 := hQ_le 0
    rwa [hQ0, map_one, pow_zero, mul_one] at h0
  obtain ⟨hgauss, _⟩ := bounded_series_gauss_mul v one_ne_zero hMP_ne hMQ_ne
    hP_eq hP_le hP_lt hQ_eq hQ_le hQ_lt
  rw [one_pow, mul_one] at hgauss
  have hprod_le : M_P * M_Q ≤ 1 := by
    rw [← hgauss]
    exact hmul (i₀ + j₀)
  have hMP_le : M_P ≤ 1 := by
    calc M_P = M_P * 1 := (mul_one M_P).symm
      _ ≤ M_P * M_Q := mul_le_mul_of_nonneg_left h1_le_MQ zero_le
      _ ≤ 1 := hprod_le
  have hMQ_le : M_Q ≤ 1 := by
    calc M_Q = 1 * M_Q := (one_mul M_Q).symm
      _ ≤ M_P * M_Q := mul_le_mul_of_nonneg_right h1_le_MP zero_le
      _ ≤ 1 := hprod_le
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have hk := hP_le k
    rw [one_pow, mul_one] at hk
    exact le_trans hk hMP_le
  · have hk := hQ_le k
    rw [one_pow, mul_one] at hk
    exact le_trans hk hMQ_le

end BoundedSeriesGauss

/-! ### 3. Unit-Discriminant Preservation under Series Factorization -/

section UnitDiscSeriesProduct

variable {K : Type*} [Field K]

private lemma series_order_of_cauchyMul_ne_zero
    {f g : ℕ → K} {ν : ℕ}
    (h_ne : cauchyMul f g ν ≠ 0) :
    (∃ k, f k ≠ 0) ∧ (∃ k, g k ≠ 0) := by
  constructor
  · by_contra hall
    push Not at hall
    apply h_ne
    unfold cauchyMul
    exact Finset.sum_eq_zero fun i _ => by rw [hall i, zero_mul]
  · by_contra hall
    push Not at hall
    apply h_ne
    unfold cauchyMul
    exact Finset.sum_eq_zero fun i _ => by rw [hall (ν - i), mul_zero]

/-- **Unit-Discriminant Preservation under Integral Series Factorization**:
If `v`-integral series `Δ_F, Δ_H : ℕ → K` satisfy `cauchyMul Δ_F Δ_H = Δ_G`, where `Δ_G` has
`T`-order `ν` and satisfies the unit-discriminant condition `∀ k, v (Δ_G k) ≤ v (Δ_G ν)`, then
`Δ_F` and `Δ_H` have exact orders `ν_F, ν_H` with `ν_F + ν_H = ν`, and both inherit the
unit-discriminant condition: `∀ k, v (Δ_F k) ≤ v (Δ_F ν_F)` and `∀ k, v (Δ_H k) ≤ v (Δ_H ν_H)`. -/
theorem unitDisc_preserved_by_two_series_product
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {Δ_F Δ_H Δ_G : ℕ → K} {ν : ℕ}
    (hF_int : ∀ k, v (Δ_F k) ≤ 1) (hH_int : ∀ k, v (Δ_H k) ≤ 1)
    (hmul : cauchyMul Δ_F Δ_H = Δ_G)
    (hG_ne : Δ_G ν ≠ 0) (hG_lt : ∀ k < ν, Δ_G k = 0)
    (hG_unit : ∀ k, v (Δ_G k) ≤ v (Δ_G ν)) :
    ∃ ν_F ν_H : ℕ,
      ν_F + ν_H = ν ∧
      Δ_F ν_F ≠ 0 ∧ (∀ k < ν_F, Δ_F k = 0) ∧
      Δ_H ν_H ≠ 0 ∧ (∀ k < ν_H, Δ_H k = 0) ∧
      (∀ k, v (Δ_F k) ≤ v (Δ_F ν_F)) ∧
      (∀ k, v (Δ_H k) ≤ v (Δ_H ν_H)) := by
  classical
  obtain ⟨hF_ex, hH_ex⟩ := series_order_of_cauchyMul_ne_zero (by rw [hmul]; exact hG_ne)
  let ν_F := Nat.find hF_ex
  let ν_H := Nat.find hH_ex
  have hF_ne : Δ_F ν_F ≠ 0 := Nat.find_spec hF_ex
  have hH_ne : Δ_H ν_H ≠ 0 := Nat.find_spec hH_ex
  have hF_lt : ∀ k < ν_F, Δ_F k = 0 := fun k hk => by
    by_contra hne; exact Nat.find_min hF_ex hk hne
  have hH_lt : ∀ k < ν_H, Δ_H k = 0 := fun k hk => by
    by_contra hne; exact Nat.find_min hH_ex hk hne
  have hsum_eq : ν_F + ν_H = ν := by
    rcases lt_trichotomy (ν_F + ν_H) ν with hlt | heq | hgt
    · have h0 := hG_lt (ν_F + ν_H) hlt
      rw [← hmul, show ν_F + ν_H = ν_F + ν_H + 0 by omega,
        cauchyMul_coeff_shift Δ_F Δ_H hF_lt hH_lt 0, cauchyMul_zero, add_zero, add_zero] at h0
      exact False.elim (mul_ne_zero hF_ne hH_ne h0)
    · exact heq
    · have h0 : Δ_G ν = 0 := by
        rw [← hmul]
        exact cauchyMul_eq_zero_of_lt Δ_F Δ_H hF_lt hH_lt hgt
      exact False.elim (hG_ne h0)
  have hlead_eq : Δ_G ν = Δ_F ν_F * Δ_H ν_H := by
    rw [← hmul, ← hsum_eq, show ν_F + ν_H = ν_F + ν_H + 0 by omega,
      cauchyMul_coeff_shift Δ_F Δ_H hF_lt hH_lt 0, cauchyMul_zero, add_zero, add_zero]
  let P : ℕ → K := fun k => (Δ_F ν_F)⁻¹ * Δ_F (ν_F + k)
  let Q : ℕ → K := fun k => (Δ_H ν_H)⁻¹ * Δ_H (ν_H + k)
  have hP0 : P 0 = 1 := by simp [P, inv_mul_cancel₀ hF_ne]
  have hQ0 : Q 0 = 1 := by simp [Q, inv_mul_cancel₀ hH_ne]
  have hP_bdd : IsBoundedSeries v 1 P := by
    refine ⟨(v (Δ_F ν_F))⁻¹, fun k => ?_⟩
    rw [one_pow, mul_one]
    simp only [P, map_mul, map_inv₀]
    calc (v (Δ_F ν_F))⁻¹ * v (Δ_F (ν_F + k))
        ≤ (v (Δ_F ν_F))⁻¹ * 1 := mul_le_mul_of_nonneg_left (hF_int _) zero_le
      _ = (v (Δ_F ν_F))⁻¹ := mul_one _
  have hQ_bdd : IsBoundedSeries v 1 Q := by
    refine ⟨(v (Δ_H ν_H))⁻¹, fun k => ?_⟩
    rw [one_pow, mul_one]
    simp only [Q, map_mul, map_inv₀]
    calc (v (Δ_H ν_H))⁻¹ * v (Δ_H (ν_H + k))
        ≤ (v (Δ_H ν_H))⁻¹ * 1 := mul_le_mul_of_nonneg_left (hH_int _) zero_le
      _ = (v (Δ_H ν_H))⁻¹ := mul_one _
  have hPQ_le : ∀ k, v (cauchyMul P Q k) ≤ 1 := by
    intro k
    have hprod : cauchyMul P Q k = (Δ_G ν)⁻¹ * Δ_G (ν + k) := by
      rw [hlead_eq, mul_inv]
      have hshift : Δ_G (ν + k) =
          cauchyMul (fun i => Δ_F (ν_F + i)) (fun j => Δ_H (ν_H + j)) k := by
        rw [← hmul, ← hsum_eq]
        exact cauchyMul_coeff_shift Δ_F Δ_H hF_lt hH_lt k
      rw [hshift]
      unfold cauchyMul
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [P, Q]; ring
    rw [hprod, map_mul, map_inv₀]
    have hν_ne : v (Δ_G ν) ≠ 0 := (v.ne_zero_iff).mpr hG_ne
    have h1 := mul_le_mul_of_nonneg_left (hG_unit (ν + k)) (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ (v (Δ_G ν))⁻¹)
    rwa [inv_mul_cancel₀ hν_ne] at h1
  obtain ⟨hP_le, hQ_le⟩ := unit_series_factor_of_mul v hP_bdd hQ_bdd hP0 hQ0 hPQ_le
  have hF_unit : ∀ k, v (Δ_F k) ≤ v (Δ_F ν_F) := by
    intro k
    by_cases hk : k < ν_F
    · rw [hF_lt k hk, map_zero]; exact zero_le
    · have hk_eq : k = ν_F + (k - ν_F) := by omega
      have h1 := hP_le (k - ν_F)
      simp only [P, map_mul, map_inv₀] at h1
      have hne : v (Δ_F ν_F) ≠ 0 := (v.ne_zero_iff).mpr hF_ne
      have h2 := mul_le_mul_of_nonneg_left h1 (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ v (Δ_F ν_F))
      rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, ← hk_eq] at h2
  have hH_unit : ∀ k, v (Δ_H k) ≤ v (Δ_H ν_H) := by
    intro k
    by_cases hk : k < ν_H
    · rw [hH_lt k hk, map_zero]; exact zero_le
    · have hk_eq : k = ν_H + (k - ν_H) := by omega
      have h1 := hQ_le (k - ν_H)
      simp only [Q, map_mul, map_inv₀] at h1
      have hne : v (Δ_H ν_H) ≠ 0 := (v.ne_zero_iff).mpr hH_ne
      have h2 := mul_le_mul_of_nonneg_left h1 (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ v (Δ_H ν_H))
      rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, ← hk_eq] at h2
  exact ⟨ν_F, ν_H, hsum_eq, hF_ne, hF_lt, hH_ne, hH_lt, hF_unit, hH_unit⟩

/-- **Unit-Discriminant Preservation under Coprime Hensel Discriminant Identity**:
If `v`-integral series `Δ_F, Δ_H, S : ℕ → K` satisfy `v (S 0) = 1` and
`cauchyMul (cauchyMul Δ_F Δ_H) (cauchyMul S S) = Δ_G`, where `Δ_G` satisfies the
unit-discriminant condition at `ν`, then `Δ_F` and `Δ_H` inherit exact orders `ν_F + ν_H = ν`
and the unit-discriminant condition. -/
theorem unitDisc_preserved_by_series_product
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {Δ_F Δ_H S Δ_G : ℕ → K} {ν : ℕ}
    (hF_int : ∀ k, v (Δ_F k) ≤ 1) (hH_int : ∀ k, v (Δ_H k) ≤ 1)
    (hS_int : ∀ k, v (S k) ≤ 1) (hS0 : v (S 0) = 1)
    (hmul : cauchyMul (cauchyMul Δ_F Δ_H) (cauchyMul S S) = Δ_G)
    (hG_ne : Δ_G ν ≠ 0) (hG_lt : ∀ k < ν, Δ_G k = 0)
    (hG_unit : ∀ k, v (Δ_G k) ≤ v (Δ_G ν)) :
    ∃ ν_F ν_H : ℕ,
      ν_F + ν_H = ν ∧
      Δ_F ν_F ≠ 0 ∧ (∀ k < ν_F, Δ_F k = 0) ∧
      Δ_H ν_H ≠ 0 ∧ (∀ k < ν_H, Δ_H k = 0) ∧
      (∀ k, v (Δ_F k) ≤ v (Δ_F ν_F)) ∧
      (∀ k, v (Δ_H k) ≤ v (Δ_H ν_H)) := by
  have hFH_int : ∀ k, v (cauchyMul Δ_F Δ_H k) ≤ 1 := by
    intro k
    unfold cauchyMul
    refine val_finset_sum_le v _ _ fun i _ => ?_
    rw [map_mul]
    calc v (Δ_F i) * v (Δ_H (k - i)) ≤ 1 * 1 := mul_le_mul' (hF_int i) (hH_int (k - i))
      _ = 1 := mul_one 1
  have hSS_int : ∀ k, v (cauchyMul S S k) ≤ 1 := by
    intro k
    unfold cauchyMul
    refine val_finset_sum_le v _ _ fun i _ => ?_
    rw [map_mul]
    calc v (S i) * v (S (k - i)) ≤ 1 * 1 := mul_le_mul' (hS_int i) (hS_int (k - i))
      _ = 1 := mul_one 1
  obtain ⟨ν_FH, ν_SS, hsum1, hFH_ne, hFH_lt, hSS_ne, hSS_lt, hFH_unit, _⟩ :=
    unitDisc_preserved_by_two_series_product v hFH_int hSS_int hmul hG_ne hG_lt hG_unit
  have hSS0_ne : cauchyMul S S 0 ≠ 0 := by
    rw [cauchyMul_zero]
    have h0 : S 0 ≠ 0 := (v.ne_zero_iff).mp (by rw [hS0]; exact one_ne_zero)
    exact mul_ne_zero h0 h0
  have hνSS : ν_SS = 0 := by
    by_contra hne
    exact hSS0_ne (hSS_lt 0 (Nat.pos_of_ne_zero hne))
  have hνFH : ν_FH = ν := by omega
  rw [hνFH] at hFH_ne hFH_lt hFH_unit
  exact unitDisc_preserved_by_two_series_product v hF_int hH_int rfl hFH_ne hFH_lt hFH_unit

end UnitDiscSeriesProduct

/-! ### 4. Uniqueness of Mod-`X^M` Hensel Lifts -/

section HenselUniqueness

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- **Uniqueness of Mod-`X^M` Coprime Hensel Lifts**:
If `F₁, H₁` and `F₂, H₂` are two monic lifts of coprime `F₀, H₀` (`v(Res(F₀, H₀)) = 1`)
satisfying `F₁ * H₁ ≡ F₂ * H₂ (mod X^M)`, then `F₁ ≡ F₂ (mod X^M)` and `H₁ ≡ H₂ (mod X^M)`. -/
theorem hensel_lift_unique_mod_X_pow (v : Valuation K Γ₀)
    {F₀ H₀ : Polynomial K} {F₁ H₁ F₂ H₂ : Polynomial (Polynomial K)} {m n M : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF₀d : F₀.natDegree = m) (hH₀d : H₀.natDegree = n)
    (hF₀v : ∀ j, v (F₀.coeff j) ≤ 1) (hH₀v : ∀ j, v (H₀.coeff j) ≤ 1)
    (hres : v (F₀.resultant H₀ m n) = 1)
    (hF₁m : F₁.Monic) (hF₁d : F₁.natDegree = m) (hF₁0 : F₁.map (Polynomial.evalRingHom 0) = F₀)
    (hH₁m : H₁.Monic) (hH₁d : H₁.natDegree = n)
    (hF₂m : F₂.Monic) (hF₂d : F₂.natDegree = m)
    (hH₂m : H₂.Monic) (hH₂d : H₂.natDegree = n) (hH₂0 : H₂.map (Polynomial.evalRingHom 0) = H₀)
    (hcongr : ∀ j, (Polynomial.X : Polynomial K) ^ M ∣ (F₁ * H₁).coeff j - (F₂ * H₂).coeff j) :
    (∀ j, (Polynomial.X : Polynomial K) ^ M ∣ F₁.coeff j - F₂.coeff j) ∧
    (∀ j, (Polynomial.X : Polynomial K) ^ M ∣ H₁.coeff j - H₂.coeff j) := by
  induction M with
  | zero =>
    simp
  | succ k ih =>
    have hcongr_k : ∀ j, (Polynomial.X : Polynomial K) ^ k ∣ (F₁ * H₁).coeff j - (F₂ * H₂).coeff j :=
      fun j => dvd_trans (pow_dvd_pow Polynomial.X (Nat.le_succ k)) (hcongr j)
    obtain ⟨hFk, hHk⟩ := ih hcongr_k
    have hcoeff_F : ∀ j < k, ∀ r, (F₁.coeff r - F₂.coeff r).coeff j = 0 :=
      fun j hj r => (Polynomial.X_pow_dvd_iff.mp (hFk r)) j hj
    have hcoeff_H : ∀ j < k, ∀ r, (H₁.coeff r - H₂.coeff r).coeff j = 0 :=
      fun j hj r => (Polynomial.X_pow_dvd_iff.mp (hHk r)) j hj
    let δF : Polynomial K := ∑ r ∈ Finset.range m, Polynomial.monomial r ((F₁.coeff r - F₂.coeff r).coeff k)
    let δH : Polynomial K := ∑ r ∈ Finset.range n, Polynomial.monomial r ((H₁.coeff r - H₂.coeff r).coeff k)
    have hδF_coeff : ∀ r, δF.coeff r = (F₁.coeff r - F₂.coeff r).coeff k := by
      intro r
      simp only [δF, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hr : r < m
      · rw [Finset.sum_eq_single r]
        · simp
        · intro i _ hi; simp [hi]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hr))
      · rw [Finset.sum_eq_zero]
        · symm
          have h1 : F₁.coeff r = F₂.coeff r := by
            by_cases hreq : r = m
            · rw [hreq]
              have h1m : F₁.coeff m = 1 := by rw [← hF₁d, ← Polynomial.leadingCoeff, hF₁m.leadingCoeff]
              have h2m : F₂.coeff m = 1 := by rw [← hF₂d, ← Polynomial.leadingCoeff, hF₂m.leadingCoeff]
              rw [h1m, h2m]
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : F₁.natDegree < r),
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : F₂.natDegree < r)]
          rw [h1, sub_self, Polynomial.coeff_zero]
        · intro i hi
          have hi_lt : i < m := Finset.mem_range.mp hi
          simp [show i ≠ r by omega]
    have hδH_coeff : ∀ r, δH.coeff r = (H₁.coeff r - H₂.coeff r).coeff k := by
      intro r
      simp only [δH, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hr : r < n
      · rw [Finset.sum_eq_single r]
        · simp
        · intro i _ hi; simp [hi]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hr))
      · rw [Finset.sum_eq_zero]
        · symm
          have h1 : H₁.coeff r = H₂.coeff r := by
            by_cases hreq : r = n
            · rw [hreq]
              have h1n : H₁.coeff n = 1 := by rw [← hH₁d, ← Polynomial.leadingCoeff, hH₁m.leadingCoeff]
              have h2n : H₂.coeff n = 1 := by rw [← hH₂d, ← Polynomial.leadingCoeff, hH₂m.leadingCoeff]
              rw [h1n, h2n]
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : H₁.natDegree < r),
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : H₂.natDegree < r)]
          rw [h1, sub_self, Polynomial.coeff_zero]
        · intro i hi
          have hi_lt : i < n := Finset.mem_range.mp hi
          simp [show i ≠ r by omega]
    have hsum_zero : F₀ * δH + H₀ * δF = 0 := by
      ext r
      rw [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul]
      have h0 := (Polynomial.X_pow_dvd_iff.mp (hcongr r)) k (Nat.lt_succ_self k)
      have hid : (F₁ * H₁).coeff r - (F₂ * H₂).coeff r =
          (F₁ * (H₁ - H₂) + (F₁ - F₂) * H₂).coeff r := by
        have h : F₁ * H₁ - F₂ * H₂ = F₁ * (H₁ - H₂) + (F₁ - F₂) * H₂ := by ring
        rw [← Polynomial.coeff_sub, h]
      rw [hid, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul,
        Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff] at h0
      have hterm1 : ∑ x ∈ Finset.antidiagonal r, (F₁.coeff x.1 * (H₁ - H₂).coeff x.2).coeff k =
          ∑ x ∈ Finset.antidiagonal r, F₀.coeff x.1 * δH.coeff x.2 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Polynomial.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => (F₁.coeff x.1).coeff i * ((H₁ - H₂).coeff x.2).coeff j) k,
          Finset.sum_eq_single 0]
        · rw [Nat.sub_zero, Polynomial.coeff_sub, hδH_coeff]
          have hc0 : (F₁.coeff x.1).coeff 0 = F₀.coeff x.1 := by
            rw [← hF₁0, Polynomial.coeff_map]
            exact Polynomial.coeff_zero_eq_eval_zero _
          rw [hc0]
        · intro i hi hi0
          have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [Polynomial.coeff_sub, hcoeff_H (k - i) (by omega) x.2, mul_zero]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.zero_lt_succ k)))
      have hterm2 : ∑ x ∈ Finset.antidiagonal r, ((F₁ - F₂).coeff x.1 * H₂.coeff x.2).coeff k =
          ∑ x ∈ Finset.antidiagonal r, H₀.coeff x.1 * δF.coeff x.2 := by
        rw [← Finset.Nat.sum_antidiagonal_swap]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Prod.fst_swap, Prod.snd_swap]
        rw [Polynomial.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => ((F₁ - F₂).coeff x.2).coeff i * (H₂.coeff x.1).coeff j) k,
          Finset.sum_eq_single k]
        · rw [Nat.sub_self, Polynomial.coeff_sub, hδF_coeff, mul_comm]
          have hc0 : (H₂.coeff x.1).coeff 0 = H₀.coeff x.1 := by
            rw [← hH₂0, Polynomial.coeff_map]
            exact Polynomial.coeff_zero_eq_eval_zero _
          rw [hc0]
        · intro i hi hik
          have hi_lt : i < k := by
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); omega
          rw [Polynomial.coeff_sub, hcoeff_F i hi_lt x.2, zero_mul]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self k)))
      rw [hterm1, hterm2] at h0
      exact h0
    obtain ⟨A, B, _, _, _, _, hbez⟩ :=
      univariate_bezout_of_val_resultant_eq_one v hm hn (le_of_eq hF₀d) (le_of_eq hH₀d) hF₀v hH₀v hres
    have hF₀_dvd_δF : F₀ ∣ δF := by
      have h1 : δF = A * F₀ * δF + B * (H₀ * δF) := by
        calc δF = 1 * δF := (one_mul _).symm
          _ = (A * F₀ + B * H₀) * δF := by rw [hbez]
          _ = A * F₀ * δF + B * (H₀ * δF) := by ring
      have h2 : H₀ * δF = -(F₀ * δH) := eq_neg_of_add_eq_zero_right hsum_zero
      refine ⟨A * δF - B * δH, ?_⟩
      calc δF = A * F₀ * δF + B * (H₀ * δF) := h1
        _ = A * F₀ * δF + B * (-(F₀ * δH)) := by rw [h2]
        _ = F₀ * (A * δF - B * δH) := by ring
    have hδF_deg : δF.natDegree < m := by
      have hle : δF.natDegree ≤ m - 1 := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun r hr => ?_
        simp only [δF, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi_lt : i < m := Finset.mem_range.mp hi
        simp [show i ≠ r by omega]
      omega
    have hδF_zero : δF = 0 := by
      by_contra hne
      obtain ⟨q, hq⟩ := hF₀_dvd_δF
      have hq_ne : q ≠ 0 := fun h0 => hne (by rw [hq, h0, mul_zero])
      have hF₀_ne : F₀ ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hF₀d; omega
      have hdeg := Polynomial.natDegree_mul hF₀_ne hq_ne
      rw [← hq, hF₀d] at hdeg
      omega
    have hδH_zero : δH = 0 := by
      rw [hδF_zero, mul_zero, add_zero] at hsum_zero
      have hF₀_ne : F₀ ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hF₀d; omega
      exact (mul_eq_zero.mp hsum_zero).resolve_left hF₀_ne
    refine ⟨fun r => ?_, fun r => ?_⟩
    · rw [Polynomial.X_pow_dvd_iff]
      intro j hj
      by_cases hjk : j < k
      · exact hcoeff_F j hjk r
      · have hjeq : j = k := by omega
        subst hjeq
        rw [← hδF_coeff r, hδF_zero, Polynomial.coeff_zero]
    · rw [Polynomial.X_pow_dvd_iff]
      intro j hj
      by_cases hjk : j < k
      · exact hcoeff_H j hjk r
      · have hjeq : j = k := by omega
        subst hjeq
        rw [← hδH_coeff r, hδH_zero, Polynomial.coeff_zero]

end HenselUniqueness

end Smale5
