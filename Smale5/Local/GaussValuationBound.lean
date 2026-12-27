/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Local.FormalRootFactor
import Smale5.Local.PrefixValuationBridge

/-! # Weighted Gauss valuations

A bound at a fixed radius controls the initial coefficients of a monic root. The
estimates are uniform in the degree and the discriminant order.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Polynomial
open IsDedekindDomain

namespace Smale5

/-! ### 0. Elementary Ordered-Group-With-Zero Helpers -/

section GroupWithZeroHelpers

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

private lemma g0_mul_lt_mul_right {a b c : Γ₀} (hab : a < b) (hc : c ≠ 0) :
    a * c < b * c := by
  refine lt_of_le_of_ne (mul_le_mul' (le_of_lt hab) le_rfl) ?_
  intro heq
  have h1 := congrArg (· * c⁻¹) heq
  simp only [mul_assoc, mul_inv_cancel₀ hc, mul_one] at h1
  exact ne_of_lt hab h1

private lemma g0_mul_lt_mul_left {a b c : Γ₀} (hab : a < b) (hc : c ≠ 0) :
    c * a < c * b := by
  rw [mul_comm c a, mul_comm c b]
  exact g0_mul_lt_mul_right hab hc

private lemma g0_lt_of_mul_lt_mul_right {a b c : Γ₀} (h : a * c < b * c) : a < b := by
  by_contra hle
  have hba : b ≤ a := not_lt.mp hle
  exact not_lt_of_ge (mul_le_mul' hba le_rfl) h

private lemma g0_le_of_mul_le_mul_left {a b c : Γ₀} (h : c * a ≤ c * b) (hc : c ≠ 0) :
    a ≤ b := by
  have h1 := mul_le_mul' (le_refl c⁻¹) h
  simpa [← mul_assoc, inv_mul_cancel₀ hc] using h1

private lemma g0_pow_le_pow_of_le_one {a : Γ₀} (ha : a ≤ 1) {m n : ℕ} (hmn : m ≤ n) :
    a ^ n ≤ a ^ m := by
  have hsub : n = m + (n - m) := by omega
  rw [hsub, pow_add]
  simpa [mul_one] using mul_le_mul' (le_refl (a ^ m)) (pow_le_one' ha (n - m))

/-- Strict ultrametric dominance: if `v b < v a`, then `v (a + b) = v a`. -/
lemma val_add_eq_left_of_lt {K : Type*} [Field K] (v : Valuation K Γ₀) {a b : K}
    (h : v b < v a) : v (a + b) = v a := by
  apply le_antisymm
  · exact le_trans (v.map_add a b) (max_le le_rfl (le_of_lt h))
  · have h1 : v a ≤ max (v (a + b)) (v b) := by
      have h2 := v.map_add (a + b) (-b)
      rw [add_neg_cancel_right, v.map_neg] at h2
      exact h2
    rcases le_total (v (a + b)) (v b) with hle | hle
    · rw [max_eq_right hle] at h1
      exact False.elim (not_lt_of_ge h1 h)
    · rwa [max_eq_left hle] at h1

end GroupWithZeroHelpers

/-! ### 1. Weighted Gauss Norm on `K[T]` and Weighted Gauss's Lemma -/

section GaussNorm

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- Weighted Gauss norm of a polynomial `p ∈ K[T]` at radius `ρ : Γ₀`:
`gaussVal v ρ p = sup_{k} v(p.coeff k) * ρ^k`. -/
def gaussVal (v : Valuation K Γ₀) (ρ : Γ₀) (p : Polynomial K) : Γ₀ :=
  p.support.sup (fun k => v (p.coeff k) * ρ ^ k)

lemma gaussVal_zero (v : Valuation K Γ₀) (ρ : Γ₀) : gaussVal v ρ 0 = 0 := by
  simp [gaussVal]
  exact bot_eq_zero

lemma le_gaussVal (v : Valuation K Γ₀) (ρ : Γ₀) (p : Polynomial K) (k : ℕ) :
    v (p.coeff k) * ρ ^ k ≤ gaussVal v ρ p := by
  by_cases hk : k ∈ p.support
  · exact Finset.le_sup (f := fun j => v (p.coeff j) * ρ ^ j) hk
  · have h0 : p.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    simp [h0]

lemma gaussVal_le_iff (v : Valuation K Γ₀) (ρ : Γ₀) (p : Polynomial K) (B : Γ₀) :
    gaussVal v ρ p ≤ B ↔ ∀ k, v (p.coeff k) * ρ ^ k ≤ B := by
  constructor
  · intro h k
    exact le_trans (le_gaussVal v ρ p k) h
  · intro h
    unfold gaussVal
    exact Finset.sup_le fun k _ => h k

lemma gaussVal_C (v : Valuation K Γ₀) (ρ : Γ₀) (c : K) :
    gaussVal v ρ (Polynomial.C c) = v c := by
  apply le_antisymm
  · rw [gaussVal_le_iff]
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [Polynomial.coeff_C, hk]
  · simpa using le_gaussVal v ρ (Polynomial.C c) 0

lemma gaussVal_one (v : Valuation K Γ₀) (ρ : Γ₀) : gaussVal v ρ 1 = 1 := by
  simpa using gaussVal_C v ρ 1

lemma gaussVal_X (v : Valuation K Γ₀) (ρ : Γ₀) : gaussVal v ρ Polynomial.X = ρ := by
  apply le_antisymm
  · rw [gaussVal_le_iff]
    intro k
    rcases eq_or_ne k 1 with rfl | hk
    · simp
    · simp [Polynomial.coeff_X, hk.symm]
  · simpa using le_gaussVal v ρ Polynomial.X 1

lemma gaussVal_add_le (v : Valuation K Γ₀) (ρ : Γ₀) (p q : Polynomial K) :
    gaussVal v ρ (p + q) ≤ max (gaussVal v ρ p) (gaussVal v ρ q) := by
  rw [gaussVal_le_iff]
  intro k
  rw [Polynomial.coeff_add]
  have h1 : v (p.coeff k + q.coeff k) ≤ max (v (p.coeff k)) (v (q.coeff k)) :=
    v.map_add _ _
  have h2 : v (p.coeff k + q.coeff k) * ρ ^ k ≤
      max (v (p.coeff k)) (v (q.coeff k)) * ρ ^ k :=
    mul_le_mul' h1 le_rfl
  refine le_trans h2 ?_
  rcases le_total (v (p.coeff k)) (v (q.coeff k)) with hle | hle
  · rw [max_eq_right hle]
    exact le_trans (le_gaussVal v ρ q k) (le_max_right _ _)
  · rw [max_eq_left hle]
    exact le_trans (le_gaussVal v ρ p k) (le_max_left _ _)

lemma gaussVal_neg (v : Valuation K Γ₀) (ρ : Γ₀) (p : Polynomial K) :
    gaussVal v ρ (-p) = gaussVal v ρ p := by
  apply le_antisymm
  · rw [gaussVal_le_iff]
    intro k
    rw [Polynomial.coeff_neg, v.map_neg]
    exact le_gaussVal v ρ p k
  · rw [gaussVal_le_iff]
    intro k
    have h := le_gaussVal v ρ (-p) k
    rw [Polynomial.coeff_neg, v.map_neg] at h
    exact h

lemma gaussVal_sub_le (v : Valuation K Γ₀) (ρ : Γ₀) (p q : Polynomial K) :
    gaussVal v ρ (p - q) ≤ max (gaussVal v ρ p) (gaussVal v ρ q) := by
  rw [sub_eq_add_neg]
  simpa [gaussVal_neg] using gaussVal_add_le v ρ p (-q)

lemma gaussVal_finsetSum_le {ι : Type*} (v : Valuation K Γ₀) (ρ : Γ₀)
    (s : Finset ι) (f : ι → Polynomial K) (B : Γ₀)
    (hf : ∀ i ∈ s, gaussVal v ρ (f i) ≤ B) :
    gaussVal v ρ (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction with
  | empty => simp [gaussVal_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (gaussVal_add_le v ρ _ _) (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

lemma gaussVal_mul_le (v : Valuation K Γ₀) (ρ : Γ₀) (p q : Polynomial K) :
    gaussVal v ρ (p * q) ≤ gaussVal v ρ p * gaussVal v ρ q := by
  rw [gaussVal_le_iff]
  intro k
  rw [Polynomial.coeff_mul]
  have h1 : ∀ x ∈ Finset.antidiagonal k,
      v (p.coeff x.1 * q.coeff x.2) * ρ ^ k ≤ gaussVal v ρ p * gaussVal v ρ q := by
    intro x hx
    have hadd : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
    rw [← hadd, map_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul' (le_gaussVal v ρ p x.1) (le_gaussVal v ρ q x.2)
  have h2 : ∀ (t : Finset (ℕ × ℕ)),
      (∀ x ∈ t, v (p.coeff x.1 * q.coeff x.2) * ρ ^ k ≤ gaussVal v ρ p * gaussVal v ρ q) →
      v (∑ x ∈ t, p.coeff x.1 * q.coeff x.2) * ρ ^ k ≤ gaussVal v ρ p * gaussVal v ρ q := by
    intro t
    induction t using Finset.induction with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro ht
      rw [Finset.sum_insert ha]
      have hadd := v.map_add (p.coeff a.1 * q.coeff a.2) (∑ x ∈ s, p.coeff x.1 * q.coeff x.2)
      have hmul := mul_le_mul' hadd (le_refl (ρ ^ k))
      refine le_trans hmul ?_
      rcases le_total (v (p.coeff a.1 * q.coeff a.2))
          (v (∑ x ∈ s, p.coeff x.1 * q.coeff x.2)) with hle | hle
      · rw [max_eq_right hle]
        exact ih fun x hx => ht x (Finset.mem_insert_of_mem hx)
      · rw [max_eq_left hle]
        exact ht a (Finset.mem_insert_self a s)
  exact h2 _ h1

lemma gaussVal_pow_le (v : Valuation K Γ₀) (ρ : Γ₀) (p : Polynomial K) (n : ℕ) :
    gaussVal v ρ (p ^ n) ≤ (gaussVal v ρ p) ^ n := by
  induction n with
  | zero => simp [gaussVal_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact le_trans (gaussVal_mul_le v ρ _ _) (mul_le_mul' ih le_rfl)

/-- Strict ultrametric upper bound for a finite sum: if `0 < B` and every term has
`v (f x) < B`, then `v (∑ x ∈ s, f x) < B`. -/
lemma val_finsetSum_lt {ι : Type*} (v : Valuation K Γ₀) (s : Finset ι) (f : ι → K)
    {B : Γ₀} (hB : 0 < B) (hf : ∀ x ∈ s, v (f x) < B) :
    v (∑ x ∈ s, f x) < B := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hB
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ ?_)
    · exact hf a (Finset.mem_insert_self a t)
    · exact ih fun x hx => hf x (Finset.mem_insert_of_mem hx)

/-- Strict ultrametric dominance for a finite sum: if one term `a ∈ s` has strictly larger
valuation than every other term `x ∈ s \ {a}`, then `v (∑ x ∈ s, f x) = v (f a)`. -/
lemma val_finsetSum_eq_of_strict_max {ι : Type*} [DecidableEq ι] (v : Valuation K Γ₀)
    (s : Finset ι) (f : ι → K) {a : ι} (ha : a ∈ s)
    (hstrict : ∀ x ∈ s, x ≠ a → v (f x) < v (f a)) :
    v (∑ x ∈ s, f x) = v (f a) := by
  rw [← Finset.add_sum_erase s f ha]
  by_cases hemp : s.erase a = ∅
  · simp [hemp]
  · have hne : (s.erase a).Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
    obtain ⟨x₀, hx₀⟩ := hne
    have hpos : 0 < v (f a) :=
      lt_of_le_of_lt zero_le (hstrict x₀ (Finset.mem_of_mem_erase hx₀) (Finset.ne_of_mem_erase hx₀))
    have hlt : v (∑ x ∈ s.erase a, f x) < v (f a) :=
      val_finsetSum_lt v (s.erase a) f hpos fun x hx =>
        hstrict x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)
    exact val_add_eq_left_of_lt v hlt

/-- Helper: in a `LinearOrderedCommGroupWithZero`, if `a < b`, `c ≤ d`, and `0 < d`,
then `a * c < b * d`. -/
lemma mul_lt_mul_of_lt_of_le_of_pos {a b c d : Γ₀} (hab : a < b) (hcd : c ≤ d) (hd : 0 < d) :
    a * c < b * d := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ c) with rfl | hc
  · rw [mul_zero]
    exact mul_pos (lt_of_le_of_lt zero_le hab) hd
  · calc a * c < b * c := g0_mul_lt_mul_right hab (ne_of_gt hc)
      _ ≤ b * d := mul_le_mul' le_rfl hcd

/-- Helper: in a `LinearOrderedCommGroupWithZero`, if `a ≤ b`, `c < d`, and `0 < b`,
then `a * c < b * d`. -/
lemma mul_lt_mul_of_le_of_lt_of_pos {a b c d : Γ₀} (hab : a ≤ b) (hcd : c < d) (hb : 0 < b) :
    a * c < b * d := by
  rw [mul_comm a c, mul_comm b d]
  exact mul_lt_mul_of_lt_of_le_of_pos hcd hab hb

/-- Every nonzero polynomial attains its `gaussVal` at a minimal index `i₀`. -/
lemma exists_min_gaussVal_index (v : Valuation K Γ₀) (ρ : Γ₀)
    {p : Polynomial K} (hp : p ≠ 0) :
    ∃ i₀ : ℕ, v (p.coeff i₀) * ρ ^ i₀ = gaussVal v ρ p ∧
      ∀ i < i₀, v (p.coeff i) * ρ ^ i < gaussVal v ρ p := by
  classical
  have hne : p.support.Nonempty := Polynomial.support_nonempty.mpr hp
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_mem_eq_sup p.support hne
    (fun k => v (p.coeff k) * ρ ^ k)
  have hex : ∃ i, v (p.coeff i) * ρ ^ i = gaussVal v ρ p := ⟨k₀, hmax.symm⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun i hi => ?_⟩
  exact lt_of_le_of_ne (le_gaussVal v ρ p i) (Nat.find_min hex hi)

/-- **Weighted Gauss's Lemma**: for any `ρ ≠ 0`, `gaussVal v ρ (p * q) = gaussVal v ρ p * gaussVal v ρ q`. -/
lemma gaussVal_mul (v : Valuation K Γ₀) {ρ : Γ₀} (hρ : ρ ≠ 0) (p q : Polynomial K) :
    gaussVal v ρ (p * q) = gaussVal v ρ p * gaussVal v ρ q := by
  apply le_antisymm (gaussVal_mul_le v ρ p q)
  by_cases hp : p = 0
  · simp [hp, gaussVal_zero]
  by_cases hq : q = 0
  · simp [hq, gaussVal_zero]
  obtain ⟨i₀, hi₀_eq, hi₀_min⟩ := exists_min_gaussVal_index v ρ hp
  obtain ⟨j₀, hj₀_eq, hj₀_min⟩ := exists_min_gaussVal_index v ρ hq
  have hp_pos : 0 < gaussVal v ρ p := by
    have hcoeff : p.coeff i₀ ≠ 0 := by
      intro h0
      have hgv0 : gaussVal v ρ p = 0 := by rw [← hi₀_eq, h0, map_zero, zero_mul]
      have ⟨k, hk⟩ := Polynomial.support_nonempty.mpr hp
      have hpk : p.coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk
      have hpos : 0 < v (p.coeff k) * ρ ^ k :=
        mul_pos (zero_lt_iff.mpr ((v.ne_zero_iff).mpr hpk)) (pow_pos (zero_lt_iff.mpr hρ) k)
      exact not_lt_of_ge (le_gaussVal v ρ p k) (hgv0 ▸ hpos)
    rw [← hi₀_eq]
    exact mul_pos (zero_lt_iff.mpr ((v.ne_zero_iff).mpr hcoeff)) (pow_pos (zero_lt_iff.mpr hρ) i₀)
  have hq_pos : 0 < gaussVal v ρ q := by
    have hcoeff : q.coeff j₀ ≠ 0 := by
      intro h0
      have hgv0 : gaussVal v ρ q = 0 := by rw [← hj₀_eq, h0, map_zero, zero_mul]
      have ⟨k, hk⟩ := Polynomial.support_nonempty.mpr hq
      have hqk : q.coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk
      have hpos : 0 < v (q.coeff k) * ρ ^ k :=
        mul_pos (zero_lt_iff.mpr ((v.ne_zero_iff).mpr hqk)) (pow_pos (zero_lt_iff.mpr hρ) k)
      exact not_lt_of_ge (le_gaussVal v ρ q k) (hgv0 ▸ hpos)
    rw [← hj₀_eq]
    exact mul_pos (zero_lt_iff.mpr ((v.ne_zero_iff).mpr hcoeff)) (pow_pos (zero_lt_iff.mpr hρ) j₀)
  -- Show `v ((p * q).coeff (i₀ + j₀)) * ρ ^ (i₀ + j₀) = gaussVal v ρ p * gaussVal v ρ q`.
  have hcoeff_eq : v ((p * q).coeff (i₀ + j₀)) = v (p.coeff i₀ * q.coeff j₀) := by
    rw [Polynomial.coeff_mul]
    refine val_finsetSum_eq_of_strict_max v (Finset.antidiagonal (i₀ + j₀))
      (fun x => p.coeff x.1 * q.coeff x.2) (a := (i₀, j₀)) (Finset.mem_antidiagonal.mpr rfl) ?_
    intro x hx hne
    have hadd : x.1 + x.2 = i₀ + j₀ := Finset.mem_antidiagonal.mp hx
    have hmul_lt : v (p.coeff x.1 * q.coeff x.2) * ρ ^ (i₀ + j₀) <
        v (p.coeff i₀ * q.coeff j₀) * ρ ^ (i₀ + j₀) := by
      have hlhs : v (p.coeff x.1 * q.coeff x.2) * ρ ^ (i₀ + j₀) =
          (v (p.coeff x.1) * ρ ^ x.1) * (v (q.coeff x.2) * ρ ^ x.2) := by
        rw [← hadd, map_mul, pow_add, mul_mul_mul_comm]
      have hrhs : v (p.coeff i₀ * q.coeff j₀) * ρ ^ (i₀ + j₀) =
          gaussVal v ρ p * gaussVal v ρ q := by
        rw [map_mul, pow_add, mul_mul_mul_comm, hi₀_eq, hj₀_eq]
      rw [hlhs, hrhs]
      by_cases hx1 : x.1 < i₀
      · exact mul_lt_mul_of_lt_of_le_of_pos (hi₀_min x.1 hx1) (le_gaussVal v ρ q x.2) hq_pos
      · have hx2 : x.2 < j₀ := by
          have : x.1 ≠ i₀ ∨ x.2 ≠ j₀ := by
            by_contra h
            push Not at h
            exact hne (Prod.ext h.1 h.2)
          omega
        exact mul_lt_mul_of_le_of_lt_of_pos (le_gaussVal v ρ p x.1) (hj₀_min x.2 hx2) hp_pos
    exact g0_lt_of_mul_lt_mul_right hmul_lt
  calc gaussVal v ρ p * gaussVal v ρ q
      = (v (p.coeff i₀) * ρ ^ i₀) * (v (q.coeff j₀) * ρ ^ j₀) := by rw [hi₀_eq, hj₀_eq]
    _ = v (p.coeff i₀ * q.coeff j₀) * ρ ^ (i₀ + j₀) := by
        rw [map_mul, pow_add, mul_mul_mul_comm]
    _ = v ((p * q).coeff (i₀ + j₀)) * ρ ^ (i₀ + j₀) := by rw [hcoeff_eq]
    _ ≤ gaussVal v ρ (p * q) := le_gaussVal v ρ (p * q) (i₀ + j₀)

lemma gaussVal_pow (v : Valuation K Γ₀) {ρ : Γ₀} (hρ : ρ ≠ 0) (p : Polynomial K) (n : ℕ) :
    gaussVal v ρ (p ^ n) = (gaussVal v ρ p) ^ n := by
  induction n with
  | zero => simp [gaussVal_one]
  | succ n ih => rw [pow_succ, pow_succ, gaussVal_mul v hρ, ih]

end GaussNorm

/-! ### 2. Monic Root Maximum-Modulus Principle (All `d ≥ 1`, All `ν`) -/

section MonicRootMaxModulus

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- Inductive dominance for the `(m * N₀)`-th coefficient of `P^m` when `N₀` is the minimal
index achieving the global maximum `M > 0` of `k ↦ v (P.coeff k) * ρ ^ k`. -/
lemma val_pow_coeff_mul_eq_and_lt (v : Valuation K Γ₀) (ρ : Γ₀) (P : Polynomial K)
    {N₀ : ℕ} {M : Γ₀} (hM : 0 < M)
    (hN₀ : v (P.coeff N₀) * ρ ^ N₀ = M)
    (hle : ∀ k, v (P.coeff k) * ρ ^ k ≤ M)
    (hlt : ∀ k < N₀, v (P.coeff k) * ρ ^ k < M) :
    ∀ m : ℕ,
      v ((P ^ m).coeff (m * N₀)) * ρ ^ (m * N₀) = M ^ m ∧
      (∀ k < m * N₀, v ((P ^ m).coeff k) * ρ ^ k < M ^ m) := by
  have hP_gv : gaussVal v ρ P ≤ M := (gaussVal_le_iff v ρ P M).mpr hle
  intro m
  induction m with
  | zero =>
    refine ⟨by simp, fun k hk => by omega⟩
  | succ m ih =>
    obtain ⟨ih_eq, ih_lt⟩ := ih
    have hPm_le : ∀ k, v ((P ^ m).coeff k) * ρ ^ k ≤ M ^ m := fun k =>
      le_trans (le_gaussVal v ρ (P ^ m) k)
        (le_trans (gaussVal_pow_le v ρ P m) (pow_le_pow_left' hP_gv m))
    have hMm_pos : 0 < M ^ m := pow_pos hM m
    have hdeg_eq : (m + 1) * N₀ = m * N₀ + N₀ := by ring
    -- Part 2: strict inequality for all `k < (m + 1) * N₀`.
    have hlt_succ : ∀ k < (m + 1) * N₀, v ((P ^ (m + 1)).coeff k) * ρ ^ k < M ^ (m + 1) := by
      intro k hk
      rw [pow_succ, Polynomial.coeff_mul]
      by_cases hρk : ρ ^ k = 0
      · rw [hρk, mul_zero]
        exact pow_pos hM (m + 1)
      · have hterm_lt : ∀ x ∈ Finset.antidiagonal k,
            v ((P ^ m).coeff x.1 * P.coeff x.2) * ρ ^ k < M ^ (m + 1) := by
          intro x hx
          have hadd : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
          have hlhs : v ((P ^ m).coeff x.1 * P.coeff x.2) * ρ ^ k =
              (v ((P ^ m).coeff x.1) * ρ ^ x.1) * (v (P.coeff x.2) * ρ ^ x.2) := by
            rw [← hadd, map_mul, pow_add, mul_mul_mul_comm]
          rw [hlhs, pow_succ]
          by_cases hx1 : x.1 < m * N₀
          · exact mul_lt_mul_of_lt_of_le_of_pos (ih_lt x.1 hx1) (hle x.2) hM
          · have hx2 : x.2 < N₀ := by omega
            exact mul_lt_mul_of_le_of_lt_of_pos (hPm_le x.1) (hlt x.2 hx2) hMm_pos
        have hB_pos : 0 < M ^ (m + 1) * (ρ ^ k)⁻¹ :=
          mul_pos (pow_pos hM (m + 1)) (inv_pos.mpr (zero_lt_iff.mpr hρk))
        have hsum_lt : v (∑ x ∈ Finset.antidiagonal k, (P ^ m).coeff x.1 * P.coeff x.2) <
            M ^ (m + 1) * (ρ ^ k)⁻¹ := by
          refine val_finsetSum_lt v _ _ hB_pos fun x hx => ?_
          have ht := hterm_lt x hx
          have h1 := g0_mul_lt_mul_right ht (inv_ne_zero hρk)
          rwa [mul_assoc, mul_inv_cancel₀ hρk, mul_one] at h1
        have h2 := g0_mul_lt_mul_right hsum_lt hρk
        rwa [mul_assoc, inv_mul_cancel₀ hρk, mul_one] at h2
    -- Part 1: exact equality at `(m + 1) * N₀`.
    have heq_succ : v ((P ^ (m + 1)).coeff ((m + 1) * N₀)) * ρ ^ ((m + 1) * N₀) =
        M ^ (m + 1) := by
      rw [pow_succ, hdeg_eq, Polynomial.coeff_mul]
      have hcoeff_eq :
          v (∑ x ∈ Finset.antidiagonal (m * N₀ + N₀), (P ^ m).coeff x.1 * P.coeff x.2) =
          v ((P ^ m).coeff (m * N₀) * P.coeff N₀) := by
        refine val_finsetSum_eq_of_strict_max v (Finset.antidiagonal (m * N₀ + N₀))
          (fun x => (P ^ m).coeff x.1 * P.coeff x.2) (a := (m * N₀, N₀))
          (Finset.mem_antidiagonal.mpr rfl) ?_
        intro x hx hne
        have hadd : x.1 + x.2 = m * N₀ + N₀ := Finset.mem_antidiagonal.mp hx
        have hmul_lt : v ((P ^ m).coeff x.1 * P.coeff x.2) * ρ ^ (m * N₀ + N₀) <
            v ((P ^ m).coeff (m * N₀) * P.coeff N₀) * ρ ^ (m * N₀ + N₀) := by
          have hlhs : v ((P ^ m).coeff x.1 * P.coeff x.2) * ρ ^ (m * N₀ + N₀) =
              (v ((P ^ m).coeff x.1) * ρ ^ x.1) * (v (P.coeff x.2) * ρ ^ x.2) := by
            rw [← hadd, map_mul, pow_add, mul_mul_mul_comm]
          have hrhs : v ((P ^ m).coeff (m * N₀) * P.coeff N₀) * ρ ^ (m * N₀ + N₀) =
              M ^ m * M := by
            rw [map_mul, pow_add, mul_mul_mul_comm, ih_eq, hN₀]
          rw [hlhs, hrhs]
          by_cases hx1 : x.1 < m * N₀
          · exact mul_lt_mul_of_lt_of_le_of_pos (ih_lt x.1 hx1) (hle x.2) hM
          · have hx2 : x.2 < N₀ := by
              have : x.1 ≠ m * N₀ ∨ x.2 ≠ N₀ := by
                by_contra h
                push Not at h
                exact hne (Prod.ext h.1 h.2)
              omega
            exact mul_lt_mul_of_le_of_lt_of_pos (hPm_le x.1) (hlt x.2 hx2) hMm_pos
        exact g0_lt_of_mul_lt_mul_right hmul_lt
      rw [hcoeff_eq, map_mul, pow_add, mul_mul_mul_comm, ih_eq, hN₀, ← pow_succ]
    exact ⟨heq_succ, hlt_succ⟩

/-- **Monic Root Maximum-Modulus Principle (All `d ≥ 1`, All `ν`)**:
If `G ∈ O_v[T][Y]` is monic of `Y`-degree `d ≥ 1`, `y : ℕ → K` is a formal power series
root of `G`, `ρ ≤ 1`, and the sequence `n ↦ v (y n) * ρ ^ n` attains a global maximum,
then `∀ n, v (y n) * ρ ^ n ≤ 1`. -/
theorem gaussVal_root_le_one_of_attained_max (v : Valuation K Γ₀)
    {d : ℕ} {G : Polynomial (Polynomial K)} {y : ℕ → K} {ρ : Γ₀}
    (hd : 1 ≤ d) (hmon : G.Monic) (hdeg : G.natDegree = d)
    (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M))
    (hρ_le : ρ ≤ 1)
    (hmax : ∃ N, ∀ n, v (y n) * ρ ^ n ≤ v (y N) * ρ ^ N) :
    ∀ n, v (y n) * ρ ^ n ≤ 1 := by
  classical
  obtain ⟨Nmax, hNmax⟩ := hmax
  set M := v (y Nmax) * ρ ^ Nmax
  by_cases hM_le : M ≤ 1
  · exact fun n => le_trans (hNmax n) hM_le
  · exfalso
    have hM_gt : 1 < M := lt_of_not_ge hM_le
    have hM_pos : 0 < M := lt_trans zero_lt_one hM_gt
    have hex : ∃ n, v (y n) * ρ ^ n = M := ⟨Nmax, rfl⟩
    let N₀ := Nat.find hex
    have hN₀_eq : v (y N₀) * ρ ^ N₀ = M := Nat.find_spec hex
    have hN₀_min : ∀ n < N₀, v (y n) * ρ ^ n < M := fun n hn =>
      lt_of_le_of_ne (hNmax n) (Nat.find_min hex hn)
    set P := seqTrunc y (d * N₀ + 1)
    have hP_coeff : ∀ k, P.coeff k = if k < d * N₀ + 1 then y k else 0 :=
      fun k => seqTrunc_coeff y (d * N₀ + 1) k
    have hN₀_lt : N₀ < d * N₀ + 1 := by
      have : N₀ ≤ d * N₀ := Nat.le_mul_of_pos_left N₀ (by omega)
      omega
    have hP_N₀ : v (P.coeff N₀) * ρ ^ N₀ = M := by
      simp [hP_coeff, hN₀_lt, hN₀_eq]
    have hP_le : ∀ k, v (P.coeff k) * ρ ^ k ≤ M := by
      intro k
      rw [hP_coeff]
      split_ifs
      · exact hNmax k
      · simp
    have hP_lt : ∀ k < N₀, v (P.coeff k) * ρ ^ k < M := by
      intro k hk
      simp [hP_coeff, show k < d * N₀ + 1 by omega, hN₀_min k hk]
    have hPd_eq : v ((P ^ d).coeff (d * N₀)) * ρ ^ (d * N₀) = M ^ d :=
      (val_pow_coeff_mul_eq_and_lt v ρ P hM_pos hP_N₀ hP_le hP_lt d).1
    have hP_gv : gaussVal v ρ P ≤ M := (gaussVal_le_iff v ρ P M).mpr hP_le
    have hlower_lt : ∀ j ∈ Finset.range d,
        gaussVal v ρ (G.coeff j * P ^ j) < M ^ d := by
      intro j hj
      have hj_lt : j < d := Finset.mem_range.mp hj
      have hGj_le : gaussVal v ρ (G.coeff j) ≤ 1 := by
        rw [gaussVal_le_iff]
        intro k
        calc v ((G.coeff j).coeff k) * ρ ^ k
            ≤ 1 * 1 ^ k := mul_le_mul' (hG j k) (pow_le_pow_left' hρ_le k)
          _ = 1 := by simp
      have hPj_le : gaussVal v ρ (P ^ j) ≤ M ^ j :=
        le_trans (gaussVal_pow_le v ρ P j) (pow_le_pow_left' hP_gv j)
      have hmul_le : gaussVal v ρ (G.coeff j * P ^ j) ≤ M ^ j := by
        calc gaussVal v ρ (G.coeff j * P ^ j)
            ≤ gaussVal v ρ (G.coeff j) * gaussVal v ρ (P ^ j) := gaussVal_mul_le v ρ _ _
          _ ≤ 1 * M ^ j := mul_le_mul' hGj_le hPj_le
          _ = M ^ j := one_mul _
      have hpow_lt : M ^ j < M ^ d := by
        have hsub : d = j + (d - j) := by omega
        have hpos_diff : 0 < d - j := by omega
        rw [hsub, pow_add]
        have h1_lt : 1 < M ^ (d - j) := by
          have : ∀ t ≥ 1, (1 : Γ₀) < M ^ t := by
            intro t ht
            induction t with
            | zero => omega
            | succ t iht =>
              rcases eq_or_ne t 0 with rfl | ht0
              · simpa using hM_gt
              · rw [pow_succ]
                calc (1 : Γ₀) = 1 * 1 := (one_mul 1).symm
                  _ < M ^ t * M := mul_lt_mul_of_lt_of_le_of_pos (iht (by omega))
                      (le_of_lt hM_gt) hM_pos
          exact this (d - j) hpos_diff
        have hMj_ne : M ^ j ≠ 0 := ne_of_gt (pow_pos hM_pos j)
        simpa [mul_one] using g0_mul_lt_mul_left h1_lt hMj_ne
      exact lt_of_le_of_lt hmul_le hpow_lt
    have heval_eq : G.eval P = P ^ d + ∑ j ∈ Finset.range d, G.coeff j * P ^ j := by
      rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, add_comm]
      have hlead : G.coeff d = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
      rw [hlead, one_mul]
    have hzero : (G.eval P).coeff (d * N₀) = 0 := by
      obtain ⟨Q, hQ⟩ := hroot (d * N₀ + 1)
      have := congrArg (fun p : Polynomial K => p.coeff (d * N₀)) hQ
      simpa [Polynomial.coeff_X_pow_mul'] using this
    have hρ_ne : ρ ^ (d * N₀) ≠ 0 := by
      rcases eq_or_ne N₀ 0 with hN₀0 | hN₀_ne
      · simp [hN₀0]
      · have hρ0 : ρ ≠ 0 := by
          intro h0
          have : M = 0 := by rw [← hN₀_eq, h0, zero_pow hN₀_ne, mul_zero]
          exact ne_of_gt hM_pos this
        exact pow_ne_zero _ hρ0
    have hsum_coeff_lt :
        v ((∑ j ∈ Finset.range d, G.coeff j * P ^ j).coeff (d * N₀)) * ρ ^ (d * N₀) < M ^ d := by
      rw [Polynomial.finsetSum_coeff]
      have hB_pos : 0 < M ^ d * (ρ ^ (d * N₀))⁻¹ :=
        mul_pos (pow_pos hM_pos d) (inv_pos.mpr (zero_lt_iff.mpr hρ_ne))
      have hlt' : v (∑ j ∈ Finset.range d, (G.coeff j * P ^ j).coeff (d * N₀)) <
          M ^ d * (ρ ^ (d * N₀))⁻¹ := by
        refine val_finsetSum_lt v _ _ hB_pos fun j hj => ?_
        have h1 : v ((G.coeff j * P ^ j).coeff (d * N₀)) * ρ ^ (d * N₀) < M ^ d :=
          lt_of_le_of_lt (le_gaussVal v ρ (G.coeff j * P ^ j) (d * N₀)) (hlower_lt j hj)
        have h2 := g0_mul_lt_mul_right h1 (inv_ne_zero hρ_ne)
        rwa [mul_assoc, mul_inv_cancel₀ hρ_ne, mul_one] at h2
      have h3 := g0_mul_lt_mul_right hlt' hρ_ne
      rwa [mul_assoc, inv_mul_cancel₀ hρ_ne, mul_one] at h3
    have hstrict_v :
        v ((∑ j ∈ Finset.range d, G.coeff j * P ^ j).coeff (d * N₀)) <
        v ((P ^ d).coeff (d * N₀)) := by
      rw [← hPd_eq] at hsum_coeff_lt
      exact g0_lt_of_mul_lt_mul_right hsum_coeff_lt
    have hcoeff_val :
        v ((G.eval P).coeff (d * N₀)) = v ((P ^ d).coeff (d * N₀)) := by
      rw [heval_eq, Polynomial.coeff_add]
      exact val_add_eq_left_of_lt v hstrict_v
    have hcontra : M ^ d = 0 := by
      rw [← hPd_eq, ← hcoeff_val, hzero, map_zero, zero_mul]
    exact ne_of_gt (pow_pos hM_pos d) hcontra

/-- **Discrete Specialization for Number Fields**:
Over any number field `K` and finite place `v : HeightOneSpectrum (RingOfIntegers K)`,
for any radius `ρ ≤ 1`, **mere boundedness** `∃ B, ∀ n, v.valuation K (y n) * ρ ^ n ≤ B`
upgrades unconditionally to `∀ n, v.valuation K (y n) * ρ ^ n ≤ 1`. -/
theorem gaussVal_root_le_one_of_heightOne_bounded
    (K : Type) [Field K] [NumberField K]
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K))
    {d : ℕ} {G : Polynomial (Polynomial K)} {y : ℕ → K}
    {ρ : WithZero (Multiplicative ℤ)}
    (hd : 1 ≤ d) (hmon : G.Monic) (hdeg : G.natDegree = d)
    (hG : ∀ j k, v.valuation K ((G.coeff j).coeff k) ≤ 1)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M))
    (hρ_le : ρ ≤ 1)
    (hbdd : ∃ B : WithZero (Multiplicative ℤ), ∀ n, v.valuation K (y n) * ρ ^ n ≤ B) :
    ∀ n, v.valuation K (y n) * ρ ^ n ≤ 1 := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨n₀, hn₀⟩ := hnot
  obtain ⟨B, hB⟩ := hbdd
  have hB_gt : (1 : WithZero (Multiplicative ℤ)) < B := lt_of_lt_of_le hn₀ (hB n₀)
  have hB_ne : B ≠ 0 := ne_of_gt (lt_trans zero_lt_one hB_gt)
  obtain ⟨b_mul, hb_eq⟩ := WithZero.ne_zero_iff_exists.mp hB_ne
  let b : ℤ := Multiplicative.toAdd b_mul
  have hb_pos : 0 < b := by
    have h1 : (1 : WithZero (Multiplicative ℤ)) < (b_mul : WithZero (Multiplicative ℤ)) := by
      rwa [hb_eq]
    have h2 : (1 : Multiplicative ℤ) < b_mul := WithZero.coe_lt_coe.mp h1
    exact Multiplicative.toAdd_lt.mpr h2
  let P : ℕ → Prop := fun k =>
    ∃ n, ((Multiplicative.ofAdd (k : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
      v.valuation K (y n) * ρ ^ n
  let S : Finset ℕ := (Finset.range (b.toNat + 1)).filter P
  have hS_ne : S.Nonempty := by
    have hn₀_ne : v.valuation K (y n₀) * ρ ^ n₀ ≠ 0 := ne_of_gt (lt_trans zero_lt_one hn₀)
    obtain ⟨m₀, hm₀⟩ := WithZero.ne_zero_iff_exists.mp hn₀_ne
    have hm₀_pos : 0 < Multiplicative.toAdd m₀ := by
      have h1 : (1 : WithZero (Multiplicative ℤ)) < (m₀ : WithZero (Multiplicative ℤ)) := by
        rwa [hm₀]
      exact Multiplicative.toAdd_lt.mpr (WithZero.coe_lt_coe.mp h1)
    have hm₀_le : Multiplicative.toAdd m₀ ≤ b := by
      have h1 : (m₀ : WithZero (Multiplicative ℤ)) ≤ (b_mul : WithZero (Multiplicative ℤ)) := by
        rw [hm₀, hb_eq]; exact hB n₀
      exact Multiplicative.toAdd_le.mpr (WithZero.coe_le_coe.mp h1)
    refine ⟨(Multiplicative.toAdd m₀).toNat, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩⟩
    · omega
    · refine ⟨n₀, ?_⟩
      rw [Int.toNat_of_nonneg (le_of_lt hm₀_pos), ofAdd_toAdd, hm₀]
  obtain ⟨k_max, hk_mem, hk_max⟩ := S.exists_max_image id hS_ne
  obtain ⟨N, hN_eq⟩ := (Finset.mem_filter.mp hk_mem).2
  have hmax : ∀ n, v.valuation K (y n) * ρ ^ n ≤ v.valuation K (y N) * ρ ^ N := by
    intro n
    by_cases hgt : (1 : WithZero (Multiplicative ℤ)) < v.valuation K (y n) * ρ ^ n
    · have hne : v.valuation K (y n) * ρ ^ n ≠ 0 := ne_of_gt (lt_trans zero_lt_one hgt)
      obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hne
      have hm_pos : 0 < Multiplicative.toAdd m := by
        have h1 : (1 : WithZero (Multiplicative ℤ)) < (m : WithZero (Multiplicative ℤ)) := by
          rwa [hm]
        exact Multiplicative.toAdd_lt.mpr (WithZero.coe_lt_coe.mp h1)
      have hm_le : Multiplicative.toAdd m ≤ b := by
        have h1 : (m : WithZero (Multiplicative ℤ)) ≤ (b_mul : WithZero (Multiplicative ℤ)) := by
          rw [hm, hb_eq]; exact hB n
        exact Multiplicative.toAdd_le.mpr (WithZero.coe_le_coe.mp h1)
      have hmem : (Multiplicative.toAdd m).toNat ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨n, ?_⟩⟩
        rw [Int.toNat_of_nonneg (le_of_lt hm_pos), ofAdd_toAdd, hm]
      have hkle : (Multiplicative.toAdd m).toNat ≤ k_max := hk_max _ hmem
      rw [← hN_eq, ← hm]
      apply WithZero.coe_le_coe.mpr
      rw [← ofAdd_toAdd m]
      apply Multiplicative.ofAdd_le.mpr
      omega
    · have hle1 : v.valuation K (y n) * ρ ^ n ≤ 1 := not_lt.mp hgt
      have h1le : (1 : WithZero (Multiplicative ℤ)) ≤ v.valuation K (y N) * ρ ^ N := by
        rw [← hN_eq]
        exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (Int.natCast_nonneg k_max))
      exact le_trans hle1 h1le
  have hall := gaussVal_root_le_one_of_attained_max (v.valuation K) hd hmon hdeg hG hroot hρ_le ⟨N, hmax⟩
  exact not_lt_of_ge (hall n₀) hn₀

end MonicRootMaxModulus

/-! ### 3. Exact `T`-Rescaling Invariance (`G(c * T, Y)`) -/

section RescaleT

/-- Univariate `T`-rescaling ring homomorphism `p(T) ↦ p(c * T)` on `R[T]`. -/
def rescalePolyRingHom {R : Type*} [CommRing R] (c : R) : Polynomial R →+* Polynomial R :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.C c * Polynomial.X)

lemma rescalePolyRingHom_coeff {R : Type*} [CommRing R] (c : R) (p : Polynomial R) (k : ℕ) :
    (rescalePolyRingHom c p).coeff k = c ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq, mul_add]
  | monomial n a =>
    change (Polynomial.eval₂ Polynomial.C (Polynomial.C c * Polynomial.X)
      (Polynomial.monomial n a)).coeff k = c ^ k * (Polynomial.monomial n a).coeff k
    rw [Polynomial.eval₂_monomial, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    split_ifs <;> first | omega | (subst_vars; ring)

lemma rescalePolyRingHom_X {R : Type*} [CommRing R] (c : R) :
    rescalePolyRingHom c Polynomial.X = Polynomial.C c * Polynomial.X := by
  simp [rescalePolyRingHom]

lemma rescalePolyRingHom_C {R : Type*} [CommRing R] (c a : R) :
    rescalePolyRingHom c (Polynomial.C a) = Polynomial.C a := by
  simp [rescalePolyRingHom]

lemma rescalePolyRingHom_seqTrunc {R : Type*} [CommRing R] (c : R) (y : ℕ → R) (M : ℕ) :
    rescalePolyRingHom c (seqTrunc y M) = seqTrunc (fun n => c ^ n * y n) M := by
  ext k
  rw [rescalePolyRingHom_coeff, seqTrunc_coeff, seqTrunc_coeff]
  split_ifs <;> ring

/-- Bivariate `T`-rescaling ring homomorphism `G(T, Y) ↦ G(c * T, Y)` on `R[T][Y]`. -/
def rescaleT {R : Type*} [CommRing R] (c : R) :
    Polynomial (Polynomial R) →+* Polynomial (Polynomial R) :=
  Polynomial.mapRingHom (rescalePolyRingHom c)

lemma rescaleT_coeff {R : Type*} [CommRing R] (c : R) (G : Polynomial (Polynomial R)) (j k : ℕ) :
    ((rescaleT c G).coeff j).coeff k = c ^ k * (G.coeff j).coeff k := by
  simp only [rescaleT, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
  exact rescalePolyRingHom_coeff c (G.coeff j) k

lemma rescaleT_monic {R : Type*} [CommRing R] (c : R) {G : Polynomial (Polynomial R)}
    (hmon : G.Monic) : (rescaleT c G).Monic :=
  hmon.map (rescalePolyRingHom c)

lemma rescaleT_natDegree {R : Type*} [CommRing R] [Nontrivial R] (c : R)
    {G : Polynomial (Polynomial R)} (hmon : G.Monic) :
    (rescaleT c G).natDegree = G.natDegree :=
  hmon.natDegree_map (rescalePolyRingHom c)

lemma rescaleT_derivative {R : Type*} [CommRing R] (c : R) (G : Polynomial (Polynomial R)) :
    (rescaleT c G).derivative = rescaleT c G.derivative := by
  change (G.map (rescalePolyRingHom c)).derivative = G.derivative.map (rescalePolyRingHom c)
  exact Polynomial.derivative_map G (rescalePolyRingHom c)

lemma rescaleT_eval {R : Type*} [CommRing R] (c : R) (G : Polynomial (Polynomial R))
    (p : Polynomial R) :
    (rescaleT c G).eval (rescalePolyRingHom c p) = rescalePolyRingHom c (G.eval p) := by
  change (G.map (rescalePolyRingHom c)).eval (rescalePolyRingHom c p) =
    rescalePolyRingHom c (G.eval p)
  exact Polynomial.eval_map_apply (f := rescalePolyRingHom c) (p := G) (x := p)

lemma rescaleT_integral {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {c : K} {G : Polynomial (Polynomial K)}
    (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1) (hc : v c ≤ 1) :
    ∀ j k, v (((rescaleT c G).coeff j).coeff k) ≤ 1 := by
  intro j k
  rw [rescaleT_coeff, map_mul, map_pow]
  calc v c ^ k * v ((G.coeff j).coeff k)
      ≤ 1 ^ k * 1 := mul_le_mul' (pow_le_pow_left' hc k) (hG j k)
    _ = 1 := by simp

lemma rescaleT_formal_root {R : Type*} [CommRing R] (c : R)
    {G : Polynomial (Polynomial R)} {y : ℕ → R}
    (hroot : ∀ M, (Polynomial.X : Polynomial R) ^ M ∣ G.eval (seqTrunc y M)) :
    ∀ M, (Polynomial.X : Polynomial R) ^ M ∣
      (rescaleT c G).eval (seqTrunc (fun n => c ^ n * y n) M) := by
  intro M
  rw [← rescalePolyRingHom_seqTrunc, rescaleT_eval]
  obtain ⟨Q, hQ⟩ := hroot M
  refine ⟨Polynomial.C (c ^ M) * rescalePolyRingHom c Q, ?_⟩
  rw [hQ, map_mul, map_pow, rescalePolyRingHom_X, mul_pow, ← Polynomial.C_pow]
  ring

lemma rescaleT_resultant {R : Type*} [CommRing R] (c : R)
    (G : Polynomial (Polynomial R)) (m n : ℕ) :
    (rescaleT c G).resultant (rescaleT c G).derivative m n =
      rescalePolyRingHom c (G.resultant G.derivative m n) := by
  rw [rescaleT_derivative]
  unfold Polynomial.resultant
  rw [RingHom.map_det (rescalePolyRingHom c)]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.sylvester, Matrix.of_apply,
    rescaleT, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
  refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
  · simp only [Fin.addCases_left]
    split_ifs <;> simp
  · simp only [Fin.addCases_right]
    split_ifs <;> simp

lemma rescaleT_resultant_coeff {R : Type*} [CommRing R] (c : R)
    (G : Polynomial (Polynomial R)) (m n k : ℕ) :
    ((rescaleT c G).resultant (rescaleT c G).derivative m n).coeff k =
      c ^ k * (G.resultant G.derivative m n).coeff k := by
  rw [rescaleT_resultant, rescalePolyRingHom_coeff]

end RescaleT

/-! ### 4. Rescaled Derivative-Order Lower Bound and Radius-to-Prefix Bridge -/

section RadiusBridge

/-- **Rescaled Derivative-Order Lower Bound**:
If `G ∈ O_v[T][Y]` is monic of `Y`-degree `d ≥ 1`, `y : ℕ → K` is a formal root of `G`,
`Δ` has order `ν`, `r = ord_T(G'(T, y(T))) ≤ ν`, and `v (y k) * (v c) ^ k ≤ 1` for all
`k ≤ ν - r` (with `c ≠ 0` and `v c ≤ 1`), then `v δ_ν * (v c) ^ (ν - r) ≤ v c_r`. -/
theorem val_delta_mul_pow_le_deriv_of_bounded
    {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀)
    {d ν r : ℕ} {G : Polynomial (Polynomial K)} {y : ℕ → K} {c : K}
    (hd : 1 ≤ d) (hmon : G.Monic) (hdeg : G.natDegree = d)
    (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1)
    (hδ_lt : ∀ k < ν, (G.resultant G.derivative d (d - 1)).coeff k = 0)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M))
    (hr_le : r ≤ ν)
    (hderiv_zero : ∀ k < r, (G.derivative.eval (seqTrunc y (r + 1))).coeff k = 0)
    (hcr_ne : (G.derivative.eval (seqTrunc y (r + 1))).coeff r ≠ 0)
    (hc_ne : c ≠ 0) (hc_le : v c ≤ 1)
    (hy_bdd : ∀ k ≤ ν - r, v (y k) * (v c) ^ k ≤ 1) :
    v ((G.resultant G.derivative d (d - 1)).coeff ν) * (v c) ^ (ν - r) ≤
      v ((G.derivative.eval (seqTrunc y (r + 1))).coeff r) := by
  let Gc := rescaleT c G
  let yc : ℕ → K := fun n => c ^ n * y n
  have hGc_deg : Gc.natDegree = d := by rw [rescaleT_natDegree c hmon, hdeg]
  have hGc_int : ∀ j k, v ((Gc.coeff j).coeff k) ≤ 1 := rescaleT_integral v hG hc_le
  have hGc_δ_lt : ∀ k < ν, (Gc.resultant Gc.derivative d (d - 1)).coeff k = 0 := by
    intro k hk
    rw [rescaleT_resultant_coeff, hδ_lt k hk, mul_zero]
  have hGc_root : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ Gc.eval (seqTrunc yc M) :=
    rescaleT_formal_root c hroot
  have hderiv_eq : ∀ k, (Gc.derivative.eval (seqTrunc yc (r + 1))).coeff k =
      c ^ k * (G.derivative.eval (seqTrunc y (r + 1))).coeff k := by
    intro k
    change ((rescaleT c G).derivative.eval (seqTrunc (fun n => c ^ n * y n) (r + 1))).coeff k = _
    rw [rescaleT_derivative, ← rescalePolyRingHom_seqTrunc, rescaleT_eval,
      rescalePolyRingHom_coeff]
  have hGc_deriv_zero : ∀ k < r, (Gc.derivative.eval (seqTrunc yc (r + 1))).coeff k = 0 := by
    intro k hk
    rw [hderiv_eq, hderiv_zero k hk, mul_zero]
  have hGc_cr_ne : (Gc.derivative.eval (seqTrunc yc (r + 1))).coeff r ≠ 0 := by
    rw [hderiv_eq]
    exact mul_ne_zero (pow_ne_zero r hc_ne) hcr_ne
  have hyc_le : ∀ k ≤ ν - r, v (yc k) ≤ 1 := by
    intro k hk
    change v (c ^ k * y k) ≤ 1
    rw [map_mul, map_pow, mul_comm]
    exact hy_bdd k hk
  have hres := val_delta_le_of_prefix_bound v hd hGc_deg hGc_int hGc_δ_lt hGc_root hr_le
    hGc_deriv_zero hGc_cr_ne (M := 1) le_rfl hyc_le
  rw [one_pow, one_mul, rescaleT_resultant_coeff, hderiv_eq, map_mul, map_mul, map_pow, map_pow] at hres
  have hsplit : (v c) ^ ν = (v c) ^ r * (v c) ^ (ν - r) := by
    rw [← pow_add, Nat.add_sub_of_le hr_le]
  rw [hsplit] at hres
  have hvr_ne : (v c) ^ r ≠ 0 := pow_ne_zero r ((v.ne_zero_iff).mpr hc_ne)
  have hres' : (v c) ^ r * (v ((G.resultant G.derivative d (d - 1)).coeff ν) * (v c) ^ (ν - r)) ≤
      (v c) ^ r * v ((G.derivative.eval (seqTrunc y (r + 1))).coeff r) := by
    calc (v c) ^ r * (v ((G.resultant G.derivative d (d - 1)).coeff ν) * (v c) ^ (ν - r))
        = (v c) ^ r * (v c) ^ (ν - r) * v ((G.resultant G.derivative d (d - 1)).coeff ν) := by
            rw [mul_comm (v ((G.resultant G.derivative d (d - 1)).coeff ν)), ← mul_assoc]
      _ ≤ (v c) ^ r * v ((G.derivative.eval (seqTrunc y (r + 1))).coeff r) := hres
  exact g0_le_of_mul_le_mul_left hres' hvr_ne

/-- **Local Single-Prime Radius-of-Boundedness Hypothesis**:
There exist universal constants `C, e : ℕ` such that for every number field `K`, finite place
`v`, monic `G ∈ O_v[T][Y]` of `Y`-degree `d ≥ 1` with discriminant order `ν` and leading
coefficient `δ_ν ≠ 0`, and formal power series root `y : ℕ → K` of `G`, the weighted sequence
`n ↦ v(y n) * v((δ_ν * d!)^(C * (d + ν + 1)^e))^n` is bounded above in `WithZero (Multiplicative ℤ)`. -/
def LocalRadiusBoundHyp : Prop :=
  ∃ C e : ℕ,
    ∀ (K : Type) [Field K] [NumberField K]
      (v : HeightOneSpectrum (NumberField.RingOfIntegers K))
      (d ν : ℕ) (G : Polynomial (Polynomial K)) (y : ℕ → K),
      1 ≤ d →
      G.Monic → G.natDegree = d →
      (∀ j k, v.valuation K ((G.coeff j).coeff k) ≤ 1) →
      (G.resultant G.derivative d (d - 1)).coeff ν ≠ 0 →
      (∀ k < ν, (G.resultant G.derivative d (d - 1)).coeff k = 0) →
      (∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M)) →
      ∃ B : WithZero (Multiplicative ℤ),
        ∀ n : ℕ,
          v.valuation K (y n) *
            (v.valuation K
              (((G.resultant G.derivative d (d - 1)).coeff ν * (d.factorial : K)) ^
                (C * (d + ν + 1) ^ e))) ^ n ≤ B

/-- **Radius-to-Prefix Bridge**: `LocalRadiusBoundHyp` implies `LocalPrefixValuationHyp`
(with exponent bumped from `e` to `e + 1`). -/
theorem localPrefixValuationHyp_of_radius_bound (h : LocalRadiusBoundHyp) :
    LocalPrefixValuationHyp := by
  obtain ⟨C, e, hrad⟩ := h
  refine ⟨C, e + 1, ?_⟩
  intro K _ _ v d ν G y hd hmon hdeg hG hδ_ne hδ_lt hroot n hn
  set δ := (G.resultant G.derivative d (d - 1)).coeff ν
  set c := (δ * (d.factorial : K)) ^ (C * (d + ν + 1) ^ e)
  have hδ_le : v.valuation K δ ≤ 1 := by
    let vv := v.valuation K
    let G₀ := ∑ j ∈ Finset.range (G.natDegree + 1),
      Polynomial.monomial j
        (∑ k ∈ Finset.range ((G.coeff j).natDegree + 1),
          Polynomial.monomial k (⟨(G.coeff j).coeff k, hG j k⟩ : vv.integer))
    have hmap_G₀ : mapBivPoly vv.integer.subtype G₀ = G := by
      ext j k
      rw [mapBivPoly_coeff]
      simp only [G₀, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hj : j ≤ G.natDegree
      · rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
          by_cases hk : k ≤ (G.coeff j).natDegree
          · rw [Finset.sum_eq_single k]
            · simp
            · intro s _ hs; simp [hs]
            · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
          · rw [Finset.sum_eq_zero]
            · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (G.coeff j).natDegree < k)]
            · intro s hs
              have hs_lt : s < (G.coeff j).natDegree + 1 := Finset.mem_range.mp hs
              simp [show s ≠ k by omega]
        · intro i _ hi; simp [hi]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
      · rw [Finset.sum_eq_zero]
        · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < j)]
        · intro i hi
          have hi_lt : i < G.natDegree + 1 := Finset.mem_range.mp hi
          simp [show i ≠ j by omega]
    have hres_map : (G₀.resultant G₀.derivative d (d - 1)).map vv.integer.subtype =
        G.resultant G.derivative d (d - 1) := by
      rw [← mapBivPoly_resultant, ← mapBivPoly_derivative, hmap_G₀]
    have hcoeff_eq : ((G₀.resultant G₀.derivative d (d - 1)).coeff ν : K) = δ := by
      have := congrArg (fun p : Polynomial K => p.coeff ν) hres_map
      simpa [Polynomial.coeff_map] using this
    rw [← hcoeff_eq]
    exact ((G₀.resultant G₀.derivative d (d - 1)).coeff ν).2
  have hfac_le : v.valuation K (d.factorial : K) ≤ 1 := val_natCast_le_one (v.valuation K) _
  have hc_le : v.valuation K c ≤ 1 := by
    rw [map_pow, map_mul]
    exact pow_le_one' (by simpa using mul_le_mul' hδ_le hfac_le) _
  obtain ⟨B, hB⟩ := hrad K v d ν G y hd hmon hdeg hG hδ_ne hδ_lt hroot
  have hall := gaussVal_root_le_one_of_heightOne_bounded K v hd hmon hdeg hG hroot hc_le ⟨B, hB⟩
  have hn_le : n ≤ d + ν + 1 := by omega
  have hpow_le : (v.valuation K c) ^ (d + ν + 1) ≤ (v.valuation K c) ^ n :=
    g0_pow_le_pow_of_le_one hc_le hn_le
  have hexp_eq : (δ * (d.factorial : K)) ^ (C * (d + ν + 1) ^ (e + 1)) = c ^ (d + ν + 1) := by
    simp only [c, ← pow_mul]
    congr 1
    rw [pow_succ]
    ring
  rw [hexp_eq, map_mul, map_pow, mul_comm]
  calc v.valuation K (y n) * (v.valuation K c) ^ (d + ν + 1)
      ≤ v.valuation K (y n) * (v.valuation K c) ^ n := mul_le_mul' le_rfl hpow_le
    _ ≤ 1 := hall n

end RadiusBridge

end Smale5
