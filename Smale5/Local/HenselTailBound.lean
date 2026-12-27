/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Local.LocalPrefixCases

/-! # Hensel estimates for the tail of a series

Taylor coefficients at a truncation of the root give bounds on the tail once the initial
coefficients are controlled.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Polynomial
open IsDedekindDomain

namespace Smale5

/-! ### 1. General Valuation Bounds and Exact Binomial Taylor Expansion -/

section HenselTail

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

lemma val_poly_mul_le {p q : Polynomial K} {Mp Mq : Γ₀}
    (hp : ∀ k, v (p.coeff k) ≤ Mp) (hq : ∀ k, v (q.coeff k) ≤ Mq) (k : ℕ) :
    v ((p * q).coeff k) ≤ Mp * Mq := by
  rw [Polynomial.coeff_mul]
  refine val_finset_sum_le v _ _ fun x _ => ?_
  rw [map_mul]
  exact mul_le_mul' (hp x.1) (hq x.2)

lemma val_poly_pow_le {p : Polynomial K} {M : Γ₀}
    (hp : ∀ k, v (p.coeff k) ≤ M) (j k : ℕ) :
    v ((p ^ j).coeff k) ≤ M ^ j := by
  induction j generalizing k with
  | zero =>
    rw [pow_zero, pow_zero, Polynomial.coeff_one]
    split_ifs <;> simp
  | succ j ih =>
    rw [pow_succ', pow_succ']
    exact val_poly_mul_le v hp ih k

lemma val_eval_biv_le {P : Polynomial (Polynomial K)} {p : Polynomial K} {M : Γ₀}
    (hM : 1 ≤ M) (hP : ∀ j k, v ((P.coeff j).coeff k) ≤ 1)
    (hp : ∀ k, v (p.coeff k) ≤ M) (r : ℕ) :
    v ((P.eval p).coeff r) ≤ M ^ P.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.finsetSum_coeff]
  refine val_finset_sum_le v _ _ fun j hj => ?_
  have hj_le : j ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : v ((P.coeff j * p ^ j).coeff r) ≤ 1 * M ^ j :=
    val_poly_mul_le v (hP j) (val_poly_pow_le v hp j) r
  rw [one_mul] at h1
  exact le_trans h1 (pow_le_pow_right₀ hM hj_le)

/-- Exact binomial Taylor coefficient of `G` at `a` of order `j`:
`taylorCoeff G a j = ∑ i = 0..deg(G), G_i * C(i, j) * a^(i - j)`. -/
def taylorCoeff {R : Type*} [CommRing R] (G : Polynomial R) (a : R) (j : ℕ) : R :=
  ∑ i ∈ Finset.range (G.natDegree + 1), G.coeff i * (Nat.choose i j : R) * a ^ (i - j)

lemma taylorCoeff_zero {R : Type*} [CommRing R] (G : Polynomial R) (a : R) :
    taylorCoeff G a 0 = G.eval a := by
  simp only [taylorCoeff, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero,
    Polynomial.eval_eq_sum_range]

lemma taylorCoeff_one {R : Type*} [CommRing R] (G : Polynomial R) (a : R) :
    taylorCoeff G a 1 = G.derivative.eval a := by
  simp only [taylorCoeff, Nat.choose_one_right]
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  have hcongr : ∑ k ∈ Finset.range G.natDegree,
      G.coeff (k + 1) * ((k + 1 : ℕ) : R) * a ^ (k + 1 - 1) =
      ∑ k ∈ Finset.range G.natDegree, G.derivative.coeff k * a ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_derivative, Nat.add_sub_cancel]
    push_cast
    ring
  rw [hcongr]
  rcases eq_or_ne G.natDegree 0 with h0 | hpos
  · rw [h0, Finset.range_zero, Finset.sum_empty]
    have hG : G = Polynomial.C (G.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    rw [hG, Polynomial.derivative_C, Polynomial.eval_zero]
  · have hlt : G.derivative.natDegree < G.natDegree :=
      Polynomial.natDegree_derivative_lt (by intro hG0; apply hpos; simp [hG0])
    exact (Polynomial.eval_eq_sum_range' hlt a).symm

lemma eval_add_eq_sum_taylorCoeff {R : Type*} [CommRing R] (G : Polynomial R) (a b : R) :
    G.eval (a + b) = ∑ j ∈ Finset.range (G.natDegree + 1), taylorCoeff G a j * b ^ j := by
  rw [Polynomial.eval_eq_sum_range]
  have hterm : ∀ i ∈ Finset.range (G.natDegree + 1),
      G.coeff i * (a + b) ^ i =
        ∑ j ∈ Finset.range (G.natDegree + 1),
          G.coeff i * (Nat.choose i j : R) * a ^ (i - j) * b ^ j := by
    intro i hi
    have hi_le : i ≤ G.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [add_comm a b, add_pow, Finset.mul_sum]
    have hsplit : ∑ j ∈ Finset.range (G.natDegree + 1),
        G.coeff i * (Nat.choose i j : R) * a ^ (i - j) * b ^ j =
      ∑ j ∈ Finset.range (i + 1),
        G.coeff i * (Nat.choose i j : R) * a ^ (i - j) * b ^ j := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
      have hgt : i < j := by
        rw [Finset.mem_range] at hj
        omega
      simp [Nat.choose_eq_zero_of_lt hgt]
    rw [hsplit]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [taylorCoeff, Finset.sum_mul]

lemma val_taylorCoeff_le {G : Polynomial (Polynomial K)} {a : Polynomial K} {M : Γ₀}
    (hM : 1 ≤ M) (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1)
    (ha : ∀ k, v (a.coeff k) ≤ M) (j s : ℕ) :
    v ((taylorCoeff G a j).coeff s) ≤ M ^ G.natDegree := by
  rw [taylorCoeff, Polynomial.finsetSum_coeff]
  refine val_finset_sum_le v _ _ fun i hi => ?_
  have hi_le : i ≤ G.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : ∀ k, v ((G.coeff i * ((Nat.choose i j : ℕ) : Polynomial K)).coeff k) ≤ 1 := by
    intro k
    rw [Polynomial.coeff_mul_natCast, map_mul]
    calc v ((G.coeff i).coeff k) * v ((Nat.choose i j : ℕ) : K)
        ≤ 1 * 1 := mul_le_mul' (hG i k) (val_natCast_le_one v _)
      _ = 1 := one_mul 1
  have h2 := val_poly_mul_le v h1 (val_poly_pow_le v ha (i - j)) s
  rw [one_mul] at h2
  exact le_trans h2 (pow_le_pow_right₀ hM (by omega))

/-! ### 2. Exact Derivative Order `r ≤ ν` and Sylvester Bézout Factor Bound -/

/-- Congruence of polynomial evaluation mod `X^N`: if `X^N ∣ p - q`, then `X^N ∣ P.eval p - P.eval q`. -/
lemma X_pow_dvd_eval_sub_of_dvd_sub {R : Type*} [CommRing R] (P : Polynomial (Polynomial R))
    {p q : Polynomial R} {N : ℕ} (h : (Polynomial.X : Polynomial R) ^ N ∣ p - q) :
    (Polynomial.X : Polynomial R) ^ N ∣ P.eval p - P.eval q := by
  have hsub : p - q ∣ P.eval p - P.eval q := Polynomial.sub_dvd_eval_sub p q P
  exact dvd_trans h hsub

/-- Truncation invariance of `P.eval (seqTrunc y M)` mod `X^N` whenever `k < M₁` and `k < M₂`. -/
lemma eval_seqTrunc_coeff_eq {R : Type*} [CommRing R] (P : Polynomial (Polynomial R))
    (y : ℕ → R) {M₁ M₂ k : ℕ} (hk1 : k < M₁) (hk2 : k < M₂) :
    (P.eval (seqTrunc y M₁)).coeff k = (P.eval (seqTrunc y M₂)).coeff k := by
  have hdiff : (Polynomial.X : Polynomial R) ^ (k + 1) ∣ seqTrunc y M₁ - seqTrunc y M₂ := by
    rw [Polynomial.X_pow_dvd_iff]
    intro i hi
    simp only [Polynomial.coeff_sub, seqTrunc_coeff]
    have h1 : i < M₁ := by omega
    have h2 : i < M₂ := by omega
    simp [h1, h2]
  have hev := X_pow_dvd_eval_sub_of_dvd_sub P hdiff
  have h0 := (Polynomial.X_pow_dvd_iff.mp hev) k (Nat.lt_succ_self k)
  rw [Polynomial.coeff_sub] at h0
  exact sub_eq_zero.mp h0

/-- **Existence of Exact Derivative Order `r ≤ ν`**:
For any `G ∈ K[T][Y]` of degree `d ≥ 1` with `(Res_Y(G, G', d, d-1)).coeff ν ≠ 0` and formal
root `y`, there exists a unique minimal `r ≤ ν` such that
`(G.derivative.eval (seqTrunc y (r + 1))).coeff r ≠ 0` and all lower coefficients vanish. -/
theorem exists_deriv_eval_order {d ν : ℕ} {G : Polynomial (Polynomial K)} {y : ℕ → K}
    (hd : 1 ≤ d) (hdeg : G.natDegree = d)
    (hΔ_ne : (G.resultant G.derivative d (d - 1)).coeff ν ≠ 0)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M)) :
    ∃ r ≤ ν,
      (∀ k < r, (G.derivative.eval (seqTrunc y (r + 1))).coeff k = 0) ∧
      (G.derivative.eval (seqTrunc y (r + 1))).coeff r ≠ 0 := by
  classical
  have hderiv_deg : G.derivative.natDegree ≤ d - 1 := by
    rw [← hdeg]; exact Polynomial.natDegree_derivative_le G
  obtain ⟨U, V, _, _, hbez⟩ := sylvester_bezout_identity
    (f := G) (g := G.derivative) (m := d) (n := d - 1)
    (by omega) (le_of_eq hdeg) hderiv_deg
  set y_nu := seqTrunc y (ν + 1)
  have hev_bez : (U.eval y_nu) * (G.eval y_nu) + (V.eval y_nu) * (G.derivative.eval y_nu) =
      G.resultant G.derivative d (d - 1) := by
    have h := congrArg (fun P => P.eval y_nu) hbez
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using h
  have hex : ∃ r ≤ ν, (G.derivative.eval y_nu).coeff r ≠ 0 := by
    by_contra hall
    push Not at hall
    have hdvd_deriv : (Polynomial.X : Polynomial K) ^ (ν + 1) ∣ G.derivative.eval y_nu := by
      rw [Polynomial.X_pow_dvd_iff]
      intro k hk
      exact hall k (by omega)
    have hdvd_G : (Polynomial.X : Polynomial K) ^ (ν + 1) ∣ G.eval y_nu := hroot (ν + 1)
    have hdvd_Δ : (Polynomial.X : Polynomial K) ^ (ν + 1) ∣ G.resultant G.derivative d (d - 1) := by
      rw [← hev_bez]
      exact dvd_add (dvd_mul_of_dvd_right hdvd_G _) (dvd_mul_of_dvd_right hdvd_deriv _)
    exact hΔ_ne ((Polynomial.X_pow_dvd_iff.mp hdvd_Δ) ν (Nat.lt_succ_self ν))
  let r := Nat.find hex
  have hr_spec : r ≤ ν ∧ (G.derivative.eval y_nu).coeff r ≠ 0 := Nat.find_spec hex
  have hr_min : ∀ k < r, (G.derivative.eval y_nu).coeff k = 0 := by
    intro k hk
    have hnot := Nat.find_min hex hk
    push Not at hnot
    exact hnot (by omega)
  refine ⟨r, hr_spec.1, ?_, ?_⟩
  · intro k hk
    rw [eval_seqTrunc_coeff_eq G.derivative y (by omega : k < r + 1) (by omega : k < ν + 1)]
    exact hr_min k hk
  · rw [eval_seqTrunc_coeff_eq G.derivative y (Nat.lt_succ_self r) (by omega : r < ν + 1)]
    exact hr_spec.2

/-- **Sylvester Bézout Lower Bound on `v c_r`**:
If `r ≤ ν` is the exact `T`-order of `G'(T, y(T))` with nonzero leading coefficient `c_r`,
and `∀ k ≤ ν - r, v (y k) ≤ M` (with `1 ≤ M`), then `v (Δ.coeff ν) ≤ M ^ (d - 1) * v c_r`. -/
theorem val_delta_le_of_prefix_bound {d ν r : ℕ} {G : Polynomial (Polynomial K)} {y : ℕ → K}
    {M : Γ₀} (hd : 1 ≤ d) (hdeg : G.natDegree = d)
    (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1)
    (hΔ_lt : ∀ k < ν, (G.resultant G.derivative d (d - 1)).coeff k = 0)
    (hroot : ∀ M', (Polynomial.X : Polynomial K) ^ M' ∣ G.eval (seqTrunc y M'))
    (hr_le : r ≤ ν)
    (hderiv_zero : ∀ k < r, (G.derivative.eval (seqTrunc y (r + 1))).coeff k = 0)
    (hcr_ne : (G.derivative.eval (seqTrunc y (r + 1))).coeff r ≠ 0)
    (hM : 1 ≤ M) (hy_pre : ∀ k ≤ ν - r, v (y k) ≤ M) :
    v ((G.resultant G.derivative d (d - 1)).coeff ν) ≤
      M ^ (d - 1) * v ((G.derivative.eval (seqTrunc y (r + 1))).coeff r) := by
  have hderiv_deg : G.derivative.natDegree ≤ d - 1 := by
    rw [← hdeg]; exact Polynomial.natDegree_derivative_le G
  -- Lift `G` to `v.integer[T][Y]` to get `O_v`-integral Bézout cofactors with `V.natDegree ≤ d - 1`.
  let G₀ := ∑ j ∈ Finset.range (G.natDegree + 1),
    Polynomial.monomial j
      (∑ k ∈ Finset.range ((G.coeff j).natDegree + 1),
        Polynomial.monomial k (⟨(G.coeff j).coeff k, hG j k⟩ : v.integer))
  have hmap_G₀ : mapBivPoly v.integer.subtype G₀ = G := by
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
  have hmap_inj : Function.Injective (Polynomial.mapRingHom v.integer.subtype) :=
    fun p q hpq => Polynomial.map_injective _ Subtype.val_injective hpq
  have hG₀_deg : G₀.natDegree ≤ d := by
    have h1 : (mapBivPoly v.integer.subtype G₀).natDegree = G₀.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hmap_inj G₀
    rw [hmap_G₀, hdeg] at h1; omega
  have hD₀_deg : G₀.derivative.natDegree ≤ d - 1 := by
    have h1 : (mapBivPoly v.integer.subtype G₀.derivative).natDegree = G₀.derivative.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hmap_inj G₀.derivative
    rw [← mapBivPoly_derivative, hmap_G₀] at h1; omega
  obtain ⟨U₀, V₀, _, hV₀_deg, hbez₀⟩ := sylvester_bezout_identity (m := d) (n := d - 1)
    (by omega) hG₀_deg hD₀_deg
  let U := mapBivPoly v.integer.subtype U₀
  let V := mapBivPoly v.integer.subtype V₀
  have hV_val : ∀ j k, v ((V.coeff j).coeff k) ≤ 1 := fun j k => by
    rw [mapBivPoly_coeff]; exact ((V₀.coeff j).coeff k).2
  have hV_deg : V.natDegree ≤ d - 1 := by
    have h1 : V.natDegree = V₀.natDegree := Polynomial.natDegree_map_eq_of_injective hmap_inj V₀
    omega
  have hbez : U * G + V * G.derivative = Polynomial.C (G.resultant G.derivative d (d - 1)) := by
    have h := congrArg (mapBivPoly v.integer.subtype) hbez₀
    rw [map_add, map_mul, map_mul, ← mapBivPoly_derivative, hmap_G₀] at h
    rw [h]
    change Polynomial.map (Polynomial.mapRingHom v.integer.subtype)
        (Polynomial.C (G₀.resultant G₀.derivative d (d - 1))) =
      Polynomial.C (G.resultant G.derivative d (d - 1))
    rw [Polynomial.map_C]
    congr 1
    change (G₀.resultant G₀.derivative d (d - 1)).map v.integer.subtype =
      G.resultant G.derivative d (d - 1)
    rw [← mapBivPoly_resultant, ← mapBivPoly_derivative, hmap_G₀]
  set y_nu := seqTrunc y (ν + 1)
  have hev_bez : (U.eval y_nu) * (G.eval y_nu) + (V.eval y_nu) * (G.derivative.eval y_nu) =
      G.resultant G.derivative d (d - 1) := by
    have h := congrArg (fun P => P.eval y_nu) hbez
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using h
  have hderiv_nu_lt : ∀ k < r, (G.derivative.eval y_nu).coeff k = 0 := by
    intro k hk
    rw [eval_seqTrunc_coeff_eq G.derivative y (by omega : k < ν + 1) (by omega : k < r + 1)]
    exact hderiv_zero k hk
  have hderiv_nu_r : (G.derivative.eval y_nu).coeff r =
      (G.derivative.eval (seqTrunc y (r + 1))).coeff r :=
    eval_seqTrunc_coeff_eq G.derivative y (by omega : r < ν + 1) (Nat.lt_succ_self r)
  have hUG_zero : ∀ k ≤ ν, ((U.eval y_nu) * (G.eval y_nu)).coeff k = 0 := by
    intro k hk
    have hdvd : (Polynomial.X : Polynomial K) ^ (ν + 1) ∣ (U.eval y_nu) * (G.eval y_nu) :=
      dvd_mul_of_dvd_right (hroot (ν + 1)) _
    exact (Polynomial.X_pow_dvd_iff.mp hdvd) k (by omega)
  -- Show `(V.eval y_nu).coeff j = 0` for all `j < ν - r`.
  have hV_zero : ∀ j < ν - r, (V.eval y_nu).coeff j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      have hcoeff := congrArg (fun p : Polynomial K => p.coeff (j + r)) hev_bez
      rw [Polynomial.coeff_add, hUG_zero (j + r) (by omega), zero_add, hΔ_lt (j + r) (by omega),
        Polynomial.coeff_mul] at hcoeff
      rw [Finset.sum_eq_single (j, r)] at hcoeff
      · rw [hderiv_nu_r] at hcoeff
        exact (mul_eq_zero.mp hcoeff).resolve_right hcr_ne
      · intro x hx hne
        have hxsum := Finset.mem_antidiagonal.mp hx
        by_cases hx2 : x.2 < r
        · rw [hderiv_nu_lt x.2 hx2, mul_zero]
        · have hx1_lt : x.1 < j := by
            by_contra hge
            have hx1_eq : x.1 = j := by omega
            have hx2_eq : x.2 = r := by omega
            exact hne (Prod.ext hx1_eq hx2_eq)
          rw [ih x.1 hx1_lt (by omega), zero_mul]
      · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))
  -- Extract `Δ.coeff ν = (V.eval y_nu).coeff (ν - r) * c_r`.
  have hΔ_eq : (G.resultant G.derivative d (d - 1)).coeff ν =
      (V.eval y_nu).coeff (ν - r) * (G.derivative.eval (seqTrunc y (r + 1))).coeff r := by
    have hcoeff := congrArg (fun p : Polynomial K => p.coeff ν) hev_bez
    rw [Polynomial.coeff_add, hUG_zero ν (le_refl ν), zero_add, Polynomial.coeff_mul] at hcoeff
    rw [Finset.sum_eq_single (ν - r, r)] at hcoeff
    · rw [hderiv_nu_r] at hcoeff
      exact hcoeff.symm
    · intro x hx hne
      have hxsum := Finset.mem_antidiagonal.mp hx
      by_cases hx2 : x.2 < r
      · rw [hderiv_nu_lt x.2 hx2, mul_zero]
      · have hx1_lt : x.1 < ν - r := by
          by_contra hge
          have hx1_eq : x.1 = ν - r := by omega
          have hx2_eq : x.2 = r := by omega
          exact hne (Prod.ext hx1_eq hx2_eq)
        rw [hV_zero x.1 hx1_lt, zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr (by omega)))
  rw [hΔ_eq, map_mul]
  have hV_eq : (V.eval y_nu).coeff (ν - r) = (V.eval (seqTrunc y (ν - r + 1))).coeff (ν - r) :=
    eval_seqTrunc_coeff_eq V y (by omega : ν - r < ν + 1) (Nat.lt_succ_self (ν - r))
  rw [hV_eq]
  have hy_trunc : ∀ k, v ((seqTrunc y (ν - r + 1)).coeff k) ≤ M := by
    intro k
    rw [seqTrunc_coeff]
    split_ifs with hk
    · exact hy_pre k (by omega)
    · rw [map_zero]; exact zero_le
  have hV_bound : v ((V.eval (seqTrunc y (ν - r + 1))).coeff (ν - r)) ≤ M ^ (d - 1) :=
    le_trans (val_eval_biv_le v hM hV_val hy_trunc (ν - r)) (pow_le_pow_right₀ hM hV_deg)
  exact mul_le_mul_of_nonneg_right hV_bound zero_le

/-! ### 3. General Hensel Tail Valuation Bound (All `d ≥ 1`, All `r : ℕ`, All `k : ℕ`) -/

/-- Helper: if `∀ t < k, v c ^ (2 * t + 1) * v (z t) ≤ B ^ (2 * t + 1)` (for `z` supported on `< k`),
then for every `j ≥ 1` and every `m < k`,
`v c ^ (2 * m + j) * v ((z ^ j).coeff m) ≤ B ^ (2 * m + j)`. -/
private lemma val_pow_tail_coeff_le {c : K} {B : Γ₀} {z : Polynomial K} {k : ℕ}
    (hz : ∀ t < k, v c ^ (2 * t + 1) * v (z.coeff t) ≤ B ^ (2 * t + 1)) :
    ∀ j ≥ 1, ∀ m < k, v c ^ (2 * m + j) * v ((z ^ j).coeff m) ≤ B ^ (2 * m + j) := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    intro m hm
    rcases j with _ | j
    · simpa [pow_one] using hz m hm
    · rw [pow_succ', Polynomial.coeff_mul]
      have hsum := val_finset_sum_le v (Finset.antidiagonal m)
        (fun x => c ^ (2 * m + (j + 2)) * (z.coeff x.1 * (z ^ (j + 1)).coeff x.2))
        (M := B ^ (2 * m + (j + 2)))
      have hterm : ∀ x ∈ Finset.antidiagonal m,
          v (c ^ (2 * m + (j + 2)) * (z.coeff x.1 * (z ^ (j + 1)).coeff x.2)) ≤
            B ^ (2 * m + (j + 2)) := by
        intro x hx
        have hxsum := Finset.mem_antidiagonal.mp hx
        have hx1 : x.1 < k := by omega
        have hx2 : x.2 < k := by omega
        have h1 := hz x.1 hx1
        have h2 := ih (Nat.succ_pos j) x.2 hx2
        have hexp : 2 * m + (j + 2) = (2 * x.1 + 1) + (2 * x.2 + (j + 1)) := by omega
        rw [hexp, pow_add, map_mul, map_mul, map_mul, map_pow, map_pow]
        calc v c ^ (2 * x.1 + 1) * v c ^ (2 * x.2 + (j + 1)) * (v (z.coeff x.1) * v ((z ^ (j + 1)).coeff x.2))
            = (v c ^ (2 * x.1 + 1) * v (z.coeff x.1)) *
              (v c ^ (2 * x.2 + (j + 1)) * v ((z ^ (j + 1)).coeff x.2)) := by ac_rfl
          _ ≤ B ^ (2 * x.1 + 1) * B ^ (2 * x.2 + (j + 1)) := mul_le_mul' h1 h2
          _ = B ^ ((2 * x.1 + 1) + (2 * x.2 + (j + 1))) := (pow_add B _ _).symm
      have hbound := hsum hterm
      rw [← Finset.mul_sum, map_mul, map_pow] at hbound
      exact hbound

/-- **General Hensel Tail Valuation Bound**:
For any `G ∈ O_v[T][Y]` of degree `d ≥ 1`, any formal root `y : ℕ → K` of `G`, any `r : ℕ`
such that `G'(T, y)` has `T`-order `r` with leading coefficient `c_r`, and any `M ≥ 1`
bounding `v (y k) ≤ M` for `k ≤ r`, **every** tail coefficient `y (r + 1 + k)` (`k : ℕ`)
satisfies:
`v (c_r ^ (2 * k + 1) * y (r + 1 + k)) ≤ M ^ (d * (2 * k + 1))`. -/
theorem local_hensel_tail_bound {d r : ℕ} {G : Polynomial (Polynomial K)} {y : ℕ → K}
    {M : Γ₀} (hdeg : G.natDegree = d)
    (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1)
    (hroot : ∀ M', (Polynomial.X : Polynomial K) ^ M' ∣ G.eval (seqTrunc y M'))
    (hderiv_zero : ∀ k < r, (G.derivative.eval (seqTrunc y (r + 1))).coeff k = 0)
    (hM : 1 ≤ M) (hy_pre : ∀ k ≤ r, v (y k) ≤ M) :
    ∀ k : ℕ,
      v (((G.derivative.eval (seqTrunc y (r + 1))).coeff r) ^ (2 * k + 1) * y (r + 1 + k)) ≤
        M ^ (d * (2 * k + 1)) := by
  set y_r : Polynomial K := seqTrunc y (r + 1)
  set c_r : K := (G.derivative.eval y_r).coeff r
  set B : Γ₀ := M ^ d
  have hB_ge : 1 ≤ B := one_le_pow₀ hM
  have hy_r_val : ∀ k, v (y_r.coeff k) ≤ M := by
    intro k
    rw [seqTrunc_coeff]
    split_ifs with hk
    · exact hy_pre k (by omega)
    · rw [map_zero]; exact zero_le
  have htaylor_val : ∀ j s, v ((taylorCoeff G y_r j).coeff s) ≤ B := by
    intro j s
    have h := val_taylorCoeff_le v hM hG hy_r_val j s
    rwa [hdeg] at h
  have hcr_le_B : v c_r ≤ B := by
    have h := htaylor_val 1 r
    rwa [taylorCoeff_one] at h
  -- Strong induction on `k`.
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    -- Expand `G.eval (seqTrunc y (2 * r + k + 2))` around `y_r = seqTrunc y (r + 1)`.
    set N := 2 * r + 1 + k
    set y_ext : Polynomial K := seqTrunc y (N + 1)
    set z_poly : Polynomial K :=
      ∑ t ∈ Finset.range (N + 1 - (r + 1)), Polynomial.monomial t (y (r + 1 + t))
    have hz_coeff : ∀ t, z_poly.coeff t = if t < N + 1 - (r + 1) then y (r + 1 + t) else 0 := by
      intro t
      simp only [z_poly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      split_ifs with ht
      · rw [Finset.sum_eq_single t]
        · simp
        · intro i _ hi; simp [hi]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr ht))
      · rw [Finset.sum_eq_zero]
        intro i hi
        have hi_lt : i < N + 1 - (r + 1) := Finset.mem_range.mp hi
        simp [show i ≠ t by omega]
    have hy_ext_eq : y_ext = y_r + Polynomial.X ^ (r + 1) * z_poly := by
      ext s
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', seqTrunc_coeff, seqTrunc_coeff]
      by_cases hs : s < r + 1
      · have hsN : s < N + 1 := by omega
        have hnot : ¬ r + 1 ≤ s := by omega
        simp [hs, hsN, hnot]
      · have hge : r + 1 ≤ s := by omega
        simp only [hs, ↓reduceIte, zero_add, hge, hz_coeff]
        by_cases hsN : s < N + 1
        · rw [ite_eq_left hsN, ite_eq_left (by omega : s - (r + 1) < N + 1 - (r + 1)),
            show r + 1 + (s - (r + 1)) = s by omega]
        · rw [ite_eq_right hsN, ite_eq_right (by omega : ¬ s - (r + 1) < N + 1 - (r + 1))]
    -- Extract the `X^N` coefficient of `G.eval y_ext = 0` (since `X^(N+1) ∣ G.eval y_ext`).
    have hev_zero : (G.eval y_ext).coeff N = 0 :=
      (Polynomial.X_pow_dvd_iff.mp (hroot (N + 1))) N (Nat.lt_succ_self N)
    rw [hy_ext_eq, eval_add_eq_sum_taylorCoeff, hdeg, Polynomial.finsetSum_coeff] at hev_zero
    -- Split the `j = 0`, `j = 1`, and `j ≥ 2` terms.
    have hsplit_j : ∑ j ∈ Finset.range (d + 1),
        (taylorCoeff G y_r j * (Polynomial.X ^ (r + 1) * z_poly) ^ j).coeff N =
      (taylorCoeff G y_r 0).coeff N +
      (taylorCoeff G y_r 1 * (Polynomial.X ^ (r + 1) * z_poly)).coeff N +
      ∑ j ∈ (Finset.range (d + 1)).filter (fun j => 2 ≤ j),
        (taylorCoeff G y_r j * (Polynomial.X ^ (r + 1) * z_poly) ^ j).coeff N := by
      rcases d with _ | d'
      · have hG0 : G = Polynomial.C (G.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
        have hf0 : ((Finset.range (0 + 1)).filter (fun j => 2 ≤ j)) = ∅ := by decide
        rw [hf0, Finset.sum_empty, add_zero, Finset.range_one, Finset.sum_singleton,
          pow_zero, mul_one, taylorCoeff_one, hG0, Polynomial.derivative_C, Polynomial.eval_zero,
          zero_mul, Polynomial.coeff_zero, add_zero]
      · have h0_mem : 0 ∈ Finset.range (d' + 1 + 1) := Finset.mem_range.mpr (by omega)
        have h1_mem : 1 ∈ Finset.range (d' + 1 + 1) := Finset.mem_range.mpr (by omega)
        rw [← Finset.add_sum_erase _ _ h0_mem]
        have h1_er : 1 ∈ (Finset.range (d' + 1 + 1)).erase 0 :=
          Finset.mem_erase.mpr ⟨by omega, h1_mem⟩
        rw [← Finset.add_sum_erase _ _ h1_er]
        simp only [pow_zero, mul_one, pow_one]
        rw [← add_assoc]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_filter]
        omega
    rw [hsplit_j] at hev_zero
    -- Split the `j = 1` term into `c_r * y (r + 1 + k)` plus the lower `t < k` terms.
    have hj1_split :
        (taylorCoeff G y_r 1 * (Polynomial.X ^ (r + 1) * z_poly)).coeff N =
          c_r * y (r + 1 + k) +
          ∑ x ∈ (Finset.antidiagonal N).erase (r, r + 1 + k),
            (G.derivative.eval y_r).coeff x.1 * (Polynomial.X ^ (r + 1) * z_poly).coeff x.2 := by
      rw [taylorCoeff_one, Polynomial.coeff_mul]
      have hmem : (r, r + 1 + k) ∈ Finset.antidiagonal N :=
        Finset.mem_antidiagonal.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ hmem]
      congr 1
      rw [Polynomial.coeff_X_pow_mul', ite_eq_left (by omega : r + 1 ≤ r + 1 + k),
        Nat.add_sub_cancel_left, hz_coeff, ite_eq_left (by omega : k < N + 1 - (r + 1))]
    rw [hj1_split] at hev_zero
    -- Isolate `c_r * y (r + 1 + k)`.
    have hcr_y_eq : c_r * y (r + 1 + k) =
        -( (taylorCoeff G y_r 0).coeff N +
           (∑ x ∈ (Finset.antidiagonal N).erase (r, r + 1 + k),
             (G.derivative.eval y_r).coeff x.1 * (Polynomial.X ^ (r + 1) * z_poly).coeff x.2) +
           (∑ j ∈ (Finset.range (d + 1)).filter (fun j => 2 ≤ j),
             (taylorCoeff G y_r j * (Polynomial.X ^ (r + 1) * z_poly) ^ j).coeff N) ) := by
      have h0 : c_r * y (r + 1 + k) +
          ( (taylorCoeff G y_r 0).coeff N +
            (∑ x ∈ (Finset.antidiagonal N).erase (r, r + 1 + k),
              (G.derivative.eval y_r).coeff x.1 * (Polynomial.X ^ (r + 1) * z_poly).coeff x.2) +
            (∑ j ∈ (Finset.range (d + 1)).filter (fun j => 2 ≤ j),
              (taylorCoeff G y_r j * (Polynomial.X ^ (r + 1) * z_poly) ^ j).coeff N) ) = 0 := by
        linear_combination hev_zero
      exact eq_neg_of_add_eq_zero_left h0
    -- Multiply by `c_r ^ (2 * k)` and bound each of the three pieces by `B ^ (2 * k + 1)`.
    have hgoal_eq : c_r ^ (2 * k + 1) * y (r + 1 + k) = c_r ^ (2 * k) * (c_r * y (r + 1 + k)) := by
      rw [pow_succ]; ring
    rw [hgoal_eq, hcr_y_eq, mul_neg, Valuation.map_neg, mul_add, mul_add]
    have hB_pow : M ^ (d * (2 * k + 1)) = B ^ (2 * k + 1) := by
      simp only [B, pow_mul]
    rw [hB_pow]
    refine le_trans (v.map_add _ _) (max_le (le_trans (v.map_add _ _) (max_le ?_ ?_)) ?_)
    · -- Piece 1: `j = 0` term.
      rw [map_mul, map_pow]
      calc v c_r ^ (2 * k) * v ((taylorCoeff G y_r 0).coeff N)
          ≤ B ^ (2 * k) * B := mul_le_mul' (pow_le_pow_left' hcr_le_B _) (htaylor_val 0 N)
        _ = B ^ (2 * k + 1) := (pow_succ B (2 * k)).symm
    · -- Piece 2: `j = 1` lower terms (`t < k`).
      rw [Finset.mul_sum]
      refine val_finset_sum_le v _ _ fun x hx => ?_
      have hne : x ≠ (r, r + 1 + k) := (Finset.mem_erase.mp hx).1
      have hxsum := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
      by_cases hx1 : x.1 < r
      · rw [hderiv_zero x.1 hx1, zero_mul, mul_zero, map_zero]; exact zero_le
      · by_cases hx2 : x.2 < r + 1
        · rw [Polynomial.coeff_X_pow_mul', ite_eq_right (by omega : ¬ r + 1 ≤ x.2),
            mul_zero, mul_zero, map_zero]
          exact zero_le
        · set t := x.2 - (r + 1)
          have ht_lt : t < k := by
            by_contra hge
            have hx1_eq : x.1 = r := by omega
            have hx2_eq : x.2 = r + 1 + k := by omega
            exact hne (Prod.ext hx1_eq hx2_eq)
          have hcoeff_x2 : (Polynomial.X ^ (r + 1) * z_poly).coeff x.2 = y (r + 1 + t) := by
            rw [Polynomial.coeff_X_pow_mul', ite_eq_left (by omega : r + 1 ≤ x.2),
              hz_coeff, ite_eq_left (by omega : t < N + 1 - (r + 1))]
          rw [hcoeff_x2]
          have hih := ih t ht_lt
          rw [map_mul, map_pow] at hih
          have hB_t : M ^ (d * (2 * t + 1)) = B ^ (2 * t + 1) := by simp only [B, pow_mul]
          rw [hB_t] at hih
          have hrem : 2 * k = (2 * t + 1) + (2 * k - (2 * t + 1)) := by omega
          have hderiv_val : v ((G.derivative.eval y_r).coeff x.1) ≤ B := by
            have h := htaylor_val 1 x.1; rwa [taylorCoeff_one] at h
          have hc_eq : c_r ^ (2 * k) = c_r ^ (2 * t + 1) * c_r ^ (2 * k - (2 * t + 1)) := by
            rw [← pow_add, ← hrem]
          have hB_eq : B ^ (2 * t + 1) * B ^ (2 * k - (2 * t + 1)) * B = B ^ (2 * k + 1) := by
            rw [← pow_add, ← hrem, ← pow_succ]
          rw [hc_eq, map_mul, map_mul, map_mul, map_pow, map_pow]
          calc v c_r ^ (2 * t + 1) * v c_r ^ (2 * k - (2 * t + 1)) *
                (v ((G.derivative.eval y_r).coeff x.1) * v (y (r + 1 + t)))
              = (v c_r ^ (2 * t + 1) * v (y (r + 1 + t))) *
                v c_r ^ (2 * k - (2 * t + 1)) * v ((G.derivative.eval y_r).coeff x.1) := by ac_rfl
            _ ≤ B ^ (2 * t + 1) * B ^ (2 * k - (2 * t + 1)) * B :=
                mul_le_mul' (mul_le_mul' hih (pow_le_pow_left' hcr_le_B _)) hderiv_val
            _ = B ^ (2 * k + 1) := hB_eq
    · -- Piece 3: `j ≥ 2` terms.
      rw [Finset.mul_sum]
      refine val_finset_sum_le v _ _ fun j hj => ?_
      have hj2 : 2 ≤ j := (Finset.mem_filter.mp hj).2
      rw [mul_pow, ← pow_mul, ← mul_assoc, Polynomial.coeff_mul, Finset.mul_sum]
      refine val_finset_sum_le v _ _ fun x hx => ?_
      have hxsum := Finset.mem_antidiagonal.mp hx
      -- Factor `X ^ ((r + 1) * j)` out of `taylorCoeff G y_r j * X ^ ((r + 1) * j)`.
      rw [mul_comm (taylorCoeff G y_r j) _, Polynomial.coeff_X_pow_mul']
      by_cases hx1 : (r + 1) * j ≤ x.1
      · simp only [hx1, ↓reduceIte]
        -- Here `x.2 = N - x.1 ≤ N - (r + 1) * j = k - ((j - 2) * r + j - 1) ≤ k - (j - 1) < k`.
        have hx2_le : x.2 + (j - 1) ≤ k := by
          have : (r + 1) * j ≥ 2 * r + j := by nlinarith
          omega
        have hx2_lt : x.2 < k := by omega
        have hz_ih : ∀ t < k, v c_r ^ (2 * t + 1) * v (z_poly.coeff t) ≤ B ^ (2 * t + 1) := by
          intro t ht
          rw [hz_coeff, ite_eq_left (by omega : t < N + 1 - (r + 1))]
          have h := ih t ht
          rw [map_mul, map_pow] at h
          have hBt : M ^ (d * (2 * t + 1)) = B ^ (2 * t + 1) := by simp only [B, pow_mul]
          rwa [hBt] at h
        have hpow_z := val_pow_tail_coeff_le v hz_ih j (by omega) x.2 hx2_lt
        have h2m_le : 2 * x.2 + j ≤ 2 * k := by omega
        have hrem : 2 * k = (2 * x.2 + j) + (2 * k - (2 * x.2 + j)) := by omega
        have hc_eq : c_r ^ (2 * k) = c_r ^ (2 * x.2 + j) * c_r ^ (2 * k - (2 * x.2 + j)) := by
          rw [← pow_add, ← hrem]
        have hB_eq : B ^ (2 * x.2 + j) * B ^ (2 * k - (2 * x.2 + j)) * B = B ^ (2 * k + 1) := by
          rw [← pow_add, ← hrem, ← pow_succ]
        rw [hc_eq, map_mul, map_mul, map_mul, map_pow, map_pow]
        calc v c_r ^ (2 * x.2 + j) * v c_r ^ (2 * k - (2 * x.2 + j)) *
              (v ((taylorCoeff G y_r j).coeff (x.1 - (r + 1) * j)) * v ((z_poly ^ j).coeff x.2))
            = (v c_r ^ (2 * x.2 + j) * v ((z_poly ^ j).coeff x.2)) *
              v c_r ^ (2 * k - (2 * x.2 + j)) *
              v ((taylorCoeff G y_r j).coeff (x.1 - (r + 1) * j)) := by ac_rfl
          _ ≤ B ^ (2 * x.2 + j) * B ^ (2 * k - (2 * x.2 + j)) * B :=
              mul_le_mul' (mul_le_mul' hpow_z (pow_le_pow_left' hcr_le_B _)) (htaylor_val j _)
          _ = B ^ (2 * k + 1) := hB_eq
      · simp only [hx1, ↓reduceIte, zero_mul, mul_zero, map_zero]
        exact zero_le

/-! ### 4. Corollaries: `r = 0` All-`n` Bound and Qualitative Eisenstein Convergence -/

/-- **`r = 0` All-`n` Bound (All `d ≥ 1`, All `ν : ℕ`)**:
For any monic `G ∈ O_v[T][Y]` and any formal root `y : ℕ → K` with `a = G'(0, y 0) ≠ 0`,
`v (a ^ (2 * n) * y n) ≤ 1` for **all** `n : ℕ` (generalizing `local_nu_zero_all_n_bound`
to arbitrary discriminant order `ν ≥ 0`). -/
theorem local_r_zero_all_n_bound {d : ℕ} {G : Polynomial (Polynomial K)} {y : ℕ → K}
    (hmon : G.Monic) (hdeg : G.natDegree = d)
    (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M)) :
    ∀ n : ℕ,
      v (((G.derivative.eval (seqTrunc y 1)).coeff 0) ^ (2 * n) * y n) ≤ 1 := by
  have hy0 : v (y 0) ≤ 1 := local_val_y_zero_le_one v hmon hG (hroot 1)
  have ha_le : v ((G.derivative.eval (seqTrunc y 1)).coeff 0) ≤ 1 := by
    refine val_eval_biv_le_one v (val_deriv_biv_le_one v hG) ?_ 0
    intro k
    rw [seqTrunc_coeff]
    split_ifs with hk
    · have hk0 : k = 0 := by omega
      subst hk0; exact hy0
    · rw [map_zero]; exact zero_le
  intro n
  rcases n with _ | k
  · simpa using hy0
  · have h := local_hensel_tail_bound v (r := 0) hdeg hG hroot
      (fun j hj => by omega) (le_refl 1)
      (fun j hj => by rw [Nat.le_zero.mp hj]; exact hy0) k
    simp only [one_pow, zero_add] at h
    rw [add_comm 1 k] at h
    have hexp : 2 * (k + 1) = 1 + (2 * k + 1) := by omega
    rw [hexp, pow_add, pow_one, mul_assoc, map_mul]
    calc v ((G.derivative.eval (seqTrunc y 1)).coeff 0) *
          v (((G.derivative.eval (seqTrunc y 1)).coeff 0) ^ (2 * k + 1) * y (k + 1))
        ≤ 1 * 1 := mul_le_mul' ha_le h
      _ = 1 := one_mul 1

/-- **Qualitative Eisenstein Bound (All `d ≥ 1`, All `ν : ℕ`, All `n : ℕ`)**:
For any `G ∈ O_v[T][Y]` of degree `d ≥ 1` with `(Res_Y(G, G', d, d-1)).coeff ν ≠ 0` and any
formal root `y : ℕ → K` of `G`, there exists a nonzero `c ∈ K` (`v c ≤ 1`) and `B ≥ 1` such
that `v (c ^ (2 * n) * y n) ≤ B ^ (2 * n)` for all `n : ℕ`. -/
theorem local_qualitative_eisenstein {d ν : ℕ} {G : Polynomial (Polynomial K)} {y : ℕ → K}
    (hd : 1 ≤ d) (hdeg : G.natDegree = d)
    (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1)
    (hΔ_ne : (G.resultant G.derivative d (d - 1)).coeff ν ≠ 0)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M)) :
    ∃ (c : K) (B : Γ₀), c ≠ 0 ∧ 1 ≤ B ∧
      ∀ n : ℕ, v (c ^ (2 * n) * y n) ≤ B ^ (2 * n + 1) := by
  classical
  obtain ⟨r, _, hderiv_zero, hcr_ne⟩ := exists_deriv_eval_order (K := K) hd hdeg hΔ_ne hroot
  set c_r : K := (G.derivative.eval (seqTrunc y (r + 1))).coeff r
  -- Let `M = max 1 (max_{k ≤ r} v (y k))`.
  let M : Γ₀ := (Finset.range (r + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩
    (fun k => max 1 (v (y k)))
  have hM_ge : 1 ≤ M :=
    le_trans (le_max_left 1 (v (y 0)))
      (Finset.le_sup' (f := fun k => max 1 (v (y k))) (Finset.mem_range.mpr (Nat.succ_pos r)))
  have hy_pre : ∀ k ≤ r, v (y k) ≤ M := fun k hk =>
    le_trans (le_max_right 1 (v (y k)))
      (Finset.le_sup' (f := fun j => max 1 (v (y j))) (Finset.mem_range.mpr (by omega)))
  have hcr_le : v c_r ≤ M ^ d := by
    have h1 : ∀ k, v ((seqTrunc y (r + 1)).coeff k) ≤ M := by
      intro k; rw [seqTrunc_coeff]; split_ifs with hk
      · exact hy_pre k (by omega)
      · rw [map_zero]; exact zero_le
    have h2 := val_taylorCoeff_le v hM_ge hG h1 1 r
    rwa [taylorCoeff_one, hdeg] at h2
  refine ⟨c_r, M ^ (d + 1), hcr_ne, one_le_pow₀ hM_ge, ?_⟩
  intro n
  by_cases hn : n ≤ r
  · rw [map_mul, map_pow]
    calc v c_r ^ (2 * n) * v (y n)
        ≤ (M ^ d) ^ (2 * n) * M := mul_le_mul' (pow_le_pow_left' hcr_le _) (hy_pre n hn)
      _ = M ^ (d * (2 * n) + 1) := by rw [← pow_mul, ← pow_succ]
      _ ≤ (M ^ (d + 1)) ^ (2 * n + 1) := by
          rw [← pow_mul]
          exact pow_le_pow_right₀ hM_ge (by nlinarith)
  · push Not at hn
    set k := n - (r + 1)
    have hn_eq : n = r + 1 + k := by omega
    rw [hn_eq]
    have htail := local_hensel_tail_bound v hdeg hG hroot hderiv_zero hM_ge hy_pre k
    have hexp : 2 * (r + 1 + k) = (2 * r + 1) + (2 * k + 1) := by omega
    have hmul_eq : c_r ^ (2 * (r + 1 + k)) * y (r + 1 + k) =
        c_r ^ (2 * r + 1) * (c_r ^ (2 * k + 1) * y (r + 1 + k)) := by
      rw [hexp, pow_add, mul_assoc]
    rw [hmul_eq, map_mul, map_pow]
    calc v c_r ^ (2 * r + 1) * v (c_r ^ (2 * k + 1) * y (r + 1 + k))
        ≤ (M ^ d) ^ (2 * r + 1) * M ^ (d * (2 * k + 1)) :=
          mul_le_mul' (pow_le_pow_left' hcr_le _) htail
      _ = M ^ (d * (2 * (r + 1 + k))) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ (M ^ (d + 1)) ^ (2 * (r + 1 + k) + 1) := by
          rw [← pow_mul]
          exact pow_le_pow_right₀ hM_ge (by nlinarith)

end HenselTail

end Smale5
