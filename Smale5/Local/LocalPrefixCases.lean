/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Local.PrefixValuationBridge

/-! # Initial coefficient estimates at a finite place

The constant coefficient bound and the low-order cases control the start of the
valuation argument.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Polynomial
open IsDedekindDomain

namespace Smale5

private abbrev QbarLoc := AlgebraicClosure ℚ

/-! ### 1. Basic Valuation Helpers and `O_v`-Integrality of Evaluation and Resultants -/

section ValuationHelpers

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

lemma val_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → K) {M : Γ₀}
    (h : ∀ i ∈ s, v (f i) ≤ M) : v (∑ i ∈ s, f i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, map_zero]
    exact zero_le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (v.map_add _ _) (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma val_natCast_le_one (n : ℕ) : v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact le_trans (v.map_add _ _) (max_le ih (by rw [map_one]))

lemma val_intCast_le_one (z : ℤ) : v (z : K) ≤ 1 := by
  rcases z with n | n
  · simpa using val_natCast_le_one v n
  · rw [Int.cast_negSucc, Valuation.map_neg]
    exact val_natCast_le_one v (n + 1)

lemma val_finset_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, v (f i) ≤ 1) : v (∏ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, map_mul]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    calc v (f a) * v (∏ i ∈ s, f i) ≤ 1 * 1 := mul_le_mul' h1 h2
      _ = 1 := one_mul 1

lemma val_poly_mul_le_one {p q : Polynomial K}
    (hp : ∀ k, v (p.coeff k) ≤ 1) (hq : ∀ k, v (q.coeff k) ≤ 1) (k : ℕ) :
    v ((p * q).coeff k) ≤ 1 := by
  rw [Polynomial.coeff_mul]
  refine val_finset_sum_le v _ _ fun x _ => ?_
  rw [map_mul]
  calc v (p.coeff x.1) * v (q.coeff x.2) ≤ 1 * 1 := mul_le_mul' (hp x.1) (hq x.2)
    _ = 1 := one_mul 1

lemma val_poly_pow_le_one {p : Polynomial K} (hp : ∀ k, v (p.coeff k) ≤ 1) (j k : ℕ) :
    v ((p ^ j).coeff k) ≤ 1 := by
  induction j generalizing k with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs <;> simp
  | succ j ih =>
    rw [pow_succ']
    exact val_poly_mul_le_one v hp ih k

lemma val_eval_biv_le_one {P : Polynomial (Polynomial K)} {p : Polynomial K}
    (hP : ∀ j k, v ((P.coeff j).coeff k) ≤ 1) (hp : ∀ k, v (p.coeff k) ≤ 1) (r : ℕ) :
    v ((P.eval p).coeff r) ≤ 1 := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.finsetSum_coeff]
  refine val_finset_sum_le v _ _ fun j _ => ?_
  exact val_poly_mul_le_one v (hP j) (val_poly_pow_le_one v hp j) r

lemma val_deriv_biv_le_one {P : Polynomial (Polynomial K)}
    (hP : ∀ j k, v ((P.coeff j).coeff k) ≤ 1) (j k : ℕ) :
    v ((P.derivative.coeff j).coeff k) ≤ 1 := by
  rw [Polynomial.coeff_derivative,
    show ((j : Polynomial K) + 1) = ((j + 1 : ℕ) : Polynomial K) by push_cast; rfl,
    Polynomial.coeff_mul_natCast, map_mul]
  calc v ((P.coeff (j + 1)).coeff k) * v ((j + 1 : ℕ) : K)
      ≤ 1 * 1 := mul_le_mul' (hP (j + 1) k) (val_natCast_le_one v (j + 1))
    _ = 1 := one_mul 1

/-- Lift a bivariate polynomial over `K` with `v`-integral coefficients to `v.integer[T][Y]`. -/
private def liftToValInt (P : Polynomial (Polynomial K))
    (hP : ∀ j k, v ((P.coeff j).coeff k) ≤ 1) : Polynomial (Polynomial v.integer) :=
  ∑ j ∈ Finset.range (P.natDegree + 1),
    Polynomial.monomial j
      (∑ k ∈ Finset.range ((P.coeff j).natDegree + 1),
        Polynomial.monomial k ⟨(P.coeff j).coeff k, hP j k⟩)

private lemma mapBivPoly_liftToValInt (P : Polynomial (Polynomial K))
    (hP : ∀ j k, v ((P.coeff j).coeff k) ≤ 1) :
    mapBivPoly v.integer.subtype (liftToValInt v P hP) = P := by
  ext j k
  rw [mapBivPoly_coeff]
  simp only [liftToValInt, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hj : j ≤ P.natDegree
  · rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hk : k ≤ (P.coeff j).natDegree
      · rw [Finset.sum_eq_single k]
        · simp
        · intro r _ hr; simp [hr]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
      · rw [Finset.sum_eq_zero]
        · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (P.coeff j).natDegree < k)]
        · intro r hr
          have hr_lt : r < (P.coeff j).natDegree + 1 := Finset.mem_range.mp hr
          simp [show r ≠ k by omega]
    · intro i _ hi; simp [hi]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  · rw [Finset.sum_eq_zero]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < j)]
    · intro i hi
      have hi_lt : i < P.natDegree + 1 := Finset.mem_range.mp hi
      simp [show i ≠ j by omega]

lemma val_resultant_le_one {G H : Polynomial (Polynomial K)} {m n : ℕ}
    (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1) (hH : ∀ j k, v ((H.coeff j).coeff k) ≤ 1) (k : ℕ) :
    v ((G.resultant H m n).coeff k) ≤ 1 := by
  let G₀ := liftToValInt v G hG
  let H₀ := liftToValInt v H hH
  have hres : (G₀.resultant H₀ m n).map v.integer.subtype = G.resultant H m n := by
    rw [← mapBivPoly_resultant, mapBivPoly_liftToValInt, mapBivPoly_liftToValInt]
  rw [← hres, Polynomial.coeff_map]
  exact ((G₀.resultant H₀ m n).coeff k).2

/-- **`v`-Integral Sylvester Bézout Identity**:
For `G ∈ O_v[T][Y]` of degree `≤ m`, there exist `U, V ∈ O_v[T][Y]` with
`U * G + V * G' = C (Res_Y(G, G'))`. -/
theorem val_sylvester_bezout {G : Polynomial (Polynomial K)} {m n : ℕ}
    (hmn : 1 ≤ m + n) (hGdeg : G.natDegree ≤ m) (hDdeg : G.derivative.natDegree ≤ n)
    (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1) :
    ∃ U V : Polynomial (Polynomial K),
      (∀ j k, v ((U.coeff j).coeff k) ≤ 1) ∧
      (∀ j k, v ((V.coeff j).coeff k) ≤ 1) ∧
      U * G + V * G.derivative = Polynomial.C (G.resultant G.derivative m n) := by
  let G₀ := liftToValInt v G hG
  have hmap_inj : Function.Injective (Polynomial.mapRingHom v.integer.subtype) :=
    fun p q hpq => Polynomial.map_injective _ Subtype.val_injective hpq
  have hG₀_deg : G₀.natDegree ≤ m := by
    have h1 : (mapBivPoly v.integer.subtype G₀).natDegree = G₀.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hmap_inj G₀
    rw [mapBivPoly_liftToValInt] at h1
    omega
  have hD₀_deg : G₀.derivative.natDegree ≤ n := by
    have h1 : (mapBivPoly v.integer.subtype G₀.derivative).natDegree = G₀.derivative.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hmap_inj G₀.derivative
    rw [← mapBivPoly_derivative, mapBivPoly_liftToValInt] at h1
    omega
  obtain ⟨U₀, V₀, _, _, hbez⟩ := sylvester_bezout_identity hmn hG₀_deg hD₀_deg
  refine ⟨mapBivPoly v.integer.subtype U₀, mapBivPoly v.integer.subtype V₀,
    fun j k => by rw [mapBivPoly_coeff]; exact ((U₀.coeff j).coeff k).2,
    fun j k => by rw [mapBivPoly_coeff]; exact ((V₀.coeff j).coeff k).2, ?_⟩
  have h := congrArg (mapBivPoly v.integer.subtype) hbez
  rw [map_add, map_mul, map_mul, ← mapBivPoly_derivative, mapBivPoly_liftToValInt] at h
  rw [h]
  change Polynomial.map (Polynomial.mapRingHom v.integer.subtype)
      (Polynomial.C (G₀.resultant G₀.derivative m n)) =
    Polynomial.C (G.resultant G.derivative m n)
  rw [Polynomial.map_C]
  congr 1
  change (G₀.resultant G₀.derivative m n).map v.integer.subtype = G.resultant G.derivative m n
  rw [← mapBivPoly_resultant, ← mapBivPoly_derivative, mapBivPoly_liftToValInt]

/-! ### 2. Local Integrality of `y 0` -/

/-- **Local Integrality of `y 0`**:
For any monic `G ∈ O_v[T][Y]` and any formal root `y : ℕ → K` (even modulo `T`),
`v (y 0) ≤ 1`. -/
theorem local_val_y_zero_le_one {G : Polynomial (Polynomial K)} {y : ℕ → K}
    (hmon : G.Monic) (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1)
    (hroot1 : (Polynomial.X : Polynomial K) ^ 1 ∣ G.eval (seqTrunc y 1)) :
    v (y 0) ≤ 1 := by
  by_contra hgt
  push Not at hgt
  set d := G.natDegree
  have h0 : (G.eval (seqTrunc y 1)).coeff 0 = 0 :=
    (Polynomial.X_pow_dvd_iff.mp hroot1) 0 (by omega)
  have hseq1 : seqTrunc y 1 = Polynomial.C (y 0) := by
    ext k
    rw [seqTrunc_coeff, Polynomial.coeff_C]
    rcases k with _ | k <;> simp
  rw [hseq1, Polynomial.eval_eq_sum_range, Polynomial.finsetSum_coeff] at h0
  rw [Finset.sum_range_succ] at h0
  have hlc : (G.coeff d * Polynomial.C (y 0) ^ d).coeff 0 = y 0 ^ d := by
    rw [show G.coeff d = G.leadingCoeff from rfl, hmon.leadingCoeff, one_mul, ← map_pow, Polynomial.coeff_C_zero]
  rw [hlc] at h0
  have hsum_eq : y 0 ^ d = -(∑ j ∈ Finset.range d, (G.coeff j * Polynomial.C (y 0) ^ j).coeff 0) :=
    eq_neg_of_add_eq_zero_right h0
  have hlt_terms : ∀ j ∈ Finset.range d,
      v ((G.coeff j * Polynomial.C (y 0) ^ j).coeff 0) < v (y 0) ^ d := by
    intro j hj
    have hj_lt : j < d := Finset.mem_range.mp hj
    rw [← map_pow, Polynomial.coeff_mul_C, map_mul, map_pow]
    have h1 : v ((G.coeff j).coeff 0) * v (y 0) ^ j ≤ 1 * v (y 0) ^ j :=
      mul_le_mul_of_nonneg_right (hG j 0) zero_le
    rw [one_mul] at h1
    refine lt_of_le_of_lt h1 ?_
    exact pow_lt_pow_right₀ hgt hj_lt
  have hle_max : v (y 0) ^ d ≤
      v (∑ j ∈ Finset.range d, (G.coeff j * Polynomial.C (y 0) ^ j).coeff 0) := by
    rw [← map_pow, hsum_eq, Valuation.map_neg]
  rcases eq_or_ne d 0 with hd0 | hd0
  · have hd0' : G.natDegree = 0 := hd0
    rw [hd0'] at h0
    simp at h0
    exact h0.2 hd0
  · have hstrict : v (∑ j ∈ Finset.range d, (G.coeff j * Polynomial.C (y 0) ^ j).coeff 0) <
        v (y 0) ^ d := by
      have hne_s : (Finset.range d).Nonempty := Finset.nonempty_range_iff.mpr hd0
      obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (Finset.range d)
        (fun j => v ((G.coeff j * Polynomial.C (y 0) ^ j).coeff 0)) hne_s
      exact lt_of_le_of_lt (val_finset_sum_le v _ _ hmax) (hlt_terms j₀ hj₀)
    exact not_lt_of_ge hle_max hstrict

/-! ### 3. Exact `Y`-Shift Invariance (`Y ↦ Y + c`) -/

/-- **Exact `Y`-Shift Invariance**:
Replacing `G(T, Y)` by `G₁(T, Y) = G(T, Y + c)` (for `c : K` with `v c ≤ 1`) and
`y(T)` by `y₁(T) = y(T) - c` preserves monicity, `Y`-degree, `v`-integrality, formal-root
divisibility, and the exact discriminant resultant `Res_Y(G, G')`. -/
theorem local_y_shift_invariance
    {d : ℕ} {G : Polynomial (Polynomial K)} {y : ℕ → K} {c : K}
    (hmon : G.Monic) (hdeg : G.natDegree = d)
    (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1) (hc : v c ≤ 1)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M)) :
    let G₁ : Polynomial (Polynomial K) := G.comp (Polynomial.X + Polynomial.C (Polynomial.C c))
    let y₁ : ℕ → K := fun n => if n = 0 then y 0 - c else y n
    G₁.Monic ∧
    G₁.natDegree = d ∧
    (∀ j k, v ((G₁.coeff j).coeff k) ≤ 1) ∧
    G₁.resultant G₁.derivative d (d - 1) = G.resultant G.derivative d (d - 1) ∧
    (∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G₁.eval (seqTrunc y₁ M)) := by
  intro G₁ y₁
  have hlin_mon : (Polynomial.X + Polynomial.C (Polynomial.C c) : Polynomial (Polynomial K)).Monic :=
    Polynomial.monic_X_add_C _
  have hlin_deg : (Polynomial.X + Polynomial.C (Polynomial.C c) : Polynomial (Polynomial K)).natDegree = 1 :=
    Polynomial.natDegree_X_add_C _
  have hG₁_mon : G₁.Monic := hmon.comp hlin_mon (by rw [hlin_deg]; omega)
  have hG₁_deg : G₁.natDegree = d := by
    rw [Polynomial.natDegree_comp, hdeg, hlin_deg, mul_one]
  have hG₁_taylor : G₁ = G.taylor (Polynomial.C c) := by
    rw [Polynomial.taylor_apply]
  have hG₁_deriv_taylor : G₁.derivative = G.derivative.taylor (Polynomial.C c) := by
    rw [show G₁ = G.comp (Polynomial.X + Polynomial.C (Polynomial.C c)) from rfl,
      Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_C, add_zero, one_mul, Polynomial.taylor_apply]
  have hG₁_val : ∀ j k, v ((G₁.coeff j).coeff k) ≤ 1 := by
    let G₀ := liftToValInt v G hG
    let c₀ : v.integer := ⟨c, hc⟩
    let G₁₀ : Polynomial (Polynomial v.integer) :=
      G₀.comp (Polynomial.X + Polynomial.C (Polynomial.C c₀))
    have hmap : mapBivPoly v.integer.subtype G₁₀ = G₁ := by
      change (G₀.comp (Polynomial.X + Polynomial.C (Polynomial.C c₀))).map
        (Polynomial.mapRingHom v.integer.subtype) = G₁
      rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
      have hG₀ : G₀.map (Polynomial.mapRingHom v.integer.subtype) = G := mapBivPoly_liftToValInt v G hG
      have hc_map : (Polynomial.mapRingHom v.integer.subtype) (Polynomial.C c₀) = Polynomial.C c := by
        change (Polynomial.C c₀).map v.integer.subtype = Polynomial.C c
        simp [c₀]
      rw [hG₀, hc_map]
    intro j k
    rw [← hmap, mapBivPoly_coeff]
    exact ((G₁₀.coeff j).coeff k).2
  have hres_eq : G₁.resultant G₁.derivative d (d - 1) = G.resultant G.derivative d (d - 1) := by
    have hD_deg : G.derivative.natDegree ≤ d - 1 := by
      rw [← hdeg]; exact Polynomial.natDegree_derivative_le G
    have ht := Polynomial.resultant_taylor G G.derivative (Polynomial.C c)
    rw [← hG₁_taylor, ← hG₁_deriv_taylor] at ht
    have hD_eq : G₁.derivative.natDegree = G.derivative.natDegree := by
      rw [hG₁_deriv_taylor, Polynomial.taylor_apply, Polynomial.natDegree_comp, hlin_deg, mul_one]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hD_deg
    have hk1 : d - 1 = G₁.derivative.natDegree + k := by omega
    have hL : G₁.resultant G₁.derivative d (d - 1) =
        G₁.leadingCoeff ^ k * G₁.resultant G₁.derivative := by
      rw [hk1, ← hG₁_deg, Polynomial.leadingCoeff]
      exact Polynomial.resultant_add_right_deg G₁ G₁.derivative G₁.natDegree G₁.derivative.natDegree k le_rfl
    have hR : G.resultant G.derivative d (d - 1) =
        G.leadingCoeff ^ k * G.resultant G.derivative := by
      rw [hk, ← hdeg, Polynomial.leadingCoeff]
      exact Polynomial.resultant_add_right_deg G G.derivative G.natDegree G.derivative.natDegree k le_rfl
    rw [hL, hR, hG₁_mon.leadingCoeff, hmon.leadingCoeff, ht]
  have hroot₁ : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G₁.eval (seqTrunc y₁ M) := by
    intro M
    rcases M with _ | M
    · simp
    · have hseq : seqTrunc y₁ (M + 1) + Polynomial.C c = seqTrunc y (M + 1) := by
        ext k
        rw [Polynomial.coeff_add, seqTrunc_coeff, seqTrunc_coeff, Polynomial.coeff_C]
        rcases k with _ | k
        · simp [y₁]
        · simp [y₁]
      change (Polynomial.X : Polynomial K) ^ (M + 1) ∣
        (G.comp (Polynomial.X + Polynomial.C (Polynomial.C c))).eval (seqTrunc y₁ (M + 1))
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, hseq]
      exact hroot (M + 1)
  exact ⟨hG₁_mon, hG₁_deg, hG₁_val, hres_eq, hroot₁⟩

/-! ### 4. Exact Monic `T`-Shift Descent (`Y = T Z`) -/

/-- **Exact Monic `T`-Shift Descent**:
If `G ∈ O_v[T][Y]` is monic of degree `d ≥ 1` and `X^(d - j) ∣ G.coeff j` for all `j < d`,
then defining `G₁(T, Z) = T^(-d) G(T, T Z)` and `y₁(T) = T⁻¹ y(T)` yields a monic
`G₁ ∈ O_v[T][Y]` of degree `d` with `Δ_G = T^(d (d - 1)) * Δ_{G₁}` (so `ν` drops by
`d (d - 1)` with the **exact same** leading coefficient `δ_ν`). -/
theorem local_t_shift_descent
    {d : ℕ} {G : Polynomial (Polynomial K)} {y : ℕ → K}
    (hmon : G.Monic) (hdeg : G.natDegree = d)
    (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1)
    (hdiv : ∀ j < d, (Polynomial.X : Polynomial K) ^ (d - j) ∣ G.coeff j)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M)) :
    let G₁ : Polynomial (Polynomial K) :=
      Polynomial.X ^ d + ∑ j ∈ Finset.range d,
        Polynomial.monomial j ((G.coeff j) /ₘ (Polynomial.X : Polynomial K) ^ (d - j))
    let y₁ : ℕ → K := fun n => y (n + 1)
    G₁.Monic ∧
    G₁.natDegree = d ∧
    (∀ j k, v ((G₁.coeff j).coeff k) ≤ 1) ∧
    G.resultant G.derivative d (d - 1) =
      (Polynomial.X : Polynomial K) ^ (d * (d - 1)) * G₁.resultant G₁.derivative d (d - 1) ∧
    (∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G₁.eval (seqTrunc y₁ M)) := by
  intro G₁ y₁
  have hG₁_coeff : ∀ j, G₁.coeff j =
      if j < d then (G.coeff j) /ₘ (Polynomial.X : Polynomial K) ^ (d - j)
      else if j = d then 1 else 0 := by
    intro j
    simp only [G₁, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial]
    by_cases hj : j < d
    · rw [Finset.sum_eq_single j]
      · simp [hj, show j ≠ d by omega]
      · intro i _ hi; simp [hi]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hj))
    · rw [Finset.sum_eq_zero]
      · by_cases hjeq : j = d
        · simp [hjeq]
        · simp [hj, hjeq]
      · intro i hi
        have hi_lt : i < d := Finset.mem_range.mp hi
        simp [show i ≠ j by omega]
  have hG₁_deg_le : G₁.natDegree ≤ d := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [hG₁_coeff]
    simp [show ¬ j < d by omega, show j ≠ d by omega]
  have hG₁_coeff_d : G₁.coeff d = 1 := by
    rw [hG₁_coeff]; simp
  have hG₁_deg : G₁.natDegree = d := by
    refine le_antisymm hG₁_deg_le (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [hG₁_coeff_d]; exact one_ne_zero
  have hG₁_mon : G₁.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hG₁_deg, hG₁_coeff_d]
  have hmul_coeff : ∀ j ≤ d, (Polynomial.X : Polynomial K) ^ (d - j) * G₁.coeff j = G.coeff j := by
    intro j hj
    rcases lt_or_eq_of_le hj with hlt | rfl
    · rw [hG₁_coeff, ite_eq_left hlt]
      obtain ⟨q, hq⟩ := hdiv j hlt
      have hdiv_eq : G.coeff j /ₘ (Polynomial.X : Polynomial K) ^ (d - j) = q := by
        rw [hq, Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_pow _)]
      rw [hdiv_eq, hq]
    · rw [Nat.sub_self, pow_zero, one_mul, hG₁_coeff_d, ← hdeg, ← Polynomial.leadingCoeff, hmon.leadingCoeff]
  have hG₁_val : ∀ j k, v ((G₁.coeff j).coeff k) ≤ 1 := by
    intro j k
    by_cases hj : j ≤ d
    · have h := congrArg (fun p : Polynomial K => p.coeff (d - j + k)) (hmul_coeff j hj)
      rw [Polynomial.coeff_X_pow_mul', ite_eq_left (Nat.le_add_right (d - j) k),
        Nat.add_sub_cancel_left] at h
      rw [h]
      exact hG j (d - j + k)
    · rw [hG₁_coeff, ite_eq_right (by omega), ite_eq_right (by omega), Polynomial.coeff_zero, map_zero]
      exact zero_le
  have hres_eq : G.resultant G.derivative d (d - 1) =
      (Polynomial.X : Polynomial K) ^ (d * (d - 1)) * G₁.resultant G₁.derivative d (d - 1) := by
    have hG_sp : G = scalePoly d (Polynomial.X : Polynomial K) G₁ := by
      ext j
      rw [scalePoly_coeff]
      by_cases hj : j ≤ d
      · rw [ite_eq_left hj, hmul_coeff j hj]
      · rw [ite_eq_right hj, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < j)]
    have hD_sp : G.derivative = scalePoly (d - 1) (Polynomial.X : Polynomial K) G₁.derivative := by
      ext j
      rw [scalePoly_coeff]
      by_cases hj : j + 1 ≤ d
      · have hj' : j ≤ d - 1 := by omega
        rw [ite_eq_left hj', Polynomial.coeff_derivative, Polynomial.coeff_derivative,
          ← hmul_coeff (j + 1) hj]
        have hsub : d - (j + 1) = d - 1 - j := by omega
        rw [hsub, mul_assoc]
      · rw [Polynomial.coeff_derivative,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < j + 1), zero_mul]
        split_ifs
        · rw [Polynomial.coeff_derivative,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G₁.natDegree < j + 1), zero_mul, mul_zero]
        · rfl
    have hstep : G.resultant G.derivative d (d - 1) =
        (scalePoly d (Polynomial.X : Polynomial K) G₁).resultant
          (scalePoly (d - 1) (Polynomial.X : Polynomial K) G₁.derivative) d (d - 1) := by
      congr 1
    rw [hstep]
    exact sylvester_scalePoly_resultant (Polynomial.X_ne_zero (R := K))
  have hy0 : y 0 = 0 := by
    have h0 := (Polynomial.X_pow_dvd_iff.mp (hroot 1)) 0 (by omega)
    have hseq1 : seqTrunc y 1 = Polynomial.C (y 0) := by
      ext k; rw [seqTrunc_coeff, Polynomial.coeff_C]; rcases k with _ | k <;> simp
    rw [hseq1, Polynomial.eval_eq_sum_range, Polynomial.finsetSum_coeff, hdeg,
      Finset.sum_range_succ] at h0
    have hlow : ∑ j ∈ Finset.range d, (G.coeff j * Polynomial.C (y 0) ^ j).coeff 0 = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj_lt : j < d := Finset.mem_range.mp hj
      have hc0 : (G.coeff j).coeff 0 = 0 :=
        (Polynomial.X_pow_dvd_iff.mp (hdiv j hj_lt)) 0 (by omega)
      rw [← map_pow, Polynomial.coeff_mul_C, hc0, zero_mul]
    rw [hlow, zero_add, ← hdeg, ← Polynomial.leadingCoeff, hmon.leadingCoeff, one_mul, ← map_pow, Polynomial.coeff_C_zero] at h0
    exact eq_zero_of_pow_eq_zero h0
  have hroot₁ : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G₁.eval (seqTrunc y₁ M) := by
    intro M
    have hseq : Polynomial.X * seqTrunc y₁ (d + M) = seqTrunc y (d + M + 1) := by
      ext k
      rcases k with _ | k
      · simp [seqTrunc_coeff, hy0]
      · rw [Polynomial.coeff_X_mul, seqTrunc_coeff, seqTrunc_coeff]
        simp [y₁]
    have hev : G.eval (Polynomial.X * seqTrunc y₁ (d + M)) =
        (Polynomial.X : Polynomial K) ^ d * G₁.eval (seqTrunc y₁ (d + M)) := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, hdeg, hG₁_deg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← hmul_coeff j hj_le, mul_pow]
      have hexp : (Polynomial.X : Polynomial K) ^ (d - j) * (Polynomial.X : Polynomial K) ^ j =
          (Polynomial.X : Polynomial K) ^ d := by
        rw [← pow_add, Nat.sub_add_cancel hj_le]
      calc (Polynomial.X ^ (d - j) * G₁.coeff j) * (Polynomial.X ^ j * seqTrunc y₁ (d + M) ^ j)
          = (Polynomial.X ^ (d - j) * Polynomial.X ^ j) * (G₁.coeff j * seqTrunc y₁ (d + M) ^ j) := by ring
        _ = Polynomial.X ^ d * (G₁.coeff j * seqTrunc y₁ (d + M) ^ j) := by rw [hexp]
    have hdvd_dM : (Polynomial.X : Polynomial K) ^ (d + M) ∣
        (Polynomial.X : Polynomial K) ^ d * G₁.eval (seqTrunc y₁ (d + M)) := by
      rw [← hev, hseq]
      exact dvd_trans (pow_dvd_pow Polynomial.X (Nat.le_succ _)) (hroot (d + M + 1))
    have hdvd_M_ext : (Polynomial.X : Polynomial K) ^ M ∣ G₁.eval (seqTrunc y₁ (d + M)) := by
      rw [pow_add] at hdvd_dM
      obtain ⟨q, hq⟩ := hdvd_dM
      refine ⟨q, ?_⟩
      have hne : (Polynomial.X : Polynomial K) ^ d ≠ 0 := pow_ne_zero d Polynomial.X_ne_zero
      exact mul_left_cancel₀ hne (by rw [hq]; ring)
    have hdiff : (Polynomial.X : Polynomial K) ^ M ∣ seqTrunc y₁ (d + M) - seqTrunc y₁ M := by
      rw [Polynomial.X_pow_dvd_iff]
      intro k hk
      rw [Polynomial.coeff_sub, seqTrunc_coeff, seqTrunc_coeff]
      simp [hk, show k < d + M by omega]
    have hdvd_sub : (Polynomial.X : Polynomial K) ^ M ∣
        G₁.eval (seqTrunc y₁ (d + M)) - G₁.eval (seqTrunc y₁ M) :=
      dvd_trans hdiff (Polynomial.sub_dvd_eval_sub _ _ G₁)
    have heq : G₁.eval (seqTrunc y₁ M) =
        G₁.eval (seqTrunc y₁ (d + M)) - (G₁.eval (seqTrunc y₁ (d + M)) - G₁.eval (seqTrunc y₁ M)) := by ring
    rw [heq]
    exact dvd_sub hdvd_M_ext hdvd_sub
  exact ⟨hG₁_mon, hG₁_deg, hG₁_val, hres_eq, hroot₁⟩

/-! ### 5. `ν = 0` All-`n` Local Valuation Bound -/

/-- **`ν = 0` All-`n` Local Valuation Bound**:
When `Δ(0) = δ₀ ≠ 0`, for **every** `n : ℕ` (not just `n = 0`),
`v (δ₀ ^ (2 * n) * y n) ≤ 1` (in fact `v (δ₀ ^ (2 * n - 1) * y n) ≤ 1` for `n ≥ 1`). -/
theorem local_nu_zero_all_n_bound
    {d : ℕ} {G : Polynomial (Polynomial K)} {y : ℕ → K}
    (hd : 1 ≤ d) (hmon : G.Monic) (hdeg : G.natDegree = d)
    (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1)
    (hδ₀ : (G.resultant G.derivative d (d - 1)).coeff 0 ≠ 0)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M)) :
    ∀ n : ℕ, v (((G.resultant G.derivative d (d - 1)).coeff 0) ^ (2 * n) * y n) ≤ 1 := by
  set δ₀ : K := (G.resultant G.derivative d (d - 1)).coeff 0
  have hvδ₀_le : v δ₀ ≤ 1 :=
    val_resultant_le_one v hG (val_deriv_biv_le_one v hG) 0
  have hvδ₀_ne : v δ₀ ≠ 0 := by rw [Valuation.ne_zero_iff]; exact hδ₀
  have hy0_le : v (y 0) ≤ 1 := local_val_y_zero_le_one v hmon hG (hroot 1)
  -- Lower bound `v δ₀ ≤ v (G_Y(0, y 0))` via `val_sylvester_bezout`.
  have hDdeg : G.derivative.natDegree ≤ d - 1 := by
    rw [← hdeg]; exact Polynomial.natDegree_derivative_le G
  obtain ⟨U, V, _, hV, hbez⟩ := val_sylvester_bezout v (by omega) (le_of_eq hdeg) hDdeg hG
  set a₀ : K := (G.derivative.eval (Polynomial.C (y 0))).coeff 0
  have hvδ₀_le_a₀ : v δ₀ ≤ v a₀ := by
    have hseq1 : seqTrunc y 1 = Polynomial.C (y 0) := by
      ext k; rw [seqTrunc_coeff, Polynomial.coeff_C]; rcases k with _ | k <;> simp
    have hev := congrArg (fun P => (P.eval (Polynomial.C (y 0))).coeff 0) hbez
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.coeff_add, Polynomial.mul_coeff_zero] at hev
    have hG0 : (G.eval (Polynomial.C (y 0))).coeff 0 = 0 := by
      rw [← hseq1]
      exact (Polynomial.X_pow_dvd_iff.mp (hroot 1)) 0 (by omega)
    rw [hG0, mul_zero, zero_add] at hev
    have hV0 : v ((V.eval (Polynomial.C (y 0))).coeff 0) ≤ 1 :=
      val_eval_biv_le_one v hV (fun k => by rw [Polynomial.coeff_C]; split_ifs <;> simp [hy0_le]) 0
    have hmul : v δ₀ = v ((V.eval (Polynomial.C (y 0))).coeff 0) * v a₀ := by
      rw [← map_mul]; exact congrArg v hev.symm
    rw [hmul]
    calc v ((V.eval (Polynomial.C (y 0))).coeff 0) * v a₀
        ≤ 1 * v a₀ := mul_le_mul_of_nonneg_right hV0 zero_le
      _ = v a₀ := one_mul _
  -- Prove the sharper bound `v (δ₀ ^ (2 * n - 1) * y n) ≤ 1` for all `n` by strong induction.
  have hsharp : ∀ n : ℕ, v (δ₀ ^ (2 * n - 1) * y n) ≤ 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | n
      · simpa using hy0_le
      · set m := n + 1
        set y_prev : Polynomial K := seqTrunc y m
        -- For a power of the truncated series, bound the coefficient of degree k by the
        -- corresponding power of δ₀. The top degree admits the stronger exponent below.
        let expF : ℕ → ℕ := fun k =>
          if k = 0 then 0 else if k < m then 2 * k - 1 else 2 * m - 2
        have hpow_bound : ∀ j k, k ≤ m → v (δ₀ ^ (expF k) * (y_prev ^ j).coeff k) ≤ 1 := by
          intro j
          induction j with
          | zero =>
            intro k _
            rw [pow_zero, Polynomial.coeff_one]
            split_ifs with hk
            · subst hk; simp [expF]
            · simp
          | succ j ihj =>
            intro k hk
            rw [pow_succ', Polynomial.coeff_mul, Finset.mul_sum]
            refine val_finset_sum_le v _ _ fun x hx => ?_
            have hxsum := Finset.mem_antidiagonal.mp hx
            by_cases hx1 : x.1 < m
            · have h1 : v (δ₀ ^ expF x.1 * y_prev.coeff x.1) ≤ 1 := by
                rw [seqTrunc_coeff, ite_eq_left hx1]
                rcases eq_or_ne x.1 0 with h0 | hne
                · rw [h0]; simpa [expF] using hy0_le
                · have hexp : expF x.1 = 2 * x.1 - 1 := by simp [expF, hne, hx1]
                  rw [hexp]
                  exact ih x.1 hx1
              have h2 : v (δ₀ ^ expF x.2 * (y_prev ^ j).coeff x.2) ≤ 1 :=
                ihj x.2 (by omega)
              have hsub : expF x.1 + expF x.2 ≤ expF k := by
                simp only [expF]
                split_ifs <;> omega
              have hsplit : δ₀ ^ expF k = δ₀ ^ (expF k - (expF x.1 + expF x.2)) *
                  (δ₀ ^ expF x.1 * δ₀ ^ expF x.2) := by
                rw [← pow_add, ← pow_add, Nat.sub_add_cancel hsub]
              rw [hsplit]
              have hre : δ₀ ^ (expF k - (expF x.1 + expF x.2)) *
                  (δ₀ ^ expF x.1 * δ₀ ^ expF x.2) *
                  (y_prev.coeff x.1 * (y_prev ^ j).coeff x.2) =
                  δ₀ ^ (expF k - (expF x.1 + expF x.2)) *
                  (δ₀ ^ expF x.1 * y_prev.coeff x.1) *
                  (δ₀ ^ expF x.2 * (y_prev ^ j).coeff x.2) := by ring
              rw [hre, map_mul, map_mul, map_pow]
              have hp0 : v δ₀ ^ (expF k - (expF x.1 + expF x.2)) ≤ 1 := pow_le_one' hvδ₀_le _
              calc v δ₀ ^ (expF k - (expF x.1 + expF x.2)) *
                    v (δ₀ ^ expF x.1 * y_prev.coeff x.1) *
                    v (δ₀ ^ expF x.2 * (y_prev ^ j).coeff x.2)
                  ≤ 1 * 1 * 1 := mul_le_mul' (mul_le_mul' hp0 h1) h2
                _ = 1 := by simp
            · have hy_zero : y_prev.coeff x.1 = 0 := by
                rw [seqTrunc_coeff, ite_eq_right hx1]
              simp [hy_zero]
        -- Step 2: Bound `v (δ₀ ^ (2 * m - 2) * (G.eval y_prev).coeff m) ≤ 1`.
        have heval_bound : v (δ₀ ^ (2 * m - 2) * (G.eval y_prev).coeff m) ≤ 1 := by
          rw [Polynomial.eval_eq_sum_range, Polynomial.finsetSum_coeff, Finset.mul_sum]
          refine val_finset_sum_le v _ _ fun j _ => ?_
          rw [Polynomial.coeff_mul, Finset.mul_sum]
          refine val_finset_sum_le v _ _ fun x hx => ?_
          have hxsum := Finset.mem_antidiagonal.mp hx
          have hsub : expF x.2 ≤ 2 * m - 2 := by
            simp only [expF]
            split_ifs <;> omega
          have hsplit : δ₀ ^ (2 * m - 2) = δ₀ ^ (2 * m - 2 - expF x.2) * δ₀ ^ expF x.2 := by
            rw [← pow_add, Nat.sub_add_cancel hsub]
          rw [hsplit]
          have hre : δ₀ ^ (2 * m - 2 - expF x.2) * δ₀ ^ expF x.2 *
              ((G.coeff j).coeff x.1 * (y_prev ^ j).coeff x.2) =
              δ₀ ^ (2 * m - 2 - expF x.2) * (G.coeff j).coeff x.1 *
              (δ₀ ^ expF x.2 * (y_prev ^ j).coeff x.2) := by ring
          rw [hre, map_mul, map_mul, map_pow]
          have hp0 : v δ₀ ^ (2 * m - 2 - expF x.2) ≤ 1 := pow_le_one' hvδ₀_le _
          have hp1 : v ((G.coeff j).coeff x.1) ≤ 1 := hG j x.1
          have hp2 : v (δ₀ ^ expF x.2 * (y_prev ^ j).coeff x.2) ≤ 1 := hpow_bound j x.2 (by omega)
          calc v δ₀ ^ (2 * m - 2 - expF x.2) * v ((G.coeff j).coeff x.1) *
                v (δ₀ ^ expF x.2 * (y_prev ^ j).coeff x.2)
              ≤ 1 * 1 * 1 := mul_le_mul' (mul_le_mul' hp0 hp1) hp2
            _ = 1 := by simp
        -- Step 3: Extract `a₀ * y m = -(G.eval y_prev).coeff m` via Taylor expansion.
        set δp : Polynomial K := Polynomial.C (y m) * Polynomial.X ^ m
        have hseq_succ : seqTrunc y (m + 1) = y_prev + δp := by
          ext k
          rw [Polynomial.coeff_add, seqTrunc_coeff, seqTrunc_coeff, Polynomial.coeff_C_mul_X_pow]
          by_cases hkm : k < m
          · simp [hkm, show k < m + 1 by omega, show k ≠ m by omega]
          · by_cases hkeq : k = m
            · subst hkeq; simp
            · simp [hkm, show ¬ k < m + 1 by omega, hkeq]
        obtain ⟨Q, hQ⟩ := poly_eval_add_taylor G y_prev δp
        have h0 : (G.eval (seqTrunc y (m + 1))).coeff m = 0 :=
          (Polynomial.X_pow_dvd_iff.mp (hroot (m + 1))) m (Nat.lt_succ_self m)
        rw [hseq_succ, hQ, Polynomial.coeff_add, Polynomial.coeff_add] at h0
        have hquad0 : (δp ^ 2 * Q).coeff m = 0 := by
          have hdvd : (Polynomial.X : Polynomial K) ^ (2 * m) ∣ δp ^ 2 * Q := by
            have h1 : δp ^ 2 = Polynomial.X ^ (2 * m) * Polynomial.C (y m ^ 2) := by
              simp only [δp, mul_pow, ← pow_mul, map_pow]; ring
            rw [h1]
            exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
          exact (Polynomial.X_pow_dvd_iff.mp hdvd) m (by omega)
        have hlin_eq : (G.derivative.eval y_prev * δp).coeff m = a₀ * y m := by
          have h1 : G.derivative.eval y_prev * δp =
              Polynomial.X ^ m * (G.derivative.eval y_prev * Polynomial.C (y m)) := by
            simp only [δp]; ring
          rw [h1, Polynomial.coeff_X_pow_mul', ite_eq_left (le_refl m), Nat.sub_self,
            Polynomial.coeff_mul_C]
          have hy0_eq : (G.derivative.eval y_prev).coeff 0 = a₀ := by
            have hdiff : (Polynomial.X : Polynomial K) ∣ y_prev - Polynomial.C (y 0) := by
              rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, seqTrunc_coeff,
                ite_eq_left (by omega : 0 < m), Polynomial.coeff_C_zero, sub_self]
            have hsub := dvd_trans hdiff (Polynomial.sub_dvd_eval_sub _ _ G.derivative)
            have hc := Polynomial.X_dvd_iff.mp hsub
            rw [Polynomial.coeff_sub] at hc
            exact sub_eq_zero.mp hc
          rw [hy0_eq]
        rw [hquad0, add_zero, hlin_eq] at h0
        have hrel : a₀ * y m = -((G.eval y_prev).coeff m) := eq_neg_of_add_eq_zero_right h0
        -- Step 4: Conclude `v (δ₀ ^ (2 * m - 1) * y m) ≤ 1`.
        have hexp_m : 2 * m - 1 = (2 * m - 2) + 1 := by omega
        rw [hexp_m, pow_succ, mul_assoc, map_mul, map_mul]
        calc v (δ₀ ^ (2 * m - 2)) * (v δ₀ * v (y m))
            ≤ v (δ₀ ^ (2 * m - 2)) * (v a₀ * v (y m)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hvδ₀_le_a₀ zero_le) zero_le
          _ = v (δ₀ ^ (2 * m - 2) * (a₀ * y m)) := by rw [map_mul, map_mul]
          _ = v (δ₀ ^ (2 * m - 2) * (G.eval y_prev).coeff m) := by
              rw [hrel, mul_neg, Valuation.map_neg]
          _ ≤ 1 := heval_bound
  intro n
  rcases n with _ | n
  · simpa using hy0_le
  · have hexp : 2 * (n + 1) = (2 * (n + 1) - 1) + 1 := by omega
    rw [hexp, pow_succ, mul_comm (δ₀ ^ (2 * (n + 1) - 1)) δ₀, mul_assoc, map_mul]
    calc v δ₀ * v (δ₀ ^ (2 * (n + 1) - 1) * y (n + 1))
        ≤ 1 * 1 := mul_le_mul' hvδ₀_le (hsharp (n + 1))
      _ = 1 := one_mul 1

/-! ### 6. `ν = 1` Local Valuation Bound for all `d ≥ 1` -/

/-- If `X^2 ∣ G.coeff 0` and `X ∣ G.coeff 1`, then `X^2 ∣ G.resultant G.derivative d (d - 1)`
for all `d ≥ 2`. Proof: every summand in the Leibniz expansion of the Sylvester determinant
has `X^2` dividing the product of its row-0 and row-1 entries. -/
lemma X_sq_dvd_resultant_of_singular
    {R : Type*} [CommRing R] {d : ℕ} {G : Polynomial (Polynomial R)}
    (hd : 2 ≤ d)
    (hc0 : (Polynomial.X : Polynomial R) ^ 2 ∣ G.coeff 0)
    (hc1 : (Polynomial.X : Polynomial R) ∣ G.coeff 1) :
    (Polynomial.X : Polynomial R) ^ 2 ∣ G.resultant G.derivative d (d - 1) := by
  rw [Polynomial.resultant, Matrix.det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine dvd_mul_of_dvd_right ?_ _
  -- Reindex the product over rows `r : Fin (d + (d - 1))` using `σ⁻¹`:
  -- `∏ i, M (σ i) i = ∏ r, M r (σ⁻¹ r)`.
  set M := Polynomial.sylvester G G.derivative d (d - 1)
  have hprod_eq : ∏ i : Fin (d + (d - 1)), M (σ i) i =
      ∏ r : Fin (d + (d - 1)), M r (σ.symm r) := by
    refine Fintype.prod_equiv σ _ _ fun i => ?_
    simp
  rw [hprod_eq]
  let r0 : Fin (d + (d - 1)) := ⟨0, by omega⟩
  let r1 : Fin (d + (d - 1)) := ⟨1, by omega⟩
  have hr01 : r0 ≠ r1 := by simp [r0, r1, Fin.ext_iff]
  have hmem0 : r0 ∈ (Finset.univ : Finset (Fin (d + (d - 1)))) := Finset.mem_univ r0
  have hmem1 : r1 ∈ (Finset.univ.erase r0 : Finset (Fin (d + (d - 1)))) :=
    Finset.mem_erase.mpr ⟨hr01.symm, Finset.mem_univ r1⟩
  have hdvd_pair : M r0 (σ.symm r0) * M r1 (σ.symm r1) ∣
      ∏ r : Fin (d + (d - 1)), M r (σ.symm r) := by
    rw [← Finset.mul_prod_erase _ _ hmem0, ← Finset.mul_prod_erase _ _ hmem1, ← mul_assoc]
    exact dvd_mul_right _ _
  refine dvd_trans ?_ hdvd_pair
  -- Analyze `j0 = σ.symm r0` and `j1 = σ.symm r1` (`j1 ≠ j0`).
  set j0 := σ.symm r0
  set j1 := σ.symm r1
  have hj01 : j0 ≠ j1 := fun h => hr01 (σ.symm.injective h)
  -- Helper: inspect row 0 of `M = sylvester G G' d (d - 1)`.
  have hrow0 : (Polynomial.X : Polynomial R) ^ 2 ∣ M r0 j0 ∨
      (j0 = Fin.castAdd (d - 1) ⟨0, by omega⟩ ∧ (Polynomial.X : Polynomial R) ∣ M r0 j0) := by
    refine Fin.addCases (fun c => ?_) (fun c => ?_) j0
    · simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc, r0]
      split_ifs with h
      · have hc_zero : c.1 = 0 := by omega
        have hce : c = ⟨0, by omega⟩ := Fin.ext hc_zero
        right
        refine ⟨by rw [hce], ?_⟩
        rw [hc_zero, Nat.sub_zero, Polynomial.coeff_derivative]
        simpa using hc1
      · left; exact dvd_zero _
    · simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc, r0]
      split_ifs with h
      · have hc_zero : c.1 = 0 := by omega
        left
        rw [hc_zero, Nat.sub_zero]
        exact hc0
      · left; exact dvd_zero _
  rcases hrow0 with hX2 | ⟨hj0_eq, hX_r0⟩
  · exact dvd_mul_of_dvd_left hX2 _
  · -- Since `j0 = castAdd (d - 1) 0` and `j1 ≠ j0`, every entry `M r1 j1` is divisible by `X`.
    have hX_r1_aux : ∀ j, j ≠ j0 → (Polynomial.X : Polynomial R) ∣ M r1 j := by
      intro j
      refine Fin.addCases (fun c => ?_) (fun c => ?_) j
      · intro hne
        simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc, r1]
        split_ifs with h
        · have hc_ne0 : c.1 ≠ 0 := by
            intro hc0'
            apply hne
            rw [hj0_eq]
            exact congrArg (Fin.castAdd (d - 1)) (Fin.ext hc0')
          have hc1_eq : c.1 = 1 := by omega
          rw [hc1_eq, Nat.sub_self, Polynomial.coeff_derivative]
          simpa using hc1
        · exact dvd_zero _
      · intro _
        simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc, r1]
        split_ifs with h
        · rcases Nat.eq_zero_or_pos c.1 with hc0' | hc_pos
          · rw [hc0', Nat.sub_zero]
            exact hc1
          · have hc1_eq : c.1 = 1 := by omega
            rw [hc1_eq, Nat.sub_self]
            exact dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hc0
        · exact dvd_zero _
    have hX_r1 : (Polynomial.X : Polynomial R) ∣ M r1 j1 := hX_r1_aux j1 hj01.symm
    rw [sq]
    exact mul_dvd_mul hX_r0 hX_r1

/-- Congruence of determinants modulo an element `m` in a commutative ring. -/
private lemma matrix_det_sub_dvd {R : Type*} [CommRing R] {n : ℕ} {m : R}
    {A B : Matrix (Fin n) (Fin n) R} (h : ∀ i j, m ∣ A i j - B i j) :
    m ∣ A.det - B.det := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun σ _ => ?_
  rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, ← mul_sub]
  refine dvd_mul_of_dvd_right ?_ _
  have hprod : ∀ s : Finset (Fin n), m ∣ (∏ i ∈ s, A (σ i) i) - (∏ i ∈ s, B (σ i) i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hsplit : A (σ a) a * (∏ i ∈ s, A (σ i) i) - B (σ a) a * (∏ i ∈ s, B (σ i) i) =
          (A (σ a) a - B (σ a) a) * (∏ i ∈ s, A (σ i) i) +
          B (σ a) a * ((∏ i ∈ s, A (σ i) i) - (∏ i ∈ s, B (σ i) i)) := by ring
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_left (h (σ a) a) _) (dvd_mul_of_dvd_right ih _)
  exact hprod Finset.univ

/-- Congruence of resultants modulo `X^2` when bivariate polynomials agree modulo `X^2`. -/
private lemma resultant_sub_dvd_of_coeff_sub_dvd {R : Type*} [CommRing R] {m n : ℕ}
    {f₁ f₂ g₁ g₂ : Polynomial (Polynomial R)} {q : Polynomial R}
    (hf : ∀ j, q ∣ f₁.coeff j - f₂.coeff j) (hg : ∀ j, q ∣ g₁.coeff j - g₂.coeff j) :
    q ∣ f₁.resultant g₁ m n - f₂.resultant g₂ m n := by
  rw [Polynomial.resultant, Polynomial.resultant]
  refine matrix_det_sub_dvd fun i j => ?_
  refine Fin.addCases (fun c => ?_) (fun c => ?_) j
  · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc]
    split_ifs
    · exact hg (i.1 - c.1)
    · rw [sub_self]; exact dvd_zero _
  · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc]
    split_ifs
    · exact hf (i.1 - c.1)
    · rw [sub_self]; exact dvd_zero _

/-- Exact resultant factorization for `F = (Y - C a) * H`:
`Res(F, F', d, d - 1) = (-1)^(d - 1) * (H.eval a)^2 * Res(H, H', d - 1, d - 2)`
whenever `H` is monic of degree `d - 1 ≥ 1` over a domain of characteristic `0`. -/
private lemma resultant_linear_mul_deriv
    {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {d : ℕ} (hd : 2 ≤ d) (a : R) {H : R[X]} (hH_mon : H.Monic) (hH_deg : H.natDegree = d - 1) :
    let L : R[X] := Polynomial.X - Polynomial.C a
    let F : R[X] := L * H
    F.resultant F.derivative d (d - 1) =
      (-1 : R) ^ (d - 1) * (H.eval a) ^ 2 * H.resultant H.derivative (d - 1) (d - 2) := by
  intro L F
  have hL_mon : L.Monic := Polynomial.monic_X_sub_C a
  have hL_deg : L.natDegree = 1 := Polynomial.natDegree_X_sub_C a
  have hF_deriv : F.derivative = H + L * H.derivative := by
    simp only [F, L, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul]
  have hH_deriv_deg : H.derivative.natDegree = d - 2 := by
    -- Direct calculation of `natDegree H.derivative`
    have hle : H.derivative.natDegree ≤ d - 2 := by
      have := Polynomial.natDegree_derivative_le H; omega
    have hge : d - 2 ≤ H.derivative.natDegree := by
      refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [Polynomial.coeff_derivative]
      have hidx : d - 2 + 1 = d - 1 := by omega
      rw [hidx, ← hH_deg, ← Polynomial.leadingCoeff, hH_mon.leadingCoeff, one_mul]
      have : ((d - 2 : ℕ) : R) + 1 ≠ 0 := by
        rw [show ((d - 2 : ℕ) : R) + 1 = ((d - 2 + 1 : ℕ) : R) by push_cast; rfl, Nat.cast_ne_zero]
        omega
      exact this
    exact le_antisymm hle hge
  have hF_deriv_deg : F.derivative.natDegree ≤ d - 1 := by
    have hF_deg : F.natDegree ≤ d := by
      refine le_trans (Polynomial.natDegree_mul_le) ?_
      rw [hL_deg, hH_deg]; omega
    exact le_trans (Polynomial.natDegree_derivative_le F) (by omega)
  have hd_eq : d = L.natDegree + H.natDegree := by rw [hL_deg, hH_deg]; omega
  have hstep1 : F.resultant F.derivative d (d - 1) =
      L.resultant F.derivative L.natDegree (d - 1) * H.resultant F.derivative H.natDegree (d - 1) := by
    have h := Polynomial.resultant_mul_left L H F.derivative (d - 1) hF_deriv_deg
    rw [← hd_eq] at h
    exact h
  rw [hstep1]
  -- Factor 1: `Res(L, F', 1, d - 1) = F'.eval a = H.eval a`
  have hfac1 : L.resultant F.derivative L.natDegree (d - 1) = H.eval a := by
    rw [hL_deg, show L = Polynomial.X - Polynomial.C a from rfl,
      Polynomial.resultant_X_sub_C_left F.derivative (d - 1) a hF_deriv_deg, hF_deriv,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
  rw [hfac1]
  -- Factor 2: `Res(H, H + L * H', d - 1, d - 1) = Res(H, L * H', d - 1, d - 1)`
  have hfac2a : H.resultant F.derivative H.natDegree (d - 1) =
      H.resultant (L * H.derivative) H.natDegree (d - 1) := by
    rw [hF_deriv, add_comm]
    have hdeg1 : (1 : R[X]).natDegree + H.natDegree ≤ d - 1 := by
      rw [Polynomial.natDegree_one, zero_add, hH_deg]
    have h := Polynomial.resultant_add_mul_right H (L * H.derivative) (1 : R[X]) H.natDegree (d - 1) hdeg1 le_rfl
    rw [mul_one] at h
    exact h
  rw [hfac2a]
  -- Factor 2b: `Res(H, L * H', d - 1, 1 + (d - 2)) = Res(H, L, d - 1, 1) * Res(H, H', d - 1, d - 2)`
  have hd1_eq : d - 1 = L.natDegree + H.derivative.natDegree := by
    rw [hL_deg, hH_deriv_deg]; omega
  have hstep2 : H.resultant (L * H.derivative) H.natDegree (d - 1) =
      H.resultant L H.natDegree L.natDegree * H.resultant H.derivative H.natDegree H.derivative.natDegree := by
    have h := Polynomial.resultant_mul_right H L H.derivative H.natDegree le_rfl
    rw [← hd1_eq] at h
    exact h
  rw [hstep2, hL_deg, show L = Polynomial.X - Polynomial.C a from rfl,
    Polynomial.resultant_X_sub_C_right H H.natDegree a le_rfl, hH_deg, hH_deriv_deg]
  ring

/-- **`ν = 1` Local Valuation Bound (All `d ≥ 1`)**:
Over any characteristic-zero field `K` with valuation `v`, for any monic `G ∈ O_v[T][Y]`
of degree `d ≥ 1` with `Δ(0) = 0` and `δ₁ = Δ.coeff 1 ≠ 0`, any formal root `y` satisfies
`v (y 0) ≤ 1` and `v (δ₁ * y 1) ≤ 1`. -/
theorem local_nu_one_bound [CharZero K]
    {d : ℕ} {G : Polynomial (Polynomial K)} {y : ℕ → K}
    (hd : 1 ≤ d) (hmon : G.Monic) (hdeg : G.natDegree = d)
    (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1)
    (hΔ₀ : (G.resultant G.derivative d (d - 1)).coeff 0 = 0)
    (hδ₁ : (G.resultant G.derivative d (d - 1)).coeff 1 ≠ 0)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M)) :
    v (y 0) ≤ 1 ∧ v ((G.resultant G.derivative d (d - 1)).coeff 1 * y 1) ≤ 1 := by
  have hy0_le : v (y 0) ≤ 1 := local_val_y_zero_le_one v hmon hG (hroot 1)
  refine ⟨hy0_le, ?_⟩
  -- `d = 1` is impossible since `Res(G, 1, 1, 0) = 1` has coeff 0 = 1 ≠ 0.
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    subst hd1
    have hD1 : G.derivative = 1 := by
      have hG1 : G = Polynomial.X + Polynomial.C (G.coeff 0) := by
        ext j
        rcases j with _ | j
        · simp
        · rcases j with _ | j
          · have hlc : G.coeff 1 = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
            simp [hlc]
          · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < j + 2), Polynomial.coeff_X]
      rw [hG1, Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C, add_zero]
    rw [hD1, Polynomial.resultant_one_right, pow_zero, Polynomial.coeff_one_zero] at hΔ₀
    exact one_ne_zero hΔ₀
  -- Shift `Y ↦ Y + y 0` so WLOG `y 0 = 0` with identical `d, Δ, y 1`.
  obtain ⟨hG₁_mon, hG₁_deg, hG₁_val, hres_eq, hroot₁⟩ :=
    local_y_shift_invariance v hmon hdeg hG hy0_le hroot
  set G₁ : Polynomial (Polynomial K) := G.comp (Polynomial.X + Polynomial.C (Polynomial.C (y 0)))
  set y₁ : ℕ → K := fun n => if n = 0 then y 0 - y 0 else y n
  have hy₁0 : y₁ 0 = 0 := sub_self (y 0)
  have hy₁1 : y₁ 1 = y 1 := rfl
  rw [← hres_eq, ← hy₁1]
  set δ₁ : K := (G₁.resultant G₁.derivative d (d - 1)).coeff 1
  have hΔ₁0 : (G₁.resultant G₁.derivative d (d - 1)).coeff 0 = 0 := by rw [hres_eq]; exact hΔ₀
  have hδ₁_ne : δ₁ ≠ 0 := by dsimp only [δ₁]; rw [hres_eq]; exact hδ₁
  -- If `v (y₁ 1) ≤ 1`, then `v (δ₁ * y₁ 1) ≤ 1 * 1 = 1` immediately.
  by_cases hy1_le : v (y₁ 1) ≤ 1
  · rw [map_mul]
    have hvδ₁ : v δ₁ ≤ 1 := val_resultant_le_one v hG₁_val (val_deriv_biv_le_one v hG₁_val) 1
    calc v δ₁ * v (y₁ 1) ≤ 1 * 1 := mul_le_mul' hvδ₁ hy1_le
      _ = 1 := one_mul 1
  push Not at hy1_le
  -- Now `1 < v (y₁ 1)`. Extract `(G₁.coeff 0).coeff 0 = 0` and `(G₁.coeff 0).coeff 1 + (G₁.coeff 1).coeff 0 * y₁ 1 = 0`.
  have hseq2 : seqTrunc y₁ 2 = Polynomial.C (y₁ 1) * Polynomial.X := by
    ext k
    rw [seqTrunc_coeff, Polynomial.coeff_C_mul_X]
    rcases k with _ | k
    · simp [hy₁0]
    · rcases k with _ | k
      · simp
      · simp [show ¬ k + 2 < 2 by omega]
  have hG₁_ev2 : (Polynomial.X : Polynomial K) ^ 2 ∣ G₁.eval (Polynomial.C (y₁ 1) * Polynomial.X) := by
    rw [← hseq2]; exact hroot₁ 2
  have hc00 : (G₁.coeff 0).coeff 0 = 0 := by
    have h0 := (Polynomial.X_pow_dvd_iff.mp hG₁_ev2) 0 (by omega)
    rw [Polynomial.eval_eq_sum_range, Polynomial.finsetSum_coeff] at h0
    rw [Finset.sum_eq_single 0] at h0
    · simpa using h0
    · intro j _ hj
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      rw [pow_succ', mul_pow, Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxsum := Finset.mem_antidiagonal.mp hx
      have hx2 : x.2 = 0 := by omega
      rw [hx2]
      have hX0 : ((Polynomial.C (y₁ 1) * Polynomial.X) * (Polynomial.C (y₁ 1) * Polynomial.X) ^ j').coeff 0 = 0 := by
        simp [Polynomial.mul_coeff_zero]
      rw [← mul_pow, hX0, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.succ_pos _)))
  have hlin_rel : (G₁.coeff 0).coeff 1 + (G₁.coeff 1).coeff 0 * y₁ 1 = 0 := by
    have h1 := (Polynomial.X_pow_dvd_iff.mp hG₁_ev2) 1 (by omega)
    rw [Polynomial.eval_eq_sum_range, Polynomial.finsetSum_coeff] at h1
    have hsum_split : ∑ j ∈ Finset.range (G₁.natDegree + 1),
        (G₁.coeff j * (Polynomial.C (y₁ 1) * Polynomial.X) ^ j).coeff 1 =
        (G₁.coeff 0).coeff 1 + (G₁.coeff 1).coeff 0 * y₁ 1 := by
      have h01 : 1 < G₁.natDegree + 1 := by omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < G₁.natDegree + 1))]
      have hmem1 : 1 ∈ (Finset.range (G₁.natDegree + 1)).erase 0 := by
        simp [Finset.mem_erase, Finset.mem_range, h01]
      rw [← Finset.add_sum_erase _ _ hmem1]
      have hrest : ∑ j ∈ ((Finset.range (G₁.natDegree + 1)).erase 0).erase 1,
          (G₁.coeff j * (Polynomial.C (y₁ 1) * Polynomial.X) ^ j).coeff 1 = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj2 : 2 ≤ j := by
          simp only [Finset.mem_erase] at hj
          omega
        have hdvd2 : (Polynomial.X : Polynomial K) ^ 2 ∣
            G₁.coeff j * (Polynomial.C (y₁ 1) * Polynomial.X) ^ j := by
          rw [mul_pow]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow Polynomial.X hj2) _) _
        exact (Polynomial.X_pow_dvd_iff.mp hdvd2) 1 (by omega)
      rw [hrest, add_zero, pow_zero, mul_one, pow_one]
      have ht1 : (G₁.coeff 1 * (Polynomial.C (y₁ 1) * Polynomial.X)).coeff 1 =
          (G₁.coeff 1).coeff 0 * y₁ 1 := by
        rw [← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
      rw [ht1]
    rw [hsum_split] at h1
    exact h1
  -- Show `(G₁.coeff 1).coeff 0 ≠ 0` using `X_sq_dvd_resultant_of_singular`.
  set a : K := (G₁.coeff 1).coeff 0
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hc01 : (G₁.coeff 0).coeff 1 = 0 := by
      rw [ha0, zero_mul, add_zero] at hlin_rel; exact hlin_rel
    have hX2_c0 : (Polynomial.X : Polynomial K) ^ 2 ∣ G₁.coeff 0 := by
      rw [Polynomial.X_pow_dvd_iff]
      intro k hk
      rcases k with _ | k
      · exact hc00
      · have hk0 : k = 0 := by omega
        subst hk0; exact hc01
    have hX_c1 : (Polynomial.X : Polynomial K) ∣ G₁.coeff 1 :=
      Polynomial.X_dvd_iff.mpr ha0
    have hX2_Δ := X_sq_dvd_resultant_of_singular hd2 hX2_c0 hX_c1
    exact hδ₁_ne ((Polynomial.X_pow_dvd_iff.mp hX2_Δ) 1 (by omega))
  -- Exact mod `X^2` factorization: divide `G₁` by `L = Y - C (C (y₁ 1) * X)`.
  set p_lin : Polynomial K := Polynomial.C (y₁ 1) * Polynomial.X
  set L : Polynomial (Polynomial K) := Polynomial.X - Polynomial.C p_lin
  set H : Polynomial (Polynomial K) := G₁ /ₘ L
  set F : Polynomial (Polynomial K) := L * H
  have hL_mon : L.Monic := Polynomial.monic_X_sub_C p_lin
  have hL_deg : L.natDegree = 1 := Polynomial.natDegree_X_sub_C p_lin
  have hdiv_eq : G₁ = F + Polynomial.C (G₁.eval p_lin) := by
    have h1 := Polynomial.modByMonic_add_div G₁ L
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at h1
    calc G₁ = Polynomial.C (G₁.eval p_lin) + L * (G₁ /ₘ L) := h1.symm
      _ = F + Polynomial.C (G₁.eval p_lin) := by rw [add_comm]
  have hH_deg : H.natDegree = d - 1 := by
    have h1 : (G₁ /ₘ L).natDegree = G₁.natDegree - L.natDegree :=
      Polynomial.natDegree_divByMonic G₁ hL_mon
    rw [hG₁_deg, hL_deg] at h1
    exact h1
  have hH_mon : H.Monic := by
    have hF_coeff_d : F.coeff d = 1 := by
      have h1 := congrArg (fun p : Polynomial (Polynomial K) => p.coeff d) hdiv_eq
      rw [Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_right (by omega : d ≠ 0), add_zero] at h1
      rw [← h1, ← hG₁_deg, ← Polynomial.leadingCoeff, hG₁_mon.leadingCoeff]
    have hF_coeff_d' : F.coeff d = H.coeff (d - 1) := by
      have hd1 : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hd1]
      simp only [F, L, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : H.natDegree < (d - 1) + 1), mul_zero, sub_zero]
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hH_deg, ← hF_coeff_d', hF_coeff_d]
  -- Compare `Δ(G₁)` and `Δ(F)` modulo `X^2`.
  have hcoeff_cong : ∀ j, (Polynomial.X : Polynomial K) ^ 2 ∣ G₁.coeff j - F.coeff j := by
    intro j
    have hsub : G₁.coeff j - F.coeff j = (Polynomial.C (G₁.eval p_lin)).coeff j := by
      have h1 := congrArg (fun p : Polynomial (Polynomial K) => p.coeff j) hdiv_eq
      rw [Polynomial.coeff_add] at h1
      rw [h1]; ring
    rw [hsub, Polynomial.coeff_C]
    split_ifs
    · exact hG₁_ev2
    · exact dvd_zero _
  have hderiv_cong : ∀ j, (Polynomial.X : Polynomial K) ^ 2 ∣ G₁.derivative.coeff j - F.derivative.coeff j := by
    intro j
    rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative, ← sub_mul]
    exact dvd_mul_of_dvd_left (hcoeff_cong (j + 1)) _
  have hres_cong : (Polynomial.X : Polynomial K) ^ 2 ∣
      G₁.resultant G₁.derivative d (d - 1) - F.resultant F.derivative d (d - 1) :=
    resultant_sub_dvd_of_coeff_sub_dvd hcoeff_cong hderiv_cong
  have hres0_eq : (F.resultant F.derivative d (d - 1)).coeff 0 = 0 := by
    have h0 := (Polynomial.X_pow_dvd_iff.mp hres_cong) 0 (by omega)
    rw [Polynomial.coeff_sub, hΔ₁0, zero_sub, neg_eq_zero] at h0
    exact h0
  have hres1_eq : (F.resultant F.derivative d (d - 1)).coeff 1 = δ₁ := by
    have h1 := (Polynomial.X_pow_dvd_iff.mp hres_cong) 1 (by omega)
    rw [Polynomial.coeff_sub] at h1
    exact (sub_eq_zero.mp h1).symm
  -- Apply `resultant_linear_mul_deriv` to `F = L * H`.
  have hF_res := resultant_linear_mul_deriv hd2 p_lin hH_mon hH_deg
  set R_H : Polynomial K := H.resultant H.derivative (d - 1) (d - 2)
  -- Determine `(H.coeff j).coeff 0` and `(H.coeff j).coeff 1` from `G₁ ≡ (Y - C p_lin) * H (mod X^2)`.
  have hH_coeff0 : ∀ j, (H.coeff j).coeff 0 = (G₁.coeff (j + 1)).coeff 0 := by
    intro j
    have hcong := (Polynomial.X_pow_dvd_iff.mp (hcoeff_cong (j + 1))) 0 (by omega)
    rw [Polynomial.coeff_sub] at hcong
    have heq := sub_eq_zero.mp hcong
    rw [heq]
    have hFj : F.coeff (j + 1) = H.coeff j - p_lin * H.coeff (j + 1) := by
      simp only [F, L, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    rw [hFj, Polynomial.coeff_sub, Polynomial.mul_coeff_zero]
    have hp0 : p_lin.coeff 0 = 0 := by simp [p_lin]
    rw [hp0, zero_mul, sub_zero]
  have hH_coeff1 : ∀ j, (H.coeff j).coeff 1 =
      (G₁.coeff (j + 1)).coeff 1 + y₁ 1 * (G₁.coeff (j + 2)).coeff 0 := by
    intro j
    have hcong := (Polynomial.X_pow_dvd_iff.mp (hcoeff_cong (j + 1))) 1 (by omega)
    rw [Polynomial.coeff_sub] at hcong
    have heq := sub_eq_zero.mp hcong
    have hFj : F.coeff (j + 1) = H.coeff j - p_lin * H.coeff (j + 1) := by
      simp only [F, L, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    rw [hFj, Polynomial.coeff_sub] at heq
    have hpmul : (p_lin * H.coeff (j + 1)).coeff 1 = y₁ 1 * (H.coeff (j + 1)).coeff 0 := by
      have h1 : p_lin * H.coeff (j + 1) = Polynomial.X * (Polynomial.C (y₁ 1) * H.coeff (j + 1)) := by
        simp only [p_lin]; ring
      rw [h1, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    rw [hpmul, hH_coeff0 (j + 1)] at heq
    rw [heq]; ring
  -- Evaluate `v` on `(H.coeff j).coeff 0` and `(H.coeff j).coeff 1`.
  have hH_v0 : ∀ j, v ((H.coeff j).coeff 0) ≤ 1 := fun j => by
    rw [hH_coeff0 j]; exact hG₁_val (j + 1) 0
  have hH_v1 : ∀ j, v ((H.coeff j).coeff 1) ≤ v (y₁ 1) := fun j => by
    rw [hH_coeff1 j]
    refine le_trans (v.map_add _ _) (max_le (le_trans (hG₁_val (j + 1) 1) (le_of_lt hy1_le)) ?_)
    rw [map_mul]
    calc v (y₁ 1) * v ((G₁.coeff (j + 2)).coeff 0)
        ≤ v (y₁ 1) * 1 := mul_le_mul_of_nonneg_left (hG₁_val (j + 2) 0) zero_le
      _ = v (y₁ 1) := mul_one _
  -- Bound `v (R_H.coeff 1) ≤ v (y₁ 1)` from the Sylvester matrix of `H` and `H'`.
  have hRH_v1 : v (R_H.coeff 1) ≤ v (y₁ 1) := by
    set M := Polynomial.sylvester H H.derivative (d - 1) (d - 2)
    have hM_v0 : ∀ i j, v ((M i j).coeff 0) ≤ 1 := by
      intro i j
      refine Fin.addCases (fun c => ?_) (fun c => ?_) j
      · simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc]
        split_ifs
        · rw [Polynomial.coeff_derivative,
            show (((i.1 - c.1 : ℕ) : Polynomial K) + 1) = (((i.1 - c.1 + 1 : ℕ) : Polynomial K)) by push_cast; rfl,
            Polynomial.coeff_mul_natCast, map_mul]
          calc v ((H.coeff (i.1 - c.1 + 1)).coeff 0) * v ((i.1 - c.1 + 1 : ℕ) : K)
              ≤ 1 * 1 := mul_le_mul' (hH_v0 _) (val_natCast_le_one v _)
            _ = 1 := one_mul 1
        · simp
      · simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc]
        split_ifs
        · exact hH_v0 _
        · simp
    have hM_v1 : ∀ i j, v ((M i j).coeff 1) ≤ v (y₁ 1) := by
      intro i j
      refine Fin.addCases (fun c => ?_) (fun c => ?_) j
      · simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc]
        split_ifs
        · rw [Polynomial.coeff_derivative,
            show (((i.1 - c.1 : ℕ) : Polynomial K) + 1) = (((i.1 - c.1 + 1 : ℕ) : Polynomial K)) by push_cast; rfl,
            Polynomial.coeff_mul_natCast, map_mul]
          calc v ((H.coeff (i.1 - c.1 + 1)).coeff 1) * v ((i.1 - c.1 + 1 : ℕ) : K)
              ≤ v (y₁ 1) * 1 := mul_le_mul' (hH_v1 _) (val_natCast_le_one v _)
            _ = v (y₁ 1) := mul_one _
        · rw [Polynomial.coeff_zero, map_zero]; exact zero_le
      · simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc]
        split_ifs
        · exact hH_v1 _
        · rw [Polynomial.coeff_zero, map_zero]; exact zero_le
    -- For any finite product of polynomials with `v(p.coeff 0) ≤ 1` and `v(p.coeff 1) ≤ v (y₁ 1)`,
    -- the product satisfies the same two bounds.
    have hprod_v : ∀ (σ : Equiv.Perm (Fin (d - 1 + (d - 2)))) (s : Finset (Fin (d - 1 + (d - 2)))),
        v ((∏ i ∈ s, M (σ i) i).coeff 0) ≤ 1 ∧ v ((∏ i ∈ s, M (σ i) i).coeff 1) ≤ v (y₁ 1) := by
      intro σ s
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty, Polynomial.coeff_one_zero, map_one, le_refl, true_and]
        rw [Polynomial.coeff_one, ite_eq_right (by decide : (1 : ℕ) ≠ 0), map_zero]
        exact zero_le
      | insert i s hi ih =>
        rw [Finset.prod_insert hi]
        refine ⟨?_, ?_⟩
        · rw [Polynomial.mul_coeff_zero, map_mul]
          calc v ((M (σ i) i).coeff 0) * v ((∏ j ∈ s, M (σ j) j).coeff 0)
              ≤ 1 * 1 := mul_le_mul' (hM_v0 _ _) ih.1
            _ = 1 := one_mul 1
        · rw [Polynomial.coeff_mul]
          refine val_finset_sum_le v _ _ fun x hx => ?_
          have hxsum := Finset.mem_antidiagonal.mp hx
          rw [map_mul]
          rcases Nat.eq_zero_or_pos x.1 with hx1 | hx1
          · have hx2 : x.2 = 1 := by omega
            rw [hx1, hx2]
            calc v ((M (σ i) i).coeff 0) * v ((∏ j ∈ s, M (σ j) j).coeff 1)
                ≤ 1 * v (y₁ 1) := mul_le_mul' (hM_v0 _ _) ih.2
              _ = v (y₁ 1) := one_mul _
          · have hx1_eq : x.1 = 1 := by omega
            have hx2_eq : x.2 = 0 := by omega
            rw [hx1_eq, hx2_eq]
            calc v ((M (σ i) i).coeff 1) * v ((∏ j ∈ s, M (σ j) j).coeff 0)
                ≤ v (y₁ 1) * 1 := mul_le_mul' (hM_v1 _ _) ih.1
              _ = v (y₁ 1) := mul_one _
    rw [show R_H = M.det from rfl, Matrix.det_apply, Polynomial.finsetSum_coeff]
    refine val_finset_sum_le v _ _ fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul, map_mul]
    calc v ((↑(Equiv.Perm.sign σ : ℤ) : K)) * v ((∏ i, M (σ i) i).coeff 1)
        ≤ 1 * v (y₁ 1) := mul_le_mul' (val_intCast_le_one v _) (hprod_v σ Finset.univ).2
      _ = v (y₁ 1) := one_mul _
  -- Compute `(H.eval p_lin).coeff 0 = a`, deduce `R_H.coeff 0 = 0`, and extract `δ₁ = (-1)^(d-1) * a^2 * R_H.coeff 1`.
  have hHev0 : (H.eval p_lin).coeff 0 = a := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single 0]
    · rw [pow_zero, mul_one, hH_coeff0 0]
    · intro j _ hj
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      rw [Polynomial.mul_coeff_zero, pow_succ', Polynomial.mul_coeff_zero]
      have hp0 : p_lin.coeff 0 = 0 := by simp [p_lin]
      rw [hp0, zero_mul, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.succ_pos _)))
  have hRH0 : R_H.coeff 0 = 0 := by
    have h0 := congrArg (fun p : Polynomial K => p.coeff 0) hF_res
    rw [hres0_eq, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, sq,
      Polynomial.mul_coeff_zero, hHev0] at h0
    have hsign0 : (((-1 : Polynomial K) ^ (d - 1)).coeff 0) = (-1 : K) ^ (d - 1) := by
      have : (-1 : Polynomial K) ^ (d - 1) = Polynomial.C ((-1 : K) ^ (d - 1)) := by
        rw [map_pow, map_neg, map_one]
      rw [this, Polynomial.coeff_C_zero]
    rw [hsign0] at h0
    have hne : (-1 : K) ^ (d - 1) * (a * a) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (mul_ne_zero ha_ne ha_ne)
    exact (mul_eq_zero.mp h0.symm).resolve_left hne
  have hδ₁_eq : δ₁ = (-1 : K) ^ (d - 1) * a ^ 2 * R_H.coeff 1 := by
    have h1 := congrArg (fun p : Polynomial K => p.coeff 1) hF_res
    rw [hres1_eq] at h1
    have hsign : (-1 : Polynomial K) ^ (d - 1) = Polynomial.C ((-1 : K) ^ (d - 1)) := by
      rw [map_pow, map_neg, map_one]
    rw [hsign, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul] at h1
    have hsum : ∑ x ∈ Finset.antidiagonal 1, ((H.eval p_lin) ^ 2).coeff x.1 * R_H.coeff x.2 =
        a ^ 2 * R_H.coeff 1 := by
      rw [Finset.sum_eq_single (0, 1)]
      · rw [sq, Polynomial.mul_coeff_zero, hHev0, sq]
      · intro x hx hne
        have hxsum := Finset.mem_antidiagonal.mp hx
        have hx2 : x.2 = 0 := by
          by_contra h2
          have h2' : x.2 = 1 := by omega
          have h1' : x.1 = 0 := by omega
          exact hne (Prod.ext h1' h2')
        rw [hx2, hRH0, mul_zero]
      · intro hnot
        exact False.elim (hnot (Finset.mem_antidiagonal.mpr (zero_add 1)))
    rw [hsum] at h1
    rw [h1]; ring
  -- Compare the valuation of the discriminant coefficient with that of the linear term.
  have hay1 : a * y₁ 1 = -((G₁.coeff 0).coeff 1) := eq_neg_of_add_eq_zero_right hlin_rel
  have hv_ay1 : v (a * y₁ 1) ≤ 1 := by
    rw [hay1, Valuation.map_neg]
    exact hG₁_val 0 1
  have hvδ₁_le_a : v δ₁ ≤ v a := by
    rw [hδ₁_eq, map_mul, map_mul, map_pow, map_pow, Valuation.map_neg, map_one, one_pow, one_mul]
    calc v a ^ 2 * v (R_H.coeff 1)
        ≤ v a ^ 2 * v (y₁ 1) := mul_le_mul_of_nonneg_left hRH_v1 zero_le
      _ = v a * v (a * y₁ 1) := by rw [sq, map_mul, mul_assoc]
      _ ≤ v a * 1 := mul_le_mul_of_nonneg_left hv_ay1 zero_le
      _ = v a := mul_one _
  rw [map_mul]
  calc v δ₁ * v (y₁ 1)
      ≤ v a * v (y₁ 1) := mul_le_mul_of_nonneg_right hvδ₁_le_a zero_le
    _ = v (a * y₁ 1) := (map_mul v a (y₁ 1)).symm
    _ ≤ 1 := hv_ay1

end ValuationHelpers

/-! ### 7. Global Corollary: `ν = 1` Case of `MonicInitialPrefixHyp` (All `d ≥ 1`) -/

/-- **`ν = 1` Global Prefix Bound (All `d ≥ 1`)**:
For any monic `Gt ∈ O[T][Y]` of degree `d ≥ 1` whose discriminant resultant `Δ` has
`Δ.coeff 0 = 0` and `Δ.coeff 1 ≠ 0` with `D_R / Δ.coeff 1 ∈ O`, the integer `D_μ = D_R`
already clears the denominators of `yt 0` and `yt 1` (`∀ n ≤ 1, IsIntegral ℤ (D_R * yt n)`). -/
theorem monicInitialPrefix_nu_one
    {d D_R : ℕ} {Gt : Polynomial (Polynomial QbarLoc)} {yt : ℕ → QbarLoc}
    (hd : 1 ≤ d) (hmon : Gt.Monic) (hdeg : Gt.natDegree = d)
    (hint : ∀ j k, IsIntegral ℤ ((Gt.coeff j).coeff k))
    (hΔ₀ : (Gt.resultant Gt.derivative d (d - 1)).coeff 0 = 0)
    (hΔ₁ : (Gt.resultant Gt.derivative d (d - 1)).coeff 1 ≠ 0)
    (hinv : IsIntegral ℤ ((D_R : QbarLoc) / (Gt.resultant Gt.derivative d (d - 1)).coeff 1))
    (hroot : ∀ M, (Polynomial.X : Polynomial QbarLoc) ^ M ∣ Gt.eval (seqTrunc yt M)) :
    ∀ n ≤ 1, IsIntegral ℤ ((D_R : QbarLoc) * yt n) := by
  classical
  -- Construct the finite extension `K / ℚ` containing all coefficients of `Gt` and `yt`.
  let S_G : Finset QbarLoc :=
    (Finset.range (Gt.natDegree + 1)).biUnion fun j =>
      (Finset.range ((Gt.coeff j).natDegree + 1)).image fun k => (Gt.coeff j).coeff k
  let S_y : Finset QbarLoc := (Finset.range 2).image yt
  let S : Finset QbarLoc := S_G ∪ S_y
  let K : IntermediateField ℚ QbarLoc := IntermediateField.adjoin ℚ (S : Set QbarLoc)
  have hK_fin : FiniteDimensional ℚ K := by
    refine IntermediateField.finiteDimensional_adjoin fun x _ => ?_
    exact (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have : NumberField K := { to_finiteDimensional := hK_fin }
  have hG_mem : ∀ j k, (Gt.coeff j).coeff k ∈ K := by
    intro j k
    by_cases hj : j ≤ Gt.natDegree
    · by_cases hk : k ≤ (Gt.coeff j).natDegree
      · refine IntermediateField.subset_adjoin ℚ (S : Set QbarLoc) ?_
        rw [Finset.mem_coe]
        refine Finset.mem_union_left S_y ?_
        rw [Finset.mem_biUnion]
        refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
        rw [Finset.mem_image]
        exact ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (Gt.coeff j).natDegree < k)]
        exact K.zero_mem
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Gt.natDegree < j),
        Polynomial.coeff_zero]
      exact K.zero_mem
  have hy_pre : ∀ i ≤ 1, yt i ∈ K := by
    intro i hi
    refine IntermediateField.subset_adjoin ℚ (S : Set QbarLoc) ?_
    rw [Finset.mem_coe]
    refine Finset.mem_union_right S_G ?_
    rw [Finset.mem_image]
    exact ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
  have hy_all : ∀ m : ℕ, yt m ∈ K :=
    formal_root_mem_subfield_of_prefix K hd hdeg hG_mem hy_pre hΔ₁ hroot
  -- Lift `Gt` and `yt` to `K`.
  let G : Polynomial (Polynomial K) :=
    ∑ j ∈ Finset.range (Gt.natDegree + 1),
      Polynomial.monomial j
        (∑ k ∈ Finset.range ((Gt.coeff j).natDegree + 1),
          Polynomial.monomial k ⟨(Gt.coeff j).coeff k, hG_mem j k⟩)
  let y : ℕ → K := fun m => ⟨yt m, hy_all m⟩
  have hmapG : mapBivPoly K.val.toRingHom G = Gt := by
    ext j k
    rw [mapBivPoly_coeff]
    simp only [G, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hj : j ≤ Gt.natDegree
    · rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        by_cases hk : k ≤ (Gt.coeff j).natDegree
        · rw [Finset.sum_eq_single k]
          · simp
          · intro r _ hr; simp [hr]
          · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
        · rw [Finset.sum_eq_zero]
          · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (Gt.coeff j).natDegree < k)]
          · intro r hr
            have hr_lt : r < (Gt.coeff j).natDegree + 1 := Finset.mem_range.mp hr
            simp [show r ≠ k by omega]
      · intro i _ hi; simp [hi]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    · rw [Finset.sum_eq_zero]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Gt.natDegree < j)]
      · intro i hi
        have hi_lt : i < Gt.natDegree + 1 := Finset.mem_range.mp hi
        simp [show i ≠ j by omega]
  have hmap_inj : Function.Injective (Polynomial.mapRingHom K.val.toRingHom) :=
    fun p q hpq => Polynomial.map_injective K.val.toRingHom K.val.injective hpq
  have hG_deg : G.natDegree = d := by
    have h1 : (mapBivPoly K.val.toRingHom G).natDegree = G.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hmap_inj G
    rw [hmapG, hdeg] at h1; exact h1.symm
  have hG_mon : G.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hG_deg]
    apply hmap_inj
    have hlc : Gt.coeff d = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
    calc (Polynomial.mapRingHom K.val.toRingHom) (G.coeff d)
        = (mapBivPoly K.val.toRingHom G).coeff d := by simp [mapBivPoly]
      _ = Gt.coeff d := by rw [hmapG]
      _ = 1 := hlc
      _ = (Polynomial.mapRingHom K.val.toRingHom) 1 := by simp
  have hmap_res : (G.resultant G.derivative d (d - 1)).map K.val.toRingHom =
      Gt.resultant Gt.derivative d (d - 1) := by
    rw [← mapBivPoly_resultant, ← mapBivPoly_derivative, hmapG]
  have hG_Δ0 : (G.resultant G.derivative d (d - 1)).coeff 0 = 0 := by
    have h0 := congrArg (fun p : Polynomial QbarLoc => p.coeff 0) hmap_res
    rw [Polynomial.coeff_map, hΔ₀] at h0
    exact K.val.injective (by simpa using h0)
  have hG_Δ1 : (G.resultant G.derivative d (d - 1)).coeff 1 ≠ 0 := by
    intro h0; apply hΔ₁
    rw [← hmap_res, Polynomial.coeff_map, h0, map_zero]
  have hG_root : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M) := by
    intro M
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    apply K.val.injective
    change K.val.toRingHom _ = K.val.toRingHom 0
    rw [map_zero, ← Polynomial.coeff_map, ← mapBivPoly_eval, hmapG, seqTrunc_map]
    exact (Polynomial.X_pow_dvd_iff.mp (hroot M)) k hk
  -- Apply `local_nu_one_bound` at every finite place `v` of `𝓞 K`.
  intro n hn
  have hval_all : ∀ v : HeightOneSpectrum (NumberField.RingOfIntegers K),
      v.valuation K ((D_R : K) * y n) ≤ 1 := by
    intro v
    have hG_v : ∀ j k, v.valuation K ((G.coeff j).coeff k) ≤ 1 := by
      intro j k
      have hcoeff : K.val ((G.coeff j).coeff k) = (Gt.coeff j).coeff k := by
        change K.val.toRingHom ((G.coeff j).coeff k) = (Gt.coeff j).coeff k
        rw [← mapBivPoly_coeff, hmapG]
      have hxK : IsIntegral ℤ ((G.coeff j).coeff k) :=
        (isIntegral_algebraMap_iff (A := K) (B := QbarLoc)).mp
          (by change IsIntegral ℤ (K.val ((G.coeff j).coeff k)); rw [hcoeff]; exact hint j k)
      exact v.valuation_le_one ⟨(G.coeff j).coeff k, hxK⟩
    obtain ⟨hy0_v, hy1_v⟩ := local_nu_one_bound (v.valuation K) hd hG_mon hG_deg hG_v hG_Δ0 hG_Δ1 hG_root
    rcases n with _ | n
    · rw [map_mul]
      calc v.valuation K (D_R : K) * v.valuation K (y 0)
          ≤ 1 * 1 := mul_le_mul' (val_natCast_le_one (v.valuation K) D_R) hy0_v
        _ = 1 := one_mul 1
    · have hn0 : n = 0 := by omega
      subst hn0
      set δ_K : K := (G.resultant G.derivative d (d - 1)).coeff 1
      have hdiv_val : K.val ((D_R : K) / δ_K) =
          (D_R : QbarLoc) / (Gt.resultant Gt.derivative d (d - 1)).coeff 1 := by
        rw [map_div₀, map_natCast, ← hmap_res, Polynomial.coeff_map]; rfl
      have hdiv_int : IsIntegral ℤ ((D_R : K) / δ_K) :=
        (isIntegral_algebraMap_iff (A := K) (B := QbarLoc)).mp
          (by change IsIntegral ℤ (K.val ((D_R : K) / δ_K)); rw [hdiv_val]; exact hinv)
      have hle1 : v.valuation K ((D_R : K) / δ_K) ≤ 1 :=
        v.valuation_le_one ⟨(D_R : K) / δ_K, hdiv_int⟩
      have hδ_pos : v.valuation K δ_K ≠ 0 := by rw [Valuation.ne_zero_iff]; exact hG_Δ1
      rw [map_div₀] at hle1
      have hmul := mul_le_mul_of_nonneg_right hle1 (zero_le (a := v.valuation K δ_K))
      rw [div_mul_cancel₀ _ hδ_pos, one_mul] at hmul
      rw [map_mul]
      rw [map_mul] at hy1_v
      exact le_trans (mul_le_mul_of_nonneg_right hmul zero_le) hy1_v
  obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K ((D_R : K) * y n) hval_all
  have hr_int : IsIntegral ℤ ((D_R : K) * y n) := by
    rw [← hr]; exact NumberField.RingOfIntegers.isIntegral_coe r
  simpa [y] using hr_int.map K.val

end Smale5
