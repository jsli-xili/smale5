/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Local.LocalHenselFactor

/-! # Discriminant order two in small degrees

For degrees at most three, the discriminant identities and coprime factorization bound
the initial coefficients when the discriminant has order two.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Polynomial
open IsDedekindDomain

namespace Smale5

private abbrev QbarNu2 := AlgebraicClosure ℚ

/-! ### 1. Exact Monic Cubic Discriminant Formula Over Any Commutative Ring -/

/-- Helper: determinant of a `4 × 4` matrix expanded by row 0. -/
private lemma det_fin_four {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M.submatrix Fin.succ (Fin.succAbove 0)).det -
      M 0 1 * (M.submatrix Fin.succ (Fin.succAbove 1)).det +
      M 0 2 * (M.submatrix Fin.succ (Fin.succAbove 2)).det -
      M 0 3 * (M.submatrix Fin.succ (Fin.succAbove 3)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have h3 : (-1 : R) ^ (3 : Fin 4).val = -1 := by
    change (-1 : R) ^ (3 : ℕ) = -1; ring
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, pow_two, h3]
  ring

/-- Helper: determinant of a concrete `3 × 3` matrix. -/
private lemma det_fin_three_entries {R : Type*} [CommRing R]
    (a b c d e f g h i : R) :
    (!![a, b, c; d, e, f; g, h, i]).det =
      a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g) := by
  rw [Matrix.det_fin_three]
  change a * e * i - a * f * h - b * d * i + b * f * g + c * d * h - c * e * g = _
  ring

/-- **Exact Monic Cubic Discriminant Formula**:
Over any commutative ring `R`, for `F = Y^3 + A Y^2 + B Y + C`,
`Res(F, F', 3, 2) = 4 A^3 C - A^2 B^2 - 18 A B C + 4 B^3 + 27 C^2`. -/
theorem resultant_monic_cubic_deriv {R : Type*} [CommRing R] (A B C : R) :
    let F : R[X] := Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X ^ 2 +
      Polynomial.C B * Polynomial.X + Polynomial.C C
    F.resultant F.derivative 3 2 =
      4 * A ^ 3 * C - A ^ 2 * B ^ 2 - 18 * A * B * C + 4 * B ^ 3 + 27 * C ^ 2 := by
  intro F
  have hF0 : F.coeff 0 = C := by
    simp only [F, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]; simp
  have hF1 : F.coeff 1 = B := by
    simp only [F, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]; simp
  have hF2 : F.coeff 2 = A := by
    simp only [F, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]; simp
  have hF3 : F.coeff 3 = 1 := by
    simp only [F, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]; simp
  have hD0 : F.derivative.coeff 0 = B := by rw [Polynomial.coeff_derivative, hF1]; simp
  have hD1 : F.derivative.coeff 1 = 2 * A := by
    rw [Polynomial.coeff_derivative, hF2]; push_cast; ring
  have hD2 : F.derivative.coeff 2 = 3 := by
    rw [Polynomial.coeff_derivative, hF3]; push_cast; ring
  let M : Matrix (Fin 5) (Fin 5) R :=
      !![B, 0, 0, C, 0;
         2 * A, B, 0, B, C;
         3, 2 * A, B, A, B;
         0, 3, 2 * A, 1, A;
         0, 0, 3, 0, 1]
  have hmat : Polynomial.sylvester F F.derivative 3 2 = M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Polynomial.sylvester, Fin.addCases, hF0, hF1, hF2, hF3, hD0, hD1, hD2]
  rw [Polynomial.resultant, hmat, Matrix.det_succ_row_zero, Fin.sum_univ_five]
  -- Only columns 0 (`B`) and 3 (`C`) are nonzero in row 0 of `M`.
  have hM00 : M 0 0 = B := rfl
  have hM01 : M 0 1 = 0 := rfl
  have hM02 : M 0 2 = 0 := rfl
  have hM03 : M 0 3 = C := rfl
  have hM04 : M 0 4 = 0 := rfl
  rw [hM00, hM01, hM02, hM03, hM04]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_mul, zero_mul, mul_zero,
    add_zero]
  have hsub0 : M.submatrix Fin.succ (Fin.succAbove 0) =
      !![B, 0, B, C;
         2 * A, B, A, B;
         3, 2 * A, 1, A;
         0, 3, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hsub3 : M.submatrix Fin.succ (Fin.succAbove 3) =
      !![2 * A, B, 0, C;
         3, 2 * A, B, B;
         0, 3, 2 * A, A;
         0, 0, 3, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hdet0 : (M.submatrix Fin.succ (Fin.succAbove 0)).det =
      4 * B ^ 2 - A ^ 2 * B - 3 * A * C := by
    -- Compute directly via `det_fin_four` + `Matrix.det_fin_three`.
    rw [hsub0, det_fin_four]
    have h00 : (!![B, 0, B, C; 2 * A, B, A, B; 3, 2 * A, 1, A; 0, 3, 0, 1].submatrix
        Fin.succ (Fin.succAbove 0)) = !![B, A, B; 2 * A, 1, A; 3, 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have h02 : (!![B, 0, B, C; 2 * A, B, A, B; 3, 2 * A, 1, A; 0, 3, 0, 1].submatrix
        Fin.succ (Fin.succAbove 2)) = !![2 * A, B, B; 3, 2 * A, A; 0, 3, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have h03 : (!![B, 0, B, C; 2 * A, B, A, B; 3, 2 * A, 1, A; 0, 3, 0, 1].submatrix
        Fin.succ (Fin.succAbove 3)) = !![2 * A, B, A; 3, 2 * A, 1; 0, 3, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [h00, h02, h03, det_fin_three_entries, det_fin_three_entries, det_fin_three_entries]
    change B * _ - 0 * _ + B * _ - C * _ = _
    ring
  have hdet3 : (M.submatrix Fin.succ (Fin.succAbove 3)).det =
      15 * A * B - 4 * A ^ 3 - 27 * C := by
    rw [hsub3, det_fin_four]
    have h30 : (!![2 * A, B, 0, C; 3, 2 * A, B, B; 0, 3, 2 * A, A; 0, 0, 3, 1].submatrix
        Fin.succ (Fin.succAbove 0)) = !![2 * A, B, B; 3, 2 * A, A; 0, 3, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have h31 : (!![2 * A, B, 0, C; 3, 2 * A, B, B; 0, 3, 2 * A, A; 0, 0, 3, 1].submatrix
        Fin.succ (Fin.succAbove 1)) = !![3, B, B; 0, 2 * A, A; 0, 3, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have h33 : (!![2 * A, B, 0, C; 3, 2 * A, B, B; 0, 3, 2 * A, A; 0, 0, 3, 1].submatrix
        Fin.succ (Fin.succAbove 3)) = !![3, 2 * A, B; 0, 3, 2 * A; 0, 0, 3] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [h30, h31, h33, det_fin_three_entries, det_fin_three_entries, det_fin_three_entries]
    change (2 * A) * _ - B * _ + 0 * _ - C * _ = _
    ring
  rw [hdet0, hdet3]
  have hneg3 : (-1 : R) ^ (3 : Fin 5).val = -1 := by
    change (-1 : R) ^ (3 : ℕ) = -1; ring
  rw [hneg3]
  ring

/-! ### 2. Coprime Smooth-Factor All-`ν` Valuation Bound -/

section LocalNuTwo

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

/-- Helper: for `x : Γ₀` with `x ≤ 1` and `a ≤ b`, `x ^ b ≤ x ^ a`. -/
private lemma pow_le_pow_of_le_one_g {x : Γ₀} (hx : x ≤ 1) {a b : ℕ} (hab : a ≤ b) :
    x ^ b ≤ x ^ a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add]
  calc x ^ a * x ^ k ≤ x ^ a * 1 ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left' hx k) zero_le
    _ = x ^ a := by simp

/-- Helper: univariate `O_v`-integral lift. -/
private def liftUniInt (p : Polynomial K) (hp : ∀ j, v (p.coeff j) ≤ 1) : Polynomial v.integer :=
  ∑ j ∈ Finset.range (p.natDegree + 1), Polynomial.monomial j ⟨p.coeff j, hp j⟩

private lemma map_liftUniInt (p : Polynomial K) (hp : ∀ j, v (p.coeff j) ≤ 1) :
    (liftUniInt v p hp).map v.integer.subtype = p := by
  ext j
  rw [Polynomial.coeff_map]
  simp only [liftUniInt, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hj : j ≤ p.natDegree
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  · rw [Finset.sum_eq_zero]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j)]
    · intro i hi
      have hi_lt : i < p.natDegree + 1 := Finset.mem_range.mp hi
      simp [show i ≠ j by omega]

private lemma map_resultant_ringHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p q : R[X]) (m n : ℕ) :
    f (Polynomial.resultant p q m n) = Polynomial.resultant (p.map f) (q.map f) m n := by
  rw [Polynomial.resultant, Polynomial.resultant, RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply]
  simp only [Polynomial.sylvester, Matrix.of_apply]
  refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
  · simp only [Fin.addCases_left, apply_ite f, map_zero, Polynomial.coeff_map]
  · simp only [Fin.addCases_right, apply_ite f, map_zero, Polynomial.coeff_map]

/-- Helper: for any `F₀ ∈ O_v[Y]` with `F₀.natDegree ≤ m` (`1 ≤ m`) and root `a` with `v a ≤ 1`,
`v (Res(F₀, F₀', m, m - 1)) ≤ v (F₀'.eval a)`. -/
private lemma val_resultant_le_val_deriv_eval {F₀ : Polynomial K} {m : ℕ} {a : K}
    (hm : 1 ≤ m) (hFd : F₀.natDegree ≤ m) (hFv : ∀ j, v (F₀.coeff j) ≤ 1)
    (ha : v a ≤ 1) (hroot : F₀.eval a = 0) :
    v (F₀.resultant F₀.derivative m (m - 1)) ≤ v (F₀.derivative.eval a) := by
  let Fi := liftUniInt v F₀ hFv
  have hinj : Function.Injective v.integer.subtype := Subtype.val_injective
  have hFi_deg : Fi.natDegree ≤ m := by
    have h1 := Polynomial.natDegree_map_eq_of_injective hinj Fi
    rw [map_liftUniInt] at h1; omega
  have hDi_deg : Fi.derivative.natDegree ≤ m - 1 :=
    le_trans (Polynomial.natDegree_derivative_le Fi) (by omega)
  obtain ⟨Ui, Vi, _, _, hbez⟩ :=
    sylvester_bezout_identity (by omega : 1 ≤ m + (m - 1)) hFi_deg hDi_deg
  have hbez_K := congrArg (Polynomial.map v.integer.subtype) hbez
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
    ← Polynomial.derivative_map, map_liftUniInt, map_resultant_ringHom,
    ← Polynomial.derivative_map, map_liftUniInt] at hbez_K
  have hev := congrArg (Polynomial.eval a) hbez_K
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hroot, mul_zero,
    zero_add] at hev
  rw [← hev, map_mul]
  have hV_val : v ((Vi.map v.integer.subtype).eval a) ≤ 1 := by
    rw [Polynomial.eval_eq_sum_range]
    refine val_finset_sum_le v _ _ fun j _ => ?_
    rw [map_mul, map_pow, Polynomial.coeff_map]
    calc v (Vi.coeff j : K) * v a ^ j ≤ 1 * 1 ^ j :=
          mul_le_mul' (Vi.coeff j).2 (pow_le_pow_left' ha j)
      _ = 1 := by simp
  calc v ((Vi.map v.integer.subtype).eval a) * v (F₀.derivative.eval a)
      ≤ 1 * v (F₀.derivative.eval a) := mul_le_mul_of_nonneg_right hV_val zero_le
    _ = v (F₀.derivative.eval a) := one_mul _

/-- **Coprime Smooth-Factor All-`ν` Valuation Bound**:
For **all** `d = m + n` (`1 ≤ m`, `1 ≤ n`), **all** `ν : ℕ`, and **all** `k : ℕ`:
if `G ∈ O_v[T][Y]` is monic of degree `m + n` with exact discriminant order `ν`, formal root `y`,
and `G(0, Y) = F₀ * H₀` splits coprimely mod `𝔪_v` (`v (Res(F₀, H₀)) = 1`) with `F₀(y 0) = 0`
and `F₀` separable (`Res(F₀, F₀', m, m - 1) ≠ 0`), then:
`v ((G.resultant G.derivative (m + n) (m + n - 1)).coeff ν ^ (2 * k) * y k) ≤ 1`. -/
theorem local_coprime_smooth_factor_all_n_bound {G : Polynomial (Polynomial K)}
    {F₀ H₀ : Polynomial K} {y : ℕ → K} {m n ν : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hGmon : G.Monic) (hGdeg : G.natDegree = m + n)
    (hGv : ∀ j k, v ((G.coeff j).coeff k) ≤ 1)
    (hΔ_ne : (G.resultant G.derivative (m + n) (m + n - 1)).coeff ν ≠ 0)
    (hΔ_lt : ∀ k < ν, (G.resultant G.derivative (m + n) (m + n - 1)).coeff k = 0)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M))
    (hF₀m : F₀.Monic) (hH₀m : H₀.Monic)
    (hF₀d : F₀.natDegree = m) (hH₀d : H₀.natDegree = n)
    (hF₀v : ∀ j, v (F₀.coeff j) ≤ 1) (hH₀v : ∀ j, v (H₀.coeff j) ≤ 1)
    (hsplit : G.map (Polynomial.evalRingHom 0) = F₀ * H₀)
    (hres : v (F₀.resultant H₀ m n) = 1)
    (hF₀_y0 : F₀.eval (y 0) = 0)
    (hF₀_sep : F₀.resultant F₀.derivative m (m - 1) ≠ 0) :
    ∀ k : ℕ,
      v (((G.resultant G.derivative (m + n) (m + n - 1)).coeff ν) ^ (2 * k) * y k) ≤ 1 := by
  obtain ⟨F, ν_F, _, _, _, _, hF0, _, hνF_lt, _, hval_le⟩ :=
    local_coprime_splitting_descent v hm hn (le_refl (ν + 1)) hGmon hGdeg hGv
      hΔ_ne hΔ_lt hroot hF₀m hH₀m hF₀d hH₀d hF₀v hH₀v hsplit hres hF₀_y0
  have hΔF0 : (F.resultant F.derivative m (m - 1)).coeff 0 =
      F₀.resultant F₀.derivative m (m - 1) := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    change (Polynomial.evalRingHom 0) (F.resultant F.derivative m (m - 1)) =
      F₀.resultant F₀.derivative m (m - 1)
    rw [map_resultant_ringHom, ← Polynomial.derivative_map, hF0]
  have hνF_zero : ν_F = 0 := by
    by_contra hne
    have h0 := hνF_lt 0 (Nat.pos_of_ne_zero hne)
    rw [hΔF0] at h0
    exact hF₀_sep h0
  subst hνF_zero
  rw [hΔF0] at hval_le
  have hy0_le : v (y 0) ≤ 1 := local_val_y_zero_le_one v hGmon hGv (hroot 1)
  have hH₀_val : v (H₀.eval (y 0)) = 1 := by
    obtain ⟨A, B, _, _, _, hBv, hbez⟩ :=
      univariate_bezout_of_val_resultant_eq_one v hm hn (le_of_eq hF₀d) (le_of_eq hH₀d) hF₀v hH₀v hres
    have hev := congrArg (Polynomial.eval (y 0)) hbez
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hF₀_y0, mul_zero,
      zero_add] at hev
    have hB_le : v (B.eval (y 0)) ≤ 1 := by
      rw [Polynomial.eval_eq_sum_range]
      refine val_finset_sum_le v _ _ fun j _ => ?_
      rw [map_mul, map_pow]
      calc v (B.coeff j) * v (y 0) ^ j ≤ 1 * 1 ^ j :=
            mul_le_mul' (hBv j) (pow_le_pow_left' hy0_le j)
        _ = 1 := by simp
    have hH_le : v (H₀.eval (y 0)) ≤ 1 := by
      rw [Polynomial.eval_eq_sum_range]
      refine val_finset_sum_le v _ _ fun j _ => ?_
      rw [map_mul, map_pow]
      calc v (H₀.coeff j) * v (y 0) ^ j ≤ 1 * 1 ^ j :=
            mul_le_mul' (hH₀v j) (pow_le_pow_left' hy0_le j)
        _ = 1 := by simp
    refine le_antisymm hH_le ?_
    by_contra hlt
    push Not at hlt
    have hprod_lt : v (B.eval (y 0)) * v (H₀.eval (y 0)) < 1 := by
      calc v (B.eval (y 0)) * v (H₀.eval (y 0))
          ≤ 1 * v (H₀.eval (y 0)) := mul_le_mul_of_nonneg_right hB_le zero_le
        _ = v (H₀.eval (y 0)) := one_mul _
        _ < 1 := hlt
    rw [← map_mul, hev, map_one] at hprod_lt
    exact lt_irrefl 1 hprod_lt
  have hc0_eq : (G.derivative.eval (seqTrunc y 1)).coeff 0 =
      F₀.derivative.eval (y 0) * H₀.eval (y 0) := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    change (Polynomial.evalRingHom 0) (G.derivative.eval (seqTrunc y 1)) = _
    rw [← Polynomial.eval_map_apply, ← Polynomial.derivative_map, hsplit,
      show (Polynomial.evalRingHom 0) (seqTrunc y 1) = y 0 by
        change (seqTrunc y 1).eval 0 = y 0
        rw [← Polynomial.coeff_zero_eq_eval_zero, seqTrunc_coeff, ite_eq_left (by omega)],
      Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
      hF₀_y0, zero_mul, add_zero]
  have hδ_le_c0 : v ((G.resultant G.derivative (m + n) (m + n - 1)).coeff ν) ≤
      v ((G.derivative.eval (seqTrunc y 1)).coeff 0) := by
    rw [hc0_eq, map_mul, hH₀_val, mul_one]
    exact le_trans hval_le (val_resultant_le_val_deriv_eval v hm (le_of_eq hF₀d) hF₀v hy0_le hF₀_y0)
  intro k
  have hbase := local_r_zero_all_n_bound v hGmon hGdeg hGv hroot k
  rw [map_mul, map_pow] at hbase ⊢
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left' hδ_le_c0 (2 * k)) zero_le) hbase

/-! ### 3. `d = 2, ν = 2` Local Bound (All `n : ℕ`) -/

/-- **`d = 2, ν = 2` Local Bound**:
For any monic `G ∈ O_v[T][Y]` of degree `2` with `Δ.coeff 0 = 0`, `Δ.coeff 2 ≠ 0`, and
formal root `y : ℕ → K`, `G'(0, y 0) = 0` holds automatically, and hence:
`v (y 0) ≤ 1`, `v (δ_2 * y 1) ≤ 1`, and `∀ k, v (δ_2 ^ (3 * (2 * k + 1)) * y (2 + k)) ≤ 1`. -/
theorem local_nu_two_d_two {G : Polynomial (Polynomial K)} {y : ℕ → K}
    (hmon : G.Monic) (hdeg : G.natDegree = 2)
    (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1)
    (hΔ₀ : (G.resultant G.derivative 2 1).coeff 0 = 0)
    (hΔ₂ : (G.resultant G.derivative 2 1).coeff 2 ≠ 0)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M)) :
    v (y 0) ≤ 1 ∧
    v ((G.resultant G.derivative 2 1).coeff 2 * y 1) ≤ 1 ∧
    ∀ k : ℕ,
      v (((G.resultant G.derivative 2 1).coeff 2) ^ (3 * (2 * k + 1)) * y (2 + k)) ≤ 1 := by
  have hy0 : v (y 0) ≤ 1 := local_val_y_zero_le_one v hmon hG (hroot 1)
  have hshift := local_y_shift_invariance v hmon hdeg hG hy0 hroot
  set G₁ : Polynomial (Polynomial K) := G.comp (Polynomial.X + Polynomial.C (Polynomial.C (y 0)))
  set y₁ : ℕ → K := fun n => if n = 0 then y 0 - y 0 else y n
  obtain ⟨hG₁_mon, hG₁_deg, _, hG₁_res, hG₁_root⟩ := hshift
  have hG₁_eq : G₁ = Polynomial.X ^ 2 + Polynomial.C (G₁.coeff 1) * Polynomial.X +
      Polynomial.C (G₁.coeff 0) := by
    ext j
    have hlc : G₁.coeff 2 = 1 := by rw [← hG₁_deg]; exact hG₁_mon.leadingCoeff
    rcases j with _ | _ | _ | j'
    · simp
    · simp
    · simp [hlc]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G₁.natDegree < j' + 3)]
      simp [Polynomial.coeff_X_pow]
  have hΔ_G₁ : G₁.resultant G₁.derivative 2 1 = 4 * G₁.coeff 0 - (G₁.coeff 1) ^ 2 := by
    have h := resultant_monic_quadratic_deriv (G₁.coeff 1) (G₁.coeff 0)
    dsimp only at h
    rw [← hG₁_eq] at h
    rw [h]; ring
  have hG₁_c00 : (G₁.coeff 0).coeff 0 = 0 := by
    have h1 := (Polynomial.X_pow_dvd_iff.mp (hG₁_root 1)) 0 (by omega)
    have hseq : seqTrunc y₁ 1 = 0 := by
      ext k; rw [seqTrunc_coeff]; split_ifs with hk
      · have hk0 : k = 0 := by omega
        subst hk0; simp [y₁]
      · rfl
    rw [hseq, ← Polynomial.coeff_zero_eq_eval_zero] at h1
    exact h1
  have hG₁_c10 : (G₁.coeff 1).coeff 0 = 0 := by
    have h0 := hΔ₀
    rw [← hG₁_res, hΔ_G₁, Polynomial.coeff_sub,
      show (4 * G₁.coeff 0).coeff 0 = 4 * (G₁.coeff 0).coeff 0 by
        rw [show (4 : Polynomial K) = Polynomial.C 4 from rfl, Polynomial.coeff_C_mul],
      hG₁_c00, mul_zero, zero_sub, sq, Polynomial.mul_coeff_zero, neg_eq_zero, mul_self_eq_zero] at h0
    exact h0
  have hsing : (G.derivative.eval (seqTrunc y 1)).coeff 0 = 0 := by
    have hseq1 : seqTrunc y 1 = Polynomial.C (y 0) := by
      ext k; rw [seqTrunc_coeff, Polynomial.coeff_C]; rcases k with _ | k <;> simp
    have hderiv_shift : G₁.derivative.eval 0 = G.derivative.eval (Polynomial.C (y 0)) := by
      have hdt : G₁.derivative = G.derivative.comp (Polynomial.X + Polynomial.C (Polynomial.C (y 0))) := by
        simp only [G₁, Polynomial.derivative_comp, Polynomial.derivative_add,
          Polynomial.derivative_X, Polynomial.derivative_C, add_zero, one_mul]
      rw [hdt, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
    rw [hseq1, ← hderiv_shift, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simpa using hG₁_c10
  exact local_nu_two_singular_bound v (le_refl 2) hmon hdeg hG hΔ₂ hroot hsing

/-! ### 4. `d = 3, ν = 2` Nonsingular and Full Local Bounds (All `n : ℕ`) -/

/-- Helper: exact degree-1 coefficient of a polynomial product. -/
private lemma coeff_zero_pow (p : Polynomial K) (k : ℕ) :
    (p ^ k).coeff 0 = p.coeff 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Polynomial.mul_coeff_zero, ih, pow_succ]

private lemma coeff_mul_one (p q : Polynomial K) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one]

/-- Helper: exact degree-2 coefficient of a polynomial product. -/
private lemma coeff_mul_two (p q : Polynomial K) :
    (p * q).coeff 2 =
      p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]

/-- Helper: if `p, q : Polynomial K` have `p.coeff 0 = 0` and `q.coeff 0 = 0`, then
`(p * q).coeff 0 = 0` and `(p * q).coeff 1 = 0`. -/
private lemma mul_coeff_lt_two_of_c0_zero {p q : Polynomial K}
    (hp : p.coeff 0 = 0) (hq : q.coeff 0 = 0) :
    (p * q).coeff 0 = 0 ∧ (p * q).coeff 1 = 0 := by
  exact ⟨by rw [Polynomial.mul_coeff_zero, hp, zero_mul], by rw [coeff_mul_one, hp, hq]; ring⟩

/-- **`d = 3, ν = 2` Nonsingular Local Bound (All Primes Including `p = 2`)**:
For any field `K` of characteristic zero, any valuation `v : Valuation K Γ₀`, and any monic
`G ∈ O_v[T][Y]` of degree `3` with `Δ.coeff 0 = 0`, `Δ.coeff 1 = 0`, formal root `y : ℕ → K`,
and `c₀ = (G.derivative.eval (seqTrunc y 1)).coeff 0 ≠ 0`, we have `v (Δ.coeff 2) ≤ v c₀`,
and hence for **every** `n : ℕ`:
`v ((G.resultant G.derivative 3 2).coeff 2 ^ (2 * n) * y n) ≤ 1`. -/
theorem local_nu_two_d_three_nonsingular [CharZero K]
    {G : Polynomial (Polynomial K)} {y : ℕ → K}
    (hmon : G.Monic) (hdeg : G.natDegree = 3)
    (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1)
    (hΔ₀ : (G.resultant G.derivative 3 2).coeff 0 = 0)
    (hΔ₁ : (G.resultant G.derivative 3 2).coeff 1 = 0)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M))
    (hns : (G.derivative.eval (seqTrunc y 1)).coeff 0 ≠ 0) :
    ∀ n : ℕ, v (((G.resultant G.derivative 3 2).coeff 2) ^ (2 * n) * y n) ≤ 1 := by
  -- Step 1: Shift `Y ↦ Y + y 0` to `G₁`.
  have hy0 : v (y 0) ≤ 1 := local_val_y_zero_le_one v hmon hG (hroot 1)
  have hshift1 := local_y_shift_invariance v hmon hdeg hG hy0 hroot
  set G₁ : Polynomial (Polynomial K) := G.comp (Polynomial.X + Polynomial.C (Polynomial.C (y 0)))
  set y₁ : ℕ → K := fun n => if n = 0 then y 0 - y 0 else y n
  obtain ⟨hG₁_mon, hG₁_deg, hG₁_v, hG₁_res, hG₁_root⟩ := hshift1
  have hsub32 : (3 : ℕ) - 1 = 2 := by decide
  rw [hsub32] at hG₁_res
  have hG₁_eq : G₁ = Polynomial.X ^ 3 + Polynomial.C (G₁.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (G₁.coeff 1) * Polynomial.X + Polynomial.C (G₁.coeff 0) := by
    ext j
    have hlc : G₁.coeff 3 = 1 := by rw [← hG₁_deg]; exact hG₁_mon.leadingCoeff
    rcases j with _ | _ | _ | _ | j'
    · simp
    · simp
    · simp
    · simp [hlc]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G₁.natDegree < j' + 4)]
      simp [Polynomial.coeff_X_pow]
  have hG₁_c00 : (G₁.coeff 0).coeff 0 = 0 := by
    have h1 := (Polynomial.X_pow_dvd_iff.mp (hG₁_root 1)) 0 (by omega)
    have hseq : seqTrunc y₁ 1 = 0 := by
      ext k; rw [seqTrunc_coeff]; split_ifs with hk
      · have hk0 : k = 0 := by omega
        subst hk0; simp [y₁]
      · rfl
    rw [hseq, ← Polynomial.coeff_zero_eq_eval_zero] at h1
    exact h1
  set c₀ : K := (G.derivative.eval (seqTrunc y 1)).coeff 0
  have hG₁_c10 : (G₁.coeff 1).coeff 0 = c₀ := by
    have hseq1 : seqTrunc y 1 = Polynomial.C (y 0) := by
      ext k; rw [seqTrunc_coeff, Polynomial.coeff_C]; rcases k with _ | k <;> simp
    have hderiv_shift : G₁.derivative.eval 0 = G.derivative.eval (Polynomial.C (y 0)) := by
      have hdt : G₁.derivative = G.derivative.comp (Polynomial.X + Polynomial.C (Polynomial.C (y 0))) := by
        simp only [G₁, Polynomial.derivative_comp, Polynomial.derivative_add,
          Polynomial.derivative_X, Polynomial.derivative_C, add_zero, one_mul]
      rw [hdt, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
    change (G₁.coeff 1).coeff 0 = (G.derivative.eval (seqTrunc y 1)).coeff 0
    rw [hseq1, ← hderiv_shift, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp
  set b : K := (G₁.coeff 2).coeff 0
  -- Step 2: From `Δ(G₁).coeff 0 = 0` and cubic discriminant formula, `b^2 = 4 * c₀`.
  have hΔ_G₁_formula : G₁.resultant G₁.derivative 3 2 =
      4 * G₁.coeff 2 ^ 3 * G₁.coeff 0 - G₁.coeff 2 ^ 2 * G₁.coeff 1 ^ 2 -
      18 * G₁.coeff 2 * G₁.coeff 1 * G₁.coeff 0 + 4 * G₁.coeff 1 ^ 3 +
      27 * G₁.coeff 0 ^ 2 := by
    have h := resultant_monic_cubic_deriv (G₁.coeff 2) (G₁.coeff 1) (G₁.coeff 0)
    dsimp only at h
    rwa [← hG₁_eq] at h
  have hb2_eq : b ^ 2 = 4 * c₀ := by
    have h0 := hΔ₀
    rw [← hG₁_res, hΔ_G₁_formula] at h0
    have hcoeff0 : (4 * G₁.coeff 2 ^ 3 * G₁.coeff 0 - G₁.coeff 2 ^ 2 * G₁.coeff 1 ^ 2 -
        18 * G₁.coeff 2 * G₁.coeff 1 * G₁.coeff 0 + 4 * G₁.coeff 1 ^ 3 +
        27 * G₁.coeff 0 ^ 2).coeff 0 = (4 * c₀ - b ^ 2) * c₀ ^ 2 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_ofNat]
      simp only [← Polynomial.coeff_zero_eq_eval_zero, hG₁_c00, hG₁_c10]
      ring
    rw [hcoeff0] at h0
    have hfac : 4 * c₀ - b ^ 2 = 0 :=
      (mul_eq_zero.mp h0).resolve_right (pow_ne_zero 2 hns)
    exact (sub_eq_zero.mp hfac).symm
  -- Step 3: Define `α := -b / 2 ∈ K`. Then `c₀ = α^2`, `α ≠ 0`, and `v α ≤ 1` (even at `p = 2`).
  set α : K := -b / 2
  have hb_eq : b = -2 * α := by
    simp only [α]; field_simp
  have hc0_eq : c₀ = α ^ 2 := by
    have h4 : (4 : K) * c₀ = 4 * α ^ 2 := by
      calc (4 : K) * c₀ = b ^ 2 := hb2_eq.symm
        _ = (-2 * α) ^ 2 := by rw [hb_eq]
        _ = 4 * α ^ 2 := by ring
    exact mul_left_cancel₀ (by norm_num : (4 : K) ≠ 0) h4
  have hα_ne : α ≠ 0 := by
    intro h0; apply hns; rw [hc0_eq, h0]; ring
  have hα_val : v α ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hsq : 1 < v α ^ 2 := by
      calc (1 : Γ₀) = 1 ^ 2 := by simp
        _ < v α ^ 2 := pow_lt_pow_left₀ hgt zero_le (by omega)
    have hc0_le : v c₀ ≤ 1 := by rw [← hG₁_c10]; exact hG₁_v 1 0
    rw [hc0_eq, map_pow] at hc0_le
    exact not_lt_of_ge hc0_le hsq
  -- Step 4: Shift `G₁` by `Y ↦ Y + α` via `local_y_shift_invariance`.
  have hshift2 := local_y_shift_invariance v hG₁_mon hG₁_deg hG₁_v hα_val hG₁_root
  set G₂ : Polynomial (Polynomial K) := G₁.comp (Polynomial.X + Polynomial.C (Polynomial.C α))
  obtain ⟨hG₂_mon, hG₂_deg, hG₂_v, hG₂_res, _⟩ := hshift2
  rw [hsub32] at hG₂_res
  have hG₂_eq : G₂ = Polynomial.X ^ 3 + Polynomial.C (G₂.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (G₂.coeff 1) * Polynomial.X + Polynomial.C (G₂.coeff 0) := by
    ext j
    have hlc : G₂.coeff 3 = 1 := by rw [← hG₂_deg]; exact hG₂_mon.leadingCoeff
    rcases j with _ | _ | _ | _ | j'
    · simp
    · simp
    · simp
    · simp [hlc]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G₂.natDegree < j' + 4)]
      simp [Polynomial.coeff_X_pow]
  -- Compute `G₂(0, Y) = Y^3 + α Y^2` directly from `G₁(0, Y) = Y^3 - 2 α Y^2 + α^2 Y`.
  have hG₂_zero : G₂.map (Polynomial.evalRingHom 0) =
      Polynomial.X ^ 3 + Polynomial.C α * Polynomial.X ^ 2 := by
    have hG₁_zero : G₁.map (Polynomial.evalRingHom 0) =
        Polynomial.X ^ 3 + Polynomial.C (-2 * α) * Polynomial.X ^ 2 +
        Polynomial.C (α ^ 2) * Polynomial.X := by
      conv_lhs => rw [hG₁_eq]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C]
      have he0 : (Polynomial.evalRingHom 0) (G₁.coeff 0) = 0 := by
        change (G₁.coeff 0).eval 0 = 0; rw [← Polynomial.coeff_zero_eq_eval_zero]; exact hG₁_c00
      have he1 : (Polynomial.evalRingHom 0) (G₁.coeff 1) = α ^ 2 := by
        change (G₁.coeff 1).eval 0 = α ^ 2
        rw [← Polynomial.coeff_zero_eq_eval_zero, hG₁_c10, hc0_eq]
      have he2 : (Polynomial.evalRingHom 0) (G₁.coeff 2) = -2 * α := by
        change (G₁.coeff 2).eval 0 = -2 * α
        rw [← Polynomial.coeff_zero_eq_eval_zero]; exact hb_eq
      rw [he0, he1, he2, map_zero, add_zero]
    change (G₁.comp (Polynomial.X + Polynomial.C (Polynomial.C α))).map (Polynomial.evalRingHom 0) = _
    rw [Polynomial.map_comp, hG₁_zero, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
    have hCα : (Polynomial.evalRingHom 0) (Polynomial.C α) = α := by
      change (Polynomial.C α).eval 0 = α; simp
    rw [hCα]
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.C_comp, Polynomial.X_comp]
    simp only [map_neg, map_mul, map_ofNat, map_pow]
    ring
  have hA0 : (G₂.coeff 2).coeff 0 = α := by
    have h := congrArg (fun p : Polynomial K => p.coeff 2) hG₂_zero
    rw [Polynomial.coeff_map] at h
    change (G₂.coeff 2).eval 0 = _ at h
    rw [← Polynomial.coeff_zero_eq_eval_zero] at h
    simpa [Polynomial.coeff_X_pow] using h
  have hB0 : (G₂.coeff 1).coeff 0 = 0 := by
    have h := congrArg (fun p : Polynomial K => p.coeff 1) hG₂_zero
    rw [Polynomial.coeff_map] at h
    change (G₂.coeff 1).eval 0 = _ at h
    rw [← Polynomial.coeff_zero_eq_eval_zero] at h
    simpa [Polynomial.coeff_X_pow] using h
  have hC0 : (G₂.coeff 0).coeff 0 = 0 := by
    have h := congrArg (fun p : Polynomial K => p.coeff 0) hG₂_zero
    rw [Polynomial.coeff_map] at h
    change (G₂.coeff 0).eval 0 = _ at h
    rw [← Polynomial.coeff_zero_eq_eval_zero] at h
    simpa [Polynomial.coeff_X_pow] using h
  -- Step 5: Apply `resultant_monic_cubic_deriv` to `G₂` at `T^1` and `T^2`.
  set A := G₂.coeff 2
  set B := G₂.coeff 1
  set C := G₂.coeff 0
  have hΔ_G₂ : G₂.resultant G₂.derivative 3 2 =
      4 * A ^ 3 * C - A ^ 2 * B ^ 2 - 18 * A * B * C + 4 * B ^ 3 + 27 * C ^ 2 := by
    have h := resultant_monic_cubic_deriv A B C
    dsimp only at h
    rwa [← hG₂_eq] at h
  have hΔ_eq : G.resultant G.derivative 3 2 =
      4 * A ^ 3 * C - A ^ 2 * B ^ 2 - 18 * A * B * C + 4 * B ^ 3 + 27 * C ^ 2 := by
    rw [← hG₁_res, ← hG₂_res, hΔ_G₂]
  have hB2_lt2 := mul_coeff_lt_two_of_c0_zero hB0 hB0
  have hBC_lt2 := mul_coeff_lt_two_of_c0_zero hB0 hC0
  have hC2_lt2 := mul_coeff_lt_two_of_c0_zero hC0 hC0
  have hC1 : C.coeff 1 = 0 := by
    have h1 := hΔ₁
    rw [hΔ_eq, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_sub] at h1
    have ht1 : (4 * A ^ 3 * C).coeff 1 = 4 * α ^ 3 * C.coeff 1 := by
      rw [show (4 : Polynomial K) * A ^ 3 * C = (4 * A ^ 3) * C by ring, coeff_mul_one, hC0,
        mul_zero, add_zero, show (4 : Polynomial K) = Polynomial.C 4 from rfl,
        Polynomial.coeff_C_mul, coeff_zero_pow, hA0]
    have ht2 : (A ^ 2 * B ^ 2).coeff 1 = 0 := by
      rw [coeff_mul_one, sq B, hB2_lt2.1, hB2_lt2.2]; ring
    have ht3 : (18 * A * B * C).coeff 1 = 0 := by
      rw [show (18 : Polynomial K) * A * B * C = (18 * A) * (B * C) by ring, coeff_mul_one,
        hBC_lt2.1, hBC_lt2.2]; ring
    have ht4 : (4 * B ^ 3).coeff 1 = 0 := by
      rw [show (4 : Polynomial K) * B ^ 3 = (4 * B) * (B * B) by ring, coeff_mul_one,
        hB2_lt2.1, hB2_lt2.2]; ring
    have ht5 : (27 * C ^ 2).coeff 1 = 0 := by
      rw [show (27 : Polynomial K) = Polynomial.C 27 from rfl, Polynomial.coeff_C_mul,
        sq, hC2_lt2.2, mul_zero]
    rw [ht1, ht2, ht3, ht4, ht5] at h1
    simp only [sub_zero, add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hα_ne))
  -- Extract `T^2` coefficient: `Δ.coeff 2 = α^2 * (4 * α * C.coeff 2 - (B.coeff 1)^2)`.
  have hΔ2_eq : (G.resultant G.derivative 3 2).coeff 2 =
      α ^ 2 * (4 * α * C.coeff 2 - B.coeff 1 ^ 2) := by
    rw [hΔ_eq, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_sub]
    have ht1 : (4 * A ^ 3 * C).coeff 2 = 4 * α ^ 3 * C.coeff 2 := by
      rw [show (4 : Polynomial K) * A ^ 3 * C = (4 * A ^ 3) * C by ring, coeff_mul_two, hC0, hC1]
      rw [show (4 : Polynomial K) = Polynomial.C 4 from rfl, Polynomial.coeff_C_mul,
        coeff_zero_pow, hA0]
      ring
    have ht2 : (A ^ 2 * B ^ 2).coeff 2 = α ^ 2 * B.coeff 1 ^ 2 := by
      have hB2_2 : (B * B).coeff 2 = B.coeff 1 ^ 2 := by
        rw [coeff_mul_two, hB0]; ring
      rw [coeff_mul_two, sq B, hB2_lt2.1, hB2_lt2.2, hB2_2, coeff_zero_pow, hA0]
      ring
    have ht3 : (18 * A * B * C).coeff 2 = 0 := by
      have hBC2 : (B * C).coeff 2 = 0 := by rw [coeff_mul_two, hB0, hC0, hC1]; ring
      rw [show (18 : Polynomial K) * A * B * C = (18 * A) * (B * C) by ring, coeff_mul_two,
        hBC_lt2.1, hBC_lt2.2, hBC2]; ring
    have ht4 : (4 * B ^ 3).coeff 2 = 0 := by
      have hB3_2 : (B * (B * B)).coeff 2 = 0 := by
        rw [coeff_mul_two, hB0, hB2_lt2.1, hB2_lt2.2]; ring
      rw [show (4 : Polynomial K) * B ^ 3 = Polynomial.C 4 * (B * (B * B)) by
          rw [show (4 : Polynomial K) = Polynomial.C 4 from rfl]; ring,
        Polynomial.coeff_C_mul, hB3_2, mul_zero]
    have ht5 : (27 * C ^ 2).coeff 2 = 0 := by
      have hC2_2 : (C * C).coeff 2 = 0 := by rw [coeff_mul_two, hC0, hC1]; ring
      rw [show (27 : Polynomial K) = Polynomial.C 27 from rfl, Polynomial.coeff_C_mul, sq,
        hC2_2, mul_zero]
    rw [ht1, ht2, ht3, ht4, ht5]
    ring
  -- Step 6: `v (Δ.coeff 2) ≤ v (α^2) = v c₀`.
  have hδ_le_c0 : v ((G.resultant G.derivative 3 2).coeff 2) ≤ v c₀ := by
    rw [hΔ2_eq, ← hc0_eq, map_mul]
    have hfac_le : v (4 * α * C.coeff 2 - B.coeff 1 ^ 2) ≤ 1 := by
      refine le_trans (v.map_sub _ _) (max_le ?_ ?_)
      · rw [map_mul, map_mul]
        calc v (4 : K) * v α * v (C.coeff 2)
            ≤ 1 * 1 * 1 := mul_le_mul' (mul_le_mul' (val_natCast_le_one v 4) hα_val) (hG₂_v 0 2)
          _ = 1 := by simp
      · rw [map_pow]
        calc v (B.coeff 1) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left' (hG₂_v 1 1) 2
          _ = 1 := by simp
    calc v c₀ * v (4 * α * C.coeff 2 - B.coeff 1 ^ 2)
        ≤ v c₀ * 1 := mul_le_mul_of_nonneg_left hfac_le zero_le
      _ = v c₀ := mul_one _
  -- Step 7: Apply `local_r_zero_all_n_bound` directly to `G`.
  intro n
  have hbase := local_r_zero_all_n_bound v hmon hdeg hG hroot n
  rw [map_mul, map_pow] at hbase ⊢
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left' hδ_le_c0 (2 * n)) zero_le) hbase

/-- **Complete Unconditional `d = 3, ν = 2` Local Bound (All `n : ℕ`)**:
Combining the singular (`local_nu_two_singular_bound`) and nonsingular
(`local_nu_two_d_three_nonsingular`) cases, for any `G ∈ O_v[T][Y]` of degree `3` with
exact discriminant order `ν = 2`, every formal root `y : ℕ → K` satisfies:
`v (y 0) ≤ 1`, `v (δ_2 ^ 2 * y 1) ≤ 1`, and `∀ k, v (δ_2 ^ (4 * (2 * k + 1)) * y (2 + k)) ≤ 1`. -/
theorem local_nu_two_d_three [CharZero K]
    {G : Polynomial (Polynomial K)} {y : ℕ → K}
    (hmon : G.Monic) (hdeg : G.natDegree = 3)
    (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1)
    (hΔ₀ : (G.resultant G.derivative 3 2).coeff 0 = 0)
    (hΔ₁ : (G.resultant G.derivative 3 2).coeff 1 = 0)
    (hΔ₂ : (G.resultant G.derivative 3 2).coeff 2 ≠ 0)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M)) :
    v (y 0) ≤ 1 ∧
    v (((G.resultant G.derivative 3 2).coeff 2) ^ 2 * y 1) ≤ 1 ∧
    ∀ k : ℕ,
      v (((G.resultant G.derivative 3 2).coeff 2) ^ (4 * (2 * k + 1)) * y (2 + k)) ≤ 1 := by
  have hδ_le1 : v ((G.resultant G.derivative 3 2).coeff 2) ≤ 1 :=
    val_resultant_le_one v hG (val_deriv_biv_le_one v hG) 2
  by_cases hsing : (G.derivative.eval (seqTrunc y 1)).coeff 0 = 0
  · have hres3 : G.resultant G.derivative 3 (3 - 1) = G.resultant G.derivative 3 2 := by
      have h32 : (3 : ℕ) - 1 = 2 := by decide
      rw [h32]
    have hΔ₂' : (G.resultant G.derivative 3 (3 - 1)).coeff 2 ≠ 0 := by rwa [hres3]
    obtain ⟨hy0, hy1, hy2⟩ := local_nu_two_singular_bound v (by omega : 2 ≤ 3)
      hmon hdeg hG hΔ₂' hroot hsing
    rw [hres3] at hy1 hy2
    refine ⟨hy0, ?_, hy2⟩
    rw [map_mul, map_pow, sq]
    rw [map_mul] at hy1
    calc v ((G.resultant G.derivative 3 2).coeff 2) * v ((G.resultant G.derivative 3 2).coeff 2) * v (y 1)
        = v ((G.resultant G.derivative 3 2).coeff 2) *
          (v ((G.resultant G.derivative 3 2).coeff 2) * v (y 1)) := mul_assoc _ _ _
      _ ≤ 1 * 1 := mul_le_mul' hδ_le1 hy1
      _ = 1 := one_mul 1
  · have hns := local_nu_two_d_three_nonsingular v hmon hdeg hG hΔ₀ hΔ₁ hroot hsing
    refine ⟨?_, ?_, ?_⟩
    · simpa using hns 0
    · simpa using hns 1
    · intro k
      have hk := hns (2 + k)
      rw [map_mul, map_pow] at hk ⊢
      have hpow : v ((G.resultant G.derivative 3 2).coeff 2) ^ (4 * (2 * k + 1)) ≤
          v ((G.resultant G.derivative 3 2).coeff 2) ^ (2 * (2 + k)) :=
        pow_le_pow_of_le_one_g hδ_le1 (by omega)
      exact le_trans (mul_le_mul_of_nonneg_right hpow zero_le) hk

/-- **Unconditional `ν = 2` Local Prefix Bound (`1 ≤ d ≤ 3`)**:
For any `1 ≤ d ≤ 3`, monic `G ∈ O_v[T][Y]` of degree `d` with exact discriminant order `ν = 2`,
and formal root `y : ℕ → K`:
`∀ n ≤ 2, v ((G.resultant G.derivative d (d - 1)).coeff 2 ^ (d + 1) * y n) ≤ 1`. -/
theorem local_nu_two_le_three [CharZero K]
    {d : ℕ} {G : Polynomial (Polynomial K)} {y : ℕ → K}
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hmon : G.Monic) (hdeg : G.natDegree = d)
    (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1)
    (hΔ₀ : (G.resultant G.derivative d (d - 1)).coeff 0 = 0)
    (hΔ₁ : (G.resultant G.derivative d (d - 1)).coeff 1 = 0)
    (hΔ₂ : (G.resultant G.derivative d (d - 1)).coeff 2 ≠ 0)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M)) :
    ∀ n ≤ 2,
      v (((G.resultant G.derivative d (d - 1)).coeff 2) ^ (d + 1) * y n) ≤ 1 := by
  have hδ_le1 : v ((G.resultant G.derivative d (d - 1)).coeff 2) ≤ 1 :=
    val_resultant_le_one v hG (val_deriv_biv_le_one v hG) 2
  interval_cases d
  · -- `d = 1`: impossible since `Res(Y + c, 1, 1, 0) = 1`, contradicting `Δ.coeff 0 = 0`.
    exfalso
    have hG1 : G = Polynomial.X + Polynomial.C (G.coeff 0) := by
      ext j
      have hlc : G.coeff 1 = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
      rcases j with _ | _ | j'
      · simp
      · simp [hlc]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < j' + 2)]
        simp [Polynomial.coeff_X]
    have hD1 : G.derivative = 1 := by rw [hG1]; simp
    have hres1 : G.resultant G.derivative 1 0 = 1 := by rw [hD1]; simp
    rw [hres1, Polynomial.coeff_one_zero] at hΔ₀
    exact one_ne_zero hΔ₀
  · -- `d = 2`: from `local_nu_two_d_two`.
    obtain ⟨hy0, hy1, hy2⟩ := local_nu_two_d_two v hmon hdeg hG hΔ₀ hΔ₂ hroot
    intro n hn
    rw [map_mul, map_pow]
    interval_cases n
    · calc v ((G.resultant G.derivative 2 1).coeff 2) ^ 3 * v (y 0)
          ≤ 1 ^ 3 * 1 := mul_le_mul' (pow_le_pow_left' hδ_le1 3) hy0
        _ = 1 := by simp
    · rw [map_mul] at hy1
      have hpow : v ((G.resultant G.derivative 2 1).coeff 2) ^ 3 ≤
          v ((G.resultant G.derivative 2 1).coeff 2) := by
        simpa [pow_one] using pow_le_pow_of_le_one_g hδ_le1 (by omega : 1 ≤ 3)
      exact le_trans (mul_le_mul_of_nonneg_right hpow zero_le) hy1
    · simpa [map_mul, map_pow] using hy2 0
  · -- `d = 3`: from `local_nu_two_d_three`.
    have hres3 : G.resultant G.derivative 3 (3 - 1) = G.resultant G.derivative 3 2 := by
      have h32 : (3 : ℕ) - 1 = 2 := by decide
      rw [h32]
    rw [hres3] at hΔ₀ hΔ₁ hΔ₂ hδ_le1 ⊢
    obtain ⟨hy0, hy1, hy2⟩ := local_nu_two_d_three v hmon hdeg hG hΔ₀ hΔ₁ hΔ₂ hroot
    intro n hn
    rw [map_mul, map_pow]
    interval_cases n
    · calc v ((G.resultant G.derivative 3 2).coeff 2) ^ 4 * v (y 0)
          ≤ 1 ^ 4 * 1 := mul_le_mul' (pow_le_pow_left' hδ_le1 4) hy0
        _ = 1 := by simp
    · rw [map_mul, map_pow] at hy1
      have hpow : v ((G.resultant G.derivative 3 2).coeff 2) ^ 4 ≤
          v ((G.resultant G.derivative 3 2).coeff 2) ^ 2 :=
        pow_le_pow_of_le_one_g hδ_le1 (by omega : 2 ≤ 4)
      exact le_trans (mul_le_mul_of_nonneg_right hpow zero_le) hy1
    · simpa [map_mul, map_pow] using hy2 0

end LocalNuTwo

/-! ### 5. Global Corollary Over `AlgebraicClosure ℚ` (`ν = 2`, All `1 ≤ d ≤ 3`) -/

/-- **Global `ν = 2` Initial-Prefix Bound (`1 ≤ d ≤ 3`)**:
For **every** monic algebraic-integer polynomial `Gt` of degree `1 ≤ d ≤ 3` over
`AlgebraicClosure ℚ` whose discriminant resultant `Δ` has exact order `ν = 2`
(`Δ.coeff 0 = 0`, `Δ.coeff 1 = 0`, `Δ.coeff 2 ≠ 0`), and any `D_R : ℕ` clearing `1 / Δ.coeff 2`,
every formal power series root `yt : ℕ → AlgebraicClosure ℚ` (singular or nonsingular)
satisfies `IsIntegral ℤ (((D_R ^ (d + 1) : ℕ) : AlgebraicClosure ℚ) * yt n)` for all `n ≤ 2`. -/
theorem monicInitialPrefix_nu_two_le_three
    {d D_R : ℕ} {Gt : Polynomial (Polynomial QbarNu2)} {yt : ℕ → QbarNu2}
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hmon : Gt.Monic) (hdeg : Gt.natDegree = d)
    (hint : ∀ j k, IsIntegral ℤ ((Gt.coeff j).coeff k))
    (hΔ₀ : (Gt.resultant Gt.derivative d (d - 1)).coeff 0 = 0)
    (hΔ₁ : (Gt.resultant Gt.derivative d (d - 1)).coeff 1 = 0)
    (hΔ₂ : (Gt.resultant Gt.derivative d (d - 1)).coeff 2 ≠ 0)
    (hinv : IsIntegral ℤ ((D_R : QbarNu2) / (Gt.resultant Gt.derivative d (d - 1)).coeff 2))
    (hroot : ∀ M, (Polynomial.X : Polynomial QbarNu2) ^ M ∣ Gt.eval (seqTrunc yt M)) :
    ∀ n ≤ 2, IsIntegral ℤ (((D_R ^ (d + 1) : ℕ) : QbarNu2) * yt n) := by
  classical
  let S_G : Finset QbarNu2 :=
    (Finset.range (Gt.natDegree + 1)).biUnion fun j =>
      (Finset.range ((Gt.coeff j).natDegree + 1)).image fun k => (Gt.coeff j).coeff k
  let S_y : Finset QbarNu2 := (Finset.range 3).image yt
  let S : Finset QbarNu2 := S_G ∪ S_y
  let K : IntermediateField ℚ QbarNu2 := IntermediateField.adjoin ℚ (S : Set QbarNu2)
  have hK_fin : FiniteDimensional ℚ K := by
    refine IntermediateField.finiteDimensional_adjoin fun x _ => ?_
    exact (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have : NumberField K := { to_finiteDimensional := hK_fin }
  have hG_mem : ∀ j k, (Gt.coeff j).coeff k ∈ K := by
    intro j k
    by_cases hj : j ≤ Gt.natDegree
    · by_cases hk : k ≤ (Gt.coeff j).natDegree
      · refine IntermediateField.subset_adjoin ℚ (S : Set QbarNu2) ?_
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
  have hy_pre : ∀ i ≤ 2, yt i ∈ K := by
    intro i hi
    refine IntermediateField.subset_adjoin ℚ (S : Set QbarNu2) ?_
    rw [Finset.mem_coe]
    refine Finset.mem_union_right S_G ?_
    rw [Finset.mem_image]
    exact ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
  have hy_all : ∀ m : ℕ, yt m ∈ K :=
    formal_root_mem_subfield_of_prefix K hd1 hdeg hG_mem hy_pre hΔ₂ hroot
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
    apply K.val.injective
    change K.val.toRingHom ((G.resultant G.derivative d (d - 1)).coeff 0) = K.val.toRingHom 0
    rw [RingHom.map_zero, ← Polynomial.coeff_map, hmap_res, hΔ₀]
  have hG_Δ1 : (G.resultant G.derivative d (d - 1)).coeff 1 = 0 := by
    apply K.val.injective
    change K.val.toRingHom ((G.resultant G.derivative d (d - 1)).coeff 1) = K.val.toRingHom 0
    rw [RingHom.map_zero, ← Polynomial.coeff_map, hmap_res, hΔ₁]
  have hG_Δ2 : (G.resultant G.derivative d (d - 1)).coeff 2 ≠ 0 := by
    intro h0; apply hΔ₂
    rw [← hmap_res, Polynomial.coeff_map, h0, RingHom.map_zero]
  have hG_root : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M) := by
    intro M
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    apply K.val.injective
    change K.val.toRingHom _ = K.val.toRingHom 0
    rw [RingHom.map_zero, ← Polynomial.coeff_map, ← mapBivPoly_eval, hmapG, seqTrunc_map]
    exact (Polynomial.X_pow_dvd_iff.mp (hroot M)) k hk
  intro n hn
  have hval_all : ∀ v : HeightOneSpectrum (NumberField.RingOfIntegers K),
      v.valuation K (((D_R ^ (d + 1) : ℕ) : K) * y n) ≤ 1 := by
    intro v
    have hG_v : ∀ j k, v.valuation K ((G.coeff j).coeff k) ≤ 1 := by
      intro j k
      have hcoeff : K.val ((G.coeff j).coeff k) = (Gt.coeff j).coeff k := by
        change K.val.toRingHom ((G.coeff j).coeff k) = (Gt.coeff j).coeff k
        rw [← mapBivPoly_coeff, hmapG]
      have hxK : IsIntegral ℤ ((G.coeff j).coeff k) :=
        (isIntegral_algebraMap_iff (A := K) (B := QbarNu2)).mp
          (by change IsIntegral ℤ (K.val ((G.coeff j).coeff k)); rw [hcoeff]; exact hint j k)
      exact v.valuation_le_one ⟨(G.coeff j).coeff k, hxK⟩
    have hloc := local_nu_two_le_three (v.valuation K) hd1 hd3 hG_mon hG_deg
      hG_v hG_Δ0 hG_Δ1 hG_Δ2 hG_root n hn
    set δ_K : K := (G.resultant G.derivative d (d - 1)).coeff 2
    have hdiv_val : K.val ((D_R : K) / δ_K) =
        (D_R : QbarNu2) / (Gt.resultant Gt.derivative d (d - 1)).coeff 2 := by
      rw [map_div₀, map_natCast, ← hmap_res, Polynomial.coeff_map]; rfl
    have hdiv_int : IsIntegral ℤ ((D_R : K) / δ_K) :=
      (isIntegral_algebraMap_iff (A := K) (B := QbarNu2)).mp
        (by change IsIntegral ℤ (K.val ((D_R : K) / δ_K)); rw [hdiv_val]; exact hinv)
    have hle1 : v.valuation K ((D_R : K) / δ_K) ≤ 1 :=
      v.valuation_le_one ⟨(D_R : K) / δ_K, hdiv_int⟩
    have hδ_pos : v.valuation K δ_K ≠ 0 := by rw [Valuation.ne_zero_iff]; exact hG_Δ2
    rw [map_div₀] at hle1
    have hDR_le_δ : v.valuation K (D_R : K) ≤ v.valuation K δ_K := by
      have hmul := mul_le_mul_of_nonneg_right hle1 (zero_le (a := v.valuation K δ_K))
      rwa [div_mul_cancel₀ _ hδ_pos, one_mul] at hmul
    rw [Nat.cast_pow, map_mul, map_pow]
    rw [map_mul, map_pow] at hloc
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left' hDR_le_δ (d + 1)) zero_le) hloc
  obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K
    (((D_R ^ (d + 1) : ℕ) : K) * y n) hval_all
  have hr_int : IsIntegral ℤ (((D_R ^ (d + 1) : ℕ) : K) * y n) := by
    rw [← hr]; exact NumberField.RingOfIntegers.isIntegral_coe r
  simpa [y] using hr_int.map K.val

end Smale5
