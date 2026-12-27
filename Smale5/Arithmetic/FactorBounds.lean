/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Arithmetic.BezoutDivisibility
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # Root bounds and coefficient estimates

Cauchy's bound controls integer roots of univariate polynomials. The coefficient
estimates are used for factors of the input and for coordinate bounds at singular
points.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Smale5

/-! ### 1. Cauchy's integer root bound -/

private theorem natAbs_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

/-- `ℓ₁`-norm of a univariate integer polynomial `p ∈ ℤ[T]`. -/
def polyL1Norm (p : Polynomial ℤ) : ℕ :=
  ∑ i ∈ p.support, (p.coeff i).natAbs

/-- Cauchy's integer root bound (Section 4):
if `p ∈ ℤ[T]` is nonzero and `p.eval x = 0`, then `|x| ≤ ‖p‖₁`. -/
theorem cauchy_int_root_bound (p : Polynomial ℤ) (hp : p ≠ 0) (x : ℤ) (hx : p.eval x = 0) :
    x.natAbs ≤ polyL1Norm p := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · set d := p.natDegree
    have hlead_ne : p.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
      rw [hpC, Polynomial.eval_C] at hx
      rw [hd0] at hlead_ne
      exact hlead_ne hx
    have hxa_pos : 1 ≤ x.natAbs := Nat.succ_le_of_lt (Int.natAbs_pos.mpr hx0)
    -- Separate the degree-`d` term from `p.eval x = ∑ i ∈ range (d + 1), p.coeff i * x ^ i`.
    have heval : p.eval x = ∑ i ∈ Finset.range (d + 1), p.coeff i * x ^ i := by
      rw [Polynomial.eval_eq_sum_range]
    rw [Finset.sum_range_succ] at heval
    have hlead_eq : p.coeff d * x ^ d = -(∑ i ∈ Finset.range d, p.coeff i * x ^ i) := by
      linarith
    have hnat_eq : (p.coeff d).natAbs * x.natAbs ^ d =
        (∑ i ∈ Finset.range d, p.coeff i * x ^ i).natAbs := by
      have h1 := congrArg Int.natAbs hlead_eq
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg] at h1
      exact h1
    -- Bound `|(∑ i < d, p_i x^i)| ≤ (∑ i < d, |p_i|) * |x|^(d-1)`.
    have hsum_le :
        (∑ i ∈ Finset.range d, p.coeff i * x ^ i).natAbs ≤
          (∑ i ∈ Finset.range d, (p.coeff i).natAbs) * x.natAbs ^ (d - 1) := by
      calc
        (∑ i ∈ Finset.range d, p.coeff i * x ^ i).natAbs
          ≤ ∑ i ∈ Finset.range d, (p.coeff i * x ^ i).natAbs := natAbs_finset_sum_le _ _
        _ = ∑ i ∈ Finset.range d, (p.coeff i).natAbs * x.natAbs ^ i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Int.natAbs_mul, Int.natAbs_pow]
        _ ≤ ∑ i ∈ Finset.range d, (p.coeff i).natAbs * x.natAbs ^ (d - 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_lt : i < d := Finset.mem_range.mp hi
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hxa_pos (by omega))
        _ = (∑ i ∈ Finset.range d, (p.coeff i).natAbs) * x.natAbs ^ (d - 1) :=
            (Finset.sum_mul _ _ _).symm
    have hpow_split : x.natAbs ^ d = x.natAbs * x.natAbs ^ (d - 1) := by
      have : d = (d - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hpow_pos : 0 < x.natAbs ^ (d - 1) := pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hxa_pos) _
    have hmul_le : ((p.coeff d).natAbs * x.natAbs) * x.natAbs ^ (d - 1) ≤
        (∑ i ∈ Finset.range d, (p.coeff i).natAbs) * x.natAbs ^ (d - 1) := by
      calc
        ((p.coeff d).natAbs * x.natAbs) * x.natAbs ^ (d - 1)
          = (p.coeff d).natAbs * (x.natAbs * x.natAbs ^ (d - 1)) := by ring
        _ = (p.coeff d).natAbs * x.natAbs ^ d := by rw [← hpow_split]
        _ = (∑ i ∈ Finset.range d, p.coeff i * x ^ i).natAbs := hnat_eq
        _ ≤ (∑ i ∈ Finset.range d, (p.coeff i).natAbs) * x.natAbs ^ (d - 1) := hsum_le
    have hpx_le : (p.coeff d).natAbs * x.natAbs ≤ ∑ i ∈ Finset.range d, (p.coeff i).natAbs :=
      Nat.le_of_mul_le_mul_right hmul_le hpow_pos
    have hlead_ge1 : 1 ≤ (p.coeff d).natAbs := Nat.succ_le_of_lt (Int.natAbs_pos.mpr hlead_ne)
    have hx_le_range : x.natAbs ≤ ∑ i ∈ Finset.range d, (p.coeff i).natAbs :=
      le_trans (by simpa using Nat.mul_le_mul_right x.natAbs hlead_ge1) hpx_le
    have hrange_le_norm : ∑ i ∈ Finset.range d, (p.coeff i).natAbs ≤ polyL1Norm p := by
      unfold polyL1Norm
      have hsub : p.support ⊆ Finset.range (d + 1) := fun i hi =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi))
      have heq_sum : ∑ i ∈ p.support, (p.coeff i).natAbs =
          ∑ i ∈ Finset.range (d + 1), (p.coeff i).natAbs :=
        Finset.sum_subset hsub fun i _ hi => by
          simp [Polynomial.notMem_support_iff.mp hi]
      rw [heq_sum, Finset.sum_range_succ]
      omega
    exact le_trans hx_le_range hrange_le_norm

/-! ### 2. Factor zero-set monotonicity -/

theorem hasIntZero_of_dvd {F f : IntBivPoly} (hdvd : F ∣ f) (hF : HasIntZero F) :
    HasIntZero f := by
  rcases hdvd with ⟨G, rfl⟩
  rcases hF with ⟨⟨x, y⟩, hxy⟩
  refine ⟨(x, y), ?_⟩
  simp [IntZeros, evalInt, map_mul, show MvPolynomial.eval ![x, y] F = 0 from hxy]

theorem hasInfinitelyManyIntZeros_of_dvd {F f : IntBivPoly} (hdvd : F ∣ f)
    (hF : HasInfinitelyManyIntZeros F) : HasInfinitelyManyIntZeros f := by
  rcases hdvd with ⟨G, rfl⟩
  refine hF.mono ?_
  intro p hp
  simp [IntZeros, evalInt, map_mul, show MvPolynomial.eval ![p.1, p.2] F = 0 from hp]

/-! ### 3. Section 4 split-denominator and imaginary-conjugate bounds -/

/-- Symmetric linear divisibility (`u ∣ A(u, v) → u ∣ A(0, 1)` for homogeneous `A` and coprime `(u, v)`). -/
theorem dvd_eval_zero_one_of_homog_coprime
    (A : IntBivPoly) (m : ℕ) (hA : A.IsHomogeneous m) (u v : ℤ)
    (hcop : IsCoprime u v) (hdvd : u ∣ evalInt A u v) :
    u ∣ evalInt A 0 1 := by
  have hsub : u ∣ evalInt A u v - evalInt A 0 v :=
    dvd_evalInt_sub A (by simp) (by simp)
  have hu0 : u ∣ evalInt A 0 v := by
    have hEq : evalInt A 0 v = evalInt A u v - (evalInt A u v - evalInt A 0 v) := by ring
    rw [hEq]
    exact dvd_sub hdvd hsub
  have hhom : evalInt A 0 v = v ^ m * evalInt A 0 1 := by
    unfold evalInt
    rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hne : A.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    have hdeg : e 0 + e 1 = m := by
      have hw := hA hne
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hw
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
    by_cases he0 : e 0 = 0
    · have he1 : e 1 = m := by omega
      simp [he0, he1]; ring
    · simp [zero_pow he0]
  rw [hhom] at hu0
  have hcopPow : IsCoprime (v ^ m) u := hcop.symm.pow_left
  exact hcopPow.symm.dvd_of_dvd_mul_left hu0

/-- Section 4 split-denominator bound (`C = c U^a V^b`):
if `A, B` are homogeneous with `A(0, 1) ≠ 0`, `B(1, 0) ≠ 0`, `IsCoprime u v`,
`u ∣ A(u, v)`, and `v ∣ B(u, v)`, then `|u| ≤ |A(0, 1)|` and `|v| ≤ |B(1, 0)|`. -/
theorem split_denom_param_bounds
    (A B : IntBivPoly) (mA mB : ℕ) (hA : A.IsHomogeneous mA) (hB : B.IsHomogeneous mB)
    (u v : ℤ) (hcop : IsCoprime u v)
    (hAu : u ∣ evalInt A u v) (hBv : v ∣ evalInt B u v)
    (hA01 : evalInt A 0 1 ≠ 0) (hB10 : evalInt B 1 0 ≠ 0) :
    u.natAbs ≤ (evalInt A 0 1).natAbs ∧ v.natAbs ≤ (evalInt B 1 0).natAbs := by
  have hu_dvd : u ∣ evalInt A 0 1 := dvd_eval_zero_one_of_homog_coprime A mA hA u v hcop hAu
  have hv_dvd : v ∣ evalInt B 1 0 := dvd_eval_one_zero_of_homog_coprime B mB hB u v hcop hBv
  constructor
  · exact Nat.le_of_dvd (Int.natAbs_pos.mpr hA01) (Int.natAbs_dvd_natAbs.mpr hu_dvd)
  · exact Nat.le_of_dvd (Int.natAbs_pos.mpr hB10) (Int.natAbs_dvd_natAbs.mpr hv_dvd)

/-- Section 4 imaginary-conjugate bound (`C = c (U^2 - D V^2)^e`, `D < 0`):
from the homogeneous Bézout identities of Section 3 with `L = U^2 - D V^2`, `K ≠ 0`,
`IsCoprime u v`, and `L(u, v) ∣ A(u, v)`, deduce `u² + |D| v² ≤ |K|`, hence `|u| ≤ |K|`
and `|v| ≤ |K|`. -/
theorem imaginary_conjugate_param_bounds
    (A S₁ T₁ S₂ T₂ : IntBivPoly) (D K u v : ℤ) (m : ℕ)
    (hD : D < 0) (hK : K ≠ 0) (hcop : IsCoprime u v)
    (h1 : S₁ * A + T₁ * (varX ^ 2 - MvPolynomial.C D * varY ^ 2) = MvPolynomial.C K * varX ^ (m + 1))
    (h2 : S₂ * A + T₂ * (varX ^ 2 - MvPolynomial.C D * varY ^ 2) = MvPolynomial.C K * varY ^ (m + 1))
    (hdivA : (u ^ 2 - D * v ^ 2) ∣ evalInt A u v) :
    u.natAbs ^ 2 + D.natAbs * v.natAbs ^ 2 ≤ K.natAbs ∧
    u.natAbs ≤ K.natAbs ∧ v.natAbs ≤ K.natAbs := by
  set L : IntBivPoly := varX ^ 2 - MvPolynomial.C D * varY ^ 2
  have hL : evalInt L u v = u ^ 2 - D * v ^ 2 := by
    simp [L, evalInt, varX, varY]
  have hdvdK : (u ^ 2 - D * v ^ 2) ∣ K :=
    dvd_of_homog_bezout A L S₁ T₁ S₂ T₂ K (u ^ 2 - D * v ^ 2) u v m hcop h1 h2 hL hdivA
  have hnorm_eq : (u ^ 2 - D * v ^ 2) = ((u.natAbs ^ 2 + D.natAbs * v.natAbs ^ 2 : ℕ) : ℤ) := by
    push_cast
    rw [sq_abs, sq_abs, abs_of_neg hD]
    ring
  have hnat_dvd : (u.natAbs ^ 2 + D.natAbs * v.natAbs ^ 2) ∣ K.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hdvdK
    rwa [hnorm_eq, Int.natAbs_natCast] at this
  have hle : u.natAbs ^ 2 + D.natAbs * v.natAbs ^ 2 ≤ K.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hK) hnat_dvd
  have hD_pos : 1 ≤ D.natAbs := Nat.succ_le_of_lt (Int.natAbs_pos.mpr (ne_of_lt hD))
  have hu_le : u.natAbs ≤ u.natAbs ^ 2 := by nlinarith
  have hv_sq : v.natAbs ≤ v.natAbs ^ 2 := by nlinarith
  have hv_le : v.natAbs ≤ D.natAbs * v.natAbs ^ 2 := le_trans hv_sq (by nlinarith)
  exact ⟨hle, by omega, by omega⟩

/-! ### 4. Section 4 singular points and resultant bounds -/

/-- A singular integer point `(x, y) ∈ ℤ²` of `F ∈ ℤ[X, Y]`. -/
def IsSingularIntPoint (F : IntBivPoly) (x y : ℤ) : Prop :=
  evalInt F x y = 0 ∧
  evalInt (MvPolynomial.pderiv 0 F) x y = 0 ∧
  evalInt (MvPolynomial.pderiv 1 F) x y = 0

/-- Leibniz singularity lemma over any commutative ring `R` (Section 4):
if `F = G₁ * G₂` in `R[X, Y]` and both factors vanish at `(x, y)`, then `F` and both partial
derivatives `∂_X F`, `∂_Y F` vanish at `(x, y)`. -/
theorem isSingular_of_mul_common_zero {R : Type*} [CommRing R]
    (G₁ G₂ : MvPolynomial (Fin 2) R) (x y : R)
    (h1 : MvPolynomial.eval ![x, y] G₁ = 0)
    (h2 : MvPolynomial.eval ![x, y] G₂ = 0) :
    MvPolynomial.eval ![x, y] (G₁ * G₂) = 0 ∧
    MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 0 (G₁ * G₂)) = 0 ∧
    MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 1 (G₁ * G₂)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [map_mul, h1]
  · simp [Derivation.leibniz, map_add, map_mul, smul_eq_mul, h1, h2]
  · simp [Derivation.leibniz, map_add, map_mul, smul_eq_mul, h1, h2]

/-- Embedding `ℤ[T] →+* ℤ[X, Y]` sending `T ↦ X` (for `i = 0`) or `T ↦ Y` (for `i = 1`). -/
noncomputable def embedUnivar (i : Fin 2) (p : Polynomial ℤ) : IntBivPoly :=
  Polynomial.aeval (MvPolynomial.X i) p

private theorem evalInt_embedUnivar_zero (p : Polynomial ℤ) (x y : ℤ) :
    evalInt (embedUnivar 0 p) x y = p.eval x := by
  unfold evalInt embedUnivar
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]

private theorem evalInt_embedUnivar_one (p : Polynomial ℤ) (x y : ℤ) :
    evalInt (embedUnivar 1 p) x y = p.eval y := by
  unfold evalInt embedUnivar
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]

/-- Section 4 singular-point coordinate bound via resultant ideal memberships:
if nonzero `R_X ∈ ℤ[X]` lies in `(F, ∂_Y F)` and nonzero `R_Y ∈ ℤ[Y]` lies in `(F, ∂_X F)`,
then every singular integer point `(x, y)` of `F` satisfies `|x| ≤ ‖R_X‖₁` and `|y| ≤ ‖R_Y‖₁`. -/
theorem singular_point_coords_le_of_bezout
    (F U₁ V₁ U₂ V₂ : IntBivPoly) (RX RY : Polynomial ℤ)
    (hRX_ne : RX ≠ 0) (hRY_ne : RY ≠ 0)
    (hResX : U₁ * F + V₁ * MvPolynomial.pderiv 1 F = embedUnivar 0 RX)
    (hResY : U₂ * F + V₂ * MvPolynomial.pderiv 0 F = embedUnivar 1 RY)
    (x y : ℤ) (hsing : IsSingularIntPoint F x y) :
    x.natAbs ≤ polyL1Norm RX ∧ y.natAbs ≤ polyL1Norm RY := by
  rcases hsing with ⟨hF, hFx, hFy⟩
  have hRX_zero : RX.eval x = 0 := by
    have := congrArg (fun p => evalInt p x y) hResX
    rw [evalInt_embedUnivar_zero] at this
    rw [← this]
    simp [evalInt, map_add, map_mul,
      show MvPolynomial.eval ![x, y] F = 0 from hF,
      show MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 1 F) = 0 from hFy]
  have hRY_zero : RY.eval y = 0 := by
    have := congrArg (fun p => evalInt p x y) hResY
    rw [evalInt_embedUnivar_one] at this
    rw [← this]
    simp [evalInt, map_add, map_mul,
      show MvPolynomial.eval ![x, y] F = 0 from hF,
      show MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 0 F) = 0 from hFx]
  exact ⟨cauchy_int_root_bound RX hRX_ne x hRX_zero,
         cauchy_int_root_bound RY hRY_ne y hRY_zero⟩

/-! ### 5. Section 2 Lemma 4 denominator canonicalization identities -/

/-- Lemma 4 linear factor canonicalization:
substituting `(U, V) ↦ (β U + α V, -α U + β V)` sends `α U + β V` to `(α² + β²) V`. -/
theorem canonicalize_linear_form (α β U V : ℤ) :
    α * (β * U + α * V) + β * (-α * U + β * V) = (α ^ 2 + β ^ 2) * V := by
  ring

/-- Lemma 4 split-factor canonicalization:
substituting the adjugate `(U, V) ↦ (β₂ U - β₁ V, -α₂ U + α₁ V)` sends `α₁ U + β₁ V` and
`α₂ U + β₂ V` to `Δ U` and `Δ V`, where `Δ = α₁ β₂ - α₂ β₁`. -/
theorem canonicalize_two_linear_forms (α₁ β₁ α₂ β₂ U V : ℤ) :
    α₁ * (β₂ * U - β₁ * V) + β₁ * (-α₂ * U + α₁ * V) = (α₁ * β₂ - α₂ * β₁) * U ∧
    α₂ * (β₂ * U - β₁ * V) + β₂ * (-α₂ * U + α₁ * V) = (α₁ * β₂ - α₂ * β₁) * V := by
  constructor <;> ring

/-- Lemma 4 quadratic factor canonicalization:
substituting `(U, V) ↦ (U - β V, 2 α V)` sends `α U² + β U V + γ V²` to
`α (U² - D V²)` with `D = β² - 4 α γ`. -/
theorem canonicalize_quadratic_form (α β γ U V : ℤ) :
    α * (U - β * V) ^ 2 + β * (U - β * V) * (2 * α * V) + γ * (2 * α * V) ^ 2 =
      α * (U ^ 2 - (β ^ 2 - 4 * α * γ) * V ^ 2) := by
  ring

end Smale5
