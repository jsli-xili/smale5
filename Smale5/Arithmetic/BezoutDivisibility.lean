/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Definitions
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.Coprime.Basic

/-! # Divisibility and congruence lifting

For coprime parameters, homogeneous Bézout identities bound the denominators that can
occur at integer points. Congruence lifting preserves the divisibility conditions in
Section 3.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Smale5

/-! ### 1. Homogeneous Bézout / Sylvester divisibility -/

/-- Pointwise Bézout divisibility lemma (Section 3):
if `S₁ A + T₁ L = K u^{m+1}` and `S₂ A + T₂ L = K v^{m+1}` at coprime `(u, v)` with
`L = λ` and `λ ∣ A`, then `λ ∣ K`. -/
theorem dvd_of_bezout_eval {u v K lam A S₁ T₁ S₂ T₂ : ℤ} {m : ℕ}
    (hcop : IsCoprime u v)
    (h1 : S₁ * A + T₁ * lam = K * u ^ (m + 1))
    (h2 : S₂ * A + T₂ * lam = K * v ^ (m + 1))
    (hdivA : lam ∣ A) :
    lam ∣ K := by
  have hd1 : lam ∣ K * u ^ (m + 1) := by
    rw [← h1]
    exact dvd_add (dvd_mul_of_dvd_right hdivA S₁) (dvd_mul_left lam T₁)
  have hd2 : lam ∣ K * v ^ (m + 1) := by
    rw [← h2]
    exact dvd_add (dvd_mul_of_dvd_right hdivA S₂) (dvd_mul_left lam T₂)
  have hcopPow : IsCoprime (u ^ (m + 1)) (v ^ (m + 1)) :=
    (hcop.pow_left (m := m + 1)).pow_right (n := m + 1)
  rcases hcopPow with ⟨a, b, hab⟩
  have hK : K = a * (K * u ^ (m + 1)) + b * (K * v ^ (m + 1)) := by
    calc
      K = K * 1 := (mul_one K).symm
      _ = K * (a * u ^ (m + 1) + b * v ^ (m + 1)) := by rw [hab]
      _ = a * (K * u ^ (m + 1)) + b * (K * v ^ (m + 1)) := by ring
  rw [hK]
  exact dvd_add (dvd_mul_of_dvd_right hd1 a) (dvd_mul_of_dvd_right hd2 b)

/-- Polynomial-level homogeneous Bézout divisibility lemma (Section 3):
given `A, L, S₁, T₁, S₂, T₂ ∈ ℤ[U, V]` and `K ∈ ℤ` satisfying the two polynomial identities
`S₁ * A + T₁ * L = C K * U^(m+1)` and `S₂ * A + T₂ * L = C K * V^(m+1)`,
if `IsCoprime u v`, `L(u, v) = λ`, and `λ ∣ A(u, v)`, then `λ ∣ K`. -/
theorem dvd_of_homog_bezout
    (A L S₁ T₁ S₂ T₂ : IntBivPoly) (K lam u v : ℤ) (m : ℕ)
    (hcop : IsCoprime u v)
    (h1 : S₁ * A + T₁ * L = MvPolynomial.C K * varX ^ (m + 1))
    (h2 : S₂ * A + T₂ * L = MvPolynomial.C K * varY ^ (m + 1))
    (hL : evalInt L u v = lam)
    (hdivA : lam ∣ evalInt A u v) :
    lam ∣ K := by
  have he1 : evalInt S₁ u v * evalInt A u v + evalInt T₁ u v * lam = K * u ^ (m + 1) := by
    have := congrArg (fun p => evalInt p u v) h1
    rw [← hL]
    simpa [evalInt, varX, map_add, map_mul, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X] using this
  have he2 : evalInt S₂ u v * evalInt A u v + evalInt T₂ u v * lam = K * v ^ (m + 1) := by
    have := congrArg (fun p => evalInt p u v) h2
    rw [← hL]
    simpa [evalInt, varY, map_add, map_mul, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X] using this
  exact dvd_of_bezout_eval hcop he1 he2 hdivA

/-! ### 2. Congruence lifting and linear denominator divisibility -/

/-- General evaluation congruence for bivariate integer polynomials:
if `M ∣ (a₁ - a₂)` and `M ∣ (b₁ - b₂)`, then `M ∣ (A(a₁, b₁) - A(a₂, b₂))`. -/
theorem dvd_evalInt_sub (A : IntBivPoly) {M a₁ b₁ a₂ b₂ : ℤ}
    (ha : M ∣ a₁ - a₂) (hb : M ∣ b₁ - b₂) :
    M ∣ evalInt A a₁ b₁ - evalInt A a₂ b₂ := by
  induction A using MvPolynomial.induction_on with
  | C c =>
    simp [evalInt]
  | add p q hp hq =>
    have hEq :
        evalInt (p + q) a₁ b₁ - evalInt (p + q) a₂ b₂ =
          (evalInt p a₁ b₁ - evalInt p a₂ b₂) + (evalInt q a₁ b₁ - evalInt q a₂ b₂) := by
      simp [evalInt, map_add]; ring
    rw [hEq]
    exact dvd_add hp hq
  | mul_X p i hp =>
    have hEq :
        evalInt (p * MvPolynomial.X i) a₁ b₁ - evalInt (p * MvPolynomial.X i) a₂ b₂ =
          (evalInt p a₁ b₁ - evalInt p a₂ b₂) * ![a₁, b₁] i +
            evalInt p a₂ b₂ * (![a₁, b₁] i - ![a₂, b₂] i) := by
      simp [evalInt, map_mul, MvPolynomial.eval_X]; ring
    rw [hEq]
    refine dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right ?_ _)
    fin_cases i
    · simpa using ha
    · simpa using hb

/-- Pointwise congruence lifting (Section 3): if `M ∣ A(a, b)`, then
`M ∣ A(M * z + a, M * w + b)` for all `z, w ∈ ℤ`. -/
theorem congruence_lifting_eval (A : IntBivPoly) {M a b : ℤ}
    (h0 : M ∣ evalInt A a b) (z w : ℤ) :
    M ∣ evalInt A (M * z + a) (M * w + b) := by
  have ha : M ∣ (M * z + a) - a := by
    have : (M * z + a) - a = M * z := by ring
    rw [this]; exact dvd_mul_right M z
  have hb : M ∣ (M * w + b) - b := by
    have : (M * w + b) - b = M * w := by ring
    rw [this]; exact dvd_mul_right M w
  have hsub := dvd_evalInt_sub A ha hb
  have hEq : evalInt A (M * z + a) (M * w + b) =
      (evalInt A (M * z + a) (M * w + b) - evalInt A a b) + evalInt A a b := by ring
  rw [hEq]
  exact dvd_add hsub h0

/-- Polynomial-level congruence lifting (Section 3):
the shifted polynomial `A(M Z + a, M W + b) - C (A(a, b))` is divisible by `C M` in `ℤ[Z, W]`. -/
theorem congruence_lifting_poly_sub (A : IntBivPoly) (M a b : ℤ) :
    MvPolynomial.C M ∣
      MvPolynomial.aeval ![MvPolynomial.C M * varX + MvPolynomial.C a,
        MvPolynomial.C M * varY + MvPolynomial.C b] A -
        MvPolynomial.C (evalInt A a b) := by
  induction A using MvPolynomial.induction_on with
  | C c =>
    simp [evalInt]
  | add p q hp hq =>
    have hEq :
        MvPolynomial.aeval ![MvPolynomial.C M * varX + MvPolynomial.C a,
          MvPolynomial.C M * varY + MvPolynomial.C b] (p + q) - MvPolynomial.C (evalInt (p + q) a b) =
        (MvPolynomial.aeval ![MvPolynomial.C M * varX + MvPolynomial.C a,
          MvPolynomial.C M * varY + MvPolynomial.C b] p - MvPolynomial.C (evalInt p a b)) +
        (MvPolynomial.aeval ![MvPolynomial.C M * varX + MvPolynomial.C a,
          MvPolynomial.C M * varY + MvPolynomial.C b] q - MvPolynomial.C (evalInt q a b)) := by
      simp [evalInt, map_add]; ring
    rw [hEq]
    exact dvd_add hp hq
  | mul_X p i hp =>
    set φ : IntBivPoly →ₐ[ℤ] IntBivPoly :=
      MvPolynomial.aeval ![MvPolynomial.C M * varX + MvPolynomial.C a,
        MvPolynomial.C M * varY + MvPolynomial.C b]
    have hEq :
        φ (p * MvPolynomial.X i) - MvPolynomial.C (evalInt (p * MvPolynomial.X i) a b) =
        (φ p - MvPolynomial.C (evalInt p a b)) * φ (MvPolynomial.X i) +
        MvPolynomial.C (evalInt p a b) * (φ (MvPolynomial.X i) - MvPolynomial.C (![a, b] i)) := by
      simp [evalInt, map_mul, MvPolynomial.eval_X]; ring
    change MvPolynomial.C M ∣ φ (p * MvPolynomial.X i) - MvPolynomial.C (evalInt (p * MvPolynomial.X i) a b)
    rw [hEq]
    refine dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right ?_ _)
    fin_cases i
    · dsimp
      have : φ (MvPolynomial.X 0) - MvPolynomial.C a = MvPolynomial.C M * varX := by
        simp [φ, varX]
      rw [this]
      exact dvd_mul_right _ _
    · dsimp
      have : φ (MvPolynomial.X 1) - MvPolynomial.C b = MvPolynomial.C M * varY := by
        simp [φ, varY]
      rw [this]
      exact dvd_mul_right _ _

/-- Polynomial-level congruence lifting (Section 3):
if `M ∣ A(a, b)`, then `C M` divides `A(M Z + a, M W + b)` in `ℤ[Z, W]`. -/
theorem congruence_lifting_poly (A : IntBivPoly) {M a b : ℤ}
    (h0 : M ∣ evalInt A a b) :
    MvPolynomial.C M ∣
      MvPolynomial.aeval ![MvPolynomial.C M * varX + MvPolynomial.C a,
        MvPolynomial.C M * varY + MvPolynomial.C b] A := by
  have hsub := congruence_lifting_poly_sub A M a b
  rcases h0 with ⟨k, hk⟩
  have hC : (MvPolynomial.C M : IntBivPoly) ∣ MvPolynomial.C (evalInt A a b) := by
    refine ⟨MvPolynomial.C k, ?_⟩
    rw [hk, map_mul]
  have hEq :
      MvPolynomial.aeval ![MvPolynomial.C M * varX + MvPolynomial.C a,
        MvPolynomial.C M * varY + MvPolynomial.C b] A =
      (MvPolynomial.aeval ![MvPolynomial.C M * varX + MvPolynomial.C a,
        MvPolynomial.C M * varY + MvPolynomial.C b] A - MvPolynomial.C (evalInt A a b)) +
      MvPolynomial.C (evalInt A a b) := by ring
  rw [hEq]
  exact dvd_add hsub hC

/-- Linear denominator divisibility (Section 3, `C = c V^e` case):
if `A ∈ ℤ[U, V]` is homogeneous of degree `m`, `IsCoprime u v`, and `v ∣ A(u, v)`,
then `v ∣ A(1, 0)`. -/
theorem dvd_eval_one_zero_of_homog_coprime
    (A : IntBivPoly) (m : ℕ) (hA : A.IsHomogeneous m) (u v : ℤ)
    (hcop : IsCoprime u v) (hdvd : v ∣ evalInt A u v) :
    v ∣ evalInt A 1 0 := by
  have hsub : v ∣ evalInt A u v - evalInt A u 0 :=
    dvd_evalInt_sub A (by simp) (by simp)
  have hv0 : v ∣ evalInt A u 0 := by
    have hEq : evalInt A u 0 = evalInt A u v - (evalInt A u v - evalInt A u 0) := by ring
    rw [hEq]
    exact dvd_sub hdvd hsub
  have hhom : evalInt A u 0 = u ^ m * evalInt A 1 0 := by
    unfold evalInt
    rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hne : A.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    have hdeg : e 0 + e 1 = m := by
      have hw := hA hne
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hw
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
    by_cases he1 : e 1 = 0
    · have he0 : e 0 = m := by omega
      simp [he1, he0]; ring
    · simp [zero_pow he1]
  rw [hhom] at hv0
  have hcopPow : IsCoprime (u ^ m) v := hcop.pow_left
  exact hcopPow.symm.dvd_of_dvd_mul_left hv0

/-! ### 3. Affine-line certificate soundness (Section 3) -/

/-- Any non-constant univariate integer polynomial `P ∈ ℤ[T]` has finite fibers over `ℤ`. -/
theorem finite_fiber_of_natDegree_pos (P : Polynomial ℤ) (hdeg : 1 ≤ P.natDegree) (c : ℤ) :
    ({ t : ℤ | P.eval t = c }).Finite := by
  have hne : P - Polynomial.C c ≠ 0 := by
    intro h0
    have hP : P = Polynomial.C c := sub_eq_zero.mp h0
    have : P.natDegree = 0 := by rw [hP]; exact Polynomial.natDegree_C c
    omega
  refine ((P - Polynomial.C c).roots.toFinset.finite_toSet).subset ?_
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
    Polynomial.eval_sub, Polynomial.eval_C]
  linarith

/-- Soundness of the affine-line infinitude certificate (Section 3):
if `P, Q ∈ ℤ[T]` with `1 ≤ P.natDegree ∨ 1 ≤ Q.natDegree` satisfy `f(P(t), Q(t)) = 0` for all
`t : ℤ`, then `f` has infinitely many integer zeros. -/
theorem affineLine_cert_implies_infinite (f : IntBivPoly) (P Q : Polynomial ℤ)
    (hnonconst : 1 ≤ P.natDegree ∨ 1 ≤ Q.natDegree)
    (hzero : ∀ t : ℤ, evalInt f (P.eval t) (Q.eval t) = 0) :
    HasInfinitelyManyIntZeros f := by
  unfold HasInfinitelyManyIntZeros
  set g : ℤ → ℤ × ℤ := fun t => (P.eval t, Q.eval t)
  have hsub : Set.range g ⊆ IntZeros f := by
    rintro _ ⟨t, rfl⟩
    exact hzero t
  refine Set.Infinite.mono hsub ?_
  intro hfin
  have hZfin : (Set.univ : Set ℤ).Finite := by
    have hcov : (Set.univ : Set ℤ) ⊆ ⋃ p ∈ Set.range g, g ⁻¹' {p} := by
      intro t _
      exact Set.mem_biUnion (Set.mem_range_self t) rfl
    refine (hfin.biUnion fun p _ => ?_).subset hcov
    rcases hnonconst with hP | hQ
    · refine (finite_fiber_of_natDegree_pos P hP p.1).subset ?_
      intro t ht
      exact congrArg Prod.fst ht
    · refine (finite_fiber_of_natDegree_pos Q hQ p.2).subset ?_
      intro t ht
      exact congrArg Prod.snd ht
  exact Set.infinite_univ hZfin

/-! ### 4. Pell conic unit action and certificate soundness (Section 3) -/

/-- The `n`-th step of the Pell unit action `(r + s √D)^n (u₀ + v₀ √D)` on `ℤ²`. -/
def pellOrbit (D r s u₀ v₀ : ℤ) : ℕ → ℤ × ℤ
  | 0 => (u₀, v₀)
  | n + 1 =>
      let p := pellOrbit D r s u₀ v₀ n
      (r * p.1 + D * s * p.2, s * p.1 + r * p.2)

/-- Norm preservation: every point on the Pell unit orbit satisfies `u² - D v² = λ`. -/
theorem pellOrbit_norm (D r s u₀ v₀ lam : ℤ)
    (hunit : r ^ 2 - D * s ^ 2 = 1)
    (hbase : u₀ ^ 2 - D * v₀ ^ 2 = lam) (n : ℕ) :
    (pellOrbit D r s u₀ v₀ n).1 ^ 2 - D * (pellOrbit D r s u₀ v₀ n).2 ^ 2 = lam := by
  induction n with
  | zero => exact hbase
  | succ k ih =>
    simp only [pellOrbit]
    calc
      (r * (pellOrbit D r s u₀ v₀ k).1 + D * s * (pellOrbit D r s u₀ v₀ k).2) ^ 2 -
        D * (s * (pellOrbit D r s u₀ v₀ k).1 + r * (pellOrbit D r s u₀ v₀ k).2) ^ 2
        = (r ^ 2 - D * s ^ 2) *
            ((pellOrbit D r s u₀ v₀ k).1 ^ 2 - D * (pellOrbit D r s u₀ v₀ k).2 ^ 2) := by ring
      _ = 1 * lam := by rw [hunit, ih]
      _ = lam := one_mul lam

private theorem pellOrbit_real_embed (D r s u₀ v₀ : ℤ) (hD : 0 ≤ D) (n : ℕ) :
    ((pellOrbit D r s u₀ v₀ n).1 : ℝ) + ((pellOrbit D r s u₀ v₀ n).2 : ℝ) * Real.sqrt (D : ℝ) =
      ((r : ℝ) + (s : ℝ) * Real.sqrt (D : ℝ)) ^ n *
        ((u₀ : ℝ) + (v₀ : ℝ) * Real.sqrt (D : ℝ)) := by
  have hDreal : (0 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hsq : Real.sqrt (D : ℝ) * Real.sqrt (D : ℝ) = (D : ℝ) := Real.mul_self_sqrt hDreal
  induction n with
  | zero => simp [pellOrbit]
  | succ k ih =>
    simp only [pellOrbit, Int.cast_add, Int.cast_mul, pow_succ]
    have hmul :
        ((r : ℝ) * ((pellOrbit D r s u₀ v₀ k).1 : ℝ) +
          (D : ℝ) * (s : ℝ) * ((pellOrbit D r s u₀ v₀ k).2 : ℝ)) +
        ((s : ℝ) * ((pellOrbit D r s u₀ v₀ k).1 : ℝ) +
          (r : ℝ) * ((pellOrbit D r s u₀ v₀ k).2 : ℝ)) * Real.sqrt (D : ℝ) =
        ((r : ℝ) + (s : ℝ) * Real.sqrt (D : ℝ)) *
          (((pellOrbit D r s u₀ v₀ k).1 : ℝ) +
            ((pellOrbit D r s u₀ v₀ k).2 : ℝ) * Real.sqrt (D : ℝ)) := by
      calc
        ((r : ℝ) * ((pellOrbit D r s u₀ v₀ k).1 : ℝ) +
          (D : ℝ) * (s : ℝ) * ((pellOrbit D r s u₀ v₀ k).2 : ℝ)) +
        ((s : ℝ) * ((pellOrbit D r s u₀ v₀ k).1 : ℝ) +
          (r : ℝ) * ((pellOrbit D r s u₀ v₀ k).2 : ℝ)) * Real.sqrt (D : ℝ)
          = (r : ℝ) * ((pellOrbit D r s u₀ v₀ k).1 : ℝ) +
            (Real.sqrt (D : ℝ) * Real.sqrt (D : ℝ)) * (s : ℝ) * ((pellOrbit D r s u₀ v₀ k).2 : ℝ) +
            ((s : ℝ) * ((pellOrbit D r s u₀ v₀ k).1 : ℝ) +
              (r : ℝ) * ((pellOrbit D r s u₀ v₀ k).2 : ℝ)) * Real.sqrt (D : ℝ) := by rw [hsq]
        _ = ((r : ℝ) + (s : ℝ) * Real.sqrt (D : ℝ)) *
              (((pellOrbit D r s u₀ v₀ k).1 : ℝ) +
                ((pellOrbit D r s u₀ v₀ k).2 : ℝ) * Real.sqrt (D : ℝ)) := by ring
    rw [hmul, ih]
    ring

/-- Injectivity of the Pell unit orbit when `D > 0`, `r ≥ 1`, `s ≥ 1`, and `u₀² - D v₀² = λ ≠ 0`. -/
theorem pellOrbit_injective (D r s u₀ v₀ lam : ℤ)
    (hD : 0 < D) (hr : 1 ≤ r) (hs : 1 ≤ s) (hlam : lam ≠ 0)
    (hbase : u₀ ^ 2 - D * v₀ ^ 2 = lam) :
    Function.Injective (pellOrbit D r s u₀ v₀) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr hD
  have hsqrtPos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hDpos
  have hbaseNe : (u₀ : ℝ) + (v₀ : ℝ) * Real.sqrt (D : ℝ) ≠ 0 := by
    intro h0
    have hprod :
        ((u₀ : ℝ) + (v₀ : ℝ) * Real.sqrt (D : ℝ)) *
          ((u₀ : ℝ) - (v₀ : ℝ) * Real.sqrt (D : ℝ)) = (lam : ℝ) := by
      have hsq : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (le_of_lt hDpos)
      calc
        ((u₀ : ℝ) + (v₀ : ℝ) * Real.sqrt (D : ℝ)) *
          ((u₀ : ℝ) - (v₀ : ℝ) * Real.sqrt (D : ℝ))
          = (u₀ : ℝ) ^ 2 - (v₀ : ℝ) ^ 2 * Real.sqrt (D : ℝ) ^ 2 := by ring
        _ = (u₀ : ℝ) ^ 2 - (D : ℝ) * (v₀ : ℝ) ^ 2 := by rw [hsq]; ring
        _ = ((u₀ ^ 2 - D * v₀ ^ 2 : ℤ) : ℝ) := by push_cast; ring
        _ = (lam : ℝ) := by rw [hbase]
    rw [h0, zero_mul] at hprod
    exact (Int.cast_ne_zero.mpr hlam) hprod.symm
  have hαgt1 : 1 < (r : ℝ) + (s : ℝ) * Real.sqrt (D : ℝ) := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hmul : 0 < (s : ℝ) * Real.sqrt (D : ℝ) := mul_pos (lt_of_lt_of_le zero_lt_one hs1) hsqrtPos
    linarith
  intro m n hmn
  have heq :
      ((r : ℝ) + (s : ℝ) * Real.sqrt (D : ℝ)) ^ m * ((u₀ : ℝ) + (v₀ : ℝ) * Real.sqrt (D : ℝ)) =
      ((r : ℝ) + (s : ℝ) * Real.sqrt (D : ℝ)) ^ n * ((u₀ : ℝ) + (v₀ : ℝ) * Real.sqrt (D : ℝ)) := by
    rw [← pellOrbit_real_embed D r s u₀ v₀ (le_of_lt hD) m,
        ← pellOrbit_real_embed D r s u₀ v₀ (le_of_lt hD) n, hmn]
  have hpow : ((r : ℝ) + (s : ℝ) * Real.sqrt (D : ℝ)) ^ m =
      ((r : ℝ) + (s : ℝ) * Real.sqrt (D : ℝ)) ^ n :=
    mul_right_cancel₀ hbaseNe heq
  exact (pow_right_strictMono₀ hαgt1).injective hpow

/-- Infinitude of the Pell conic `{(u, v) ∈ ℤ² | u² - D v² = λ}` whenever `D > 0`, `λ ≠ 0`,
there is a non-trivial unit `(r, s)` with `r² - D s² = 1`, `r ≥ 1`, `s ≥ 1`, and a base point
`(u₀, v₀)` with `u₀² - D v₀² = λ`. -/
theorem pellConic_infinite (D r s u₀ v₀ lam : ℤ)
    (hD : 0 < D) (hr : 1 ≤ r) (hs : 1 ≤ s) (hlam : lam ≠ 0)
    (hunit : r ^ 2 - D * s ^ 2 = 1) (hbase : u₀ ^ 2 - D * v₀ ^ 2 = lam) :
    ({ p : ℤ × ℤ | p.1 ^ 2 - D * p.2 ^ 2 = lam }).Infinite := by
  have hsub : Set.range (pellOrbit D r s u₀ v₀) ⊆ { p : ℤ × ℤ | p.1 ^ 2 - D * p.2 ^ 2 = lam } := by
    rintro _ ⟨n, rfl⟩
    exact pellOrbit_norm D r s u₀ v₀ lam hunit hbase n
  exact (Set.infinite_range_of_injective
    (pellOrbit_injective D r s u₀ v₀ lam hD hr hs hlam hbase)).mono hsub

/-- Soundness of the Pell conic infinitude certificate (Section 3):
given a non-trivial Pell conic (`D > 0`, unit `(r, s)`, base solution `(u₀, v₀)` with norm `λ ≠ 0`)
and a polynomial map `(P, Q) : ℤ² → ℤ²` mapping the Pell conic into `IntZeros f` with finite fibers
on the conic, `f` has infinitely many integer zeros. -/
theorem pellConic_cert_implies_infinite (f P Q : IntBivPoly)
    (D r s u₀ v₀ lam : ℤ)
    (hD : 0 < D) (hr : 1 ≤ r) (hs : 1 ≤ s) (hlam : lam ≠ 0)
    (hunit : r ^ 2 - D * s ^ 2 = 1) (hbase : u₀ ^ 2 - D * v₀ ^ 2 = lam)
    (hzero : ∀ u v : ℤ, u ^ 2 - D * v ^ 2 = lam →
      evalInt f (evalInt P u v) (evalInt Q u v) = 0)
    (hfiber : ∀ x y : ℤ,
      ({ p : ℤ × ℤ | p.1 ^ 2 - D * p.2 ^ 2 = lam ∧
        evalInt P p.1 p.2 = x ∧ evalInt Q p.1 p.2 = y }).Finite) :
    HasInfinitelyManyIntZeros f := by
  unfold HasInfinitelyManyIntZeros
  set S : Set (ℤ × ℤ) := { p : ℤ × ℤ | p.1 ^ 2 - D * p.2 ^ 2 = lam }
  set φ : ℤ × ℤ → ℤ × ℤ := fun p => (evalInt P p.1 p.2, evalInt Q p.1 p.2)
  have hSinf : S.Infinite := pellConic_infinite D r s u₀ v₀ lam hD hr hs hlam hunit hbase
  have himg : φ '' S ⊆ IntZeros f := by
    rintro _ ⟨p, hp, rfl⟩
    exact hzero p.1 p.2 hp
  refine Set.Infinite.mono himg ?_
  intro hfin
  have hSfin : S.Finite := by
    have hcov : S ⊆ ⋃ q ∈ φ '' S, (S ∩ φ ⁻¹' {q}) := by
      intro p hp
      exact Set.mem_biUnion (Set.mem_image_of_mem φ hp) ⟨hp, rfl⟩
    refine (hfin.biUnion fun q _ => ?_).subset hcov
    refine (hfiber q.1 q.2).subset ?_
    rintro p ⟨hp, hq⟩
    have hq' : evalInt P p.1 p.2 = q.1 ∧ evalInt Q p.1 p.2 = q.2 := Prod.mk.inj hq
    exact ⟨hp, hq'.1, hq'.2⟩
  exact hSinf hSfin

end Smale5
