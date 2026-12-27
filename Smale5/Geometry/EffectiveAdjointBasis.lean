/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Parametrization.ConicParamPipeline

/-! # An effective basis for the adjoint system

Following Poulakis's Proposition 2.1, reduce the polynomial conditions to a linear
system and bound the height of a basis for its kernel.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Smale5

open MvPolynomial Polynomial Matrix

/-! ### 1. Homogeneous Ternary Monomial Vector Representation -/

/-- Canonical enumeration of degree-`k` ternary exponents. -/
noncomputable def ternMonomEquiv (k : ℕ) : Fin (ternMonoms k).card ≃ ternMonoms k :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (ternMonoms k))).symm

/-- Build a homogeneous degree-`k` ternary polynomial over `ℤ` from a coefficient vector indexed
by `Fin (ternMonoms k).card`. -/
noncomputable def ternPolyOfVec (k : ℕ) (v : Fin (ternMonoms k).card → ℤ) : IntTernPoly :=
  ∑ j : Fin (ternMonoms k).card, MvPolynomial.monomial (ternMonomEquiv k j).1 (v j)

/-- Extract the coefficient vector of a ternary polynomial on degree-`k` monomials. -/
noncomputable def vecOfTernPoly (k : ℕ) (P : IntTernPoly) : Fin (ternMonoms k).card → ℤ :=
  fun j => P.coeff (ternMonomEquiv k j).1

lemma isHomogeneous_ternPolyOfVec (k : ℕ) (v : Fin (ternMonoms k).card → ℤ) :
    (ternPolyOfVec k v).IsHomogeneous k := by
  unfold ternPolyOfVec
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
  exact isHomogeneous_monomial_of_mem_ternMonoms (ternMonomEquiv k j).2 (v j)

lemma coeff_ternPolyOfVec_of_idx (k : ℕ) (v : Fin (ternMonoms k).card → ℤ)
    (j : Fin (ternMonoms k).card) :
    (ternPolyOfVec k v).coeff (ternMonomEquiv k j).1 = v j := by
  unfold ternPolyOfVec
  rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single j]
  · simp [MvPolynomial.coeff_monomial]
  · intro b _ hbj
    have hne : (ternMonomEquiv k b).1 ≠ (ternMonomEquiv k j).1 := by
      intro h
      exact hbj ((ternMonomEquiv k).injective (Subtype.ext h))
    simp [MvPolynomial.coeff_monomial, hne]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

lemma vecOfTernPoly_ternPolyOfVec (k : ℕ) (v : Fin (ternMonoms k).card → ℤ) :
    vecOfTernPoly k (ternPolyOfVec k v) = v := by
  ext j
  exact coeff_ternPolyOfVec_of_idx k v j

lemma coeff_ternPolyOfVec_of_not_mem (k : ℕ) (v : Fin (ternMonoms k).card → ℤ)
    {e : Fin 3 →₀ ℕ} (he : e ∉ ternMonoms k) :
    (ternPolyOfVec k v).coeff e = 0 := by
  have hsub := support_subset_ternMonoms (isHomogeneous_ternPolyOfVec k v)
  by_contra hne
  exact he (hsub (MvPolynomial.mem_support_iff.mpr hne))

/-- If every entry of `v` has `natAbs ≤ H`, then `maxCoeff3 (ternPolyOfVec k v) ≤ H`. -/
theorem maxCoeff3_ternPolyOfVec_le (k : ℕ) (v : Fin (ternMonoms k).card → ℤ) (H : ℕ)
    (hv : ∀ j, (v j).natAbs ≤ H) :
    maxCoeff3 (ternPolyOfVec k v) ≤ H := by
  unfold maxCoeff3
  refine Finset.sup_le fun e _ => ?_
  by_cases he : e ∈ ternMonoms k
  · let j := (ternMonomEquiv k).symm ⟨e, he⟩
    have hj : (ternMonomEquiv k j).1 = e := by
      change (ternMonomEquiv k ((ternMonomEquiv k).symm ⟨e, he⟩)).1 = e
      simp
    rw [← hj, coeff_ternPolyOfVec_of_idx]
    exact hv j
  · rw [coeff_ternPolyOfVec_of_not_mem k v he]
    exact Nat.zero_le H

/-- Lifting `ℚ`-linearly independent integer coefficient vectors via `ternPolyOfVec` preserves
`ℚ`-linear independence of the resulting ternary polynomials over `ℚ`. -/
theorem linearIndependent_ternPolyOfVec {k r : ℕ}
    (t : Fin r → Fin (ternMonoms k).card → ℤ)
    (hli : LinearIndependent ℚ (fun i j => (t i j : ℚ))) :
    LinearIndependent ℚ (fun i : Fin r => (ternPolyOfVec k (t i)).map (Int.castRingHom ℚ)) := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc
  apply hli c
  ext j
  have hcoeff := congrArg (fun P : MvPolynomial (Fin 3) ℚ => P.coeff (ternMonomEquiv k j).1) hc
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [MvPolynomial.coeff_sum] at hcoeff
  simpa [MvPolynomial.coeff_smul, MvPolynomial.coeff_map, coeff_ternPolyOfVec_of_idx] using hcoeff

/-! ### 2. Effective Integer Basis of an Adjoint Linear System (Lemma 4, Step 2) -/

/-- **Effective Adjoint Linear System Basis (Lemma 4, Step 2)**:
Given an `M × (ternMonoms k).card` integer matrix `A` with entries bounded by `H_A`, if its
`ℚ`-kernel admits `r` linearly independent rational vectors, then there exist `r`
`ℚ`-linearly independent homogeneous degree-`k` integer ternary forms `P : Fin r → IntTernPoly`
such that:
1. Each `P i` is homogeneous of degree `k`;
2. Each coefficient vector `vecOfTernPoly k (P i)` lies in the integer kernel of `A`;
3. `maxCoeff3 (P i) ≤ N_k! * (max 1 H_A) ^ N_k`, where `N_k = (ternMonoms k).card ≤ (k + 1) ^ 2`. -/
theorem effective_adjoint_basis {M k r : ℕ}
    (A : Matrix (Fin M) (Fin (ternMonoms k).card) ℤ) (H_A : ℕ)
    (hA : ∀ i j, (A i j).natAbs ≤ H_A)
    (hker : ∃ v : Fin r → Fin (ternMonoms k).card → ℚ,
      LinearIndependent ℚ v ∧ ∀ i : Fin r, A.map (Int.castRingHom ℚ) *ᵥ v i = 0) :
    let N_k : ℕ := (ternMonoms k).card
    let H_P : ℕ := N_k.factorial * (max 1 H_A) ^ N_k
    ∃ P : Fin r → IntTernPoly,
      LinearIndependent ℚ (fun i : Fin r => (P i).map (Int.castRingHom ℚ)) ∧
      (∀ i : Fin r, (P i).IsHomogeneous k) ∧
      (∀ i : Fin r, A *ᵥ vecOfTernPoly k (P i) = 0) ∧
      (∀ i : Fin r, maxCoeff3 (P i) ≤ H_P) := by
  obtain ⟨t, ht_li, ht_ker, ht_bound⟩ := cramer_int_kernel_basis A H_A hA hker
  refine ⟨fun i => ternPolyOfVec k (t i),
    linearIndependent_ternPolyOfVec t ht_li,
    fun i => isHomogeneous_ternPolyOfVec k (t i),
    fun i => by rw [vecOfTernPoly_ternPolyOfVec]; exact ht_ker i,
    fun i => maxCoeff3_ternPolyOfVec_le k (t i) _ (ht_bound i)⟩

/-- Polynomial bit-size bound for the adjoint basis height `H_P = N_k! * (max 1 H_A) ^ N_k`. -/
theorem size_le_of_adjoint_basis_bound (k H_A : ℕ) :
    let N_k : ℕ := (ternMonoms k).card
    let H_P : ℕ := N_k.factorial * (max 1 H_A) ^ N_k
    H_P.size ≤ N_k * (N_k.size + (max 1 H_A).size + 2) + 2 :=
  size_le_of_birational_inverse_bound (ternMonoms k).card H_A

/-! ### 3. Effective Integer Pseudo-Remainder Reduction for Algebraic Constraints -/

/-- **Effective Integer Power Reduction Modulo `f ∈ ℤ[X]`**:
Let `f ∈ ℤ[X]` have degree `D = f.natDegree ≥ 1`, leading coefficient `lc = f.leadingCoeff`,
and coefficient height `≤ H_f`. Then for every `j : ℕ`, there exist integer polynomials
`q, r ∈ ℤ[X]` such that:
1. `C (lc ^ j) * X ^ j = q * f + r`,
2. `r` has degree `< D` (i.e., `∀ i ≥ D, r.coeff i = 0`),
3. Every coefficient of `r` satisfies `|(r.coeff i)| ≤ (2 * max 1 H_f) ^ j`.

In particular, evaluating at any root `α` of `f` expresses `lc ^ j * α ^ j` as an integer
linear combination of `1, α, ..., α ^ (D - 1)` with coefficients bounded by `(2 * max 1 H_f) ^ j`. -/
theorem pseudoRem_pow_bound (f : ℤ[X]) (H_f : ℕ)
    (hD : 1 ≤ f.natDegree)
    (hHf : ∀ i, (f.coeff i).natAbs ≤ H_f) (j : ℕ) :
    ∃ q r : ℤ[X],
      Polynomial.C (f.leadingCoeff ^ j) * Polynomial.X ^ j = q * f + r ∧
      (∀ i, f.natDegree ≤ i → r.coeff i = 0) ∧
      (∀ i, (r.coeff i).natAbs ≤ (2 * max 1 H_f) ^ j) := by
  set D : ℕ := f.natDegree
  set lc : ℤ := f.leadingCoeff
  set B : ℕ := 2 * max 1 H_f
  have hlc_le : lc.natAbs ≤ max 1 H_f := by
    have h1 : lc = f.coeff D := rfl
    rw [h1]
    exact le_trans (hHf D) (le_max_right 1 H_f)
  induction j with
  | zero =>
    refine ⟨0, 1, by simp, ?_, ?_⟩
    · intro i hi
      rw [Polynomial.coeff_one]
      have hi0 : i ≠ 0 := by omega
      simp [hi0]
    · intro i
      rw [Polynomial.coeff_one]
      split_ifs <;> simp
  | succ j ih =>
    rcases ih with ⟨q, r, heq, hdeg, hbound⟩
    let c : ℤ := r.coeff (D - 1)
    let q' : ℤ[X] := Polynomial.C lc * Polynomial.X * q + Polynomial.C c
    let r' : ℤ[X] := Polynomial.C lc * (Polynomial.X * r) - Polynomial.C c * f
    refine ⟨q', r', ?_, ?_, ?_⟩
    · -- Algebraic identity: `C (lc ^ (j + 1)) * X ^ (j + 1) = q' * f + r'`.
      have hpow : Polynomial.C (lc ^ (j + 1)) * Polynomial.X ^ (j + 1) =
          (Polynomial.C lc * Polynomial.X) * (Polynomial.C (lc ^ j) * Polynomial.X ^ j) := by
        rw [pow_succ, pow_succ, map_mul]
        ring
      rw [hpow, heq]
      dsimp only [q', r']
      ring
    · -- Degree bound: `∀ i ≥ D, r'.coeff i = 0`.
      intro i hi
      dsimp only [r']
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
      have hi_pos : 0 < i := by omega
      have hXr : (Polynomial.X * r).coeff i = r.coeff (i - 1) := by
        cases i with
        | zero => omega
        | succ i' =>
          simp [Polynomial.coeff_X_mul]
      rw [hXr]
      by_cases hiD : i = D
      · subst hiD
        have hflc : f.coeff D = lc := rfl
        rw [hflc]
        dsimp only [c]
        ring
      · have hgt : D < i := by omega
        have hri : r.coeff (i - 1) = 0 := hdeg (i - 1) (by omega)
        have hfi : f.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
        rw [hri, hfi]
        ring
    · -- Coefficient height bound: `|(r'.coeff i)| ≤ B ^ (j + 1)`.
      intro i
      dsimp only [r']
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
      have hterm1 : (lc * (Polynomial.X * r).coeff i).natAbs ≤ max 1 H_f * B ^ j := by
        rw [Int.natAbs_mul]
        have hXr_le : ((Polynomial.X * r).coeff i).natAbs ≤ B ^ j := by
          cases i with
          | zero => simp
          | succ i' =>
            simp only [Polynomial.coeff_X_mul]
            exact hbound i'
        exact Nat.mul_le_mul hlc_le hXr_le
      have hterm2 : (c * f.coeff i).natAbs ≤ B ^ j * max 1 H_f := by
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (hbound (D - 1)) (le_trans (hHf i) (le_max_right 1 H_f))
      have htri : (lc * (Polynomial.X * r).coeff i - c * f.coeff i).natAbs ≤
          (lc * (Polynomial.X * r).coeff i).natAbs + (c * f.coeff i).natAbs :=
        Int.natAbs_sub_le _ _
      calc
        (lc * (Polynomial.X * r).coeff i - c * f.coeff i).natAbs
          ≤ (lc * (Polynomial.X * r).coeff i).natAbs + (c * f.coeff i).natAbs := htri
        _ ≤ max 1 H_f * B ^ j + B ^ j * max 1 H_f := Nat.add_le_add hterm1 hterm2
        _ = B ^ j * (2 * max 1 H_f) := by ring
        _ = B ^ (j + 1) := by rw [pow_succ]

/-- **Effective Integer Polynomial Reduction Modulo `f ∈ ℤ[X]`**:
For any `g ∈ ℤ[X]` of degree `≤ m` and coefficient height `≤ H_g`, and any `f ∈ ℤ[X]` of
degree `D = f.natDegree ≥ 1` and height `≤ H_f`, there exist `q, r ∈ ℤ[X]` such that:
1. `C (f.leadingCoeff ^ m) * g = q * f + r`,
2. `∀ i ≥ f.natDegree, r.coeff i = 0`,
3. `∀ i, (r.coeff i).natAbs ≤ (m + 1) * H_g * (2 * max 1 H_f) ^ m`. -/
theorem pseudoRem_poly_bound (f g : ℤ[X]) (m H_f H_g : ℕ)
    (hD : 1 ≤ f.natDegree) (hHf : ∀ i, (f.coeff i).natAbs ≤ H_f)
    (hdeg_g : g.natDegree ≤ m) (hHg : ∀ i, (g.coeff i).natAbs ≤ H_g) :
    ∃ q r : ℤ[X],
      Polynomial.C (f.leadingCoeff ^ m) * g = q * f + r ∧
      (∀ i, f.natDegree ≤ i → r.coeff i = 0) ∧
      (∀ i, (r.coeff i).natAbs ≤ (m + 1) * H_g * (2 * max 1 H_f) ^ m) := by
  classical
  set lc : ℤ := f.leadingCoeff
  set B : ℕ := 2 * max 1 H_f
  have hB_pos : 1 ≤ B := by
    have := le_max_left 1 H_f
    omega
  have hlc_le : lc.natAbs ≤ B := by
    have h1 : lc = f.coeff f.natDegree := rfl
    rw [h1]
    have h2 := le_trans (hHf f.natDegree) (le_max_right 1 H_f)
    omega
  -- Choose a pseudo-remainder pair `(qj j, rj j)` for each `j : ℕ`.
  let qj : ℕ → ℤ[X] := fun j => Classical.choose (pseudoRem_pow_bound f H_f hD hHf j)
  let rj : ℕ → ℤ[X] := fun j =>
    Classical.choose (Classical.choose_spec (pseudoRem_pow_bound f H_f hD hHf j))
  have hspec : ∀ j : ℕ,
      Polynomial.C (lc ^ j) * Polynomial.X ^ j = qj j * f + rj j ∧
      (∀ i, f.natDegree ≤ i → (rj j).coeff i = 0) ∧
      (∀ i, ((rj j).coeff i).natAbs ≤ B ^ j) := fun j =>
    Classical.choose_spec (Classical.choose_spec (pseudoRem_pow_bound f H_f hD hHf j))
  let q : ℤ[X] := ∑ j ∈ Finset.range (m + 1),
    Polynomial.C (g.coeff j * lc ^ (m - j)) * qj j
  let r : ℤ[X] := ∑ j ∈ Finset.range (m + 1),
    Polynomial.C (g.coeff j * lc ^ (m - j)) * rj j
  refine ⟨q, r, ?_, ?_, ?_⟩
  · -- `C (lc ^ m) * g = q * f + r`.
    have hg_sum : g = ∑ j ∈ Finset.range (m + 1), Polynomial.C (g.coeff j) * Polynomial.X ^ j := by
      conv_lhs => rw [Polynomial.as_sum_range' g (m + 1) (Nat.lt_succ_of_le hdeg_g)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
    conv_lhs => rw [hg_sum]
    rw [Finset.mul_sum]
    dsimp only [q, r]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : lc ^ m = lc ^ (m - j) * lc ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjm]
    have h1 := (hspec j).1
    calc
      Polynomial.C (lc ^ m) * (Polynomial.C (g.coeff j) * Polynomial.X ^ j)
        = Polynomial.C (g.coeff j * lc ^ (m - j)) * (Polynomial.C (lc ^ j) * Polynomial.X ^ j) := by
          rw [hpow, map_mul, map_mul]
          ring
      _ = Polynomial.C (g.coeff j * lc ^ (m - j)) * (qj j * f + rj j) := by rw [h1]
      _ = Polynomial.C (g.coeff j * lc ^ (m - j)) * qj j * f +
          Polynomial.C (g.coeff j * lc ^ (m - j)) * rj j := by ring
  · -- Degree bound: `∀ i ≥ f.natDegree, r.coeff i = 0`.
    intro i hi
    dsimp only [r]
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Polynomial.coeff_C_mul, (hspec j).2.1 i hi, mul_zero]
  · -- Height bound: `|(r.coeff i)| ≤ (m + 1) * H_g * B ^ m`.
    intro i
    dsimp only [r]
    rw [Polynomial.finsetSum_coeff]
    have hsum_le : (∑ j ∈ Finset.range (m + 1),
        (Polynomial.C (g.coeff j * lc ^ (m - j)) * rj j).coeff i).natAbs ≤
        ∑ j ∈ Finset.range (m + 1),
          ((Polynomial.C (g.coeff j * lc ^ (m - j)) * rj j).coeff i).natAbs := by
      have hgen : ∀ (s : Finset ℕ) (u : ℕ → ℤ),
          (∑ j ∈ s, u j).natAbs ≤ ∑ j ∈ s, (u j).natAbs := by
        intro s u
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
      exact hgen _ _
    refine le_trans hsum_le ?_
    have hterm : ∀ j ∈ Finset.range (m + 1),
        ((Polynomial.C (g.coeff j * lc ^ (m - j)) * rj j).coeff i).natAbs ≤ H_g * B ^ m := by
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Polynomial.coeff_C_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
      have hpow_le : lc.natAbs ^ (m - j) * ((rj j).coeff i).natAbs ≤ B ^ m := by
        calc
          lc.natAbs ^ (m - j) * ((rj j).coeff i).natAbs
            ≤ B ^ (m - j) * B ^ j :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hlc_le (m - j)) ((hspec j).2.2 i)
          _ = B ^ (m - j + j) := (pow_add B (m - j) j).symm
          _ = B ^ m := by rw [Nat.sub_add_cancel hjm]
      calc
        (g.coeff j).natAbs * lc.natAbs ^ (m - j) * ((rj j).coeff i).natAbs
          = (g.coeff j).natAbs * (lc.natAbs ^ (m - j) * ((rj j).coeff i).natAbs) := by ring
        _ ≤ H_g * B ^ m := Nat.mul_le_mul (hHg j) hpow_le
    calc
      ∑ j ∈ Finset.range (m + 1),
          ((Polynomial.C (g.coeff j * lc ^ (m - j)) * rj j).coeff i).natAbs
        ≤ ∑ _j ∈ Finset.range (m + 1), (H_g * B ^ m) := Finset.sum_le_sum hterm
      _ = (m + 1) * (H_g * B ^ m) := by simp
      _ = (m + 1) * H_g * B ^ m := by ring

/-! ### 4. Combined adjoint and conic construction -/

/-- **Combined Lemma 4 adjoint and conic construction**:
Starting from:
- a nonzero homogeneous degree-`d` integer curve `F` (`maxCoeff3 F ≤ HF`, homogenization of `g`),
- an integer adjoint linear system matrix `A_adj : Matrix (Fin M_adj) (Fin (ternMonoms k).card) ℤ`
  with entries bounded by `H_adj` whose `ℚ`-kernel has dimension `≥ 3`,
- the geometric existence of a base point, rational conic implicitization, and rational degree-`m`
  birational inverse for any 3 linearly independent integer forms in `ker A_adj`,
unconditionally constructs:
1. Three `ℚ`-linearly independent degree-`k` integer adjoint forms `(P₀, P₁, P₂)` in `ker A_adj`
   with explicit height `≤ H_P = N_k! * (max 1 H_adj) ^ N_k` and polynomial bit-size bound;
2. An explicit nonzero integer ternary conic `Q` (`maxCoeff ≤ H_Q`), an explicit degree-`m`
   integer birational inverse `(ψ₀, ψ₁, ψ₂)` (`maxCoeff3 ≤ H_ψ`), and a Cassels small zero `p` on
   `Q = 0`;
3. Pulled-back homogeneous degree-`2 * m` binary forms `(A, B, C)` on `g = 0` with explicit
   polynomial bit-size bounds purely in terms of `(d, k, m, HF.size, H_adj.size)`. -/
theorem effective_step2_to_step4_pipeline
    (g : IntBivPoly) (F : IntTernPoly) (d k m M_adj HF H_adj : ℕ)
    (hF_ne : F ≠ 0) (hF_hom : F.IsHomogeneous d) (hHF : maxCoeff3 F ≤ HF)
    (hFg : ∀ x y : ℤ, evalInt3 F x y 1 = evalInt g x y)
    (hdeg_Q : d ≤ 2 * k) (hdeg_inv : d ≤ k * m + 1)
    (A_adj : Matrix (Fin M_adj) (Fin (ternMonoms k).card) ℤ)
    (hA_adj : ∀ i j, (A_adj i j).natAbs ≤ H_adj)
    (hker_adj : ∃ v : Fin 3 → Fin (ternMonoms k).card → ℚ,
      LinearIndependent ℚ v ∧ ∀ i : Fin 3, A_adj.map (Int.castRingHom ℚ) *ᵥ v i = 0)
    (hgeom : ∀ P : Fin 3 → IntTernPoly,
      LinearIndependent ℚ (fun i : Fin 3 => (P i).map (Int.castRingHom ℚ)) →
      (∀ i : Fin 3, (P i).IsHomogeneous k) →
      (∀ i : Fin 3, A_adj *ᵥ vecOfTernPoly k (P i) = 0) →
      ∃ (x₀ y₀ z₀ : ℤ) (q₀ : Fin 3 → ℚ),
        evalInt3 F x₀ y₀ z₀ = 0 ∧
        (evalInt3 (P 0) x₀ y₀ z₀, evalInt3 (P 1) x₀ y₀ z₀, evalInt3 (P 2) x₀ y₀ z₀) ≠ (0, 0, 0) ∧
        (∃ (q : Fin 6 → ℚ) (RQ : MvPolynomial (Fin 3) ℚ),
          q ≠ 0 ∧ RQ.IsHomogeneous (2 * k - d) ∧
          let fQ : IntTernPoly →+* MvPolynomial (Fin 3) ℚ := MvPolynomial.map (Int.castRingHom ℚ)
          MvPolynomial.C (q 0) * (fQ (P 0) * fQ (P 0)) +
          MvPolynomial.C (q 1) * (fQ (P 0) * fQ (P 1)) +
          MvPolynomial.C (q 2) * (fQ (P 1) * fQ (P 1)) +
          MvPolynomial.C (q 3) * (fQ (P 0) * fQ (P 2)) +
          MvPolynomial.C (q 4) * (fQ (P 1) * fQ (P 2)) +
          MvPolynomial.C (q 5) * (fQ (P 2) * fQ (P 2)) = fQ F * RQ) ∧
        (∃ (ψ₀Q ψ₁Q ψ₂Q R₀Q R₁Q : MvPolynomial (Fin 3) ℚ),
          ψ₀Q.IsHomogeneous m ∧ ψ₁Q.IsHomogeneous m ∧ ψ₂Q.IsHomogeneous m ∧
          R₀Q.IsHomogeneous (k * m + 1 - d) ∧ R₁Q.IsHomogeneous (k * m + 1 - d) ∧
          MvPolynomial.eval q₀ ψ₂Q ≠ 0 ∧
          MvPolynomial.aeval ![((P 0).map (Int.castRingHom ℚ)), ((P 1).map (Int.castRingHom ℚ)),
              ((P 2).map (Int.castRingHom ℚ))] ψ₀Q * MvPolynomial.X 2 -
            MvPolynomial.aeval ![((P 0).map (Int.castRingHom ℚ)), ((P 1).map (Int.castRingHom ℚ)),
              ((P 2).map (Int.castRingHom ℚ))] ψ₂Q * MvPolynomial.X 0 =
            F.map (Int.castRingHom ℚ) * R₀Q ∧
          MvPolynomial.aeval ![((P 0).map (Int.castRingHom ℚ)), ((P 1).map (Int.castRingHom ℚ)),
              ((P 2).map (Int.castRingHom ℚ))] ψ₁Q * MvPolynomial.X 2 -
            MvPolynomial.aeval ![((P 0).map (Int.castRingHom ℚ)), ((P 1).map (Int.castRingHom ℚ)),
              ((P 2).map (Int.castRingHom ℚ))] ψ₂Q * MvPolynomial.X 1 =
            F.map (Int.castRingHom ℚ) * R₁Q)) :
    let N_k : ℕ := (ternMonoms k).card
    let H_P : ℕ := N_k.factorial * (max 1 H_adj) ^ N_k
    let N_Q : ℕ := 6 + (2 * k - d + 1) ^ 2
    let H_Q : ℕ := (N_Q * max 1 (max HF ((k + 1) ^ 2 * H_P ^ 2))) ^ (N_Q - 1)
    let N_ψ : ℕ := 3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card
    let H_mat_ψ : ℕ := max (((k + 1) ^ 2 * H_P) ^ m) HF
    let H_ψ : ℕ := N_ψ.factorial * (max 1 H_mat_ψ) ^ N_ψ
    ∃ (P : Fin 3 → IntTernPoly) (a b c d' e f : ℤ) (ψ₀ ψ₁ ψ₂ : IntTernPoly) (p : ℤ × ℤ × ℤ),
      LinearIndependent ℚ (fun i : Fin 3 => (P i).map (Int.castRingHom ℚ)) ∧
      (∀ i : Fin 3, (P i).IsHomogeneous k) ∧
      (∀ i : Fin 3, A_adj *ᵥ vecOfTernPoly k (P i) = 0) ∧
      (∀ i : Fin 3, maxCoeff3 (P i) ≤ H_P) ∧
      H_P.size ≤ N_k * (N_k.size + (max 1 H_adj).size + 2) + 2 ∧
      (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d' ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) ∧
      H_Q.size ≤ N_Q * (N_Q.size + max HF.size (2 * H_P.size + 2 * k + 6) + 3) + 1 ∧
      ψ₀.IsHomogeneous m ∧ ψ₁.IsHomogeneous m ∧ ψ₂.IsHomogeneous m ∧
      H_ψ.size ≤ N_ψ * (N_ψ.size + (max 1 H_mat_ψ).size + 2) + 2 ∧
      p ≠ (0, 0, 0) ∧
      ternaryQuad a b c d' e f p = 0 ∧
      tripleSup p ≤ (5 * H_Q + 1) ^ 2 ∧
      ((∀ x y z : ℤ, ternaryQuad a b c d' e f (x, y, z) = 0 →
          evalInt3 F (evalInt3 ψ₀ x y z) (evalInt3 ψ₁ x y z) (evalInt3 ψ₂ x y z) = 0) →
        let (w₁, w₂) := conicDirectionBasis p
        let (U, V, Wp) := conicProjectPoly a b c d' e f p w₁ w₂
        let A := pullback3 ψ₀ U V Wp
        let B := pullback3 ψ₁ U V Wp
        let C := pullback3 ψ₂ U V Wp
        A.IsHomogeneous (2 * m) ∧ B.IsHomogeneous (2 * m) ∧ C.IsHomogeneous (2 * m) ∧
        (∀ u v : ℤ, evalInt C u v ≠ 0 → evalInt C u v ∣ evalInt A u v →
          evalInt C u v ∣ evalInt B u v →
          evalInt g (evalInt A u v / evalInt C u v) (evalInt B u v / evalInt C u v) = 0) ∧
        (maxCoeff2 A).size ≤ H_ψ.size + m * (3 * H_Q.size + 20) + 3 * m + 5 ∧
        (maxCoeff2 B).size ≤ H_ψ.size + m * (3 * H_Q.size + 20) + 3 * m + 5 ∧
        (maxCoeff2 C).size ≤ H_ψ.size + m * (3 * H_Q.size + 20) + 3 * m + 5) := by
  -- Step 2: Effective adjoint linear system basis (`r = 3`).
  obtain ⟨P, hP_li, hP_hom, hP_ker, hP_H⟩ :=
    effective_adjoint_basis A_adj H_adj hA_adj hker_adj
  have hHP_sz := size_le_of_adjoint_basis_bound k H_adj
  -- Geometric existence hypotheses for the chosen basis `(P 0, P 1, P 2)`.
  obtain ⟨x₀, y₀, z₀, q₀, hF_pt, hP_pt, hrat_Q, hrat_inv⟩ :=
    hgeom P hP_li hP_hom hP_ker
  -- Apply `effective_step3_to_step4_pipeline`.
  obtain ⟨a, b, c, d', e, f, ψ₀, ψ₁, ψ₂, p,
      hQ_ne, _hQ_van, _ha, _hb, _hc, _hd', _he, _hf, hHQ_sz,
      hψ₀, hψ₁, hψ₂, _hψ₂_q₀, _hpt_rec, _hψ₀H, _hψ₁H, _hψ₂H, hHψ_sz,
      hp_ne, hp_zero, hp_sup, hpull⟩ :=
    effective_step3_to_step4_pipeline g F (P 0) (P 1) (P 2) d k m HF
      ((ternMonoms k).card.factorial * (max 1 H_adj) ^ (ternMonoms k).card)
      hF_ne hF_hom hHF hFg (hP_hom 0) (hP_hom 1) (hP_hom 2)
      (hP_H 0) (hP_H 1) (hP_H 2) hdeg_Q hdeg_inv x₀ y₀ z₀ hF_pt hP_pt
      hrat_Q q₀ hrat_inv
  exact ⟨P, a, b, c, d', e, f, ψ₀, ψ₁, ψ₂, p,
    hP_li, hP_hom, hP_ker, hP_H, hHP_sz,
    hQ_ne, hHQ_sz, hψ₀, hψ₁, hψ₂, hHψ_sz,
    hp_ne, hp_zero, hp_sup, hpull⟩

end Smale5
