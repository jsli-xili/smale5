/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Parametrization.ExactParamDegree
import Smale5.Geometry.AdjointDivisorToParam

/-! # Conductor and base point conditions

The conductor divisor and the base point conditions give the matrix used to construct
the canonical parametrization.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Smale5

open MvPolynomial Polynomial Matrix

private abbrev QbarB := AlgebraicNumbers
private abbrev QbarFunB := RatFunc AlgebraicNumbers

/-! ### 1. Polynomial Root Divisibility and Coprime Conductor Product -/

/-- Evaluating `MvPolynomial.aeval ![A, B, C] F` at a point `r ∈ ℚ̄` equals evaluating `F` at
`![A.eval r, B.eval r, C.eval r]`. -/
theorem eval_aeval_tern (F : MvPolynomial (Fin 3) QbarB) (A B C : Polynomial QbarB) (r : QbarB) :
    (MvPolynomial.aeval ![A, B, C] F).eval r =
      MvPolynomial.eval ![A.eval r, B.eval r, C.eval r] F := by
  let lhs : MvPolynomial (Fin 3) QbarB →+* QbarB :=
    (Polynomial.evalRingHom r).comp (MvPolynomial.aeval ![A, B, C]).toRingHom
  let rhs : MvPolynomial (Fin 3) QbarB →+* QbarB :=
    MvPolynomial.eval ![A.eval r, B.eval r, C.eval r]
  change lhs F = rhs F
  have hEq : lhs = rhs := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [lhs, rhs]
    · intro i; fin_cases i <;> simp [lhs, rhs]
  exact RingHom.congr_fun hEq F

/-- If `P ∈ ℤ[X, Y, Z]` vanishes at `(A(r), B(r), C(r))`, then `(X - C r)` divides
`P(A, B, C)` in `ℚ̄[X]`. -/
theorem X_sub_C_dvd_aeval_of_eval_eq_zero
    (P : IntTernPoly) (A B C : Polynomial QbarB) (r : QbarB)
    (heval : MvPolynomial.eval ![A.eval r, B.eval r, C.eval r] (P.map (Int.castRingHom QbarB)) = 0) :
    Polynomial.X - Polynomial.C r ∣
      MvPolynomial.aeval ![A, B, C] (P.map (Int.castRingHom QbarB)) := by
  rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, eval_aeval_tern]
  exact heval

/-- Scaling property for homogeneous ternary polynomials over `ℚ̄`. -/
lemma eval_tern_scale {k : ℕ} (F : MvPolynomial (Fin 3) QbarB) (hF : F.IsHomogeneous k)
    (lam x y z : QbarB) :
    MvPolynomial.eval ![lam * x, lam * y, lam * z] F = lam ^ k * MvPolynomial.eval ![x, y, z] F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdeg : e 0 + e 1 + e 2 = k := by
    have h := hF (MvPolynomial.mem_support_iff.mp he)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at h
    simpa using h
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp),
    Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_pow]
  rw [← hdeg, pow_add, pow_add]
  ring

/-- If `P ∈ ℤ[X, Y, Z]` is homogeneous of degree `k`, `C(r) ≠ 0`, and `P` vanishes at the affine
point `(A(r) / C(r), B(r) / C(r), 1)`, then `(X - C r)` divides `P(A, B, C)` in `ℚ̄[X]`. -/
theorem X_sub_C_dvd_aeval_of_affine_eval_eq_zero
    {k : ℕ} (P : IntTernPoly) (hP : P.IsHomogeneous k)
    (A B C : Polynomial QbarB) (r : QbarB) (hCr : C.eval r ≠ 0)
    (heval : MvPolynomial.eval ![A.eval r / C.eval r, B.eval r / C.eval r, 1]
      (P.map (Int.castRingHom QbarB)) = 0) :
    Polynomial.X - Polynomial.C r ∣
      MvPolynomial.aeval ![A, B, C] (P.map (Int.castRingHom QbarB)) := by
  apply X_sub_C_dvd_aeval_of_eval_eq_zero
  have hvec : ![A.eval r, B.eval r, C.eval r] =
      ![C.eval r * (A.eval r / C.eval r), C.eval r * (B.eval r / C.eval r), C.eval r * 1] := by
    ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hCr]
  rw [hvec, eval_tern_scale _ (hP.map (Int.castRingHom QbarB)), heval, mul_zero]

/-- If `D.eval r ≠ 0` in `ℚ̄`, then `D` and `X - C r` are coprime in `ℚ̄[X]`. -/
theorem isCoprime_of_eval_ne_zero (D : Polynomial QbarB) (r : QbarB) (hDr : D.eval r ≠ 0) :
    IsCoprime D (Polynomial.X - Polynomial.C r) := by
  have hirr : Irreducible (Polynomial.X - Polynomial.C r) := Polynomial.irreducible_X_sub_C r
  have hndvd : ¬ (Polynomial.X - Polynomial.C r ∣ D) := by
    intro hdvd
    exact hDr (Polynomial.dvd_iff_isRoot.mp hdvd)
  exact (hirr.coprime_iff_not_dvd.mpr hndvd).symm

/-- For any finite set `S ⊆ ℚ̄`, if `(X - C r) ∣ Q` for every `r ∈ S`, then
`∏ r ∈ S, (X - C r) ∣ Q`. -/
theorem prod_X_sub_C_dvd_of_forall_dvd (S : Finset QbarB) (Q : Polynomial QbarB)
    (hdvd : ∀ r ∈ S, Polynomial.X - Polynomial.C r ∣ Q) :
    (∏ r ∈ S, (Polynomial.X - Polynomial.C r)) ∣ Q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_dvd : Polynomial.X - Polynomial.C a ∣ Q := hdvd a (Finset.mem_insert_self a s)
    have hs_dvd : (∏ r ∈ s, (Polynomial.X - Polynomial.C r)) ∣ Q :=
      ih (fun r hr => hdvd r (Finset.mem_insert_of_mem hr))
    have hcop : IsCoprime (Polynomial.X - Polynomial.C a)
        (∏ r ∈ s, (Polynomial.X - Polynomial.C r)) := by
      apply IsCoprime.prod_right
      intro r hr
      have hne : a ≠ r := fun h => ha (h ▸ hr)
      have heval : (Polynomial.X - Polynomial.C r).eval a ≠ 0 := by
        simp [sub_ne_zero.mpr hne]
      exact (isCoprime_of_eval_ne_zero _ _ heval).symm
    exact hcop.mul_dvd ha_dvd hs_dvd

/-- The nodal product `∏ r ∈ S, (X - C r)` is monic, hence nonzero, with `natDegree = S.card`. -/
theorem prod_X_sub_C_monic (S : Finset QbarB) :
    (∏ r ∈ S, (Polynomial.X - Polynomial.C r)).Monic :=
  Polynomial.monic_prod_of_monic S _ (fun r _ => Polynomial.monic_X_sub_C r)

theorem prod_X_sub_C_ne_zero (S : Finset QbarB) :
    (∏ r ∈ S, (Polynomial.X - Polynomial.C r)) ≠ 0 :=
  (prod_X_sub_C_monic S).ne_zero

theorem natDegree_prod_X_sub_C (S : Finset QbarB) :
    (∏ r ∈ S, (Polynomial.X - Polynomial.C r)).natDegree = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) (prod_X_sub_C_ne_zero s),
      Polynomial.natDegree_X_sub_C, ih, add_comm]

theorem eval_prod_X_sub_C_ne_zero {S : Finset QbarB} {t₀ : QbarB} (ht₀ : t₀ ∉ S) :
    (∏ r ∈ S, (Polynomial.X - Polynomial.C r)).eval t₀ ≠ 0 := by
  rw [Polynomial.eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro r hr
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.mpr (fun h => ht₀ (h ▸ hr))

/-- **Coprime Conductor-Times-Basepoints Divisibility**:
If `D_adj ∣ Q`, `D_adj.eval r ≠ 0` for all `r ∈ S`, and `(X - C r) ∣ Q` for all `r ∈ S`, then
`D_adj * (∏ r ∈ S, (X - C r)) ∣ Q`. -/
theorem mul_prod_X_sub_C_dvd_of_conductor_and_roots
    (D_adj Q : Polynomial QbarB) (S : Finset QbarB)
    (hD_dvd : D_adj ∣ Q)
    (hD_avoid : ∀ r ∈ S, D_adj.eval r ≠ 0)
    (hS_dvd : ∀ r ∈ S, Polynomial.X - Polynomial.C r ∣ Q) :
    D_adj * (∏ r ∈ S, (Polynomial.X - Polynomial.C r)) ∣ Q := by
  have hprod_dvd : (∏ r ∈ S, (Polynomial.X - Polynomial.C r)) ∣ Q :=
    prod_X_sub_C_dvd_of_forall_dvd S Q hS_dvd
  have hcop : IsCoprime D_adj (∏ r ∈ S, (Polynomial.X - Polynomial.C r)) := by
    apply IsCoprime.prod_right
    intro r hr
    exact isCoprime_of_eval_ne_zero D_adj r (hD_avoid r hr)
  exact hcop.mul_dvd hD_dvd hprod_dvd

/-! ### 2. Vertical Matrix Stacking and Kernel Dimension Counting -/

/-- Vertically stack two integer matrices `A₁ : Matrix (Fin M₁) (Fin N) ℤ` and
`A₂ : Matrix (Fin M₂) (Fin N) ℤ` into a single `(M₁ + M₂) × N` integer matrix. -/
def stackTwoMatrices {M₁ M₂ N : ℕ}
    (A₁ : Matrix (Fin M₁) (Fin N) ℤ) (A₂ : Matrix (Fin M₂) (Fin N) ℤ) :
    Matrix (Fin (M₁ + M₂)) (Fin N) ℤ :=
  Matrix.of fun i j => Fin.addCases (fun i₁ => A₁ i₁ j) (fun i₂ => A₂ i₂ j) i

theorem stackTwoMatrices_entry_bound {M₁ M₂ N H₁ H₂ : ℕ}
    (A₁ : Matrix (Fin M₁) (Fin N) ℤ) (A₂ : Matrix (Fin M₂) (Fin N) ℤ)
    (h₁ : ∀ i j, (A₁ i j).natAbs ≤ H₁) (h₂ : ∀ i j, (A₂ i j).natAbs ≤ H₂) :
    ∀ i j, (stackTwoMatrices A₁ A₂ i j).natAbs ≤ max H₁ H₂ := by
  intro i j
  unfold stackTwoMatrices
  simp only [Matrix.of_apply]
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
  · simp only [Fin.addCases_left]
    exact le_trans (h₁ i₁ j) (le_max_left H₁ H₂)
  · simp only [Fin.addCases_right]
    exact le_trans (h₂ i₂ j) (le_max_right H₁ H₂)

theorem stackTwoMatrices_mulVec_eq_zero_iff {M₁ M₂ N : ℕ}
    (A₁ : Matrix (Fin M₁) (Fin N) ℤ) (A₂ : Matrix (Fin M₂) (Fin N) ℤ)
    (v : Fin N → ℤ) :
    stackTwoMatrices A₁ A₂ *ᵥ v = 0 ↔ A₁ *ᵥ v = 0 ∧ A₂ *ᵥ v = 0 := by
  constructor
  · intro h
    constructor
    · ext i₁
      have hi := congrFun h (Fin.castAdd M₂ i₁)
      simpa [stackTwoMatrices, Matrix.mulVec, dotProduct] using hi
    · ext i₂
      have hi := congrFun h (Fin.natAdd M₁ i₂)
      simpa [stackTwoMatrices, Matrix.mulVec, dotProduct] using hi
  · rintro ⟨h₁, h₂⟩
    ext i
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · have hi := congrFun h₁ i₁
      simpa [stackTwoMatrices, Matrix.mulVec, dotProduct] using hi
    · have hi := congrFun h₂ i₂
      simpa [stackTwoMatrices, Matrix.mulVec, dotProduct] using hi

theorem stackTwoMatrices_map_mulVec_eq_zero_iff {M₁ M₂ N : ℕ}
    (A₁ : Matrix (Fin M₁) (Fin N) ℤ) (A₂ : Matrix (Fin M₂) (Fin N) ℤ)
    (v : Fin N → ℚ) :
    (stackTwoMatrices A₁ A₂).map (Int.castRingHom ℚ) *ᵥ v = 0 ↔
      A₁.map (Int.castRingHom ℚ) *ᵥ v = 0 ∧ A₂.map (Int.castRingHom ℚ) *ᵥ v = 0 := by
  constructor
  · intro h
    constructor
    · ext i₁
      have hi := congrFun h (Fin.castAdd M₂ i₁)
      simpa [stackTwoMatrices, Matrix.mulVec, dotProduct] using hi
    · ext i₂
      have hi := congrFun h (Fin.natAdd M₁ i₂)
      simpa [stackTwoMatrices, Matrix.mulVec, dotProduct] using hi
  · rintro ⟨h₁, h₂⟩
    ext i
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · have hi := congrFun h₁ i₁
      simpa [stackTwoMatrices, Matrix.mulVec, dotProduct] using hi
    · have hi := congrFun h₂ i₂
      simpa [stackTwoMatrices, Matrix.mulVec, dotProduct] using hi

/-- Adding `M₂` linear rows to `A₁` drops the `ℚ`-kernel dimension by at most `M₂`. -/
theorem finrank_ker_stackTwoMatrices_ge {M₁ M₂ N : ℕ}
    (A₁ : Matrix (Fin M₁) (Fin N) ℤ) (A₂ : Matrix (Fin M₂) (Fin N) ℤ) :
    Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin (A₁.map (Int.castRingHom ℚ)))) ≤
      Module.finrank ℚ
        (LinearMap.ker (Matrix.mulVecLin ((stackTwoMatrices A₁ A₂).map (Int.castRingHom ℚ)))) +
        M₂ := by
  set K₁ := LinearMap.ker (Matrix.mulVecLin (A₁.map (Int.castRingHom ℚ)))
  set K_all := LinearMap.ker (Matrix.mulVecLin ((stackTwoMatrices A₁ A₂).map (Int.castRingHom ℚ)))
  let f : K₁ →ₗ[ℚ] (Fin M₂ → ℚ) :=
    (Matrix.mulVecLin (A₂.map (Int.castRingHom ℚ))).comp K₁.subtype
  have hrank := LinearMap.finrank_range_add_finrank_ker f
  have hrange_le : Module.finrank ℚ (LinearMap.range f) ≤ M₂ := by
    calc
      Module.finrank ℚ (LinearMap.range f)
        ≤ Module.finrank ℚ (Fin M₂ → ℚ) := Submodule.finrank_le _
      _ = M₂ := by simp
  have hker_le : Module.finrank ℚ (LinearMap.ker f) ≤ Module.finrank ℚ K_all := by
    let g : LinearMap.ker f →ₗ[ℚ] K_all :=
      { toFun := fun x => ⟨x.1.1, by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, stackTwoMatrices_map_mulVec_eq_zero_iff]
          refine ⟨?_, ?_⟩
          · exact x.1.2
          · exact x.2⟩
        map_add' := fun x y => rfl
        map_smul' := fun c x => rfl }
    have hg_inj : Function.Injective g := by
      intro x y hxy
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : K_all => z.1) hxy
    exact LinearMap.finrank_le_finrank_of_injective hg_inj
  omega

/-- Extract `k` linearly independent `ℚ`-kernel vectors from a matrix whose `ℚ`-kernel has
`finrank ≥ k`. -/
theorem exists_linIndep_kernel_of_finrank_ge {M N k : ℕ}
    (A : Matrix (Fin M) (Fin N) ℤ)
    (hdim : k ≤ Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin (A.map (Int.castRingHom ℚ))))) :
    ∃ v : Fin k → Fin N → ℚ,
      LinearIndependent ℚ v ∧ ∀ i : Fin k, A.map (Int.castRingHom ℚ) *ᵥ v i = 0 := by
  set K := LinearMap.ker (Matrix.mulVecLin (A.map (Int.castRingHom ℚ)))
  let b := Module.finBasis ℚ K
  let emb : Fin k ↪ Fin (Module.finrank ℚ K) :=
    ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 hdim⟩, fun i j hij => Fin.ext (Fin.mk.inj hij)⟩
  refine ⟨fun i => (b (emb i)).1, ?_, ?_⟩
  · have hli_K : LinearIndependent ℚ (fun i : Fin k => b (emb i)) :=
      b.linearIndependent.comp emb emb.injective
    exact hli_K.map' K.subtype K.ker_subtype
  · intro i
    exact (b (emb i)).2

/-- If `3 + M₂ ≤ finrank ℚ (ker A₁)`, then `stackTwoMatrices A₁ A₂` has a 3-dimensional
`ℚ`-kernel. -/
theorem exists_kernel_dim_three_of_stackTwoMatrices {M₁ M₂ N : ℕ}
    (A₁ : Matrix (Fin M₁) (Fin N) ℤ) (A₂ : Matrix (Fin M₂) (Fin N) ℤ)
    (hdim : 3 + M₂ ≤ Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin (A₁.map (Int.castRingHom ℚ))))) :
    ∃ v : Fin 3 → Fin N → ℚ,
      LinearIndependent ℚ v ∧
        ∀ i : Fin 3, (stackTwoMatrices A₁ A₂).map (Int.castRingHom ℚ) *ᵥ v i = 0 := by
  have hge := finrank_ker_stackTwoMatrices_ge A₁ A₂
  exact exists_linIndep_kernel_of_finrank_ge (stackTwoMatrices A₁ A₂) (by omega)

/-! ### 3. Rational-Point Evaluation Block -/

/-- Explicit integer matrix enforcing vanishing of homogeneous degree-`k` ternary forms at
`R` projective integer points `pts i = (u_i, v_i, w_i)`. -/
noncomputable def rationalPointEvalMatrix (k : ℕ) {R : ℕ} (pts : Fin R → ℤ × ℤ × ℤ) :
    Matrix (Fin R) (Fin (ternMonoms k).card) ℤ :=
  Matrix.of fun i j =>
    let e := (ternMonomEquiv k j).1
    (pts i).1 ^ e 0 * (pts i).2.1 ^ e 1 * (pts i).2.2 ^ e 2

theorem rationalPointEvalMatrix_entry_bound (k : ℕ) {R H_pt : ℕ} (pts : Fin R → ℤ × ℤ × ℤ)
    (hpts : ∀ i, (pts i).1.natAbs ≤ H_pt ∧ (pts i).2.1.natAbs ≤ H_pt ∧ (pts i).2.2.natAbs ≤ H_pt) :
    ∀ i j, (rationalPointEvalMatrix k pts i j).natAbs ≤ H_pt ^ k := by
  intro i j
  unfold rationalPointEvalMatrix
  simp only [Matrix.of_apply]
  set e := ternMonomEquiv k j
  have he_sum : e.1 0 + e.1 1 + e.1 2 = k := mem_ternMonoms_iff.mp e.2
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_pow]
  obtain ⟨h1, h2, h3⟩ := hpts i
  calc
    (pts i).1.natAbs ^ e.1 0 * (pts i).2.1.natAbs ^ e.1 1 * (pts i).2.2.natAbs ^ e.1 2
      ≤ H_pt ^ e.1 0 * H_pt ^ e.1 1 * H_pt ^ e.1 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) (Nat.pow_le_pow_left h2 _))
          (Nat.pow_le_pow_left h3 _)
    _ = H_pt ^ (e.1 0 + e.1 1 + e.1 2) := by rw [← pow_add, ← pow_add]
    _ = H_pt ^ k := by rw [he_sum]

theorem rationalPointEvalMatrix_mulVec_eq_zero_iff (k : ℕ) {R : ℕ} (pts : Fin R → ℤ × ℤ × ℤ)
    (P : IntTernPoly) (hP : P.IsHomogeneous k) :
    rationalPointEvalMatrix k pts *ᵥ vecOfTernPoly k P = 0 ↔
      ∀ i : Fin R, MvPolynomial.eval ![(pts i).1, (pts i).2.1, (pts i).2.2] P = 0 := by
  have heval : ∀ i : Fin R,
      (rationalPointEvalMatrix k pts *ᵥ vecOfTernPoly k P) i =
        MvPolynomial.eval ![(pts i).1, (pts i).2.1, (pts i).2.2] P := by
    intro i
    rw [Matrix.mulVec, dotProduct]
    have hsum_P : MvPolynomial.eval ![(pts i).1, (pts i).2.1, (pts i).2.2] P =
        ∑ e ∈ ternMonoms k, P.coeff e * ((pts i).1 ^ e 0 * (pts i).2.1 ^ e 1 * (pts i).2.2 ^ e 2) := by
      conv_lhs => rw [P.as_sum]
      rw [map_sum]
      have hsub : P.support ⊆ ternMonoms k := by
        intro e he
        rw [mem_ternMonoms_iff]
        have h := hP (MvPolynomial.mem_support_iff.mp he)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at h
        simpa using h
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun e _ => ?_
        rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
        simp
      · intro e _ hnot
        have h0 : P.coeff e = 0 := by
          by_contra hne; exact hnot (MvPolynomial.mem_support_iff.mpr hne)
        rw [h0, zero_mul]
    rw [hsum_P]
    rw [← Finset.sum_coe_sort (ternMonoms k)]
    rw [← Equiv.sum_comp (ternMonomEquiv k)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [rationalPointEvalMatrix, Matrix.of_apply, vecOfTernPoly]
    ring
  constructor
  · intro h i
    rw [← heval i, congrFun h i, Pi.zero_apply]
  · intro h
    ext i
    rw [heval i, h i, Pi.zero_apply]

/-- If `P` is in the kernel of `rationalPointEvalMatrix k pts` and `(A(r_i), B(r_i), C(r_i))`
is proportional to `(pts i)` (with `lam ≠ 0`), then `(X - C r_i) ∣ P(A, B, C)`. -/
theorem X_sub_C_dvd_of_rationalPointEvalMatrix_ker
    {k R : ℕ} (pts : Fin R → ℤ × ℤ × ℤ)
    (P : IntTernPoly) (hP : P.IsHomogeneous k)
    (hker : rationalPointEvalMatrix k pts *ᵥ vecOfTernPoly k P = 0)
    (A B C : Polynomial QbarB) (i : Fin R) (r lam : QbarB)
    (hA : A.eval r = lam * ((pts i).1 : QbarB))
    (hB : B.eval r = lam * ((pts i).2.1 : QbarB))
    (hC : C.eval r = lam * ((pts i).2.2 : QbarB)) :
    Polynomial.X - Polynomial.C r ∣
      MvPolynomial.aeval ![A, B, C] (P.map (Int.castRingHom QbarB)) := by
  have hzero_int : MvPolynomial.eval ![(pts i).1, (pts i).2.1, (pts i).2.2] P = 0 :=
    (rationalPointEvalMatrix_mulVec_eq_zero_iff k pts P hP).mp hker i
  have hzero_qbar : MvPolynomial.eval ![((pts i).1 : QbarB), ((pts i).2.1 : QbarB), ((pts i).2.2 : QbarB)]
      (P.map (Int.castRingHom QbarB)) = 0 := by
    have hmap : MvPolynomial.eval ![((pts i).1 : QbarB), ((pts i).2.1 : QbarB), ((pts i).2.2 : QbarB)]
        (P.map (Int.castRingHom QbarB)) =
        ((MvPolynomial.eval ![(pts i).1, (pts i).2.1, (pts i).2.2] P : ℤ) : QbarB) := by
      rw [MvPolynomial.eval_map]
      have hcomp : MvPolynomial.eval₂Hom (Int.castRingHom QbarB)
          ![((pts i).1 : QbarB), ((pts i).2.1 : QbarB), ((pts i).2.2 : QbarB)] =
          (Int.castRingHom QbarB).comp (MvPolynomial.eval ![(pts i).1, (pts i).2.1, (pts i).2.2]) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro j; fin_cases j <;> simp
      exact RingHom.congr_fun hcomp P
    rw [hmap, hzero_int, Int.cast_zero]
  apply X_sub_C_dvd_aeval_of_eval_eq_zero
  rw [hA, hB, hC, eval_tern_scale _ (hP.map (Int.castRingHom QbarB)), hzero_qbar, mul_zero]

/-! ### 4. Parametrization (`d ≥ 3`, `k = d - 1`): Conductor + Basepoints → `CanonicalParam g` -/

/-- **Parametrization (Conductor + General Basepoint Matrix → `CanonicalParam g`)**:
For any absolutely irreducible nonhyperbolic curve `g` of total degree `d ≥ 3` with
`1 ≤ deg_X(g)`, `1 ≤ deg_Y(g)`, and `maxCoeff2 g ≤ HF`, given:
- an exact-degree parametrization `(m, A, B, C, D_adj, t₀)` (e.g. from
  `nonhyperbolic_exists_exact_deg_param_and_conductor`),
- a degree-`(d - 1)` integer conductor matrix `A_cond` (entry height `≤ H_cond`) enforcing
  `D_adj ∣ P(A, B, C)`, and
- an integer basepoint matrix `A_base` (entry height `≤ H_base`) enforcing vanishing at a finite
  set `S ⊆ ℚ̄` avoiding `t₀` and all roots of `D_adj`, with `(d - 1) * m ≤ D_adj.natDegree + S.card + 2`
  and `3 + M_base ≤ finrank ℚ (ker A_cond)`,
unconditionally produces a full `CanonicalParam g` with explicit `(d, m, HF, max H_cond H_base)`
polynomial bit-size bound and full nonsingular integer-point surjectivity. -/
theorem conductor_plus_basepoints_to_canonicalParam
    {g : IntBivPoly} {d m M_cond M_base HF H_cond H_base : ℕ}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hnh : IsNonhyperbolic g) (hd : g.totalDegree = d) (hd3 : 3 ≤ d) (hHF : maxCoeff2 g ≤ HF)
    (hm : 1 ≤ m)
    {x₀ y₀ : ℤ} (hg0 : evalInt g x₀ y₀ = 0)
    {A B C D_adj : Polynomial QbarB}
    (hA_deg : A.natDegree ≤ m) (hB_deg : B.natDegree ≤ m) (hC_deg : C.natDegree ≤ m)
    (hC_ne : C ≠ 0) (hD_adj_ne : D_adj ≠ 0)
    (htrans : Transcendental QbarB (algebraMap (Polynomial QbarB) QbarFunB A /
        algebraMap (Polynomial QbarB) QbarFunB C) ∨
      Transcendental QbarB (algebraMap (Polynomial QbarB) QbarFunB B /
        algebraMap (Polynomial QbarB) QbarFunB C))
    (hon : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarB) QbarFunB A / algebraMap (Polynomial QbarB) QbarFunB C,
        algebraMap (Polynomial QbarB) QbarFunB B / algebraMap (Polynomial QbarB) QbarFunB C]
      (toAlgClosure g) = 0)
    {t₀ : QbarB}
    (hC_t₀ : C.eval t₀ ≠ 0)
    (hx₀ : A.eval t₀ / C.eval t₀ = (x₀ : QbarB))
    (hy₀ : B.eval t₀ / C.eval t₀ = (y₀ : QbarB))
    (hD_adj_t₀ : D_adj.eval t₀ ≠ 0)
    (A_cond : Matrix (Fin M_cond) (Fin (ternMonoms (d - 1)).card) ℤ)
    (hA_cond_bound : ∀ i j, (A_cond i j).natAbs ≤ H_cond)
    (hcond_dvd : ∀ P : IntTernPoly, P.IsHomogeneous (d - 1) →
      A_cond *ᵥ vecOfTernPoly (d - 1) P = 0 →
      D_adj ∣ MvPolynomial.aeval ![A, B, C] (P.map (Int.castRingHom QbarB)))
    (A_base : Matrix (Fin M_base) (Fin (ternMonoms (d - 1)).card) ℤ)
    (hA_base_bound : ∀ i j, (A_base i j).natAbs ≤ H_base)
    (S : Finset QbarB)
    (hS_t₀ : t₀ ∉ S)
    (hS_avoid : ∀ r ∈ S, D_adj.eval r ≠ 0)
    (hbase_dvd : ∀ P : IntTernPoly, P.IsHomogeneous (d - 1) →
      A_base *ᵥ vecOfTernPoly (d - 1) P = 0 →
      ∀ r ∈ S, Polynomial.X - Polynomial.C r ∣
        MvPolynomial.aeval ![A, B, C] (P.map (Int.castRingHom QbarB)))
    (hdeg_sum : (d - 1) * m ≤ D_adj.natDegree + S.card + 2)
    (hdim : 3 + M_base ≤
      Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin (A_cond.map (Int.castRingHom ℚ))))) :
    let k : ℕ := d - 1
    let H_A : ℕ := max H_cond H_base
    let N_k : ℕ := (ternMonoms k).card
    let HP : ℕ := N_k.factorial * (max 1 H_A) ^ N_k
    let N_Q : ℕ := 6 + (2 * k - d + 1) ^ 2
    let H_Q : ℕ := (N_Q * max 1 (max HF ((k + 1) ^ 2 * HP ^ 2))) ^ (N_Q - 1)
    let N_ψ : ℕ := 3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card
    let H_mat_ψ : ℕ := max (((k + 1) ^ 2 * HP) ^ m) HF
    let H_ψ : ℕ := N_ψ.factorial * (max 1 H_mat_ψ) ^ N_ψ
    let P_cas : ℕ := (5 * H_Q + 1) ^ 2
    let H_proj : ℕ := 72 * H_Q * P_cas
    let H_pull : ℕ := (m + 1) ^ 3 * H_ψ * (9 * H_proj) ^ m
    let H' : ℕ := (2 * m + 1) ^ 2 * (4 * m + 2) ^ (4 * m) * H_pull
    ∃ (N' : ℕ) (cp : CanonicalParam g),
      1 ≤ N' ∧ N' ≤ 2 * m ∧
      cp.bitSize ≤ canonicalParamBitSizeBoundArb N' H' ∧
      (∀ x y : ℤ, IsNonsingularIntZero g x y →
        ∃ u' v' : ℤ, IsCoprime u' v' ∧
          evalInt cp.C u' v' ≠ 0 ∧
          evalInt cp.C u' v' ∣ evalInt cp.A u' v' ∧
          evalInt cp.C u' v' ∣ evalInt cp.B u' v' ∧
          x = evalInt cp.A u' v' / evalInt cp.C u' v' ∧
          y = evalInt cp.B u' v' / evalInt cp.C u' v') := by
  have hk_lt : d - 1 < d := by omega
  have h2k : d ≤ 2 * (d - 1) := by omega
  have hdeg_inv : d ≤ (d - 1) * m + 1 := by
    have h1 : d - 1 ≤ (d - 1) * m := Nat.le_mul_of_pos_right (d - 1) (by omega)
    omega
  let A_mat := stackTwoMatrices A_cond A_base
  have hA_bound : ∀ i j, (A_mat i j).natAbs ≤ max H_cond H_base :=
    stackTwoMatrices_entry_bound A_cond A_base hA_cond_bound hA_base_bound
  have hker : ∃ v : Fin 3 → Fin (ternMonoms (d - 1)).card → ℚ,
      LinearIndependent ℚ v ∧ ∀ i : Fin 3, A_mat.map (Int.castRingHom ℚ) *ᵥ v i = 0 :=
    exists_kernel_dim_three_of_stackTwoMatrices A_cond A_base hdim
  let D : Polynomial QbarB := D_adj * (∏ r ∈ S, (Polynomial.X - Polynomial.C r))
  have hD_ne : D ≠ 0 := mul_ne_zero hD_adj_ne (prod_X_sub_C_ne_zero S)
  have hD_t₀ : D.eval t₀ ≠ 0 := by
    dsimp only [D]
    rw [Polynomial.eval_mul]
    exact mul_ne_zero hD_adj_t₀ (eval_prod_X_sub_C_ne_zero hS_t₀)
  have hD_deg : (d - 1) * m ≤ D.natDegree + 2 := by
    dsimp only [D]
    rw [Polynomial.natDegree_mul hD_adj_ne (prod_X_sub_C_ne_zero S), natDegree_prod_X_sub_C]
    exact hdeg_sum
  have hker_dvd : ∀ P : IntTernPoly, P.IsHomogeneous (d - 1) →
      A_mat *ᵥ vecOfTernPoly (d - 1) P = 0 →
      D ∣ MvPolynomial.aeval ![A, B, C] (P.map (Int.castRingHom QbarB)) := by
    intro P hP hP_ker
    obtain ⟨h1, h2⟩ := (stackTwoMatrices_mulVec_eq_zero_iff A_cond A_base _).mp hP_ker
    exact mul_prod_X_sub_C_dvd_of_conductor_and_roots D_adj _ S
      (hcond_dvd P hP h1) hS_avoid (hbase_dvd P hP h2)
  exact effective_adjoint_matrix_to_canonicalParam
    hg hdegX hdegY hnh hd hHF hk_lt h2k hm hdeg_inv
    A_mat hA_bound hker hg0
    hA_deg hB_deg hC_deg hC_ne hD_ne htrans hon
    hC_t₀ hx₀ hy₀ hD_t₀ hD_deg hker_dvd

/-- **Specialization for Rational-Point Basepoints**:
Given `R` projective integer points `pts : Fin R → ℤ × ℤ × ℤ` of coordinate height `≤ H_pt`
matching distinct parameter values `r : Fin R → ℚ̄` avoiding `t₀` and all roots of `D_adj`,
unconditionally produces `CanonicalParam g` with explicit `(d, m, HF, max H_cond (H_pt ^ (d - 1)))`
bit-size bound. -/
theorem conductor_plus_rational_points_to_canonicalParam
    {g : IntBivPoly} {d m M_cond R HF H_cond H_pt : ℕ}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hnh : IsNonhyperbolic g) (hd : g.totalDegree = d) (hd3 : 3 ≤ d) (hHF : maxCoeff2 g ≤ HF)
    (hm : 1 ≤ m)
    {x₀ y₀ : ℤ} (hg0 : evalInt g x₀ y₀ = 0)
    {A B C D_adj : Polynomial QbarB}
    (hA_deg : A.natDegree ≤ m) (hB_deg : B.natDegree ≤ m) (hC_deg : C.natDegree ≤ m)
    (hC_ne : C ≠ 0) (hD_adj_ne : D_adj ≠ 0)
    (htrans : Transcendental QbarB (algebraMap (Polynomial QbarB) QbarFunB A /
        algebraMap (Polynomial QbarB) QbarFunB C) ∨
      Transcendental QbarB (algebraMap (Polynomial QbarB) QbarFunB B /
        algebraMap (Polynomial QbarB) QbarFunB C))
    (hon : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarB) QbarFunB A / algebraMap (Polynomial QbarB) QbarFunB C,
        algebraMap (Polynomial QbarB) QbarFunB B / algebraMap (Polynomial QbarB) QbarFunB C]
      (toAlgClosure g) = 0)
    {t₀ : QbarB}
    (hC_t₀ : C.eval t₀ ≠ 0)
    (hx₀ : A.eval t₀ / C.eval t₀ = (x₀ : QbarB))
    (hy₀ : B.eval t₀ / C.eval t₀ = (y₀ : QbarB))
    (hD_adj_t₀ : D_adj.eval t₀ ≠ 0)
    (A_cond : Matrix (Fin M_cond) (Fin (ternMonoms (d - 1)).card) ℤ)
    (hA_cond_bound : ∀ i j, (A_cond i j).natAbs ≤ H_cond)
    (hcond_dvd : ∀ P : IntTernPoly, P.IsHomogeneous (d - 1) →
      A_cond *ᵥ vecOfTernPoly (d - 1) P = 0 →
      D_adj ∣ MvPolynomial.aeval ![A, B, C] (P.map (Int.castRingHom QbarB)))
    (pts : Fin R → ℤ × ℤ × ℤ)
    (hpts_bound : ∀ i, (pts i).1.natAbs ≤ H_pt ∧ (pts i).2.1.natAbs ≤ H_pt ∧ (pts i).2.2.natAbs ≤ H_pt)
    (r : Fin R → QbarB) (hr_inj : Function.Injective r)
    (hr_t₀ : ∀ i, r i ≠ t₀)
    (hr_avoid : ∀ i, D_adj.eval (r i) ≠ 0)
    (hr_prop : ∀ i, ∃ lam : QbarB,
      A.eval (r i) = lam * ((pts i).1 : QbarB) ∧
      B.eval (r i) = lam * ((pts i).2.1 : QbarB) ∧
      C.eval (r i) = lam * ((pts i).2.2 : QbarB))
    (hdeg_sum : (d - 1) * m ≤ D_adj.natDegree + R + 2)
    (hdim : 3 + R ≤
      Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin (A_cond.map (Int.castRingHom ℚ))))) :
    let k : ℕ := d - 1
    let H_A : ℕ := max H_cond (H_pt ^ k)
    let N_k : ℕ := (ternMonoms k).card
    let HP : ℕ := N_k.factorial * (max 1 H_A) ^ N_k
    let N_Q : ℕ := 6 + (2 * k - d + 1) ^ 2
    let H_Q : ℕ := (N_Q * max 1 (max HF ((k + 1) ^ 2 * HP ^ 2))) ^ (N_Q - 1)
    let N_ψ : ℕ := 3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card
    let H_mat_ψ : ℕ := max (((k + 1) ^ 2 * HP) ^ m) HF
    let H_ψ : ℕ := N_ψ.factorial * (max 1 H_mat_ψ) ^ N_ψ
    let P_cas : ℕ := (5 * H_Q + 1) ^ 2
    let H_proj : ℕ := 72 * H_Q * P_cas
    let H_pull : ℕ := (m + 1) ^ 3 * H_ψ * (9 * H_proj) ^ m
    let H' : ℕ := (2 * m + 1) ^ 2 * (4 * m + 2) ^ (4 * m) * H_pull
    ∃ (N' : ℕ) (cp : CanonicalParam g),
      1 ≤ N' ∧ N' ≤ 2 * m ∧
      cp.bitSize ≤ canonicalParamBitSizeBoundArb N' H' ∧
      (∀ x y : ℤ, IsNonsingularIntZero g x y →
        ∃ u' v' : ℤ, IsCoprime u' v' ∧
          evalInt cp.C u' v' ≠ 0 ∧
          evalInt cp.C u' v' ∣ evalInt cp.A u' v' ∧
          evalInt cp.C u' v' ∣ evalInt cp.B u' v' ∧
          x = evalInt cp.A u' v' / evalInt cp.C u' v' ∧
          y = evalInt cp.B u' v' / evalInt cp.C u' v') := by
  classical
  let S : Finset QbarB := Finset.univ.image r
  have hS_card : S.card = R := by
    rw [Finset.card_image_of_injective _ hr_inj, Finset.card_univ, Fintype.card_fin]
  have hS_t₀ : t₀ ∉ S := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    exact hr_t₀ i hi
  have hS_avoid : ∀ q ∈ S, D_adj.eval q ≠ 0 := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
    exact hr_avoid i
  have hbase_dvd : ∀ P : IntTernPoly, P.IsHomogeneous (d - 1) →
      rationalPointEvalMatrix (d - 1) pts *ᵥ vecOfTernPoly (d - 1) P = 0 →
      ∀ q ∈ S, Polynomial.X - Polynomial.C q ∣
        MvPolynomial.aeval ![A, B, C] (P.map (Int.castRingHom QbarB)) := by
    intro P hP hP_ker q hq
    rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
    obtain ⟨lam, hA, hB, hC⟩ := hr_prop i
    exact X_sub_C_dvd_of_rationalPointEvalMatrix_ker pts P hP hP_ker A B C i (r i) lam hA hB hC
  exact conductor_plus_basepoints_to_canonicalParam
    hg hdegX hdegY hnh hd hd3 hHF hm hg0
    hA_deg hB_deg hC_deg hC_ne hD_adj_ne htrans hon
    hC_t₀ hx₀ hy₀ hD_adj_t₀
    A_cond hA_cond_bound hcond_dvd
    (rationalPointEvalMatrix (d - 1) pts) (rationalPointEvalMatrix_entry_bound (d - 1) pts hpts_bound)
    S hS_t₀ hS_avoid hbase_dvd (by rw [hS_card]; exact hdeg_sum) hdim

end Smale5
