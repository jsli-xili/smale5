/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import Smale5.Geometry.AdjointRationalExistence
import Smale5.Geometry.EffectiveAdjointBasis

/-! # From an adjoint divisor to a parametrization

The divisor conditions give a linear system. The associated forms recover a
parametrization with controlled coefficients.
-/

namespace Smale5

open Matrix

private abbrev QbarD := AlgebraicNumbers
private abbrev QbarFunD := RatFunc AlgebraicNumbers

/-! ### 1. Homogeneous Pullback Evaluation and Degree Bounds -/

/-- Evaluating a homogeneous degree-`k` ternary polynomial `P ∈ ℚ̄[X₀, X₁, X₂]` at
`(A/C, B/C, 1)` in `RatFunc ℚ̄` equals `P(A, B, C) / C^k`. -/
theorem aeval_homog_div_eq {P : MvPolynomial (Fin 3) QbarD} {k : ℕ}
    (hP : P.IsHomogeneous k) (A B C : Polynomial QbarD) (hC : C ≠ 0) :
    let alg := algebraMap (Polynomial QbarD) QbarFunD
    MvPolynomial.aeval ![alg A / alg C, alg B / alg C, 1] P =
      alg (MvPolynomial.aeval ![A, B, C] P) / (alg C) ^ k := by
  intro alg
  have hC_ne : alg C ≠ 0 := (map_ne_zero_iff alg (RatFunc.algebraMap_injective QbarD)).mpr hC
  have halg_comp :
      alg (MvPolynomial.aeval ![A, B, C] P) =
        MvPolynomial.aeval ![alg A, alg B, alg C] P := by
    let φ₁ : MvPolynomial (Fin 3) QbarD →ₐ[QbarD] QbarFunD :=
      (IsScalarTower.toAlgHom QbarD (Polynomial QbarD) QbarFunD).comp
        (MvPolynomial.aeval ![A, B, C])
    let φ₂ : MvPolynomial (Fin 3) QbarD →ₐ[QbarD] QbarFunD :=
      MvPolynomial.aeval ![alg A, alg B, alg C]
    have hφ : φ₁ = φ₂ := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp [φ₁, φ₂, alg]
    exact AlgHom.congr_fun hφ P
  rw [halg_comp, eq_div_iff (pow_ne_zero k hC_ne)]
  -- By homogeneity of `P`, `(alg C)^k * P(alg A / alg C, alg B / alg C, 1) = P(alg A, alg B, alg C)`.
  rw [MvPolynomial.as_sum P, map_sum, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e he
  have hdeg : e 0 + e 1 + e 2 = k := by
    have hmem := hP (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using hmem
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one, div_pow]
  have hpow : alg C ^ k = alg C ^ (e 0) * alg C ^ (e 1) * alg C ^ (e 2) := by
    rw [← pow_add, ← pow_add, hdeg]
  rw [hpow]
  have h0_ne : alg C ^ (e 0) ≠ 0 := pow_ne_zero _ hC_ne
  have h1_ne : alg C ^ (e 1) ≠ 0 := pow_ne_zero _ hC_ne
  field_simp [h0_ne, h1_ne]

/-- Evaluating a homogeneous degree-`k` ternary polynomial `P ∈ ℚ̄[X₀, X₁, X₂]` at
`(A(t₀)/C(t₀), B(t₀)/C(t₀), 1)` in `ℚ̄` equals `(P(A, B, C)).eval t₀ / (C.eval t₀)^k`. -/
theorem eval_homog_div_eq {P : MvPolynomial (Fin 3) QbarD} {k : ℕ}
    (hP : P.IsHomogeneous k) (A B C : Polynomial QbarD) (t₀ : QbarD)
    (hC : C.eval t₀ ≠ 0) :
    MvPolynomial.eval ![A.eval t₀ / C.eval t₀, B.eval t₀ / C.eval t₀, 1] P =
      (MvPolynomial.aeval ![A, B, C] P).eval t₀ / (C.eval t₀) ^ k := by
  have hev_comp :
      (MvPolynomial.aeval ![A, B, C] P).eval t₀ =
        MvPolynomial.eval ![A.eval t₀, B.eval t₀, C.eval t₀] P := by
    let ev : Polynomial QbarD →ₐ[QbarD] QbarD := Polynomial.aeval t₀
    let φ₁ : MvPolynomial (Fin 3) QbarD →ₐ[QbarD] QbarD :=
      ev.comp (MvPolynomial.aeval ![A, B, C])
    let φ₂ : MvPolynomial (Fin 3) QbarD →ₐ[QbarD] QbarD :=
      MvPolynomial.aeval ![A.eval t₀, B.eval t₀, C.eval t₀]
    have hφ : φ₁ = φ₂ := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp [φ₁, φ₂, ev]
    exact AlgHom.congr_fun hφ P
  rw [hev_comp, eq_div_iff (pow_ne_zero k hC)]
  rw [MvPolynomial.as_sum P, map_sum, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e he
  have hdeg : e 0 + e 1 + e 2 = k := by
    have hmem := hP (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using hmem
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one, div_pow]
  have hpow : C.eval t₀ ^ k = C.eval t₀ ^ (e 0) * C.eval t₀ ^ (e 1) * C.eval t₀ ^ (e 2) := by
    rw [← pow_add, ← pow_add, hdeg]
  rw [hpow]
  have h0_ne : C.eval t₀ ^ (e 0) ≠ 0 := pow_ne_zero _ hC
  have h1_ne : C.eval t₀ ^ (e 1) ≠ 0 := pow_ne_zero _ hC
  field_simp [h0_ne, h1_ne]

/-- If `P` is homogeneous of degree `k` and `A, B, C` each have `natDegree ≤ m`, then
`MvPolynomial.aeval ![A, B, C] P` has `natDegree ≤ k * m`. -/
theorem natDegree_aeval_homog_le {P : MvPolynomial (Fin 3) QbarD} {k m : ℕ}
    (hP : P.IsHomogeneous k) {A B C : Polynomial QbarD}
    (hA : A.natDegree ≤ m) (hB : B.natDegree ≤ m) (hC : C.natDegree ≤ m) :
    (MvPolynomial.aeval ![A, B, C] P).natDegree ≤ k * m := by
  rw [MvPolynomial.as_sum P, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  have hdeg : e 0 + e 1 + e 2 = k := by
    have hmem := hP (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using hmem
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Polynomial.algebraMap_eq]
  calc (Polynomial.C (P.coeff e) * (A ^ e 0 * B ^ e 1 * C ^ e 2)).natDegree
      ≤ (Polynomial.C (P.coeff e)).natDegree + (A ^ e 0 * B ^ e 1 * C ^ e 2).natDegree :=
        Polynomial.natDegree_mul_le
    _ = (A ^ e 0 * B ^ e 1 * C ^ e 2).natDegree := by simp
    _ ≤ (A ^ e 0 * B ^ e 1).natDegree + (C ^ e 2).natDegree := Polynomial.natDegree_mul_le
    _ ≤ (A ^ e 0).natDegree + (B ^ e 1).natDegree + (C ^ e 2).natDegree :=
        Nat.add_le_add_right Polynomial.natDegree_mul_le _
    _ ≤ e 0 * A.natDegree + e 1 * B.natDegree + e 2 * C.natDegree := by
        exact Nat.add_le_add
          (Nat.add_le_add (Polynomial.natDegree_pow_le) (Polynomial.natDegree_pow_le))
          (Polynomial.natDegree_pow_le)
    _ ≤ e 0 * m + e 1 * m + e 2 * m := by
        exact Nat.add_le_add
          (Nat.add_le_add (Nat.mul_le_mul_left _ hA) (Nat.mul_le_mul_left _ hB))
          (Nat.mul_le_mul_left _ hC)
    _ = (e 0 + e 1 + e 2) * m := by ring
    _ = k * m := by rw [hdeg]

/-! ### 2. Linear Independence of Residual Polynomials and Linear Recovery -/

/-- If `P₀, P₁, P₂` are `ℚ`-linearly independent homogeneous degree-`k` forms (`k < d`) and
`Pᵢ(A, B, C) = D * qᵢ` for a nonzero polynomial `D`, then `q₀, q₁, q₂` are `ℚ̄`-linearly
independent. -/
theorem linIndep_residual_deg_le_two
    {g : IntBivPoly} {d k : ℕ}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hd : g.totalDegree = d) (hk_lt : k < d)
    {P₀ P₁ P₂ : IntTernPoly}
    (hP₀ : P₀.IsHomogeneous k) (hP₁ : P₁.IsHomogeneous k) (hP₂ : P₂.IsHomogeneous k)
    (hli_rat : LinearIndependent ℚ (fun i : Fin 3 =>
      (![P₀, P₁, P₂] i).map (Int.castRingHom ℚ)))
    {A B C D : Polynomial QbarD} (hC_ne : C ≠ 0)
    (htrans : Transcendental QbarD (algebraMap (Polynomial QbarD) QbarFunD A /
        algebraMap (Polynomial QbarD) QbarFunD C) ∨
      Transcendental QbarD (algebraMap (Polynomial QbarD) QbarFunD B /
        algebraMap (Polynomial QbarD) QbarFunD C))
    (hon : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarD) QbarFunD A / algebraMap (Polynomial QbarD) QbarFunD C,
        algebraMap (Polynomial QbarD) QbarFunD B / algebraMap (Polynomial QbarD) QbarFunD C]
      (toAlgClosure g) = 0)
    {q₀ q₁ q₂ : Polynomial QbarD}
    (hq₀ : MvPolynomial.aeval ![A, B, C] (P₀.map (Int.castRingHom QbarD)) = D * q₀)
    (hq₁ : MvPolynomial.aeval ![A, B, C] (P₁.map (Int.castRingHom QbarD)) = D * q₁)
    (hq₂ : MvPolynomial.aeval ![A, B, C] (P₂.map (Int.castRingHom QbarD)) = D * q₂) :
    LinearIndependent QbarD ![q₀, q₁, q₂] := by
  have hP_hom : ∀ i : Fin 3, (![P₀, P₁, P₂] i).IsHomogeneous k := by
    intro i; fin_cases i
    · exact hP₀
    · exact hP₁
    · exact hP₂
  have hli_mod := linIndep_mod_g_of_linIndep_rat_lt_deg (g := g) (k := k)
    (hk_lt.trans_eq hd.symm) hP_hom hli_rat
  rw [Fintype.linearIndependent_iff]
  intro c hc
  -- Consider `H = c 0 * P₀ + c 1 * P₁ + c 2 * P₂ ∈ ℚ̄[X₀, X₁, X₂]`.
  let fB : IntTernPoly →+* MvPolynomial (Fin 3) QbarD := MvPolynomial.map (Int.castRingHom QbarD)
  let H : MvPolynomial (Fin 3) QbarD :=
    MvPolynomial.C (c 0) * fB P₀ + MvPolynomial.C (c 1) * fB P₁ + MvPolynomial.C (c 2) * fB P₂
  have hH_hom : H.IsHomogeneous k := by
    have hterm : ∀ (a : QbarD) {P : IntTernPoly}, P.IsHomogeneous k →
        (MvPolynomial.C a * fB P).IsHomogeneous k := by
      intro a P hP
      simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) a).mul (hP.map _)
    exact ((hterm _ hP₀).add (hterm _ hP₁)).add (hterm _ hP₂)
  have hH_pull : MvPolynomial.aeval ![A, B, C] H = 0 := by
    simp only [H, fB, map_add, map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq,
      hq₀, hq₁, hq₂]
    have hsum : Polynomial.C (c 0) * q₀ + Polynomial.C (c 1) * q₁ + Polynomial.C (c 2) * q₂ = 0 := by
      simpa [Fin.sum_univ_three, Algebra.smul_def, Polynomial.algebraMap_eq] using hc
    calc Polynomial.C (c 0) * (D * q₀) + Polynomial.C (c 1) * (D * q₁) +
          Polynomial.C (c 2) * (D * q₂)
        = D * (Polynomial.C (c 0) * q₀ + Polynomial.C (c 1) * q₁ + Polynomial.C (c 2) * q₂) := by
          ring
      _ = D * 0 := by rw [hsum]
      _ = 0 := mul_zero _
  let x := algebraMap (Polynomial QbarD) QbarFunD A / algebraMap (Polynomial QbarD) QbarFunD C
  let y := algebraMap (Polynomial QbarD) QbarFunD B / algebraMap (Polynomial QbarD) QbarFunD C
  have hH_zero : MvPolynomial.aeval ![x, y] (dehomog3 H) = 0 := by
    have haev_deh : MvPolynomial.aeval ![x, y] (dehomog3 H) = MvPolynomial.aeval ![x, y, 1] H := by
      unfold dehomog3
      have hcomp : (MvPolynomial.aeval ![x, y]).comp
          (MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1,
            (1 : MvPolynomial (Fin 2) QbarD)]) = MvPolynomial.aeval ![x, y, 1] := by
        apply MvPolynomial.algHom_ext
        intro i; fin_cases i <;> simp
      exact AlgHom.congr_fun hcomp H
    rw [haev_deh, aeval_homog_div_eq hH_hom A B C hC_ne, hH_pull, map_zero, zero_div]
  have hker := ker_aeval_eq_span_of_isAbsIrreducible hg hdegX hdegY htrans hon
  have hdvd : toAlgClosure g ∣ dehomog3 H :=
    Ideal.mem_span_singleton.mp (by rw [← hker, RingHom.mem_ker]; exact hH_zero)
  have hzero := hli_mod (c 0) (c 1) (c 2) hdvd
  intro i; fin_cases i
  · exact hzero.1
  · exact hzero.2.1
  · exact hzero.2.2

/-- **Linear Recovery from Three Linearly Independent Degree-`≤ 2` Polynomials**:
Any three `ℚ̄`-linearly independent polynomials `q₀, q₁, q₂ ∈ ℚ̄[t]` of `natDegree ≤ 2`
form a basis of `ℚ̄[t]_{≤ 2}`, hence there exist homogeneous degree-1 forms
`L₁, L₂ ∈ ℚ̄[U, V, W]` with `L₁(q₀, q₁, q₂) = t` and `L₂(q₀, q₁, q₂) = 1`. -/
theorem exists_linear_recovery_of_linIndep_deg_le_two
    {q₀ q₁ q₂ : Polynomial QbarD}
    (hq₀ : q₀.natDegree ≤ 2) (hq₁ : q₁.natDegree ≤ 2) (hq₂ : q₂.natDegree ≤ 2)
    (hli : LinearIndependent QbarD ![q₀, q₁, q₂]) :
    ∃ L₁ L₂ : MvPolynomial (Fin 3) QbarD,
      L₁.IsHomogeneous 1 ∧ L₂.IsHomogeneous 1 ∧
      MvPolynomial.aeval ![q₀, q₁, q₂] L₁ = Polynomial.X ∧
      MvPolynomial.aeval ![q₀, q₁, q₂] L₂ = 1 := by
  let q : Fin 3 → Polynomial QbarD := ![q₀, q₁, q₂]
  have hdeg : ∀ i : Fin 3, (q i).natDegree ≤ 2 := by
    intro i; fin_cases i
    · exact hq₀
    · exact hq₁
    · exact hq₂
  -- Define the `ℚ̄`-linear map `Φ : (Fin 3 → ℚ̄) →ₗ[ℚ̄] (Fin 3 → ℚ̄)` sending `c` to the
  -- `(0, 1, 2)`-coefficients of `∑ i, c i • q i`.
  let Φ : (Fin 3 → QbarD) →ₗ[QbarD] (Fin 3 → QbarD) :=
    { toFun := fun c r => (∑ i : Fin 3, c i • q i).coeff r.1
      map_add' := fun c₁ c₂ => by
        ext r
        simp [add_smul, Finset.sum_add_distrib, Polynomial.coeff_add]
      map_smul' := fun a c => by
        ext r
        simp [Polynomial.coeff_smul, Finset.mul_sum, mul_assoc] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hpoly_zero : ∑ i : Fin 3, c i • q i = 0 := by
      ext n
      rw [Polynomial.coeff_zero]
      by_cases hn : n ≤ 2
      · have := congrFun hc ⟨n, Nat.lt_succ_of_le hn⟩
        simpa [Φ] using this
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        calc (∑ i : Fin 3, c i • q i).natDegree
            ≤ 2 := by
              apply Polynomial.natDegree_sum_le_of_forall_le
              intro i _
              exact le_trans (Polynomial.natDegree_smul_le _ _) (hdeg i)
          _ < n := by omega
    ext i
    exact (Fintype.linearIndependent_iff.mp hli c hpoly_zero) i
  have hΦ_surj : Function.Surjective Φ := LinearMap.injective_iff_surjective.mp hΦ_inj
  obtain ⟨α, hα⟩ := hΦ_surj ![0, 1, 0]
  obtain ⟨β, hβ⟩ := hΦ_surj ![1, 0, 0]
  have hα_poly : ∑ i : Fin 3, α i • q i = Polynomial.X := by
    ext n
    by_cases hn : n ≤ 2
    · have h := congrFun hα ⟨n, Nat.lt_succ_of_le hn⟩
      dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at h
      rw [h]
      interval_cases n <;> simp [Polynomial.coeff_X]
    · have h0 : (∑ i : Fin 3, α i • q i).coeff n = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        calc (∑ i : Fin 3, α i • q i).natDegree
            ≤ 2 := by
              apply Polynomial.natDegree_sum_le_of_forall_le
              intro i _
              exact le_trans (Polynomial.natDegree_smul_le _ _) (hdeg i)
          _ < n := by omega
      rw [h0, Polynomial.coeff_X, ite_eq_right (by omega)]
  have hβ_poly : ∑ i : Fin 3, β i • q i = 1 := by
    ext n
    by_cases hn : n ≤ 2
    · have h := congrFun hβ ⟨n, Nat.lt_succ_of_le hn⟩
      dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at h
      rw [h]
      interval_cases n <;> simp [Polynomial.coeff_one]
    · have h0 : (∑ i : Fin 3, β i • q i).coeff n = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        calc (∑ i : Fin 3, β i • q i).natDegree
            ≤ 2 := by
              apply Polynomial.natDegree_sum_le_of_forall_le
              intro i _
              exact le_trans (Polynomial.natDegree_smul_le _ _) (hdeg i)
          _ < n := by omega
      rw [h0, Polynomial.coeff_one, ite_eq_right (by omega)]
  let L₁ : MvPolynomial (Fin 3) QbarD := ∑ i : Fin 3, MvPolynomial.C (α i) * MvPolynomial.X i
  let L₂ : MvPolynomial (Fin 3) QbarD := ∑ i : Fin 3, MvPolynomial.C (β i) * MvPolynomial.X i
  have hlin_hom : ∀ γ : Fin 3 → QbarD,
      (∑ i : Fin 3, MvPolynomial.C (γ i) * MvPolynomial.X i).IsHomogeneous 1 := by
    intro γ
    apply MvPolynomial.IsHomogeneous.sum
    intro i _
    simpa [zero_add] using
      (MvPolynomial.isHomogeneous_C (Fin 3) (γ i)).mul (MvPolynomial.isHomogeneous_X QbarD i)
  refine ⟨L₁, L₂, hlin_hom α, hlin_hom β, ?_, ?_⟩
  · simp only [L₁, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      ← Algebra.smul_def]
    exact hα_poly
  · simp only [L₂, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      ← Algebra.smul_def]
    exact hβ_poly

/-! ### 3. Non-Vanishing at a Parameter Point `t₀ ∈ ℚ̄` -/

/-- Helper: `MvPolynomial.eval v (homogEvalLinear p m L₁ L₂) = (eval v L₂)^m * p.eval (eval v L₁ / eval v L₂)`. -/
private lemma eval_homogEvalLinear_eq
    {p : Polynomial QbarD} {m : ℕ} (hp : p.natDegree ≤ m)
    (L₁ L₂ : MvPolynomial (Fin 3) QbarD) (v : Fin 3 → QbarD)
    (hL₂_ne : MvPolynomial.eval v L₂ ≠ 0) :
    MvPolynomial.eval v (homogEvalLinear p m L₁ L₂) =
      (MvPolynomial.eval v L₂) ^ m *
        p.eval (MvPolynomial.eval v L₁ / MvPolynomial.eval v L₂) := by
  set a := MvPolynomial.eval v L₁
  set b := MvPolynomial.eval v L₂
  unfold homogEvalLinear
  rw [map_sum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [map_mul, map_pow, MvPolynomial.eval_C]
  rw [div_pow]
  have hbm : b ^ m = b ^ j * b ^ (m - j) := by rw [← pow_add, Nat.add_sub_of_le hjm]
  have hbj_ne : b ^ j ≠ 0 := pow_ne_zero j hL₂_ne
  rw [hbm]
  field_simp [hbj_ne]
  dsimp only [a, b]
  ring

/-- Helper: a homogeneous degree-1 form scales linearly under scalar multiplication of its input. -/
private lemma eval_homog_one_scale {L : MvPolynomial (Fin 3) QbarD} (hL : L.IsHomogeneous 1)
    (c : QbarD) (v : Fin 3 → QbarD) :
    MvPolynomial.eval (fun i => c * v i) L = c * MvPolynomial.eval v L := by
  rw [MvPolynomial.as_sum L, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hdeg : e 0 + e 1 + e 2 = 1 := by
    have hmem := hL (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using hmem
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [mul_pow]
  have hpow : c ^ e 0 * c ^ e 1 * c ^ e 2 = c := by
    rw [← pow_add, ← pow_add, hdeg, pow_one]
  calc L.coeff e * (c ^ e 0 * v 0 ^ e 0 * (c ^ e 1 * v 1 ^ e 1) * (c ^ e 2 * v 2 ^ e 2))
      = (c ^ e 0 * c ^ e 1 * c ^ e 2) * (L.coeff e * (v 0 ^ e 0 * v 1 ^ e 1 * v 2 ^ e 2)) := by
        ring
    _ = c * (L.coeff e * (v 0 ^ e 0 * v 1 ^ e 1 * v 2 ^ e 2)) := by rw [hpow]

/-- **Non-Vanishing at a Parameter Point**:
If `P₀, P₁, P₂` are homogeneous of degree `k` with `Pᵢ(A, B, C) = D * qᵢ`, `L₁, L₂` are
homogeneous of degree `1` with `L₁(q₀, q₁, q₂) = X` and `L₂(q₀, q₁, q₂) = 1`, and `t₀ ∈ ℚ̄`
satisfies `C.eval t₀ ≠ 0`, `A.eval t₀ / C.eval t₀ = x₀`, `B.eval t₀ / C.eval t₀ = y₀`, and
`D.eval t₀ ≠ 0`, then:
1. `(evalInt3 P₀ x₀ y₀ 1, evalInt3 P₁ x₀ y₀ 1, evalInt3 P₂ x₀ y₀ 1) ≠ (0, 0, 0)`;
2. `MvPolynomial.eval (P(x₀, y₀, 1)) (homogEvalLinear C m L₁ L₂) ≠ 0`. -/
theorem eval_homogEvalLinear_ne_zero_of_param_point
    {k m : ℕ} {P₀ P₁ P₂ : IntTernPoly}
    (hP₀ : P₀.IsHomogeneous k) (hP₁ : P₁.IsHomogeneous k) (hP₂ : P₂.IsHomogeneous k)
    {A B C D : Polynomial QbarD} (hC_deg : C.natDegree ≤ m)
    {q₀ q₁ q₂ : Polynomial QbarD}
    (hq₀ : MvPolynomial.aeval ![A, B, C] (P₀.map (Int.castRingHom QbarD)) = D * q₀)
    (hq₁ : MvPolynomial.aeval ![A, B, C] (P₁.map (Int.castRingHom QbarD)) = D * q₁)
    (hq₂ : MvPolynomial.aeval ![A, B, C] (P₂.map (Int.castRingHom QbarD)) = D * q₂)
    {L₁ L₂ : MvPolynomial (Fin 3) QbarD}
    (hL₁ : L₁.IsHomogeneous 1) (hL₂ : L₂.IsHomogeneous 1)
    (hL₁_q : MvPolynomial.aeval ![q₀, q₁, q₂] L₁ = Polynomial.X)
    (hL₂_q : MvPolynomial.aeval ![q₀, q₁, q₂] L₂ = 1)
    {x₀ y₀ : ℤ} {t₀ : QbarD}
    (hC_t₀ : C.eval t₀ ≠ 0)
    (hx₀ : A.eval t₀ / C.eval t₀ = (x₀ : QbarD))
    (hy₀ : B.eval t₀ / C.eval t₀ = (y₀ : QbarD))
    (hD_t₀ : D.eval t₀ ≠ 0) :
    (evalInt3 P₀ x₀ y₀ 1, evalInt3 P₁ x₀ y₀ 1, evalInt3 P₂ x₀ y₀ 1) ≠ (0, 0, 0) ∧
    MvPolynomial.eval
      (fun i => (algebraMap ℚ QbarD)
        (![(evalInt3 P₀ x₀ y₀ 1 : ℚ), (evalInt3 P₁ x₀ y₀ 1 : ℚ), (evalInt3 P₂ x₀ y₀ 1 : ℚ)] i))
      (homogEvalLinear C m L₁ L₂) ≠ 0 := by
  let c₀ : QbarD := D.eval t₀ / (C.eval t₀) ^ k
  have hc₀_ne : c₀ ≠ 0 := div_ne_zero hD_t₀ (pow_ne_zero k hC_t₀)
  have hev_int3 : ∀ P : IntTernPoly,
      (evalInt3 P x₀ y₀ 1 : QbarD) =
        MvPolynomial.eval ![(x₀ : QbarD), (y₀ : QbarD), 1] (P.map (Int.castRingHom QbarD)) := by
    intro P
    unfold evalInt3
    change (Int.castRingHom QbarD) (MvPolynomial.eval₂ (RingHom.id ℤ) ![x₀, y₀, 1] P) = _
    rw [MvPolynomial.hom_eval₂]
    simp only [RingHom.comp_id, MvPolynomial.eval_map]
    congr 1
    ext i; fin_cases i <;> simp
  have hP_val : ∀ {P : IntTernPoly} {q : Polynomial QbarD},
      P.IsHomogeneous k →
      MvPolynomial.aeval ![A, B, C] (P.map (Int.castRingHom QbarD)) = D * q →
      (evalInt3 P x₀ y₀ 1 : QbarD) = c₀ * q.eval t₀ := by
    intro P q hP hq
    rw [hev_int3, ← hx₀, ← hy₀, eval_homog_div_eq (hP.map _) A B C t₀ hC_t₀, hq,
      Polynomial.eval_mul, mul_div_right_comm]
  have hv₀ := hP_val hP₀ hq₀
  have hv₁ := hP_val hP₁ hq₁
  have hv₂ := hP_val hP₂ hq₂
  let v_pt : Fin 3 → QbarD := fun i =>
    (algebraMap ℚ QbarD)
      (![(evalInt3 P₀ x₀ y₀ 1 : ℚ), (evalInt3 P₁ x₀ y₀ 1 : ℚ), (evalInt3 P₂ x₀ y₀ 1 : ℚ)] i)
  have hv_eq : v_pt = fun i => c₀ * (![q₀.eval t₀, q₁.eval t₀, q₂.eval t₀] i) := by
    ext i; fin_cases i
    · simpa [v_pt] using hv₀
    · simpa [v_pt] using hv₁
    · simpa [v_pt] using hv₂
  -- Evaluate `L₁` and `L₂` at `![q₀.eval t₀, q₁.eval t₀, q₂.eval t₀]`.
  have hev_L : ∀ L : MvPolynomial (Fin 3) QbarD,
      MvPolynomial.eval ![q₀.eval t₀, q₁.eval t₀, q₂.eval t₀] L =
        (MvPolynomial.aeval ![q₀, q₁, q₂] L).eval t₀ := by
    intro L
    let ev : Polynomial QbarD →ₐ[QbarD] QbarD := Polynomial.aeval t₀
    let φ₁ : MvPolynomial (Fin 3) QbarD →ₐ[QbarD] QbarD :=
      ev.comp (MvPolynomial.aeval ![q₀, q₁, q₂])
    let φ₂ : MvPolynomial (Fin 3) QbarD →ₐ[QbarD] QbarD :=
      MvPolynomial.aeval ![q₀.eval t₀, q₁.eval t₀, q₂.eval t₀]
    have hφ : φ₁ = φ₂ := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp [φ₁, φ₂, ev]
    exact (AlgHom.congr_fun hφ L).symm
  have hL₂_pt : MvPolynomial.eval v_pt L₂ = c₀ := by
    rw [hv_eq, eval_homog_one_scale hL₂, hev_L L₂, hL₂_q, Polynomial.eval_one, mul_one]
  have hL₁_pt : MvPolynomial.eval v_pt L₁ = c₀ * t₀ := by
    rw [hv_eq, eval_homog_one_scale hL₁, hev_L L₁, hL₁_q, Polynomial.eval_X]
  have hL₂_pt_ne : MvPolynomial.eval v_pt L₂ ≠ 0 := by rw [hL₂_pt]; exact hc₀_ne
  refine ⟨?_, ?_⟩
  · intro h0
    have h00 : evalInt3 P₀ x₀ y₀ 1 = 0 := congrArg Prod.fst h0
    have h01 : evalInt3 P₁ x₀ y₀ 1 = 0 := congrArg (fun p => p.2.1) h0
    have h02 : evalInt3 P₂ x₀ y₀ 1 = 0 := congrArg (fun p => p.2.2) h0
    have hv_zero : v_pt = fun _ => 0 := by
      ext i; fin_cases i <;> simp [v_pt, h00, h01, h02]
    have hL₂_zero : MvPolynomial.eval v_pt L₂ = 0 := by
      rw [hv_zero]
      have hscale := eval_homog_one_scale hL₂ 0 (fun _ => 0)
      simpa using hscale
    exact hL₂_pt_ne hL₂_zero
  · change MvPolynomial.eval v_pt (homogEvalLinear C m L₁ L₂) ≠ 0
    rw [eval_homogEvalLinear_eq hC_deg L₁ L₂ v_pt hL₂_pt_ne, hL₁_pt, hL₂_pt,
      mul_div_cancel_left₀ t₀ hc₀_ne]
    exact mul_ne_zero (pow_ne_zero m hc₀_ne) hC_t₀

/-! ### 4. Adjoint Divisor and Adjoint Matrix → Full `CanonicalParam g` -/

/-- **Adjoint Divisor → `CanonicalParam g` Bridge**:
Given an absolutely irreducible nonhyperbolic curve `g` (`d = g.totalDegree`, `maxCoeff2 g ≤ HF`),
a `RatFunc ℚ̄` parametrization `(A/C, B/C)` of degree `≤ m`, a finite parameter `t₀ ∈ ℚ̄` hitting
an integer zero `(x₀, y₀)` of `g` (`C.eval t₀ ≠ 0`), three `ℚ`-linearly independent homogeneous
degree-`k` integer forms `(P₀, P₁, P₂)` (`k < d ≤ 2 * k`, `maxCoeff3 ≤ HP`), and a nonzero
divisor `D ∈ ℚ̄[t]` with `k * m ≤ D.natDegree + 2`, `D.eval t₀ ≠ 0`, and `D ∣ Pᵢ(A, B, C)`,
unconditionally constructs a full `CanonicalParam g` with explicit polynomial bit-size bound
and full nonsingular integer-point surjectivity. -/
theorem effective_adjoint_divisor_to_canonicalParam
    {g : IntBivPoly} {d k m HF HP : ℕ}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hnh : IsNonhyperbolic g) (hd : g.totalDegree = d) (hHF : maxCoeff2 g ≤ HF)
    (hk_lt : k < d) (h2k : d ≤ 2 * k) (hm : 1 ≤ m) (hdeg_inv : d ≤ k * m + 1)
    {P₀ P₁ P₂ : IntTernPoly}
    (hP₀_hom : P₀.IsHomogeneous k) (hP₁_hom : P₁.IsHomogeneous k) (hP₂_hom : P₂.IsHomogeneous k)
    (hHP₀ : maxCoeff3 P₀ ≤ HP) (hHP₁ : maxCoeff3 P₁ ≤ HP) (hHP₂ : maxCoeff3 P₂ ≤ HP)
    (hli_rat : LinearIndependent ℚ (fun i : Fin 3 =>
      (![P₀, P₁, P₂] i).map (Int.castRingHom ℚ)))
    {x₀ y₀ : ℤ} (hg0 : evalInt g x₀ y₀ = 0)
    {A B C D : Polynomial QbarD}
    (hA_deg : A.natDegree ≤ m) (hB_deg : B.natDegree ≤ m) (hC_deg : C.natDegree ≤ m)
    (hC_ne : C ≠ 0) (hD_ne : D ≠ 0)
    (htrans : Transcendental QbarD (algebraMap (Polynomial QbarD) QbarFunD A /
        algebraMap (Polynomial QbarD) QbarFunD C) ∨
      Transcendental QbarD (algebraMap (Polynomial QbarD) QbarFunD B /
        algebraMap (Polynomial QbarD) QbarFunD C))
    (hon : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarD) QbarFunD A / algebraMap (Polynomial QbarD) QbarFunD C,
        algebraMap (Polynomial QbarD) QbarFunD B / algebraMap (Polynomial QbarD) QbarFunD C]
      (toAlgClosure g) = 0)
    {t₀ : QbarD}
    (hC_t₀ : C.eval t₀ ≠ 0)
    (hx₀ : A.eval t₀ / C.eval t₀ = (x₀ : QbarD))
    (hy₀ : B.eval t₀ / C.eval t₀ = (y₀ : QbarD))
    (hD_t₀ : D.eval t₀ ≠ 0)
    (hD_deg : k * m ≤ D.natDegree + 2)
    (hdvd₀ : D ∣ MvPolynomial.aeval ![A, B, C] (P₀.map (Int.castRingHom QbarD)))
    (hdvd₁ : D ∣ MvPolynomial.aeval ![A, B, C] (P₁.map (Int.castRingHom QbarD)))
    (hdvd₂ : D ∣ MvPolynomial.aeval ![A, B, C] (P₂.map (Int.castRingHom QbarD))) :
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
  rcases hdvd₀ with ⟨q₀, hq₀⟩
  rcases hdvd₁ with ⟨q₁, hq₁⟩
  rcases hdvd₂ with ⟨q₂, hq₂⟩
  have hdeg_q : ∀ {P : IntTernPoly} {q : Polynomial QbarD},
      P.IsHomogeneous k →
      MvPolynomial.aeval ![A, B, C] (P.map (Int.castRingHom QbarD)) = D * q →
      q.natDegree ≤ 2 := by
    intro P q hP hq
    by_cases hq_zero : q = 0
    · simp [hq_zero]
    · have hle := natDegree_aeval_homog_le (hP.map (Int.castRingHom QbarD)) hA_deg hB_deg hC_deg
      rw [hq, Polynomial.natDegree_mul hD_ne hq_zero] at hle
      omega
  have hq₀_deg : q₀.natDegree ≤ 2 := hdeg_q hP₀_hom hq₀
  have hq₁_deg : q₁.natDegree ≤ 2 := hdeg_q hP₁_hom hq₁
  have hq₂_deg : q₂.natDegree ≤ 2 := hdeg_q hP₂_hom hq₂
  have hq_li := linIndep_residual_deg_le_two hg hdegX hdegY hd hk_lt
    hP₀_hom hP₁_hom hP₂_hom hli_rat hC_ne htrans hon hq₀ hq₁ hq₂
  obtain ⟨L₁, L₂, hL₁, hL₂, hL₁_q, hL₂_q⟩ :=
    exists_linear_recovery_of_linIndep_deg_le_two hq₀_deg hq₁_deg hq₂_deg hq_li
  obtain ⟨hP_pt, hq₀_ne⟩ := eval_homogEvalLinear_ne_zero_of_param_point
    hP₀_hom hP₁_hom hP₂_hom hC_deg hq₀ hq₁ hq₂ hL₁ hL₂ hL₁_q hL₂_q hC_t₀ hx₀ hy₀ hD_t₀
  let alg := algebraMap (Polynomial QbarD) QbarFunD
  let lam : QbarFunD := alg D / (alg C) ^ k
  have hC_rf_ne : alg C ≠ 0 := (map_ne_zero_iff alg (RatFunc.algebraMap_injective QbarD)).mpr hC_ne
  have hD_rf_ne : alg D ≠ 0 := (map_ne_zero_iff alg (RatFunc.algebraMap_injective QbarD)).mpr hD_ne
  have hlam_ne : lam ≠ 0 := div_ne_zero hD_rf_ne (pow_ne_zero k hC_rf_ne)
  have hP_ev : ∀ {P : IntTernPoly} {q : Polynomial QbarD},
      P.IsHomogeneous k →
      MvPolynomial.aeval ![A, B, C] (P.map (Int.castRingHom QbarD)) = D * q →
      MvPolynomial.aeval ![alg A / alg C, alg B / alg C, 1] (P.map (Int.castRingHom QbarD)) =
        lam * alg q := by
    intro P q hP hq
    rw [aeval_homog_div_eq (hP.map _) A B C hC_ne, hq, map_mul, mul_div_right_comm]
  have hP₀_ev := hP_ev hP₀_hom hq₀
  have hP₁_ev := hP_ev hP₁_hom hq₁
  have hP₂_ev := hP_ev hP₂_hom hq₂
  -- Helper: scaling by `lam` in `QbarFunD` for homogeneous degree-1 `L`.
  have haev_L_scale : ∀ {L : MvPolynomial (Fin 3) QbarD}, L.IsHomogeneous 1 →
      MvPolynomial.aeval ![lam * alg q₀, lam * alg q₁, lam * alg q₂] L =
        lam * alg (MvPolynomial.aeval ![q₀, q₁, q₂] L) := by
    intro L hL
    have halg_L :
        alg (MvPolynomial.aeval ![q₀, q₁, q₂] L) =
          MvPolynomial.aeval ![alg q₀, alg q₁, alg q₂] L := by
      let φ₁ : MvPolynomial (Fin 3) QbarD →ₐ[QbarD] QbarFunD :=
        (IsScalarTower.toAlgHom QbarD (Polynomial QbarD) QbarFunD).comp
          (MvPolynomial.aeval ![q₀, q₁, q₂])
      let φ₂ : MvPolynomial (Fin 3) QbarD →ₐ[QbarD] QbarFunD :=
        MvPolynomial.aeval ![alg q₀, alg q₁, alg q₂]
      have hφ : φ₁ = φ₂ := by
        apply MvPolynomial.algHom_ext
        intro i; fin_cases i <;> simp [φ₁, φ₂, alg]
      exact AlgHom.congr_fun hφ L
    rw [halg_L, MvPolynomial.as_sum L, map_sum, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    have hdeg : e 0 + e 1 + e 2 = 1 := by
      have hmem := hL (MvPolynomial.mem_support_iff.mp he)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using hmem
    rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_pow]
    have hpow : lam ^ e 0 * lam ^ e 1 * lam ^ e 2 = lam := by
      rw [← pow_add, ← pow_add, hdeg, pow_one]
    calc algebraMap QbarD QbarFunD (L.coeff e) *
          (lam ^ e 0 * alg q₀ ^ e 0 * (lam ^ e 1 * alg q₁ ^ e 1) * (lam ^ e 2 * alg q₂ ^ e 2))
        = (lam ^ e 0 * lam ^ e 1 * lam ^ e 2) *
          (algebraMap QbarD QbarFunD (L.coeff e) *
            (alg q₀ ^ e 0 * alg q₁ ^ e 1 * alg q₂ ^ e 2)) := by ring
      _ = lam * (algebraMap QbarD QbarFunD (L.coeff e) *
            (alg q₀ ^ e 0 * alg q₁ ^ e 1 * alg q₂ ^ e 2)) := by rw [hpow]
  have hL₂_ne :
      let x := alg A / alg C
      let y := alg B / alg C
      let p₀ := MvPolynomial.aeval ![x, y, 1] (P₀.map (Int.castRingHom QbarD))
      let p₁ := MvPolynomial.aeval ![x, y, 1] (P₁.map (Int.castRingHom QbarD))
      let p₂ := MvPolynomial.aeval ![x, y, 1] (P₂.map (Int.castRingHom QbarD))
      MvPolynomial.aeval ![p₀, p₁, p₂] L₂ ≠ 0 := by
    dsimp only
    rw [hP₀_ev, hP₁_ev, hP₂_ev, haev_L_scale hL₂, hL₂_q, map_one, mul_one]
    exact hlam_ne
  have hrec :
      let x := alg A / alg C
      let y := alg B / alg C
      let p₀ := MvPolynomial.aeval ![x, y, 1] (P₀.map (Int.castRingHom QbarD))
      let p₁ := MvPolynomial.aeval ![x, y, 1] (P₁.map (Int.castRingHom QbarD))
      let p₂ := MvPolynomial.aeval ![x, y, 1] (P₂.map (Int.castRingHom QbarD))
      MvPolynomial.aeval ![p₀, p₁, p₂] L₁ / MvPolynomial.aeval ![p₀, p₁, p₂] L₂ =
        alg Polynomial.X := by
    dsimp only
    rw [hP₀_ev, hP₁_ev, hP₂_ev, haev_L_scale hL₁, haev_L_scale hL₂, hL₁_q, hL₂_q,
      map_one, mul_one, mul_div_cancel_left₀ _ hlam_ne]
  exact effective_adjoint_to_canonicalParam_of_deg_le_two_and_linear_recovery
    hg hdegX hdegY hnh hd hHF hk_lt h2k hm hdeg_inv
    hP₀_hom hP₁_hom hP₂_hom hHP₀ hHP₁ hHP₂ hli_rat hg0 hP_pt
    hA_deg hB_deg hC_deg hC_ne htrans hon
    hq₀_deg hq₁_deg hq₂_deg hP₀_ev hP₁_ev hP₂_ev
    hL₁ hL₂ hL₂_ne hrec hq₀_ne

/-- **Adjoint Linear System Matrix → `CanonicalParam g`**:
Combines `effective_adjoint_basis` (Siegel/Cramer integer basis extraction) with
`effective_adjoint_divisor_to_canonicalParam`: given an integer constraint matrix
`A_mat : Matrix (Fin M) (Fin (ternMonoms k).card) ℤ` with entry height `≤ H_A` whose rational
kernel has dimension `≥ 3` and every integer kernel vector `v` yields a degree-`k` form
`P = ternPolyOfVec k v` divisible by `D` of degree `≥ k * m - 2` (`D.eval t₀ ≠ 0`),
unconditionally produces a full `CanonicalParam g` with explicit polynomial bit-size bound
depending only on `d, k, m, HF, H_A` and full nonsingular integer-point surjectivity. -/
theorem effective_adjoint_matrix_to_canonicalParam
    {g : IntBivPoly} {d k m M HF H_A : ℕ}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hnh : IsNonhyperbolic g) (hd : g.totalDegree = d) (hHF : maxCoeff2 g ≤ HF)
    (hk_lt : k < d) (h2k : d ≤ 2 * k) (hm : 1 ≤ m) (hdeg_inv : d ≤ k * m + 1)
    (A_mat : Matrix (Fin M) (Fin (ternMonoms k).card) ℤ)
    (hA_bound : ∀ i j, (A_mat i j).natAbs ≤ H_A)
    (hker : ∃ v : Fin 3 → Fin (ternMonoms k).card → ℚ,
      LinearIndependent ℚ v ∧ ∀ i : Fin 3, A_mat.map (Int.castRingHom ℚ) *ᵥ v i = 0)
    {x₀ y₀ : ℤ} (hg0 : evalInt g x₀ y₀ = 0)
    {A B C D : Polynomial QbarD}
    (hA_deg : A.natDegree ≤ m) (hB_deg : B.natDegree ≤ m) (hC_deg : C.natDegree ≤ m)
    (hC_ne : C ≠ 0) (hD_ne : D ≠ 0)
    (htrans : Transcendental QbarD (algebraMap (Polynomial QbarD) QbarFunD A /
        algebraMap (Polynomial QbarD) QbarFunD C) ∨
      Transcendental QbarD (algebraMap (Polynomial QbarD) QbarFunD B /
        algebraMap (Polynomial QbarD) QbarFunD C))
    (hon : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarD) QbarFunD A / algebraMap (Polynomial QbarD) QbarFunD C,
        algebraMap (Polynomial QbarD) QbarFunD B / algebraMap (Polynomial QbarD) QbarFunD C]
      (toAlgClosure g) = 0)
    {t₀ : QbarD}
    (hC_t₀ : C.eval t₀ ≠ 0)
    (hx₀ : A.eval t₀ / C.eval t₀ = (x₀ : QbarD))
    (hy₀ : B.eval t₀ / C.eval t₀ = (y₀ : QbarD))
    (hD_t₀ : D.eval t₀ ≠ 0)
    (hD_deg : k * m ≤ D.natDegree + 2)
    (hker_dvd : ∀ P : IntTernPoly, P.IsHomogeneous k → A_mat *ᵥ vecOfTernPoly k P = 0 →
      D ∣ MvPolynomial.aeval ![A, B, C] (P.map (Int.castRingHom QbarD))) :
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
  obtain ⟨P, hP_li, hP_hom, hP_ker, hP_bound⟩ := effective_adjoint_basis A_mat H_A hA_bound hker
  have hli_vec : LinearIndependent ℚ (fun i : Fin 3 =>
      (![P 0, P 1, P 2] i).map (Int.castRingHom ℚ)) := by
    have heq : (fun i : Fin 3 => (![P 0, P 1, P 2] i).map (Int.castRingHom ℚ)) =
        (fun i : Fin 3 => (P i).map (Int.castRingHom ℚ)) := by
      ext i; fin_cases i <;> rfl
    rw [heq]; exact hP_li
  exact effective_adjoint_divisor_to_canonicalParam
    hg hdegX hdegY hnh hd hHF hk_lt h2k hm hdeg_inv
    (hP_hom 0) (hP_hom 1) (hP_hom 2)
    (hP_bound 0) (hP_bound 1) (hP_bound 2)
    hli_vec hg0
    hA_deg hB_deg hC_deg hC_ne hD_ne htrans hon
    hC_t₀ hx₀ hy₀ hD_t₀ hD_deg
    (hker_dvd (P 0) (hP_hom 0) (hP_ker 0))
    (hker_dvd (P 1) (hP_hom 1) (hP_ker 1))
    (hker_dvd (P 2) (hP_hom 2) (hP_ker 2))

end Smale5
