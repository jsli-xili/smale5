/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Mathlib.LinearAlgebra.Dimension.Finrank
import Smale5.Arithmetic.ResultantHeight
import Smale5.Parametrization.ConicPullback
import Smale5.Parametrization.ParamCompleteness

/-! # Finding the conic equation

An effective form of Siegel's lemma gives a small nonzero vector in the kernel of the
relation matrix. Its coordinates define the implicit conic.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Smale5

open MvPolynomial Matrix

/-! ### 1. Rank-Deficient Effective Siegel's Lemma -/

/-- Rank-deficient effective Siegel's Lemma: if an `M × n` integer matrix `A` with entries
bounded by `H` has a nontrivial rational kernel vector, then it has a nonzero integer kernel
vector `t` with `|(t j)| ≤ (n * max 1 H) ^ (n - 1)` for every `j`. -/
theorem siegel_int_kernel_of_exists_rat_ne_zero {M n : ℕ}
    (A : Matrix (Fin M) (Fin n) ℤ) (H : ℕ)
    (hA : ∀ i j, (A i j).natAbs ≤ H)
    (hker : ∃ v : Fin n → ℚ, v ≠ 0 ∧ A.map (Int.castRingHom ℚ) *ᵥ v = 0) :
    ∃ t : Fin n → ℤ, t ≠ 0 ∧ A *ᵥ t = 0 ∧
      ∀ j : Fin n, (t j).natAbs ≤ (n * max 1 H) ^ (n - 1) := by
  classical
  rcases hker with ⟨v, hv0, hAv⟩
  -- Since `v ≠ 0`, `n` must be positive.
  have hv_exists : ∃ j₀ : Fin n, v j₀ ≠ 0 := by
    by_contra hall
    apply hv0
    ext j
    exact not_not.mp (fun hj => hall ⟨j, hj⟩)
  rcases hv_exists with ⟨j₀, hj₀⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (by intro hn0; subst hn0; exact Fin.elim0 j₀)
  let AQ : Matrix (Fin M) (Fin n) ℚ := A.map (Int.castRingHom ℚ)
  -- Orthogonal complement of `v` in `ℚⁿ` is a proper subspace containing all rows of `AQ`.
  let V : Submodule ℚ (Fin n → ℚ) :=
    { carrier := {w | dotProduct w v = 0}
      add_mem' := fun {x y} hx hy => by
        change dotProduct (x + y) v = 0
        rw [add_dotProduct, hx, hy, add_zero]
      zero_mem' := by change dotProduct 0 v = 0; simp
      smul_mem' := fun c {x} hx => by
        change dotProduct (c • x) v = 0
        rw [smul_dotProduct, hx, smul_zero] }
  have hV_ne_top : V ≠ ⊤ := by
    intro htop
    have hmem : Pi.single j₀ (1 : ℚ) ∈ V := by rw [htop]; trivial
    have hdot : dotProduct (Pi.single j₀ (1 : ℚ)) v = 0 := hmem
    simp [dotProduct, Pi.single_apply] at hdot
    exact hj₀ hdot
  have hV_finrank_lt : Module.finrank ℚ V < n := by
    have hlt : Module.finrank ℚ V < Module.finrank ℚ (Fin n → ℚ) :=
      Submodule.finrank_lt hV_ne_top
    simpa [Module.finrank_pi] using hlt
  -- Extract a linearly independent subset of rows spanning the row space of `AQ`.
  let s : Set (Fin n → ℚ) := Set.range AQ
  obtain ⟨S, hS_sub, hS_span, hS_li⟩ := exists_linearIndependent ℚ s
  have hS_fin : S.Finite := (Set.finite_range AQ).subset hS_sub
  let Sf : Finset (Fin n → ℚ) := hS_fin.toFinset
  have hSf_coe : (Sf : Set (Fin n → ℚ)) = S := Set.Finite.coe_toFinset hS_fin
  have hS_le_V : Submodule.span ℚ S ≤ V := by
    rw [Submodule.span_le]
    intro w hw
    rcases hS_sub hw with ⟨i, rfl⟩
    change (AQ *ᵥ v) i = 0
    rw [hAv]
    rfl
  let r : ℕ := Sf.card
  have hr_eq : Module.finrank ℚ (Submodule.span ℚ S) = r := by
    let _ : Fintype S := hS_fin.fintype
    have h1 : Module.finrank ℚ (Submodule.span ℚ S) = Fintype.card S := by
      have h := finrank_span_eq_card (R := ℚ) hS_li
      rwa [Subtype.range_coe] at h
    have h2 : Fintype.card S = r := by
      simp [r, Sf]
    exact h1.trans h2
  have hr_lt : r < n := by
    have hle : Module.finrank ℚ (Submodule.span ℚ S) ≤ Module.finrank ℚ V :=
      Submodule.finrank_mono hS_le_V
    omega
  -- Case 1: `r = 0` means `AQ = 0`, hence `A = 0`, and a unit vector works.
  by_cases hr0 : r = 0
  · have hS_empty : S = ∅ := by
      rw [← hSf_coe]
      have : Sf = ∅ := Finset.card_eq_zero.mp hr0
      simp [this]
    have hA_zero : A = 0 := by
      ext i j
      have hrow_mem : AQ i ∈ Submodule.span ℚ s := Submodule.subset_span ⟨i, rfl⟩
      rw [← hS_span, hS_empty, Submodule.span_empty, Submodule.mem_bot] at hrow_mem
      have hij : AQ i j = 0 := congr_fun hrow_mem j
      simpa [AQ, Matrix.map_apply] using hij
    refine ⟨Pi.single j₀ (1 : ℤ), ?_, ?_, ?_⟩
    · intro h0
      have := congr_fun h0 j₀
      simp at this
    · rw [hA_zero, Matrix.zero_mulVec]
    · intro j
      have hbase : 1 ≤ n * max 1 H := by
        have h1 : 1 ≤ max 1 H := le_max_left 1 H
        exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      have hpow : 1 ≤ (n * max 1 H) ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
      by_cases hj : j = j₀
      · subst hj; simpa using hpow
      · simp [Pi.single_eq_of_ne hj]
  -- Case 2: `0 < r < n`. Form the `r × n` submatrix of `A` from the rows in `Sf`.
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    let eS : Fin r ≃ Sf := (Fintype.equivFinOfCardEq (by simp [r])).symm
    have hrow_ex : ∀ k : Fin r, ∃ i : Fin M, AQ i = (eS k).1 := fun k =>
      hS_sub (by rw [← hSf_coe]; exact (eS k).2)
    choose rowIdx hrowIdx using hrow_ex
    let B : Matrix (Fin r) (Fin n) ℤ := fun k j => A (rowIdx k) j
    have hB : ∀ k j, (B k j).natAbs ≤ H := fun k j => hA (rowIdx k) j
    obtain ⟨t, ht0, hBt, ht_pow⟩ := siegel_int_kernel_pow_bound B H hr_pos hr_lt hB
    refine ⟨t, ht0, ?_, ?_⟩
    · -- Lift `B *ᵥ t = 0` to `A *ᵥ t = 0` via row-space spanning over `ℚ`.
      let tQ : Fin n → ℚ := fun j => (t j : ℚ)
      let K : Submodule ℚ (Fin n → ℚ) :=
        { carrier := {w | dotProduct w tQ = 0}
          add_mem' := fun {x y} hx hy => by
            change dotProduct (x + y) tQ = 0
            rw [add_dotProduct, hx, hy, add_zero]
          zero_mem' := by change dotProduct 0 tQ = 0; simp
          smul_mem' := fun c {x} hx => by
            change dotProduct (c • x) tQ = 0
            rw [smul_dotProduct, hx, smul_zero] }
      have hS_le_K : Submodule.span ℚ S ≤ K := by
        rw [Submodule.span_le]
        intro w hw
        have hw_f : w ∈ Sf := by rwa [← hSf_coe] at hw
        let k : Fin r := eS.symm ⟨w, hw_f⟩
        have hwk : AQ (rowIdx k) = w := by
          simpa [k] using hrowIdx k
        rw [← hwk]
        change dotProduct (AQ (rowIdx k)) tQ = 0
        have hBk : (B *ᵥ t) k = 0 := congr_fun hBt k
        have hcast : ((B *ᵥ t) k : ℚ) = dotProduct (AQ (rowIdx k)) tQ := by
          simp [Matrix.mulVec, dotProduct, B, AQ, tQ]
        rw [← hcast, hBk, Int.cast_zero]
      ext i
      have hi_mem : AQ i ∈ K := by
        apply hS_le_K
        rw [hS_span]
        exact Submodule.subset_span ⟨i, rfl⟩
      have hcast : ((A *ᵥ t) i : ℚ) = dotProduct (AQ i) tQ := by
        simp [Matrix.mulVec, dotProduct, AQ, tQ]
      exact Int.cast_eq_zero.mp (hcast.trans hi_mem)
    · -- Convert `|(t j)| ^ (n - r) ≤ (n * max 1 H) ^ r` to `|(t j)| ≤ (n * max 1 H) ^ (n - 1)`.
      intro j
      have hle1 : (t j).natAbs ≤ (t j).natAbs ^ (n - r) := by
        rcases Nat.eq_zero_or_pos (t j).natAbs with h0 | hpos
        · rw [h0]; exact Nat.zero_le _
        · exact Nat.le_self_pow (by omega) _
      have hbase_pos : 1 ≤ n * max 1 H :=
        Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by have := le_max_left 1 H; omega))
      have hle2 : (n * max 1 H) ^ r ≤ (n * max 1 H) ^ (n - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact le_trans hle1 (le_trans (ht_pow j) hle2)

/-! ### 2. Homogeneous Ternary Monomial Indexing and Product Bounds -/

/-- Construct a ternary exponent vector `(a, b, c) : Fin 3 →₀ ℕ`. -/
noncomputable def ternMonom (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

@[simp]
lemma ternMonom_apply_zero (a b c : ℕ) : ternMonom a b c 0 = a := by
  simp [ternMonom]

@[simp]
lemma ternMonom_apply_one (a b c : ℕ) : ternMonom a b c 1 = b := by
  simp [ternMonom]

@[simp]
lemma ternMonom_apply_two (a b c : ℕ) : ternMonom a b c 2 = c := by
  simp [ternMonom]

lemma ternMonom_eta (e : Fin 3 →₀ ℕ) : ternMonom (e 0) (e 1) (e 2) = e := by
  ext i
  fin_cases i <;> simp

/-- Finset of all ternary exponents of total degree exactly `m`. -/
noncomputable def ternMonoms (m : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p => p.1 + p.2 ≤ m)).image
    (fun p => ternMonom p.1 p.2 (m - p.1 - p.2))

lemma mem_ternMonoms_iff {m : ℕ} {e : Fin 3 →₀ ℕ} :
    e ∈ ternMonoms m ↔ e 0 + e 1 + e 2 = m := by
  constructor
  · intro he
    rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_filter] at hab
    simp only [ternMonom_apply_zero, ternMonom_apply_one, ternMonom_apply_two]
    omega
  · intro hsum
    rw [ternMonoms, Finset.mem_image]
    refine ⟨(e 0, e 1), ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      omega
    · have h2 : m - e 0 - e 1 = e 2 := by omega
      rw [h2, ternMonom_eta]

lemma card_ternMonoms_le (m : ℕ) : (ternMonoms m).card ≤ (m + 1) ^ 2 := by
  unfold ternMonoms
  calc
    (((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p => p.1 + p.2 ≤ m)).image
        (fun p => ternMonom p.1 p.2 (m - p.1 - p.2))).card
      ≤ ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p => p.1 + p.2 ≤ m)).card :=
        Finset.card_image_le
    _ ≤ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).card := Finset.card_filter_le _ _
    _ = (m + 1) ^ 2 := by simp [Finset.card_product, sq]

lemma support_subset_ternMonoms {R : Type*} [CommSemiring R] {P : MvPolynomial (Fin 3) R} {m : ℕ}
    (hP : P.IsHomogeneous m) : P.support ⊆ ternMonoms m := by
  intro e he
  rw [mem_ternMonoms_iff]
  have hdeg := hP (MvPolynomial.mem_support_iff.mp he)
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using hdeg

lemma isHomogeneous_monomial_of_mem_ternMonoms {R : Type*} [CommSemiring R] {m : ℕ}
    {e : Fin 3 →₀ ℕ} (he : e ∈ ternMonoms m) (c : R) :
    (MvPolynomial.monomial e c).IsHomogeneous m := by
  have hsum : e 0 + e 1 + e 2 = m := mem_ternMonoms_iff.mp he
  intro e' he'
  have hne : e = e' := by
    by_contra h
    exact he' (by simp [MvPolynomial.coeff_monomial, h])
  subst hne
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using hsum

/-- Coefficient height bound for the product of two ternary integer polynomials where the first
is homogeneous of degree `k`: `maxCoeff3 (P * Q) ≤ (k + 1) ^ 2 * maxCoeff3 P * maxCoeff3 Q`. -/
theorem maxCoeff3_mul_le {P Q : IntTernPoly} {k : ℕ} (hP : P.IsHomogeneous k) :
    maxCoeff3 (P * Q) ≤ (k + 1) ^ 2 * maxCoeff3 P * maxCoeff3 Q := by
  classical
  unfold maxCoeff3
  refine Finset.sup_le fun e _ => ?_
  rw [MvPolynomial.coeff_mul]
  let S := (Finset.antidiagonal e).filter (fun x => x.1 ∈ P.support)
  have hsum_eq :
      ∑ x ∈ Finset.antidiagonal e, P.coeff x.1 * Q.coeff x.2 =
        ∑ x ∈ S, P.coeff x.1 * Q.coeff x.2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro x _ hxnot
    have hnot : x.1 ∉ P.support := by
      intro hmem
      exact hxnot (Finset.mem_filter.mpr ⟨‹_›, hmem⟩)
    rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
  rw [hsum_eq]
  have hcard_S : S.card ≤ (k + 1) ^ 2 := by
    have hinj : Set.InjOn Prod.fst (S : Set ((Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ))) := by
      intro x hx y hy hfst
      have hx' := (Finset.mem_filter.mp hx).1
      have hy' := (Finset.mem_filter.mp hy).1
      rw [Finset.mem_antidiagonal] at hx' hy'
      ext i
      · exact congr_fun (congr_arg DFunLike.coe hfst) i
      · have hx2 : x.1 i + x.2 i = e i := by simpa using congr_fun (congr_arg DFunLike.coe hx') i
        have hy2 : y.1 i + y.2 i = e i := by simpa using congr_fun (congr_arg DFunLike.coe hy') i
        have h1 : x.1 i = y.1 i := congr_fun (congr_arg DFunLike.coe hfst) i
        omega
    have himg : S.image Prod.fst ⊆ ternMonoms k := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
      exact support_subset_ternMonoms hP (Finset.mem_filter.mp hx).2
    calc
      S.card = (S.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (ternMonoms k).card := Finset.card_le_card himg
      _ ≤ (k + 1) ^ 2 := card_ternMonoms_le k
  have habs_sum : ∀ (T : Finset ((Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ))) (f : _ → ℤ),
      (∑ x ∈ T, f x).natAbs ≤ ∑ x ∈ T, (f x).natAbs := by
    intro T f
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
  calc
    (∑ x ∈ S, P.coeff x.1 * Q.coeff x.2).natAbs
      ≤ ∑ x ∈ S, (P.coeff x.1 * Q.coeff x.2).natAbs := habs_sum S _
    _ ≤ ∑ _x ∈ S, maxCoeff3 P * maxCoeff3 Q := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (natAbs_coeff_le_maxCoeff3 P x.1) (natAbs_coeff_le_maxCoeff3 Q x.2)
    _ = S.card * (maxCoeff3 P * maxCoeff3 Q) := by simp
    _ ≤ (k + 1) ^ 2 * (maxCoeff3 P * maxCoeff3 Q) := Nat.mul_le_mul_right _ hcard_S
    _ = (k + 1) ^ 2 * maxCoeff3 P * maxCoeff3 Q := by ring

lemma natAbs_coeff_mul_monomial_one_le (F : IntTernPoly) (m e : Fin 3 →₀ ℕ) :
    ((F * MvPolynomial.monomial m (1 : ℤ)).coeff e).natAbs ≤ maxCoeff3 F := by
  by_cases hm : m ≤ e
  · have hcoeff : (F * MvPolynomial.monomial m (1 : ℤ)).coeff e = F.coeff (e - m) := by
      have heq : e = (e - m) + m := (tsub_add_cancel_of_le hm).symm
      conv_lhs => rw [heq]
      rw [MvPolynomial.coeff_mul_monomial, mul_one]
    rw [hcoeff]
    exact natAbs_coeff_le_maxCoeff3 F (e - m)
  · have hcoeff : (F * MvPolynomial.monomial m (1 : ℤ)).coeff e = 0 := by
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      by_cases hx2 : x.2 = m
      · exfalso
        apply hm
        rw [← hx, ← hx2]
        exact le_add_left le_rfl
      · simp [MvPolynomial.coeff_monomial, Ne.symm hx2]
    rw [hcoeff]
    simp

/-! ### 3. Effective Conic Implicitization (Lemma 4, Step 3) -/

private lemma cast_intTernPoly_coeff (P : IntTernPoly) (e : Fin 3 →₀ ℕ) :
    (MvPolynomial.map (Int.castRingHom ℚ) P).coeff e = (P.coeff e : ℚ) := by
  simp [MvPolynomial.coeff_map]

/-- **Effective Conic Implicitization (Lemma 4, Step 3)**:
Suppose `F ∈ ℤ[X₀, X₁, X₂]` is a nonzero homogeneous polynomial of degree `d` with
`maxCoeff3 F ≤ HF`, and `P₀, P₁, P₂ ∈ ℤ[X₀, X₁, X₂]` are homogeneous polynomials of degree `k`
(`2 * k ≥ d`) with `maxCoeff3 Pᵢ ≤ HP`. If `(P₀, P₁, P₂)` satisfies a nontrivial homogeneous
quadratic relation modulo `F` over `ℚ`, then it satisfies a nontrivial **integer** ternary conic
relation
  `a P₀² + b P₀ P₁ + c P₁² + d' P₀ P₂ + e P₁ P₂ + f P₂² = F * R`
with explicit coefficient height bound
  `max(|a|, |b|, |c|, |d'|, |e|, |f|) ≤ (N * max 1 H_mat) ^ (N - 1)`,
where `N = 6 + (2 * k - d + 1) ^ 2` and `H_mat = max HF ((k + 1) ^ 2 * HP ^ 2)`. -/
theorem effective_conic_implicitization
    (F P₀ P₁ P₂ : IntTernPoly) {d k HF HP : ℕ}
    (hF_ne : F ≠ 0) (hF_hom : F.IsHomogeneous d) (hFH : maxCoeff3 F ≤ HF)
    (hP0_hom : P₀.IsHomogeneous k) (hP1_hom : P₁.IsHomogeneous k) (hP2_hom : P₂.IsHomogeneous k)
    (hP0H : maxCoeff3 P₀ ≤ HP) (hP1H : maxCoeff3 P₁ ≤ HP) (hP2H : maxCoeff3 P₂ ≤ HP)
    (h2k : d ≤ 2 * k)
    (hrat : ∃ (q : Fin 6 → ℚ) (RQ : MvPolynomial (Fin 3) ℚ),
      q ≠ 0 ∧ RQ.IsHomogeneous (2 * k - d) ∧
      let fQ : IntTernPoly →+* MvPolynomial (Fin 3) ℚ := MvPolynomial.map (Int.castRingHom ℚ)
      MvPolynomial.C (q 0) * (fQ P₀ * fQ P₀) +
      MvPolynomial.C (q 1) * (fQ P₀ * fQ P₁) +
      MvPolynomial.C (q 2) * (fQ P₁ * fQ P₁) +
      MvPolynomial.C (q 3) * (fQ P₀ * fQ P₂) +
      MvPolynomial.C (q 4) * (fQ P₁ * fQ P₂) +
      MvPolynomial.C (q 5) * (fQ P₂ * fQ P₂) = fQ F * RQ) :
    ∃ (a b c d' e f : ℤ) (R : IntTernPoly),
      (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d' ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) ∧
      R.IsHomogeneous (2 * k - d) ∧
      MvPolynomial.C a * (P₀ * P₀) + MvPolynomial.C b * (P₀ * P₁) +
        MvPolynomial.C c * (P₁ * P₁) + MvPolynomial.C d' * (P₀ * P₂) +
        MvPolynomial.C e * (P₁ * P₂) + MvPolynomial.C f * (P₂ * P₂) = F * R ∧
      (∀ x y z : ℤ, evalInt3 F x y z = 0 →
        ternaryQuad a b c d' e f (evalInt3 P₀ x y z, evalInt3 P₁ x y z, evalInt3 P₂ x y z) = 0) ∧
      let N := 6 + (2 * k - d + 1) ^ 2
      let H_mat := max HF ((k + 1) ^ 2 * HP ^ 2)
      a.natAbs ≤ (N * max 1 H_mat) ^ (N - 1) ∧
      b.natAbs ≤ (N * max 1 H_mat) ^ (N - 1) ∧
      c.natAbs ≤ (N * max 1 H_mat) ^ (N - 1) ∧
      d'.natAbs ≤ (N * max 1 H_mat) ^ (N - 1) ∧
      e.natAbs ≤ (N * max 1 H_mat) ^ (N - 1) ∧
      f.natAbs ≤ (N * max 1 H_mat) ^ (N - 1) := by
  classical
  rcases hrat with ⟨q, RQ, hq0, hRQ_hom, hRQ_eq⟩
  let Q : Fin 6 → IntTernPoly := fun j =>
    match j with
    | ⟨0, _⟩ => P₀ * P₀
    | ⟨1, _⟩ => P₀ * P₁
    | ⟨2, _⟩ => P₁ * P₁
    | ⟨3, _⟩ => P₀ * P₂
    | ⟨4, _⟩ => P₁ * P₂
    | ⟨5, _⟩ => P₂ * P₂
  have hQ_hom : ∀ j : Fin 6, (Q j).IsHomogeneous (2 * k) := by
    intro j
    have h2k_eq : k + k = 2 * k := by ring
    fin_cases j
    · simpa [Q, h2k_eq] using hP0_hom.mul hP0_hom
    · simpa [Q, h2k_eq] using hP0_hom.mul hP1_hom
    · simpa [Q, h2k_eq] using hP1_hom.mul hP1_hom
    · simpa [Q, h2k_eq] using hP0_hom.mul hP2_hom
    · simpa [Q, h2k_eq] using hP1_hom.mul hP2_hom
    · simpa [Q, h2k_eq] using hP2_hom.mul hP2_hom
  let H_mat : ℕ := max HF ((k + 1) ^ 2 * HP ^ 2)
  have hQ_bound : ∀ j : Fin 6, maxCoeff3 (Q j) ≤ H_mat := by
    intro j
    refine le_trans ?_ (le_max_right HF ((k + 1) ^ 2 * HP ^ 2))
    fin_cases j <;> dsimp only [Q]
    · calc maxCoeff3 (P₀ * P₀) ≤ (k + 1) ^ 2 * maxCoeff3 P₀ * maxCoeff3 P₀ := maxCoeff3_mul_le hP0_hom
        _ ≤ (k + 1) ^ 2 * HP * HP := Nat.mul_le_mul (Nat.mul_le_mul_left _ hP0H) hP0H
        _ = (k + 1) ^ 2 * HP ^ 2 := by ring
    · calc maxCoeff3 (P₀ * P₁) ≤ (k + 1) ^ 2 * maxCoeff3 P₀ * maxCoeff3 P₁ := maxCoeff3_mul_le hP0_hom
        _ ≤ (k + 1) ^ 2 * HP * HP := Nat.mul_le_mul (Nat.mul_le_mul_left _ hP0H) hP1H
        _ = (k + 1) ^ 2 * HP ^ 2 := by ring
    · calc maxCoeff3 (P₁ * P₁) ≤ (k + 1) ^ 2 * maxCoeff3 P₁ * maxCoeff3 P₁ := maxCoeff3_mul_le hP1_hom
        _ ≤ (k + 1) ^ 2 * HP * HP := Nat.mul_le_mul (Nat.mul_le_mul_left _ hP1H) hP1H
        _ = (k + 1) ^ 2 * HP ^ 2 := by ring
    · calc maxCoeff3 (P₀ * P₂) ≤ (k + 1) ^ 2 * maxCoeff3 P₀ * maxCoeff3 P₂ := maxCoeff3_mul_le hP0_hom
        _ ≤ (k + 1) ^ 2 * HP * HP := Nat.mul_le_mul (Nat.mul_le_mul_left _ hP0H) hP2H
        _ = (k + 1) ^ 2 * HP ^ 2 := by ring
    · calc maxCoeff3 (P₁ * P₂) ≤ (k + 1) ^ 2 * maxCoeff3 P₁ * maxCoeff3 P₂ := maxCoeff3_mul_le hP1_hom
        _ ≤ (k + 1) ^ 2 * HP * HP := Nat.mul_le_mul (Nat.mul_le_mul_left _ hP1H) hP2H
        _ = (k + 1) ^ 2 * HP ^ 2 := by ring
    · calc maxCoeff3 (P₂ * P₂) ≤ (k + 1) ^ 2 * maxCoeff3 P₂ * maxCoeff3 P₂ := maxCoeff3_mul_le hP2_hom
        _ ≤ (k + 1) ^ 2 * HP * HP := Nat.mul_le_mul (Nat.mul_le_mul_left _ hP2H) hP2H
        _ = (k + 1) ^ 2 * HP ^ 2 := by ring
  let S_eq := ternMonoms (2 * k)
  let S_R := ternMonoms (2 * k - d)
  let M := S_eq.card
  let nR := S_R.card
  let n := 6 + nR
  let e_eq : Fin M ≃ S_eq := (Fintype.equivFinOfCardEq (by simp [M])).symm
  let e_R : Fin nR ≃ S_R := (Fintype.equivFinOfCardEq (by simp [nR])).symm
  -- Build the `M × n` integer matrix for `∑ q_j Q_j - F * R = 0`.
  let A : Matrix (Fin M) (Fin n) ℤ := fun i j =>
    if hj : j.1 < 6 then
      (Q ⟨j.1, hj⟩).coeff (e_eq i).1
    else
      -((F * MvPolynomial.monomial (e_R ⟨j.1 - 6, by omega⟩).1 (1 : ℤ)).coeff (e_eq i).1)
  have hA_bound : ∀ i j, (A i j).natAbs ≤ H_mat := by
    intro i j
    dsimp only [A]
    split_ifs with hj
    · exact le_trans (natAbs_coeff_le_maxCoeff3 (Q ⟨j.1, hj⟩) _) (hQ_bound _)
    · rw [Int.natAbs_neg]
      exact le_trans (natAbs_coeff_mul_monomial_one_le F _ _)
        (le_trans hFH (le_max_left HF _))
  -- Construct the nontrivial rational kernel vector from `(q, RQ)`.
  let v : Fin n → ℚ := fun j =>
    if hj : j.1 < 6 then q ⟨j.1, hj⟩
    else RQ.coeff (e_R ⟨j.1 - 6, by omega⟩).1
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hq0
    ext j
    have := congr_fun hv0 ⟨j.1, by omega⟩
    simpa [v, j.2] using this
  have hAv : A.map (Int.castRingHom ℚ) *ᵥ v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom, Pi.zero_apply]
    let fQ : IntTernPoly →+* MvPolynomial (Fin 3) ℚ := MvPolynomial.map (Int.castRingHom ℚ)
    have hcoeff_i := congr_arg (fun P => P.coeff (e_eq i).1) hRQ_eq
    have hRQ_sum : RQ = ∑ idx : Fin nR, MvPolynomial.monomial (e_R idx).1 (RQ.coeff (e_R idx).1) := by
      conv_lhs => rw [MvPolynomial.as_sum RQ]
      have hsub : RQ.support ⊆ S_R := support_subset_ternMonoms hRQ_hom
      rw [Finset.sum_subset hsub (fun m _ hm => by
        rw [MvPolynomial.notMem_support_iff.mp hm]; simp)]
      rw [← Finset.sum_coe_sort S_R (fun m => MvPolynomial.monomial m (RQ.coeff m))]
      exact (Equiv.sum_comp e_R (fun m : S_R => MvPolynomial.monomial m.1 (RQ.coeff m.1))).symm
    have hRHS : (fQ F * RQ).coeff (e_eq i).1 =
        ∑ idx : Fin nR,
          ((F * MvPolynomial.monomial (e_R idx).1 (1 : ℤ)).coeff (e_eq i).1 : ℚ) *
            RQ.coeff (e_R idx).1 := by
      conv_lhs => rw [hRQ_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      have hmon : MvPolynomial.monomial (e_R idx).1 (RQ.coeff (e_R idx).1) =
          MvPolynomial.C (RQ.coeff (e_R idx).1) * MvPolynomial.monomial (e_R idx).1 (1 : ℚ) := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [hmon, mul_left_comm, MvPolynomial.coeff_C_mul, mul_comm]
      congr 1
      have hmap_mon : fQ (F * MvPolynomial.monomial (e_R idx).1 (1 : ℤ)) =
          fQ F * MvPolynomial.monomial (e_R idx).1 (1 : ℚ) := by
        simp [fQ, map_mul, MvPolynomial.map_monomial]
      rw [← hmap_mon, cast_intTernPoly_coeff]
    have hLHS :
        (MvPolynomial.C (q 0) * (fQ P₀ * fQ P₀) +
         MvPolynomial.C (q 1) * (fQ P₀ * fQ P₁) +
         MvPolynomial.C (q 2) * (fQ P₁ * fQ P₁) +
         MvPolynomial.C (q 3) * (fQ P₀ * fQ P₂) +
         MvPolynomial.C (q 4) * (fQ P₁ * fQ P₂) +
         MvPolynomial.C (q 5) * (fQ P₂ * fQ P₂)).coeff (e_eq i).1 =
        ∑ j : Fin 6, ((Q j).coeff (e_eq i).1 : ℚ) * q j := by
      simp only [Fin.sum_univ_six, Q, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul]
      have hm : ∀ P₁' P₂' : IntTernPoly,
          (fQ P₁' * fQ P₂').coeff (e_eq i).1 = ((P₁' * P₂').coeff (e_eq i).1 : ℚ) := by
        intro P₁' P₂'
        rw [← map_mul, cast_intTernPoly_coeff]
      simp only [hm]
      ring
    -- Split `∑ j : Fin (6 + nR)` into `Fin 6` and `Fin nR`.
    have hsplit :
        ∑ j : Fin n, ((A i j : ℤ) : ℚ) * v j =
          (∑ j : Fin 6, ((Q j).coeff (e_eq i).1 : ℚ) * q j) -
          (∑ idx : Fin nR,
            ((F * MvPolynomial.monomial (e_R idx).1 (1 : ℤ)).coeff (e_eq i).1 : ℚ) *
              RQ.coeff (e_R idx).1) := by
      have hsum_add : ∑ j : Fin n, ((A i j : ℤ) : ℚ) * v j =
          (∑ j : Fin 6, ((A i (Fin.castAdd nR j) : ℤ) : ℚ) * v (Fin.castAdd nR j)) +
          (∑ idx : Fin nR, ((A i (Fin.natAdd 6 idx) : ℤ) : ℚ) * v (Fin.natAdd 6 idx)) :=
        Fin.sum_univ_add (a := 6) (b := nR) (fun j => ((A i j : ℤ) : ℚ) * v j)
      rw [hsum_add, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp [A, v]
      · refine Finset.sum_congr rfl fun idx _ => ?_
        simp [A, v]
    rw [hsplit, ← hLHS, ← hRHS, hcoeff_i, sub_self]
  -- Apply rank-deficient Siegel's Lemma.
  obtain ⟨t, ht0, hAt, ht_bound⟩ := siegel_int_kernel_of_exists_rat_ne_zero A H_mat hA_bound ⟨v, hv_ne, hAv⟩
  let a : ℤ := t ⟨0, by omega⟩
  let b : ℤ := t ⟨1, by omega⟩
  let c : ℤ := t ⟨2, by omega⟩
  let d' : ℤ := t ⟨3, by omega⟩
  let e : ℤ := t ⟨4, by omega⟩
  let f : ℤ := t ⟨5, by omega⟩
  let R : IntTernPoly := ∑ idx : Fin nR, MvPolynomial.monomial (e_R idx).1 (t ⟨6 + idx.1, by omega⟩)
  have hR_hom : R.IsHomogeneous (2 * k - d) := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun idx _ => ?_
    exact isHomogeneous_monomial_of_mem_ternMonoms (e_R idx).2 _
  let L : IntTernPoly :=
    MvPolynomial.C a * (P₀ * P₀) + MvPolynomial.C b * (P₀ * P₁) +
    MvPolynomial.C c * (P₁ * P₁) + MvPolynomial.C d' * (P₀ * P₂) +
    MvPolynomial.C e * (P₁ * P₂) + MvPolynomial.C f * (P₂ * P₂)
  have hL_hom : L.IsHomogeneous (2 * k) := by
    have hc : ∀ (x : ℤ) (j : Fin 6), (MvPolynomial.C x * Q j).IsHomogeneous (2 * k) := by
      intro x j
      simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) x).mul (hQ_hom j)
    exact (((((hc a 0).add (hc b 1)).add (hc c 2)).add (hc d' 3)).add (hc e 4)).add (hc f 5)
  have hFR_hom : (F * R).IsHomogeneous (2 * k) := by
    have hsum : d + (2 * k - d) = 2 * k := by omega
    simpa [hsum] using hF_hom.mul hR_hom
  have hEq : L = F * R := by
    ext m
    by_cases hm : m ∈ S_eq
    · let i : Fin M := e_eq.symm ⟨m, hm⟩
      have hmi : (e_eq i).1 = m := by simp [i]
      have hAt_i : (A *ᵥ t) i = 0 := congr_fun hAt i
      simp only [Matrix.mulVec, dotProduct] at hAt_i
      have hAt_split :
          (∑ j : Fin 6, A i (Fin.castAdd nR j) * t (Fin.castAdd nR j)) +
          (∑ idx : Fin nR, A i (Fin.natAdd 6 idx) * t (Fin.natAdd 6 idx)) = 0 := by
        rw [← Fin.sum_univ_add (a := 6) (b := nR) (fun j => A i j * t j)]
        exact hAt_i
      have hL_coeff : L.coeff m = ∑ j : Fin 6, A i (Fin.castAdd nR j) * t (Fin.castAdd nR j) := by
        simp only [Fin.sum_univ_six, L, A, Q, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          MvPolynomial.coeff_C_mul, Fin.val_castAdd, hmi, a, b, c, d', e, f,
          Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
        have h3 : (3 : Fin 6).1 = 3 := rfl
        have h4 : (4 : Fin 6).1 = 4 := rfl
        have h5 : (5 : Fin 6).1 = 5 := rfl
        have hc0 : (⟨0, by omega⟩ : Fin n) = Fin.castAdd nR 0 := rfl
        have hc1 : (⟨1, by omega⟩ : Fin n) = Fin.castAdd nR 1 := rfl
        have hc2 : (⟨2, by omega⟩ : Fin n) = Fin.castAdd nR 2 := rfl
        have hc3 : (⟨3, by omega⟩ : Fin n) = Fin.castAdd nR 3 := rfl
        have hc4 : (⟨4, by omega⟩ : Fin n) = Fin.castAdd nR 4 := rfl
        have hc5 : (⟨5, by omega⟩ : Fin n) = Fin.castAdd nR 5 := rfl
        simp only [h3, h4, h5, hc0, hc1, hc2, hc3, hc4, hc5,
          show (0 : ℕ) < 6 by decide, show (1 : ℕ) < 6 by decide,
          show (2 : ℕ) < 6 by decide, show (3 : ℕ) < 6 by decide,
          show (4 : ℕ) < 6 by decide, show (5 : ℕ) < 6 by decide, ↓reduceDIte]
        ring
      have hFR_coeff : (F * R).coeff m =
          -(∑ idx : Fin nR, A i (Fin.natAdd 6 idx) * t (Fin.natAdd 6 idx)) := by
        have hFR_sum : F * R =
            ∑ idx : Fin nR, MvPolynomial.C (t ⟨6 + idx.1, by omega⟩) *
              (F * MvPolynomial.monomial (e_R idx).1 (1 : ℤ)) := by
          simp only [R, Finset.mul_sum]
          refine Finset.sum_congr rfl fun idx _ => ?_
          have hmon : MvPolynomial.monomial (e_R idx).1 (t ⟨6 + idx.1, by omega⟩) =
              MvPolynomial.C (t ⟨6 + idx.1, by omega⟩) * MvPolynomial.monomial (e_R idx).1 (1 : ℤ) := by
            rw [MvPolynomial.C_mul_monomial, mul_one]
          rw [hmon, mul_left_comm]
        rw [hFR_sum, MvPolynomial.coeff_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun idx _ => ?_
        have hnot : ¬ (Fin.natAdd 6 idx).1 < 6 := by simp
        have hsub : (Fin.natAdd 6 idx).1 - 6 = idx.1 := by simp
        have hidx : (⟨6 + idx.1, by omega⟩ : Fin n) = Fin.natAdd 6 idx := by ext; simp
        rw [MvPolynomial.coeff_C_mul, hidx]
        simp only [A, hnot, hsub, hmi, ↓reduceDIte]
        ring
      rw [hL_coeff, hFR_coeff]
      linarith [hAt_split]
    · have hL0 : L.coeff m = 0 :=
        MvPolynomial.notMem_support_iff.mp (fun hmem => hm (support_subset_ternMonoms hL_hom hmem))
      have hFR0 : (F * R).coeff m = 0 :=
        MvPolynomial.notMem_support_iff.mp (fun hmem => hm (support_subset_ternMonoms hFR_hom hmem))
      rw [hL0, hFR0]
  -- Non-vanishing of `(a, b, c, d', e, f)`: if all 6 vanish, then `F * R = 0 ⇒ R = 0 ⇒ t = 0`.
  have hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d' ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨ha, hb, hc, hd', he, hf⟩
    have hL0 : L = 0 := by simp [L, ha, hb, hc, hd', he, hf]
    have hFR0 : F * R = 0 := hEq.symm.trans hL0
    have hR0 : R = 0 := (mul_eq_zero.mp hFR0).resolve_left hF_ne
    apply ht0
    ext j
    simp only [Pi.zero_apply]
    by_cases hj : j.1 < 6
    · have hfin : j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ ∨ j = ⟨2, by omega⟩ ∨
          j = ⟨3, by omega⟩ ∨ j = ⟨4, by omega⟩ ∨ j = ⟨5, by omega⟩ := by
        rcases j with ⟨jv, hjv⟩
        interval_cases jv <;> simp
      rcases hfin with h | h | h | h | h | h <;> rwa [h]
    · let idx : Fin nR := ⟨j.1 - 6, by omega⟩
      have hj_eq : j = ⟨6 + idx.1, by omega⟩ := by ext; simp [idx]; omega
      have hcoeff_R : R.coeff (e_R idx).1 = t ⟨6 + idx.1, by omega⟩ := by
        simp only [R, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        rw [Finset.sum_eq_single idx]
        · simp
        · intro b _ hb
          have hne_e : (e_R b).1 ≠ (e_R idx).1 := fun h => hb (e_R.injective (Subtype.ext h))
          simp [hne_e]
        · intro h; exact absurd (Finset.mem_univ idx) h
      have h0 : R.coeff (e_R idx).1 = 0 := by rw [hR0]; simp
      rw [hj_eq, ← hcoeff_R, h0]
  -- Monotonicity from `n = 6 + nR ≤ N = 6 + (2 * k - d + 1) ^ 2`.
  let N : ℕ := 6 + (2 * k - d + 1) ^ 2
  have hn_le_N : n ≤ N := Nat.add_le_add_left (card_ternMonoms_le (2 * k - d)) 6
  have hmono : (n * max 1 H_mat) ^ (n - 1) ≤ (N * max 1 H_mat) ^ (N - 1) := by
    have hbase : n * max 1 H_mat ≤ N * max 1 H_mat := Nat.mul_le_mul_right _ hn_le_N
    have hN_pos : 1 ≤ N * max 1 H_mat :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by have := le_max_left 1 H_mat; omega))
    calc
      (n * max 1 H_mat) ^ (n - 1) ≤ (N * max 1 H_mat) ^ (n - 1) := Nat.pow_le_pow_left hbase _
      _ ≤ (N * max 1 H_mat) ^ (N - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨a, b, c, d', e, f, R, hne, hR_hom, hEq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z hFxyz
    have hev := congr_arg (fun P => evalInt3 P x y z) hEq
    simp only [L, evalInt3, map_add, map_mul, MvPolynomial.eval_C] at hev
    unfold evalInt3 at hFxyz
    unfold ternaryQuad evalInt3
    dsimp only
    rw [hFxyz, zero_mul] at hev
    linear_combination hev
  · exact le_trans (ht_bound ⟨0, by omega⟩) hmono
  · exact le_trans (ht_bound ⟨1, by omega⟩) hmono
  · exact le_trans (ht_bound ⟨2, by omega⟩) hmono
  · exact le_trans (ht_bound ⟨3, by omega⟩) hmono
  · exact le_trans (ht_bound ⟨4, by omega⟩) hmono
  · exact le_trans (ht_bound ⟨5, by omega⟩) hmono

/-- Explicit bit-size bound for the integer conic coefficients produced by
`effective_conic_implicitization`: every coefficient has bit-length bounded by
`N * (N.size + max HF.size (2 * HP.size + 2 * k + 6) + 2)`, where
`N = 6 + (2 * k - d + 1) ^ 2`. -/
theorem size_le_of_conic_implicitization_bound {N HF HP k x : ℕ}
    (hx : x ≤ (N * max 1 (max HF ((k + 1) ^ 2 * HP ^ 2))) ^ (N - 1)) :
    x.size ≤ N * (N.size + max HF.size (2 * HP.size + 2 * k + 6) + 3) + 1 := by
  let H_mat := max HF ((k + 1) ^ 2 * HP ^ 2)
  have hk2_sz : ((k + 1) ^ 2).size ≤ 2 * k + 3 := by
    calc
      ((k + 1) ^ 2).size ≤ 2 * (k + 1).size + 1 := nat_size_pow_le (k + 1) 2
      _ ≤ 2 * (k + 1) + 1 := by have := nat_size_le_self (k + 1); omega
      _ = 2 * k + 3 := by omega
  have hHP2_sz : (HP ^ 2).size ≤ 2 * HP.size + 1 := nat_size_pow_le HP 2
  have hprod_sz : ((k + 1) ^ 2 * HP ^ 2).size ≤ 2 * HP.size + 2 * k + 6 := by
    calc
      ((k + 1) ^ 2 * HP ^ 2).size ≤ ((k + 1) ^ 2).size + (HP ^ 2).size := nat_size_mul_le _ _
      _ ≤ (2 * k + 3) + (2 * HP.size + 1) := Nat.add_le_add hk2_sz hHP2_sz
      _ ≤ 2 * HP.size + 2 * k + 6 := by omega
  have hH_sz : (max 1 H_mat).size ≤ max HF.size (2 * HP.size + 2 * k + 6) + 1 := by
    rcases le_total 1 H_mat with h1 | h1
    · rw [max_eq_right h1]
      rcases le_total HF ((k + 1) ^ 2 * HP ^ 2) with h2 | h2
      · simp only [H_mat, max_eq_right h2]
        exact le_trans hprod_sz (by omega)
      · simp only [H_mat, max_eq_left h2]
        exact le_trans (le_max_left HF.size (2 * HP.size + 2 * k + 6)) (Nat.le_succ _)
    · rw [max_eq_left h1]
      simp
  have hbase_sz : (N * max 1 H_mat).size ≤ N.size + max HF.size (2 * HP.size + 2 * k + 6) + 1 := by
    calc
      (N * max 1 H_mat).size ≤ N.size + (max 1 H_mat).size := nat_size_mul_le _ _
      _ ≤ N.size + (max HF.size (2 * HP.size + 2 * k + 6) + 1) := Nat.add_le_add_left hH_sz _
      _ = N.size + max HF.size (2 * HP.size + 2 * k + 6) + 1 := by omega
  calc
    x.size ≤ ((N * max 1 H_mat) ^ (N - 1)).size := Nat.size_le_size hx
    _ ≤ (N - 1) * (N * max 1 H_mat).size + 1 := nat_size_pow_le _ _
    _ ≤ N * (N.size + max HF.size (2 * HP.size + 2 * k + 6) + 3) + 1 := by
        have h1 : N - 1 ≤ N := Nat.sub_le N 1
        have h2 : (N * max 1 H_mat).size ≤ N.size + max HF.size (2 * HP.size + 2 * k + 6) + 3 := by
          omega
        have hmul := Nat.mul_le_mul h1 h2
        omega

end Smale5
