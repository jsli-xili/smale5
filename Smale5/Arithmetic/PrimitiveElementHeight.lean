/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Local.LocalBranchReparam
import Smale5.Geometry.AlgLinearSystemToInt
import Smale5.Parametrization.InfinityDivisorParam
import Mathlib.Analysis.Complex.Basic

/-! # Heights in a primitive element basis

A primitive element and interpolation bounds control the coefficients used to express
algebraic constraints over the integers.
-/

namespace Smale5

open scoped Polynomial

private abbrev QbarP := AlgebraicClosure ℚ

/-! ### 1. Complex Embedding and Galois Invariance of `ℚ̄` -/

/-- `QbarP` is a normal extension of `ℚ`. -/
private lemma normal_rat_qbarP : Normal ℚ QbarP :=
  { toIsAlgebraic := inferInstance
    splits' := fun _ => IsAlgClosed.splits _ }

/-- Any element of `ℚ̄` fixed by every `ℚ`-algebra endomorphism `g : ℚ̄ →ₐ[ℚ] ℚ̄` lies in `ℚ`. -/
theorem exists_rat_of_forall_algHom_eq {z : QbarP}
    (hfix : ∀ g : QbarP →ₐ[ℚ] QbarP, g z = z) :
    ∃ q : ℚ, algebraMap ℚ QbarP q = z := by
  classical
  have : Normal ℚ QbarP := normal_rat_qbarP
  set K : IntermediateField ℚ QbarP := IntermediateField.adjoin ℚ ({z} : Set QbarP)
  have hz_alg : ∀ x ∈ ({z} : Set QbarP), IsIntegral ℚ x := fun x _ =>
    IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic x)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin hz_alg
  have hzK : z ∈ K := IntermediateField.subset_adjoin ℚ {z} (Set.mem_singleton z)
  -- Every embedding `σ : K →ₐ[ℚ] QbarP` sends `⟨z, hzK⟩` to `z`, so `K →ₐ[ℚ] QbarP` is subsingleton.
  have hsub : Subsingleton (K →ₐ[ℚ] QbarP) := by
    constructor
    intro σ₁ σ₂
    apply AlgHom.ext
    intro x
    let E : IntermediateField ℚ QbarP :=
      { carrier := { w : QbarP | (σ₁.liftNormal QbarP) w = (σ₂.liftNormal QbarP) w }
        add_mem' := fun {a b} ha hb => by
          change (σ₁.liftNormal QbarP) (a + b) = (σ₂.liftNormal QbarP) (a + b)
          change (σ₁.liftNormal QbarP) a = (σ₂.liftNormal QbarP) a at ha
          change (σ₁.liftNormal QbarP) b = (σ₂.liftNormal QbarP) b at hb
          rw [map_add, map_add, ha, hb]
        mul_mem' := fun {a b} ha hb => by
          change (σ₁.liftNormal QbarP) (a * b) = (σ₂.liftNormal QbarP) (a * b)
          change (σ₁.liftNormal QbarP) a = (σ₂.liftNormal QbarP) a at ha
          change (σ₁.liftNormal QbarP) b = (σ₂.liftNormal QbarP) b at hb
          rw [map_mul, map_mul, ha, hb]
        inv_mem' := fun {a} ha => by
          change (σ₁.liftNormal QbarP) a⁻¹ = (σ₂.liftNormal QbarP) a⁻¹
          change (σ₁.liftNormal QbarP) a = (σ₂.liftNormal QbarP) a at ha
          rw [map_inv₀, map_inv₀, ha]
        algebraMap_mem' := fun c => by
          change (σ₁.liftNormal QbarP) (algebraMap ℚ QbarP c) =
            (σ₂.liftNormal QbarP) (algebraMap ℚ QbarP c)
          rw [AlgHom.commutes, AlgHom.commutes] }
    have hKE : K ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      rintro w hw
      rw [Set.mem_singleton_iff.mp hw]
      change (σ₁.liftNormal QbarP) z = (σ₂.liftNormal QbarP) z
      rw [hfix (σ₁.liftNormal QbarP), hfix (σ₂.liftNormal QbarP)]
    have h1 := σ₁.liftNormal_commutes QbarP x
    have h2 := σ₂.liftNormal_commutes QbarP x
    have h3 : (σ₁.liftNormal QbarP) x.1 = (σ₂.liftNormal QbarP) x.1 := hKE x.2
    simpa using h1.symm.trans (h3.trans h2)
  have hcard : Module.finrank ℚ K = Fintype.card (K →ₐ[ℚ] QbarP) := (AlgHom.card ℚ K QbarP).symm
  have hcard_le : Module.finrank ℚ K ≤ 1 := by
    rw [hcard]
    exact Fintype.card_le_one_iff_subsingleton.mpr hsub
  have hKbot : K = ⊥ := by
    have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
    exact IntermediateField.finrank_eq_one_iff.mp (by omega)
  rw [hKbot] at hzK
  exact IntermediateField.mem_bot.mp hzK

/-- Any algebraic integer in `ℚ̄` fixed by every `g : ℚ̄ →ₐ[ℚ] ℚ̄` is a rational integer. -/
theorem exists_int_of_forall_algHom_eq_of_isIntegral {z : QbarP}
    (hint : IsIntegral ℤ z) (hfix : ∀ g : QbarP →ₐ[ℚ] QbarP, g z = z) :
    ∃ n : ℤ, (n : QbarP) = z := by
  obtain ⟨q, hq⟩ := exists_rat_of_forall_algHom_eq hfix
  have hint_q : IsIntegral ℤ q := by
    obtain ⟨p, hp_mon, hp_ev⟩ := hint
    refine ⟨p, hp_mon, ?_⟩
    apply (algebraMap ℚ QbarP).injective
    rw [map_zero, ← hp_ev, ← hq]
    rw [Polynomial.hom_eval₂]
    congr 1
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_q
  refine ⟨n, ?_⟩
  rw [← hq, ← hn]
  simp

/-- Polynomial version: if every coefficient of `P ∈ ℚ̄[X]` is an algebraic integer and `P` is
invariant under every `g : ℚ̄ →ₐ[ℚ] ℚ̄`, then `P` lifts to `P_Z ∈ ℤ[X]` of the same `natDegree`. -/
theorem exists_intPoly_of_forall_algHom_map_eq {P : Polynomial QbarP}
    (hint : ∀ k, IsIntegral ℤ (P.coeff k))
    (hfix : ∀ g : QbarP →ₐ[ℚ] QbarP, P.map g.toRingHom = P) :
    ∃ P_Z : ℤ[X], P_Z.map (Int.castRingHom QbarP) = P ∧ P_Z.natDegree = P.natDegree := by
  have hcoeff : ∀ k, ∃ n : ℤ, (n : QbarP) = P.coeff k := fun k =>
    exists_int_of_forall_algHom_eq_of_isIntegral (hint k) fun g => by
      have h := congrArg (fun q : Polynomial QbarP => q.coeff k) (hfix g)
      simpa [Polynomial.coeff_map] using h
  choose c hc using hcoeff
  let P_Z : ℤ[X] := ∑ k ∈ Finset.range (P.natDegree + 1), Polynomial.C (c k) * Polynomial.X ^ k
  have hmap : P_Z.map (Int.castRingHom QbarP) = P := by
    ext k
    rw [Polynomial.coeff_map]
    simp only [P_Z, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k < P.natDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp [hc k]
      · intro j _ hj; simp [hj.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
    · rw [Finset.sum_eq_zero]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k)]
      · intro j hj
        have hne : k ≠ j := by have := Finset.mem_range.mp hj; omega
        simp [hne]
  have hdeg : P_Z.natDegree = P.natDegree := by
    rw [← hmap]
    exact (Polynomial.natDegree_map_eq_of_injective Int.cast_injective P_Z).symm
  exact ⟨P_Z, hmap, hdeg⟩

/-! ### 2. `ℓ¹` Coefficient Norm Bound for Products of Linear Factors over `ℂ` -/

/-- `ℓ¹` norm of the coefficients of a complex polynomial. -/
noncomputable def complexPolyL1Norm (p : ℂ[X]) : ℝ :=
  ∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖

lemma complexPolyL1Norm_nonneg (p : ℂ[X]) : 0 ≤ complexPolyL1Norm p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma coeff_norm_le_complexPolyL1Norm (p : ℂ[X]) (k : ℕ) :
    ‖p.coeff k‖ ≤ complexPolyL1Norm p := by
  by_cases hk : k < p.natDegree + 1
  · exact Finset.single_le_sum (fun i _ => norm_nonneg (p.coeff i)) (Finset.mem_range.mpr hk)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]
    exact complexPolyL1Norm_nonneg p

lemma complexPolyL1Norm_one : complexPolyL1Norm (1 : ℂ[X]) = 1 := by
  simp [complexPolyL1Norm]

lemma complexPolyL1Norm_eq_sum_range {p : ℂ[X]} {N : ℕ} (hN : p.natDegree < N) :
    complexPolyL1Norm p = ∑ i ∈ Finset.range N, ‖p.coeff i‖ := by
  unfold complexPolyL1Norm
  apply Finset.sum_subset (Finset.range_mono (by omega : p.natDegree + 1 ≤ N))
  intro i _ hi
  simp only [Finset.mem_range] at hi
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]

lemma complexPolyL1Norm_mul_X_sub_C_le (p : ℂ[X]) (z : ℂ) :
    complexPolyL1Norm (p * (Polynomial.X - Polynomial.C z)) ≤ (1 + ‖z‖) * complexPolyL1Norm p := by
  have hdeg : (p * (Polynomial.X - Polynomial.C z)).natDegree < p.natDegree + 2 := by
    have h1 : (p * (Polynomial.X - Polynomial.C z)).natDegree ≤
        p.natDegree + (Polynomial.X - Polynomial.C z).natDegree :=
      Polynomial.natDegree_mul_le
    rw [Polynomial.natDegree_X_sub_C] at h1
    omega
  rw [complexPolyL1Norm_eq_sum_range hdeg]
  have hterm : ∀ i ∈ Finset.range (p.natDegree + 2),
      ‖(p * (Polynomial.X - Polynomial.C z)).coeff i‖ ≤
        (if i = 0 then 0 else ‖p.coeff (i - 1)‖) + ‖z‖ * ‖p.coeff i‖ := by
    intro i _
    have hrew : p * (Polynomial.X - Polynomial.C z) = p * Polynomial.X - p * Polynomial.C z := by ring
    rw [hrew, Polynomial.coeff_sub, Polynomial.coeff_mul_C]
    rcases i with _ | j
    · simp only [Polynomial.coeff_mul_X_zero, zero_sub, norm_neg, ↓reduceIte, zero_add, norm_mul,
        mul_comm]
      exact le_refl _
    · simp only [Polynomial.coeff_mul_X, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      calc ‖p.coeff j - p.coeff (j + 1) * z‖
          ≤ ‖p.coeff j‖ + ‖p.coeff (j + 1) * z‖ := norm_sub_le _ _
        _ = ‖p.coeff j‖ + ‖z‖ * ‖p.coeff (j + 1)‖ := by rw [norm_mul, mul_comm]
  calc ∑ i ∈ Finset.range (p.natDegree + 2), ‖(p * (Polynomial.X - Polynomial.C z)).coeff i‖
      ≤ ∑ i ∈ Finset.range (p.natDegree + 2),
          ((if i = 0 then 0 else ‖p.coeff (i - 1)‖) + ‖z‖ * ‖p.coeff i‖) :=
        Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.range (p.natDegree + 2), if i = 0 then 0 else ‖p.coeff (i - 1)‖) +
        ‖z‖ * (∑ i ∈ Finset.range (p.natDegree + 2), ‖p.coeff i‖) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = complexPolyL1Norm p + ‖z‖ * complexPolyL1Norm p := by
        congr 1
        · rw [Finset.sum_range_succ']
          simp [complexPolyL1Norm]
        · congr 1
          exact (complexPolyL1Norm_eq_sum_range (by omega : p.natDegree < p.natDegree + 2)).symm
    _ = (1 + ‖z‖) * complexPolyL1Norm p := by ring

/-- Coefficient norm bound for any product of monic linear factors over `ℂ`:
if `∀ i ∈ s, ‖z i‖ ≤ R` (`0 ≤ R`), then every coefficient of `∏ i ∈ s, (X - C (z i))` has
norm `≤ (1 + R) ^ s.card`. -/
theorem coeff_norm_prod_X_sub_C_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (z : ι → ℂ) {R : ℝ} (hR : 0 ≤ R) (hz : ∀ i ∈ s, ‖z i‖ ≤ R) (k : ℕ) :
    ‖(∏ i ∈ s, (Polynomial.X - Polynomial.C (z i))).coeff k‖ ≤ (1 + R) ^ s.card := by
  have hL1 : complexPolyL1Norm (∏ i ∈ s, (Polynomial.X - Polynomial.C (z i))) ≤ (1 + R) ^ s.card := by
    induction s using Finset.induction_on with
    | empty =>
        simp [complexPolyL1Norm_one]
    | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ, mul_comm (Polynomial.X - Polynomial.C (z a))]
        have hza : ‖z a‖ ≤ R := hz a (Finset.mem_insert_self a t)
        have hzt : ∀ i ∈ t, ‖z i‖ ≤ R := fun i hi => hz i (Finset.mem_insert_of_mem hi)
        calc complexPolyL1Norm ((∏ i ∈ t, (Polynomial.X - Polynomial.C (z i))) * (Polynomial.X - Polynomial.C (z a)))
            ≤ (1 + ‖z a‖) * complexPolyL1Norm (∏ i ∈ t, (Polynomial.X - Polynomial.C (z i))) :=
              complexPolyL1Norm_mul_X_sub_C_le _ _
          _ ≤ (1 + R) * (1 + R) ^ t.card := by
              have h1 : 1 + ‖z a‖ ≤ 1 + R := by linarith
              have h2 : 0 ≤ 1 + ‖z a‖ := by positivity
              exact mul_le_mul h1 (ih hzt) (complexPolyL1Norm_nonneg _) (by linarith)
          _ = (1 + R) ^ t.card * (1 + R) := by ring
  exact le_trans (coeff_norm_le_complexPolyL1Norm _ k) hL1

/-! ### 3. Effective Primitive Element Theorem with Linear Conjugate Bound -/

/-- **Effective Primitive Element Theorem**:
Given algebraic integers `α : Fin r → ℚ̄` with conjugate norm bound `‖σ (α j)‖ ≤ B` (`1 ≤ B`)
and `L = ℚ(α_0, ..., α_{r-1})` of degree `m = [L : ℚ]`, there exists a linear combination
`θ = ∑ j, c j * α j` with `0 ≤ c j ≤ m^2` such that:
1. `θ ∈ L`,
2. `IsIntegral ℤ θ`,
3. `θ` separates all `m` embeddings `L →ₐ[ℚ] ℚ̄`,
4. `∀ σ : ℚ̄ →+* ℂ, ‖σ θ‖ ≤ r * m^2 * B`. -/
theorem exists_effective_primitive_element {r B : ℕ} (_hB : 1 ≤ B)
    (α : Fin r → QbarP)
    (hα_int : ∀ j : Fin r, IsIntegral ℤ (α j))
    (hα_norm : ∀ (σ : QbarP →+* ℂ) (j : Fin r), ‖σ (α j)‖ ≤ (B : ℝ)) :
    let L : IntermediateField ℚ QbarP := IntermediateField.adjoin ℚ (Set.range α)
    let m : ℕ := Module.finrank ℚ L
    ∃ c : Fin r → ℕ,
      (∀ j, c j ≤ m ^ 2) ∧
      ∃ hθL : (∑ j : Fin r, (c j : QbarP) * α j) ∈ L,
        IsIntegral ℤ (∑ j : Fin r, (c j : QbarP) * α j) ∧
        (∀ σ₁ σ₂ : L →ₐ[ℚ] QbarP,
          σ₁ ⟨∑ j : Fin r, (c j : QbarP) * α j, hθL⟩ =
          σ₂ ⟨∑ j : Fin r, (c j : QbarP) * α j, hθL⟩ → σ₁ = σ₂) ∧
        (∀ σ : QbarP →+* ℂ,
          ‖σ (∑ j : Fin r, (c j : QbarP) * α j)‖ ≤ ((r * m ^ 2 * B : ℕ) : ℝ)) := by
  classical
  intro L m
  have hS_alg : ∀ x ∈ Set.range α, IsIntegral ℚ x := fun x _ =>
    IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic x)
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin hS_alg
  have hcard_emb : Fintype.card (L →ₐ[ℚ] QbarP) = m := AlgHom.card ℚ L QbarP
  have hαL : ∀ j : Fin r, α j ∈ L := fun j =>
    IntermediateField.subset_adjoin ℚ (Set.range α) ⟨j, rfl⟩
  -- Helper: given a prefix sum `s ∈ L` and a new element `a ∈ L`, there exists `c ≤ m^2` such that
  -- any two embeddings `σ₁, σ₂ : L →ₐ[ℚ] QbarP` agreeing on `s + c * a` agree on both `s` and `a`.
  have hstep : ∀ (s a : L), ∃ c : ℕ, c ≤ m ^ 2 ∧
      ∀ σ₁ σ₂ : L →ₐ[ℚ] QbarP,
        σ₁ s + (c : QbarP) * σ₁ a = σ₂ s + (c : QbarP) * σ₂ a →
        σ₁ s = σ₂ s ∧ σ₁ a = σ₂ a := by
    intro s a
    -- For each pair `(σ₁, σ₂)` with `σ₁ a ≠ σ₂ a`, at most one `c ∈ Finset.range (m^2 + 1)`
    -- satisfies `σ₁ s + c * σ₁ a = σ₂ s + c * σ₂ a`.
    let pairs : Finset ((L →ₐ[ℚ] QbarP) × (L →ₐ[ℚ] QbarP)) :=
      Finset.univ.filter fun p => p.1 a ≠ p.2 a
    let bad : Finset ℕ :=
      (Finset.range (m ^ 2 + 1)).filter fun c =>
        ∃ p ∈ pairs, p.1 s + (c : QbarP) * p.1 a = p.2 s + (c : QbarP) * p.2 a
    -- Map each `c ∈ bad` to a witnessing pair `p ∈ pairs`; this map is injective.
    have hbad_le : bad.card ≤ pairs.card := by
      have hex : ∀ c : ℕ, c ∈ bad →
          ∃ p ∈ pairs, p.1 s + (c : QbarP) * p.1 a = p.2 s + (c : QbarP) * p.2 a := fun c hc =>
        (Finset.mem_filter.mp hc).2
      choose f hf_mem hf_eq using hex
      let g_inj : ℕ → (L →ₐ[ℚ] QbarP) × (L →ₐ[ℚ] QbarP) := fun c =>
        if hc : c ∈ bad then f c hc else (IntermediateField.val L, IntermediateField.val L)
      refine Finset.card_le_card_of_injOn g_inj ?_ ?_
      · intro c hc
        have hc' : c ∈ bad := Finset.mem_coe.mp hc
        exact Finset.mem_coe.mpr (by simp only [g_inj, hc', ↓reduceDIte]; exact hf_mem c hc')
      · intro c₁ hc₁ c₂ hc₂ hfeq
        have hc₁' : c₁ ∈ bad := Finset.mem_coe.mp hc₁
        have hc₂' : c₂ ∈ bad := Finset.mem_coe.mp hc₂
        simp only [g_inj, hc₁', hc₂', ↓reduceDIte] at hfeq
        set p := f c₁ hc₁'
        have hp_ne : p.1 a ≠ p.2 a := (Finset.mem_filter.mp (hf_mem c₁ hc₁')).2
        have heq1 : p.1 s + (c₁ : QbarP) * p.1 a = p.2 s + (c₁ : QbarP) * p.2 a := hf_eq c₁ hc₁'
        have heq2 : p.1 s + (c₂ : QbarP) * p.1 a = p.2 s + (c₂ : QbarP) * p.2 a := by
          have h2 := hf_eq c₂ hc₂'
          rwa [← hfeq] at h2
        have hsub : ((c₁ : QbarP) - (c₂ : QbarP)) * (p.1 a - p.2 a) = 0 := by
          linear_combination heq1 - heq2
        have hdiff_ne : p.1 a - p.2 a ≠ 0 := sub_ne_zero.mpr hp_ne
        have hc_eq : (c₁ : QbarP) = (c₂ : QbarP) := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hdiff_ne)
        exact Nat.cast_injective hc_eq
    have hpairs_le : pairs.card ≤ m ^ 2 := by
      calc pairs.card
          ≤ (Finset.univ : Finset ((L →ₐ[ℚ] QbarP) × (L →ₐ[ℚ] QbarP))).card :=
            Finset.card_filter_le _ _
        _ = m * m := by simp [Fintype.card_prod, hcard_emb]
        _ = m ^ 2 := (sq m).symm
    have hlt : bad.card < (Finset.range (m ^ 2 + 1)).card := by
      rw [Finset.card_range]; omega
    obtain ⟨c, hc_range, hc_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨c, Nat.lt_succ_iff.mp (Finset.mem_range.mp hc_range), fun σ₁ σ₂ heq => ?_⟩
    by_cases ha : σ₁ a = σ₂ a
    · refine ⟨?_, ha⟩
      rw [ha] at heq
      exact add_right_cancel heq
    · exfalso
      apply hc_not_bad
      exact Finset.mem_filter.mpr ⟨hc_range, ⟨(σ₁, σ₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, heq⟩⟩
  -- Inductively pick `c : Fin k → ℕ` for `k ≤ r` such that `∑_{j < k} c j * α j` separates
  -- all embeddings on `α 0, ..., α (k - 1)`.
  have hind : ∀ (k : ℕ) (hk : k ≤ r),
      ∃ c : Fin k → ℕ,
        (∀ j, c j ≤ m ^ 2) ∧
        ∀ σ₁ σ₂ : L →ₐ[ℚ] QbarP,
          (∑ j : Fin k, (c j : QbarP) * σ₁ ⟨α ⟨j.1, lt_of_lt_of_le j.2 hk⟩, hαL _⟩) =
          (∑ j : Fin k, (c j : QbarP) * σ₂ ⟨α ⟨j.1, lt_of_lt_of_le j.2 hk⟩, hαL _⟩) →
          ∀ j : Fin k, σ₁ ⟨α ⟨j.1, lt_of_lt_of_le j.2 hk⟩, hαL _⟩ =
            σ₂ ⟨α ⟨j.1, lt_of_lt_of_le j.2 hk⟩, hαL _⟩ := by
    intro k hk
    induction k with
    | zero =>
        exact ⟨Fin.elim0, fun j => Fin.elim0 j, fun _ _ _ j => Fin.elim0 j⟩
    | succ k ih =>
        obtain ⟨cPrev, hcPrev_le, hcPrev_sep⟩ := ih (by omega)
        let sPrev : L := ∑ j : Fin k, (cPrev j : L) * ⟨α ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩, hαL _⟩
        let aNew : L := ⟨α ⟨k, by omega⟩, hαL _⟩
        obtain ⟨cNew, hcNew_le, hcNew_sep⟩ := hstep sPrev aNew
        let cNext : Fin (k + 1) → ℕ := Fin.snoc cPrev cNew
        refine ⟨cNext, ?_, ?_⟩
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · simpa [cNext] using hcNew_le
          · intro j'; simpa [cNext] using hcPrev_le j'
        · intro σ₁ σ₂ heq j
          have hs_map : ∀ σ : L →ₐ[ℚ] QbarP,
              σ sPrev = ∑ j : Fin k, (cPrev j : QbarP) * σ ⟨α ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩, hαL _⟩ := fun σ => by
            simp only [sPrev, map_sum, map_mul, map_natCast]
          have hsum_split : ∀ σ : L →ₐ[ℚ] QbarP,
              (∑ j : Fin (k + 1), (cNext j : QbarP) * σ ⟨α ⟨j.1, lt_of_lt_of_le j.2 hk⟩, hαL _⟩) =
              σ sPrev + (cNew : QbarP) * σ aNew := fun σ => by
            rw [Fin.sum_univ_castSucc, hs_map σ]
            simp [cNext, aNew]
          rw [hsum_split σ₁, hsum_split σ₂] at heq
          obtain ⟨hs_eq, ha_eq⟩ := hcNew_sep σ₁ σ₂ heq
          rw [hs_map σ₁, hs_map σ₂] at hs_eq
          refine Fin.lastCases ?_ ?_ j
          · simpa [aNew] using ha_eq
          · intro j'; exact hcPrev_sep σ₁ σ₂ hs_eq j'
  obtain ⟨c, hc_le, hc_sep⟩ := hind r (le_refl r)
  have hθL : (∑ j : Fin r, (c j : QbarP) * α j) ∈ L :=
    L.sum_mem fun j _ => L.mul_mem (L.natCast_mem (c j)) (hαL j)
  have hθ_int : IsIntegral ℤ (∑ j : Fin r, (c j : QbarP) * α j) :=
    IsIntegral.sum _ fun j _ =>
      IsIntegral.mul (by simpa using isIntegral_algebraMap (x := (c j : ℤ))) (hα_int j)
  have hθ_sep : ∀ σ₁ σ₂ : L →ₐ[ℚ] QbarP,
      σ₁ ⟨∑ j : Fin r, (c j : QbarP) * α j, hθL⟩ =
      σ₂ ⟨∑ j : Fin r, (c j : QbarP) * α j, hθL⟩ → σ₁ = σ₂ := by
    intro σ₁ σ₂ heq
    have hmap : ∀ σ : L →ₐ[ℚ] QbarP,
        σ ⟨∑ j : Fin r, (c j : QbarP) * α j, hθL⟩ =
        ∑ j : Fin r, (c j : QbarP) * σ ⟨α j, hαL j⟩ := fun σ => by
      have hsub : (⟨∑ j : Fin r, (c j : QbarP) * α j, hθL⟩ : L) =
          ∑ j : Fin r, (c j : L) * ⟨α j, hαL j⟩ := by
        apply Subtype.ext
        simp
      rw [hsub, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul, map_natCast]
    rw [hmap σ₁, hmap σ₂] at heq
    have hall := hc_sep σ₁ σ₂ heq
    -- Since `σ₁` and `σ₂` agree on all generators `α j` of `L`, they are equal on `L`.
    have : Normal ℚ QbarP := normal_rat_qbarP
    apply AlgHom.ext
    intro x
    let E : IntermediateField ℚ QbarP :=
      { carrier := { w : QbarP | (σ₁.liftNormal QbarP) w = (σ₂.liftNormal QbarP) w }
        add_mem' := fun {a b} ha hb => by
          change (σ₁.liftNormal QbarP) (a + b) = (σ₂.liftNormal QbarP) (a + b)
          change (σ₁.liftNormal QbarP) a = (σ₂.liftNormal QbarP) a at ha
          change (σ₁.liftNormal QbarP) b = (σ₂.liftNormal QbarP) b at hb
          rw [map_add, map_add, ha, hb]
        mul_mem' := fun {a b} ha hb => by
          change (σ₁.liftNormal QbarP) (a * b) = (σ₂.liftNormal QbarP) (a * b)
          change (σ₁.liftNormal QbarP) a = (σ₂.liftNormal QbarP) a at ha
          change (σ₁.liftNormal QbarP) b = (σ₂.liftNormal QbarP) b at hb
          rw [map_mul, map_mul, ha, hb]
        inv_mem' := fun {a} ha => by
          change (σ₁.liftNormal QbarP) a⁻¹ = (σ₂.liftNormal QbarP) a⁻¹
          change (σ₁.liftNormal QbarP) a = (σ₂.liftNormal QbarP) a at ha
          rw [map_inv₀, map_inv₀, ha]
        algebraMap_mem' := fun q => by
          change (σ₁.liftNormal QbarP) (algebraMap ℚ QbarP q) =
            (σ₂.liftNormal QbarP) (algebraMap ℚ QbarP q)
          rw [AlgHom.commutes, AlgHom.commutes] }
    have hLE : L ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      change (σ₁.liftNormal QbarP) (α j) = (σ₂.liftNormal QbarP) (α j)
      have h1 := σ₁.liftNormal_commutes QbarP ⟨α j, hαL j⟩
      have h2 := σ₂.liftNormal_commutes QbarP ⟨α j, hαL j⟩
      have hj := hall j
      simpa using h1.trans (hj.trans h2.symm)
    have h1 := σ₁.liftNormal_commutes QbarP x
    have h2 := σ₂.liftNormal_commutes QbarP x
    have h3 : (σ₁.liftNormal QbarP) x.1 = (σ₂.liftNormal QbarP) x.1 := hLE x.2
    simpa using h1.symm.trans (h3.trans h2)
  have hθ_norm : ∀ σ : QbarP →+* ℂ,
      ‖σ (∑ j : Fin r, (c j : QbarP) * α j)‖ ≤ ((r * m ^ 2 * B : ℕ) : ℝ) := by
    intro σ
    rw [map_sum]
    calc ‖∑ j : Fin r, σ ((c j : QbarP) * α j)‖
        ≤ ∑ j : Fin r, ‖σ ((c j : QbarP) * α j)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin r, ((m ^ 2 * B : ℕ) : ℝ) := by
          apply Finset.sum_le_sum
          intro j _
          rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
          have hc_r : (c j : ℝ) ≤ (m ^ 2 : ℝ) := by exact_mod_cast hc_le j
          calc (c j : ℝ) * ‖σ (α j)‖
              ≤ (m ^ 2 : ℝ) * (B : ℝ) :=
                mul_le_mul hc_r (hα_norm σ j) (norm_nonneg _) (by positivity)
            _ = ((m ^ 2 * B : ℕ) : ℝ) := by push_cast; ring
      _ = ((r * m ^ 2 * B : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  exact ⟨c, hc_le, hθL, hθ_int, hθ_sep, hθ_norm⟩

private lemma natAbs_cast_eq_norm_intCast (n : ℤ) : (n.natAbs : ℝ) = ‖(n : ℂ)‖ := by
  rw [Complex.norm_intCast]
  rcases Int.natAbs_eq n with h | h
  · conv_rhs => rw [h]
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.natAbs)]
  · conv_rhs => rw [h]
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.natAbs)]

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
      have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
      have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hgt : ∀ i ∈ t, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
      exact mul_le_mul hga (ih hft hgt) (Finset.prod_nonneg hft) (le_trans hfa hga)

private lemma squarefree_prod_X_sub_C {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → K) (hinj : Set.InjOn a s) :
    Squarefree (∏ i ∈ s, (Polynomial.X - Polynomial.C (a i))) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
      rw [Finset.prod_insert hx]
      have hxt : Set.InjOn a t := hinj.mono (Finset.subset_insert x t)
      have hcop : IsCoprime (Polynomial.X - Polynomial.C (a x)) (∏ i ∈ t, (Polynomial.X - Polynomial.C (a i))) := by
        apply IsCoprime.prod_right
        intro i hi
        refine (Polynomial.irreducible_X_sub_C (a x)).coprime_iff_not_dvd.mpr fun hdvd => ?_
        have hroot := Polynomial.dvd_iff_isRoot.mp hdvd
        simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_eq_zero] at hroot
        have heq := hinj (Finset.mem_insert_self x t) (Finset.mem_insert_of_mem hi) hroot
        exact hx (heq ▸ hi)
      have hirr : Irreducible (Polynomial.X - Polynomial.C (a x)) := Polynomial.irreducible_X_sub_C (a x)
      have hprime : Prime (Polynomial.X - Polynomial.C (a x)) := hirr.prime
      have hndvd : ¬ (Polynomial.X - Polynomial.C (a x)) ∣ ∏ i ∈ t, (Polynomial.X - Polynomial.C (a i)) :=
        hirr.coprime_iff_not_dvd.mp hcop
      intro d hd
      by_cases hdx : (Polynomial.X - Polynomial.C (a x)) ∣ d
      · obtain ⟨d', rfl⟩ := hdx
        have hsq : (Polynomial.X - Polynomial.C (a x)) * ((Polynomial.X - Polynomial.C (a x)) * (d' * d')) ∣
            (Polynomial.X - Polynomial.C (a x)) * (∏ i ∈ t, (Polynomial.X - Polynomial.C (a i))) := by
          have : (Polynomial.X - Polynomial.C (a x)) * d' * ((Polynomial.X - Polynomial.C (a x)) * d') =
              (Polynomial.X - Polynomial.C (a x)) * ((Polynomial.X - Polynomial.C (a x)) * (d' * d')) := by ring
          rwa [← this]
        have hcancel := (mul_dvd_mul_iff_left hprime.ne_zero).mp hsq
        exact absurd (dvd_trans (dvd_mul_right _ _) hcancel) hndvd
      · have hcop_d : IsCoprime (Polynomial.X - Polynomial.C (a x)) d :=
          hirr.coprime_iff_not_dvd.mpr hdx
        have hd_dvd_t : d * d ∣ ∏ i ∈ t, (Polynomial.X - Polynomial.C (a i)) :=
          (hcop_d.mul_right hcop_d).symm.dvd_of_dvd_mul_left hd
        exact ih hxt d hd_dvd_t

/-! ### 4. Minimal Polynomial and Euler-Lagrange Discriminant Representation -/

/-- Helper: every `g : QbarP →ₐ[ℚ] QbarP` induces a permutation of `L →ₐ[ℚ] QbarP` via
left composition `σ ↦ g.comp σ`. -/
private noncomputable def algHomPerm {L : IntermediateField ℚ QbarP} [FiniteDimensional ℚ L]
    (g : QbarP →ₐ[ℚ] QbarP) : (L →ₐ[ℚ] QbarP) ≃ (L →ₐ[ℚ] QbarP) :=
  Equiv.ofBijective (fun σ => g.comp σ) <| by
    have hinj : Function.Injective (fun σ : L →ₐ[ℚ] QbarP => g.comp σ) := by
      intro σ₁ σ₂ heq
      apply AlgHom.ext
      intro x
      exact g.toRingHom.injective (AlgHom.congr_fun heq x)
    exact (Finite.injective_iff_bijective).mp hinj

/-- **Effective Primitive Polynomial Representation (Algebraic Integer Case)**:
Given algebraic integers `α : Fin r → ℚ̄` with conjugate norm bound `‖σ (α j)‖ ≤ B` (`1 ≤ B`)
and `L = ℚ(α_0, ..., α_{r-1})` of degree `m = [L : ℚ]` (`1 ≤ m`), constructs:
- a primitive element `θ ∈ L`,
- its monic minimal polynomial `f_θ ∈ ℤ[X]` (`natDegree = m`, irreducible over `ℚ`,
  squarefree over `ℚ̄`, `f_θ(θ) = 0`),
- a nonzero rational integer denominator `D_θ ∈ ℤ \ {0}`,
- integer polynomials `P : Fin r → ℤ[X]` of degree `< m`,
such that for every embedding `σ : L →ₐ[ℚ] ℚ̄` and every `j : Fin r`:
`P_j(σ θ) = D_θ * σ(α_j)`,
with explicit polynomial-bit-size bounds on `f_θ`, `D_θ`, and `P_j`. -/
theorem exists_primitive_poly_representation {r B : ℕ} (hB : 1 ≤ B)
    (ι : QbarP →+* ℂ) (α : Fin r → QbarP)
    (hα_int : ∀ j : Fin r, IsIntegral ℤ (α j))
    (hα_norm : ∀ (σ : QbarP →+* ℂ) (j : Fin r), ‖σ (α j)‖ ≤ (B : ℝ)) :
    let L : IntermediateField ℚ QbarP := IntermediateField.adjoin ℚ (Set.range α)
    let m : ℕ := Module.finrank ℚ L
    let R : ℕ := r * m ^ 2 * B
    ∃ (θ : L) (f_θ : ℤ[X]) (D_θ : ℤ) (P : Fin r → ℤ[X]),
      f_θ.Monic ∧
      f_θ.natDegree = m ∧
      1 ≤ m ∧
      Irreducible (f_θ.map (Int.castRingHom ℚ)) ∧
      Squarefree (f_θ.map (Int.castRingHom QbarP)) ∧
      (f_θ.map (Int.castRingHom QbarP)).eval θ.1 = 0 ∧
      D_θ ≠ 0 ∧
      (∀ j, (P j).natDegree ≤ m - 1) ∧
      (∀ (σ : L →ₐ[ℚ] QbarP) (j : Fin r),
        ((P j).map (Int.castRingHom QbarP)).eval (σ θ) =
          (D_θ : QbarP) * σ ⟨α j, IntermediateField.subset_adjoin ℚ (Set.range α) ⟨j, rfl⟩⟩) ∧
      maxCoeff1 f_θ ≤ (1 + R) ^ m ∧
      D_θ.natAbs ≤ (2 * R + 1) ^ (m * m) ∧
      (∀ j k, ((P j).coeff k).natAbs ≤ m * B * (2 * R + 1) ^ (m * m)) := by
  classical
  intro L m R
  have hS_alg : ∀ x ∈ Set.range α, IsIntegral ℚ x := fun x _ =>
    IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic x)
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin hS_alg
  have hm_pos : 1 ≤ m := Module.finrank_pos
  have hcard_emb : Fintype.card (L →ₐ[ℚ] QbarP) = m := AlgHom.card ℚ L QbarP
  have hαL : ∀ j : Fin r, α j ∈ L := fun j =>
    IntermediateField.subset_adjoin ℚ (Set.range α) ⟨j, rfl⟩
  -- Step 1: Pick the effective primitive element `θ ∈ L`.
  obtain ⟨c, _hc_le, hθL, hθ_int, hθ_sep, hθ_norm⟩ :=
    exists_effective_primitive_element hB α hα_int hα_norm
  let θ : L := ⟨∑ j : Fin r, (c j : QbarP) * α j, hθL⟩
  have : Normal ℚ QbarP := normal_rat_qbarP
  -- Every embedding `σ : L →ₐ[ℚ] QbarP` preserves integrality and norm bounds via `liftNormal`.
  have hσ_int : ∀ (σ : L →ₐ[ℚ] QbarP) (x : L), IsIntegral ℤ x.1 → IsIntegral ℤ (σ x) := by
    intro σ x hx
    have h1 : (σ.liftNormal QbarP) x.1 = σ x := σ.liftNormal_commutes QbarP x
    have h2 : IsIntegral ℤ ((σ.liftNormal QbarP) x.1) :=
      hx.map ((σ.liftNormal QbarP).restrictScalars ℤ)
    rwa [h1] at h2
  have hσ_norm_θ : ∀ (σ : L →ₐ[ℚ] QbarP), ‖ι (σ θ)‖ ≤ (R : ℝ) := by
    intro σ
    have h1 : (σ.liftNormal QbarP) θ.1 = σ θ := σ.liftNormal_commutes QbarP θ
    have h2 := hθ_norm (ι.comp (σ.liftNormal QbarP).toRingHom)
    change ‖ι ((σ.liftNormal QbarP) θ.1)‖ ≤ ((R : ℕ) : ℝ) at h2
    rwa [h1] at h2
  have hσ_norm_α : ∀ (σ : L →ₐ[ℚ] QbarP) (j : Fin r),
      ‖ι (σ ⟨α j, hαL j⟩)‖ ≤ (B : ℝ) := by
    intro σ j
    have h1 : (σ.liftNormal QbarP) (α j) = σ ⟨α j, hαL j⟩ := σ.liftNormal_commutes QbarP ⟨α j, hαL j⟩
    have h2 := hα_norm (ι.comp (σ.liftNormal QbarP).toRingHom) j
    change ‖ι ((σ.liftNormal QbarP) (α j))‖ ≤ (B : ℝ) at h2
    rwa [h1] at h2
  -- Step 2: Construct `f_Qbar(X) = ∏ σ, (X - C (σ θ))` over `QbarP`, and descend to `f_θ ∈ ℤ[X]`.
  let f_Qbar : Polynomial QbarP :=
    ∏ σ : L →ₐ[ℚ] QbarP, (Polynomial.X - Polynomial.C (σ θ))
  have hf_Qbar_monic : f_Qbar.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C (σ θ)
  have hf_Qbar_deg : f_Qbar.natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun σ _ => Polynomial.monic_X_sub_C (σ θ))]
    simp [hcard_emb]
  have hf_Qbar_int : ∀ k, IsIntegral ℤ (f_Qbar.coeff k) := by
    have hpoly_int : ∀ (s : Finset (L →ₐ[ℚ] QbarP)),
        ∀ k, IsIntegral ℤ ((∏ σ ∈ s, (Polynomial.X - Polynomial.C (σ θ))).coeff k) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          intro k
          rw [Finset.prod_empty, Polynomial.coeff_one]
          split_ifs
          · exact isIntegral_one
          · exact isIntegral_zero
      | @insert a t ha ih =>
          intro k
          rw [Finset.prod_insert ha, mul_comm, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C]
          apply IsIntegral.sub
          · rcases k with _ | j
            · rw [Polynomial.coeff_mul_X_zero]; exact isIntegral_zero
            · rw [Polynomial.coeff_mul_X]; exact ih j
          · exact IsIntegral.mul (ih k) (hσ_int a θ hθ_int)
    exact hpoly_int Finset.univ
  have hf_Qbar_fix : ∀ g : QbarP →ₐ[ℚ] QbarP, f_Qbar.map g.toRingHom = f_Qbar := by
    intro g
    dsimp only [f_Qbar]
    rw [Polynomial.map_prod]
    refine Fintype.prod_equiv (algHomPerm g) _ _ fun σ => ?_
    simp [algHomPerm]
  obtain ⟨f_θ, hf_map, hf_deg⟩ := exists_intPoly_of_forall_algHom_map_eq hf_Qbar_int hf_Qbar_fix
  rw [hf_Qbar_deg] at hf_deg
  have hf_monic : f_θ.Monic := by
    rw [Polynomial.Monic]
    apply Int.cast_injective (α := QbarP)
    rw [Int.cast_one]
    have hlc := congrArg Polynomial.leadingCoeff hf_map
    rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective, hf_Qbar_monic.leadingCoeff] at hlc
    exact hlc
  -- `f_θ(θ) = 0` because `L.val : L →ₐ[ℚ] QbarP` is one of the embeddings.
  have hf_eval_θ : (f_θ.map (Int.castRingHom QbarP)).eval θ.1 = 0 := by
    rw [hf_map]
    dsimp only [f_Qbar]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (IntermediateField.val L))
      (by rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, IntermediateField.coe_val, sub_self])
  -- `f_θ` is squarefree over `QbarP` since `σ ↦ σ θ` is injective.
  have hf_sqf : Squarefree (f_θ.map (Int.castRingHom QbarP)) := by
    rw [hf_map]
    exact squarefree_prod_X_sub_C Finset.univ (fun σ : L →ₐ[ℚ] QbarP => σ θ)
      (fun σ₁ _ σ₂ _ h => hθ_sep σ₁ σ₂ h)
  -- `f_θ` is irreducible over `ℚ` since `minpoly ℚ θ.1` has degree `m = f_θ.natDegree` and divides `f_θ`.
  have hf_irred : Irreducible (f_θ.map (Int.castRingHom ℚ)) := by
    set μ := minpoly ℚ θ.1
    have hμ_irred : Irreducible μ := minpoly.irreducible (IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic θ.1))
    have hμ_monic : μ.Monic := minpoly.monic (IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic θ.1))
    -- `θ` generates `L`, so `μ.natDegree = m`.
    have hθ_gen : IntermediateField.adjoin ℚ ({θ.1} : Set QbarP) = L := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]; rintro _ rfl; exact θ.2
      · -- Both have the same `finrank ℚ`, since `adjoin ℚ {θ.1}` has `m` distinct embeddings into `QbarP`.
        set K := IntermediateField.adjoin ℚ ({θ.1} : Set QbarP)
        have hKL : K ≤ L := by rw [IntermediateField.adjoin_le_iff]; rintro _ rfl; exact θ.2
        have hK_fin : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin
          (fun x _ => IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic x))
        have hcard_K : Fintype.card (K →ₐ[ℚ] QbarP) = Module.finrank ℚ K := AlgHom.card ℚ K QbarP
        -- Restriction `(L →ₐ[ℚ] QbarP) → (K →ₐ[ℚ] QbarP)` is injective because `θ ∈ K` separates `L →ₐ[ℚ] QbarP`.
        let incl : K →ₐ[ℚ] L := IntermediateField.inclusion hKL
        have hres_inj : Function.Injective (fun σ : L →ₐ[ℚ] QbarP => σ.comp incl) := by
          intro σ₁ σ₂ heq
          apply hθ_sep
          have hθK : θ.1 ∈ K := IntermediateField.subset_adjoin ℚ {θ.1} (Set.mem_singleton _)
          exact AlgHom.congr_fun heq ⟨θ.1, hθK⟩
        have hle_m : m ≤ Module.finrank ℚ K := by
          rw [← hcard_emb, ← hcard_K]
          exact Fintype.card_le_of_injective _ hres_inj
        exact (IntermediateField.eq_of_le_of_finrank_le hKL hle_m).symm.le
    have hμ_deg : μ.natDegree = m := by
      have h1 := IntermediateField.adjoin.finrank (IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) θ.1))
      rw [hθ_gen] at h1
      exact h1.symm
    have hμ_dvd : μ ∣ f_θ.map (Int.castRingHom ℚ) := by
      apply minpoly.dvd
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_map]
      have hring : (algebraMap ℚ QbarP).comp (Int.castRingHom ℚ) = Int.castRingHom QbarP := by
        ext; simp
      rw [hring]
      exact hf_eval_θ
    have hfQ_monic : (f_θ.map (Int.castRingHom ℚ)).Monic := hf_monic.map _
    have hfQ_deg : (f_θ.map (Int.castRingHom ℚ)).natDegree = m := by
      rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)), hf_deg]
    obtain ⟨q, hq⟩ := hμ_dvd
    have hq_ne : q ≠ 0 := fun h0 => hfQ_monic.ne_zero (by rw [hq, h0, mul_zero])
    have hq_deg : q.natDegree = 0 := by
      have hadd := Polynomial.natDegree_mul hμ_monic.ne_zero hq_ne
      rw [← hq, hfQ_deg, hμ_deg] at hadd
      omega
    have hq_monic : q.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hq
      rw [hfQ_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hμ_monic.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hq_one : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg
    rw [hq, hq_one, mul_one]
    exact hμ_irred
  -- Step 3: Height bound for `f_θ`: `maxCoeff1 f_θ ≤ (1 + R)^m`.
  have hf_height : maxCoeff1 f_θ ≤ (1 + R) ^ m := by
    have hcoeff_bound : ∀ k, (f_θ.coeff k).natAbs ≤ (1 + R) ^ m := by
      intro k
      have hreal : ((f_θ.coeff k).natAbs : ℝ) ≤ ((1 + R) ^ m : ℝ) := by
        have hc_eq : ((f_θ.coeff k : ℤ) : ℂ) =
            (∏ σ : L →ₐ[ℚ] QbarP, (Polynomial.X - Polynomial.C (ι (σ θ)))).coeff k := by
          have h1 := congrArg (fun p : Polynomial QbarP => ι (p.coeff k)) hf_map
          have h2 : ι ((f_θ.map (Int.castRingHom QbarP)).coeff k) = ((f_θ.coeff k : ℤ) : ℂ) := by
            simp [Polynomial.coeff_map]
          rw [h2] at h1
          rw [h1]
          have h3 : (f_Qbar.map ι).coeff k = ι (f_Qbar.coeff k) :=
            Polynomial.coeff_map _ _
          rw [← h3]
          congr 1
          dsimp only [f_Qbar]
          rw [Polynomial.map_prod]
          simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        have hnorm : ((f_θ.coeff k).natAbs : ℝ) = ‖((f_θ.coeff k : ℤ) : ℂ)‖ := by
          exact natAbs_cast_eq_norm_intCast _
        rw [hnorm, hc_eq]
        have hbound := coeff_norm_prod_X_sub_C_le Finset.univ (fun σ : L →ₐ[ℚ] QbarP => ι (σ θ))
          (Nat.cast_nonneg R) (fun σ _ => hσ_norm_θ σ) k
        simpa [hcard_emb] using hbound
      exact_mod_cast hreal
    unfold maxCoeff1
    apply Finset.sup_le
    intro k _
    exact hcoeff_bound k
  -- Step 4: Construct the discriminant `D_θ = ∏_ρ ∏_{τ ≠ ρ} (ρ θ - τ θ) ∈ ℤ \ {0}` and
  -- Euler-Lagrange polynomials `P_j ∈ ℤ[X]`.
  let dval : (L →ₐ[ℚ] QbarP) → QbarP := fun ρ =>
    ∏ τ ∈ Finset.univ.erase ρ, (ρ θ - τ θ)
  have hdval_ne : ∀ ρ, dval ρ ≠ 0 := fun ρ =>
    Finset.prod_ne_zero_iff.mpr fun τ hτ =>
      sub_ne_zero.mpr fun heq => (Finset.mem_erase.mp hτ).1 (hθ_sep ρ τ heq).symm
  have hdval_int : ∀ ρ, IsIntegral ℤ (dval ρ) := fun ρ =>
    IsIntegral.prod _ fun τ _ => IsIntegral.sub (hσ_int ρ θ hθ_int) (hσ_int τ θ hθ_int)
  have hdval_norm : ∀ ρ, ‖ι (dval ρ)‖ ≤ ((2 * R : ℕ) : ℝ) ^ (m - 1) := by
    intro ρ
    dsimp only [dval]
    rw [map_prod, norm_prod]
    calc ∏ τ ∈ Finset.univ.erase ρ, ‖ι (ρ θ - τ θ)‖
        ≤ ∏ _τ ∈ Finset.univ.erase ρ, ((2 * R : ℕ) : ℝ) := by
          apply prod_le_prod_real _ (fun _ _ => norm_nonneg _)
          intro τ _
          rw [map_sub]
          calc ‖ι (ρ θ) - ι (τ θ)‖
              ≤ ‖ι (ρ θ)‖ + ‖ι (τ θ)‖ := norm_sub_le _ _
            _ ≤ (R : ℝ) + (R : ℝ) := add_le_add (hσ_norm_θ ρ) (hσ_norm_θ τ)
            _ = ((2 * R : ℕ) : ℝ) := by push_cast; ring
      _ = ((2 * R : ℕ) : ℝ) ^ (m - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ ρ),
            Finset.card_univ, hcard_emb]
  let D_Qbar : QbarP := ∏ ρ : L →ₐ[ℚ] QbarP, dval ρ
  have hD_Qbar_ne : D_Qbar ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ρ _ => hdval_ne ρ
  have hD_Qbar_int : IsIntegral ℤ D_Qbar := IsIntegral.prod _ fun ρ _ => hdval_int ρ
  have hD_Qbar_fix : ∀ g : QbarP →ₐ[ℚ] QbarP, g D_Qbar = D_Qbar := by
    intro g
    dsimp only [D_Qbar]
    rw [map_prod]
    refine Fintype.prod_equiv (algHomPerm g) _ _ fun ρ => ?_
    dsimp only [dval]
    rw [map_prod]
    refine Finset.prod_bij (fun τ _ => algHomPerm g τ)
      (fun τ hτ => Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_erase.mp hτ).1 ((algHomPerm g).injective heq), Finset.mem_univ _⟩)
      (fun τ₁ _ τ₂ _ h => (algHomPerm g).injective h)
      (fun τ' hτ' => ⟨(algHomPerm g).symm τ',
        Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_erase.mp hτ').1 (by rw [← heq]; simp), Finset.mem_univ _⟩,
        by simp⟩)
      (fun τ _ => by simp [algHomPerm])
  obtain ⟨D_θ, hD_eq⟩ := exists_int_of_forall_algHom_eq_of_isIntegral hD_Qbar_int hD_Qbar_fix
  have hD_ne : D_θ ≠ 0 := fun h0 => hD_Qbar_ne (by rw [← hD_eq, h0, Int.cast_zero])
  have hD_bound : D_θ.natAbs ≤ (2 * R + 1) ^ (m * m) := by
    have hreal : (D_θ.natAbs : ℝ) ≤ (((2 * R + 1) ^ (m * m) : ℕ) : ℝ) := by
      have h1 : (D_θ.natAbs : ℝ) = ‖ι D_Qbar‖ := by
        rw [← hD_eq, map_intCast]; exact natAbs_cast_eq_norm_intCast D_θ
      rw [h1]
      dsimp only [D_Qbar]
      rw [map_prod, norm_prod]
      calc ∏ ρ : L →ₐ[ℚ] QbarP, ‖ι (dval ρ)‖
          ≤ ∏ _ρ : L →ₐ[ℚ] QbarP, ((2 * R : ℕ) : ℝ) ^ (m - 1) :=
            prod_le_prod_real _ (fun _ _ => norm_nonneg _) fun ρ _ => hdval_norm ρ
        _ = ((2 * R : ℕ) : ℝ) ^ ((m - 1) * m) := by
            rw [Finset.prod_const, Finset.card_univ, hcard_emb, ← pow_mul]
        _ ≤ ((2 * R + 1 : ℕ) : ℝ) ^ ((m - 1) * m) := by
            gcongr; omega
        _ ≤ ((2 * R + 1 : ℕ) : ℝ) ^ (m * m) := by
            have hge1 : (1 : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * R + 1)
            exact pow_le_pow_right₀ hge1 (Nat.mul_le_mul_right m (Nat.sub_le m 1))
        _ = (((2 * R + 1) ^ (m * m) : ℕ) : ℝ) := by push_cast; rfl
    exact_mod_cast hreal
  -- Step 5: Construct Euler-Lagrange polynomials `P_Qbar j` and descend to `P j ∈ ℤ[X]`.
  let P_Qbar : Fin r → Polynomial QbarP := fun j =>
    ∑ σ : L →ₐ[ℚ] QbarP,
      Polynomial.C (σ ⟨α j, hαL j⟩ * (∏ ρ ∈ Finset.univ.erase σ, dval ρ)) *
        (∏ τ ∈ Finset.univ.erase σ, (Polynomial.X - Polynomial.C (τ θ)))
  have hP_descend : ∀ j : Fin r, ∃ Pj : ℤ[X],
      Pj.map (Int.castRingHom QbarP) = P_Qbar j ∧
      Pj.natDegree ≤ m - 1 ∧
      ∀ k, (Pj.coeff k).natAbs ≤ m * B * (2 * R + 1) ^ (m * m) := by
    intro j
    have hP_int : ∀ k, IsIntegral ℤ ((P_Qbar j).coeff k) := by
      intro k
      dsimp only [P_Qbar]
      rw [Polynomial.finsetSum_coeff]
      refine IsIntegral.sum _ fun σ _ => ?_
      rw [Polynomial.coeff_C_mul]
      refine IsIntegral.mul (IsIntegral.mul (hσ_int σ ⟨α j, hαL j⟩ (hα_int j))
        (IsIntegral.prod _ fun ρ _ => hdval_int ρ)) ?_
      have hpoly_int : ∀ (s : Finset (L →ₐ[ℚ] QbarP)) (k' : ℕ),
          IsIntegral ℤ ((∏ τ ∈ s, (Polynomial.X - Polynomial.C (τ θ))).coeff k') := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
            intro k'
            rw [Finset.prod_empty, Polynomial.coeff_one]
            split_ifs
            · exact isIntegral_one
            · exact isIntegral_zero
        | @insert a t ha ih =>
            intro k'
            rw [Finset.prod_insert ha, mul_comm, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C]
            apply IsIntegral.sub
            · rcases k' with _ | i
              · rw [Polynomial.coeff_mul_X_zero]; exact isIntegral_zero
              · rw [Polynomial.coeff_mul_X]; exact ih i
            · exact IsIntegral.mul (ih k') (hσ_int a θ hθ_int)
      exact hpoly_int (Finset.univ.erase σ) k
    have hP_fix : ∀ g : QbarP →ₐ[ℚ] QbarP, (P_Qbar j).map g.toRingHom = P_Qbar j := by
      intro g
      dsimp only [P_Qbar]
      rw [Polynomial.map_sum]
      refine Fintype.sum_equiv (algHomPerm g) _ _ fun σ => ?_
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
      congr 1
      · congr 1
        rw [map_mul, map_prod]
        congr 1
        refine Finset.prod_bij (fun ρ _ => algHomPerm g ρ)
          (fun ρ hρ => Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_erase.mp hρ).1 ((algHomPerm g).injective heq), Finset.mem_univ _⟩)
          (fun ρ₁ _ ρ₂ _ h => (algHomPerm g).injective h)
          (fun ρ' hρ' => ⟨(algHomPerm g).symm ρ',
            Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_erase.mp hρ').1 (by rw [← heq]; simp), Finset.mem_univ _⟩,
            by simp⟩)
          (fun ρ _ => by
            dsimp only [dval]
            rw [map_prod]
            refine Finset.prod_bij (fun τ _ => algHomPerm g τ)
              (fun τ hτ => Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_erase.mp hτ).1 ((algHomPerm g).injective heq), Finset.mem_univ _⟩)
              (fun τ₁ _ τ₂ _ h => (algHomPerm g).injective h)
              (fun τ' hτ' => ⟨(algHomPerm g).symm τ',
                Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_erase.mp hτ').1 (by rw [← heq]; simp), Finset.mem_univ _⟩,
                by simp⟩)
              (fun τ _ => by simp [algHomPerm]))
      · refine Finset.prod_bij (fun τ _ => algHomPerm g τ)
          (fun τ hτ => Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_erase.mp hτ).1 ((algHomPerm g).injective heq), Finset.mem_univ _⟩)
          (fun τ₁ _ τ₂ _ h => (algHomPerm g).injective h)
          (fun τ' hτ' => ⟨(algHomPerm g).symm τ',
            Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_erase.mp hτ').1 (by rw [← heq]; simp), Finset.mem_univ _⟩,
            by simp⟩)
          (fun τ _ => by simp [algHomPerm])
    obtain ⟨Pj, hPj_map, hPj_deg_eq⟩ := exists_intPoly_of_forall_algHom_map_eq hP_int hP_fix
    have hPj_deg : Pj.natDegree ≤ m - 1 := by
      rw [hPj_deg_eq]
      dsimp only [P_Qbar]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun τ _ => Polynomial.monic_X_sub_C (τ θ))]
      simp [Finset.card_erase_of_mem (Finset.mem_univ σ), hcard_emb]
    have hPj_bound : ∀ k, (Pj.coeff k).natAbs ≤ m * B * (2 * R + 1) ^ (m * m) := by
      intro k
      have hreal : ((Pj.coeff k).natAbs : ℝ) ≤ ((m * B * (2 * R + 1) ^ (m * m) : ℕ) : ℝ) := by
        have hc_eq : ((Pj.coeff k : ℤ) : ℂ) = ι ((P_Qbar j).coeff k) := by
          have h1 := congrArg (fun p : Polynomial QbarP => ι (p.coeff k)) hPj_map
          simpa [Polynomial.coeff_map] using h1
        have hnorm : ((Pj.coeff k).natAbs : ℝ) = ‖ι ((P_Qbar j).coeff k)‖ := by
          rw [← hc_eq]; exact natAbs_cast_eq_norm_intCast _
        rw [hnorm]
        dsimp only [P_Qbar]
        rw [Polynomial.finsetSum_coeff, map_sum]
        calc ‖∑ σ : L →ₐ[ℚ] QbarP,
              ι ((Polynomial.C (σ ⟨α j, hαL j⟩ * ∏ ρ ∈ Finset.univ.erase σ, dval ρ) *
                ∏ τ ∈ Finset.univ.erase σ, (Polynomial.X - Polynomial.C (τ θ))).coeff k)‖
            ≤ ∑ σ : L →ₐ[ℚ] QbarP,
              ‖ι ((Polynomial.C (σ ⟨α j, hαL j⟩ * ∏ ρ ∈ Finset.univ.erase σ, dval ρ) *
                ∏ τ ∈ Finset.univ.erase σ, (Polynomial.X - Polynomial.C (τ θ))).coeff k)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _σ : L →ₐ[ℚ] QbarP, ((B : ℝ) * ((2 * R + 1 : ℕ) : ℝ) ^ (m * m)) := by
              apply Finset.sum_le_sum
              intro σ _
              rw [Polynomial.coeff_C_mul, map_mul, map_mul, map_prod, norm_mul, norm_mul, norm_prod]
              have h1 : ‖ι (σ ⟨α j, hαL j⟩)‖ ≤ (B : ℝ) := hσ_norm_α σ j
              have h2 : ∏ ρ ∈ Finset.univ.erase σ, ‖ι (dval ρ)‖ ≤
                  ((2 * R + 1 : ℕ) : ℝ) ^ ((m - 1) * (m - 1)) := by
                calc ∏ ρ ∈ Finset.univ.erase σ, ‖ι (dval ρ)‖
                    ≤ ∏ _ρ ∈ Finset.univ.erase σ, ((2 * R : ℕ) : ℝ) ^ (m - 1) :=
                      prod_le_prod_real _ (fun _ _ => norm_nonneg _) fun ρ _ => hdval_norm ρ
                  _ = ((2 * R : ℕ) : ℝ) ^ ((m - 1) * (m - 1)) := by
                      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ σ),
                        Finset.card_univ, hcard_emb, ← pow_mul]
                  _ ≤ ((2 * R + 1 : ℕ) : ℝ) ^ ((m - 1) * (m - 1)) := by
                      gcongr; omega
              have h3 : ‖ι ((∏ τ ∈ Finset.univ.erase σ, (Polynomial.X - Polynomial.C (τ θ))).coeff k)‖ ≤
                  ((2 * R + 1 : ℕ) : ℝ) ^ (m - 1) := by
                have hmap_k : ι ((∏ τ ∈ Finset.univ.erase σ, (Polynomial.X - Polynomial.C (τ θ))).coeff k) =
                    (∏ τ ∈ Finset.univ.erase σ, (Polynomial.X - Polynomial.C (ι (τ θ)))).coeff k := by
                  rw [← Polynomial.coeff_map, Polynomial.map_prod]
                  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
                rw [hmap_k]
                have hb := coeff_norm_prod_X_sub_C_le (Finset.univ.erase σ)
                  (fun τ : L →ₐ[ℚ] QbarP => ι (τ θ))
                  (Nat.cast_nonneg R) (fun τ _ => hσ_norm_θ τ) k
                rw [Finset.card_erase_of_mem (Finset.mem_univ σ), Finset.card_univ, hcard_emb] at hb
                refine le_trans hb ?_
                gcongr
                push_cast; linarith
              have hprod23 : (∏ ρ ∈ Finset.univ.erase σ, ‖ι (dval ρ)‖) *
                  ‖ι ((∏ τ ∈ Finset.univ.erase σ, (Polynomial.X - Polynomial.C (τ θ))).coeff k)‖ ≤
                  ((2 * R + 1 : ℕ) : ℝ) ^ (m * m) := by
                have hmul := mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
                rw [← pow_add] at hmul
                refine le_trans hmul ?_
                have hge1 : (1 : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * R + 1)
                have hexp : (m - 1) * (m - 1) + (m - 1) ≤ m * m := by
                  have hle : m - 1 ≤ m := Nat.sub_le m 1
                  have h1 : (m - 1) * (m - 1) + (m - 1) = (m - 1) * m := by
                    cases m with
                    | zero => simp
                    | succ m' => simp; ring
                  rw [h1]
                  exact Nat.mul_le_mul_right m hle
                exact pow_le_pow_right₀ hge1 hexp
              rw [mul_assoc]
              exact mul_le_mul h1 hprod23 (by positivity) (by positivity)
          _ = ((m * B * (2 * R + 1) ^ (m * m) : ℕ) : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, hcard_emb, nsmul_eq_mul]
              push_cast; ring
      exact_mod_cast hreal
    exact ⟨Pj, hPj_map, hPj_deg, hPj_bound⟩
  choose P hP_map hP_deg hP_bound using hP_descend
  -- Step 6: Verify the exact Euler-Lagrange evaluation identity `P_j(σ θ) = D_θ * σ(α_j)`.
  have hP_eval : ∀ (σ : L →ₐ[ℚ] QbarP) (j : Fin r),
      ((P j).map (Int.castRingHom QbarP)).eval (σ θ) =
        (D_θ : QbarP) * σ ⟨α j, hαL j⟩ := by
    intro σ j
    rw [hP_map j]
    dsimp only [P_Qbar]
    rw [Polynomial.eval_finsetSum, Finset.sum_eq_single σ]
    · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hd_eq : (∏ τ ∈ Finset.univ.erase σ, (Polynomial.X - Polynomial.C (τ θ)).eval (σ θ)) = dval σ := by
        dsimp only [dval]
        apply Finset.prod_congr rfl
        intro τ _
        simp
      rw [hd_eq, mul_assoc, mul_comm (∏ ρ ∈ Finset.univ.erase σ, dval ρ) (dval σ),
        Finset.mul_prod_erase Finset.univ dval (Finset.mem_univ σ)]
      change σ ⟨α j, hαL j⟩ * D_Qbar = (D_θ : QbarP) * σ ⟨α j, hαL j⟩
      rw [hD_eq, mul_comm]
    · intro σ' _ hne
      rw [Polynomial.eval_mul, Polynomial.eval_prod]
      have hzero : (∏ τ ∈ Finset.univ.erase σ', (Polynomial.X - Polynomial.C (τ θ)).eval (σ θ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ σ⟩) (by simp)
      rw [hzero, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ σ) hnot
  exact ⟨θ, f_θ, D_θ, P, hf_monic, hf_deg, hm_pos, hf_irred, hf_sqf, hf_eval_θ, hD_ne,
    hP_deg, hP_eval, hf_height, hD_bound, hP_bound⟩

/-- **Denominator-Cleared Primitive Polynomial Representation (General Algebraic Numbers)**:
Given algebraic numbers `y : Fin r → ℚ̄` with a common integer denominator `D_den ≥ 1`
(`∀ j, IsIntegral ℤ ((D_den : ℚ̄) * y j)`) and conjugate norm bound `‖σ (y j)‖ ≤ B_∞` (`1 ≤ B_∞`),
produces a primitive element `θ` of `L = ℚ(y_0, ..., y_{r-1})` (`m = [L : ℚ]`), its monic
minimal polynomial `f_θ ∈ ℤ[X]`, a nonzero integer denominator `q_den ∈ ℤ \ {0}`, and
integer polynomials `P : Fin r → ℤ[X]` of degree `< m` such that
`P_j(σ θ) = q_den * σ(y_j)` for every `σ : L →ₐ[ℚ] ℚ̄` and `j : Fin r`, with explicit
polynomial-bit-size bounds in `(r, m, D_den, B_∞)`. -/
theorem exists_primitive_poly_representation_rat {r D_den B_inf : ℕ}
    (hD_pos : 1 ≤ D_den) (hB_pos : 1 ≤ B_inf)
    (ι : QbarP →+* ℂ) (y : Fin r → QbarP)
    (hy_int : ∀ j : Fin r, IsIntegral ℤ ((D_den : QbarP) * y j))
    (hy_norm : ∀ (σ : QbarP →+* ℂ) (j : Fin r), ‖σ (y j)‖ ≤ (B_inf : ℝ)) :
    let L : IntermediateField ℚ QbarP := IntermediateField.adjoin ℚ (Set.range y)
    let m : ℕ := Module.finrank ℚ L
    let B : ℕ := D_den * B_inf
    let R : ℕ := r * m ^ 2 * B
    ∃ (θ : L) (f_θ : ℤ[X]) (q_den : ℤ) (P : Fin r → ℤ[X]),
      f_θ.Monic ∧
      f_θ.natDegree = m ∧
      1 ≤ m ∧
      Irreducible (f_θ.map (Int.castRingHom ℚ)) ∧
      Squarefree (f_θ.map (Int.castRingHom QbarP)) ∧
      (f_θ.map (Int.castRingHom QbarP)).eval θ.1 = 0 ∧
      q_den ≠ 0 ∧
      (∀ j, (P j).natDegree ≤ m - 1) ∧
      (∀ (σ : L →ₐ[ℚ] QbarP) (j : Fin r),
        ((P j).map (Int.castRingHom QbarP)).eval (σ θ) =
          (q_den : QbarP) * σ ⟨y j, IntermediateField.subset_adjoin ℚ (Set.range y) ⟨j, rfl⟩⟩) ∧
      maxCoeff1 f_θ ≤ (1 + R) ^ m ∧
      q_den.natAbs ≤ D_den * (2 * R + 1) ^ (m * m) ∧
      (∀ j k, ((P j).coeff k).natAbs ≤ m * B * (2 * R + 1) ^ (m * m)) := by
  intro L m B R
  let α : Fin r → QbarP := fun j => (D_den : QbarP) * y j
  have hD_ne_q : (D_den : QbarP) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL_eq : IntermediateField.adjoin ℚ (Set.range α) = L := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact L.mul_mem (L.natCast_mem D_den)
        (IntermediateField.subset_adjoin ℚ (Set.range y) ⟨j, rfl⟩)
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      have hα_mem : (D_den : QbarP) * y j ∈ IntermediateField.adjoin ℚ (Set.range α) :=
        IntermediateField.subset_adjoin ℚ (Set.range α) ⟨j, rfl⟩
      have hinv : (D_den : QbarP)⁻¹ ∈ IntermediateField.adjoin ℚ (Set.range α) :=
        (IntermediateField.adjoin ℚ (Set.range α)).inv_mem
          ((IntermediateField.adjoin ℚ (Set.range α)).natCast_mem D_den)
      have hy_eq : y j = (D_den : QbarP)⁻¹ * ((D_den : QbarP) * y j) := by
        rw [← mul_assoc, inv_mul_cancel₀ hD_ne_q, one_mul]
      rw [hy_eq]
      exact (IntermediateField.adjoin ℚ (Set.range α)).mul_mem hinv hα_mem
  have hB_ge : 1 ≤ B := Nat.mul_pos hD_pos hB_pos
  have hα_norm : ∀ (σ : QbarP →+* ℂ) (j : Fin r), ‖σ (α j)‖ ≤ (B : ℝ) := by
    intro σ j
    dsimp only [α]
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    calc (D_den : ℝ) * ‖σ (y j)‖
        ≤ (D_den : ℝ) * (B_inf : ℝ) :=
          mul_le_mul_of_nonneg_left (hy_norm σ j) (Nat.cast_nonneg D_den)
      _ = (B : ℝ) := by push_cast [B]; rfl
  obtain ⟨θ₀, f_θ, D_θ, P, hf_mon, hf_deg, hm_pos, hf_irr, hf_sqf, hf_ev, hD_ne,
    hP_deg, hP_ev, hf_ht, hD_bd, hP_bd⟩ :=
    exists_primitive_poly_representation hB_ge ι α hy_int hα_norm
  -- Transport `θ₀` and embeddings along `hL_eq`.
  let eL : IntermediateField.adjoin ℚ (Set.range α) ≃ₐ[ℚ] L := IntermediateField.equivOfEq hL_eq
  have hm_eq : Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range α)) = m :=
    LinearEquiv.finrank_eq eL.toLinearEquiv
  let θ : L := eL θ₀
  let q_den : ℤ := (D_den : ℤ) * D_θ
  have hq_ne : q_den ≠ 0 := mul_ne_zero (Int.ofNat_ne_zero.mpr (by omega)) hD_ne
  refine ⟨θ, f_θ, q_den, P, hf_mon, by simpa [hm_eq] using hf_deg, by simpa [hm_eq] using hm_pos,
    hf_irr, hf_sqf, by simpa [θ, eL] using hf_ev, hq_ne, by simpa [hm_eq] using hP_deg, ?_,
    by simpa [hm_eq, R] using hf_ht, ?_, by simpa [hm_eq, R] using hP_bd⟩
  · intro σ j
    have hev := hP_ev (σ.comp eL.toAlgHom) j
    have h1 : (σ.comp eL.toAlgHom) θ₀ = σ θ := rfl
    have h2 : (σ.comp eL.toAlgHom) ⟨α j, IntermediateField.subset_adjoin ℚ (Set.range α) ⟨j, rfl⟩⟩ =
        (D_den : QbarP) * σ ⟨y j, IntermediateField.subset_adjoin ℚ (Set.range y) ⟨j, rfl⟩⟩ := by
      have hsub : eL ⟨α j, IntermediateField.subset_adjoin ℚ (Set.range α) ⟨j, rfl⟩⟩ =
          (D_den : L) * ⟨y j, IntermediateField.subset_adjoin ℚ (Set.range y) ⟨j, rfl⟩⟩ := by
        apply Subtype.ext; rfl
      change σ (eL ⟨α j, _⟩) = _
      rw [hsub, map_mul, map_natCast]
    rw [h1, h2] at hev
    rw [hev]
    dsimp only [q_den]
    push_cast
    ring
  · dsimp only [q_den]
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left D_den (by simpa [hm_eq, R] using hD_bd)

end Smale5
