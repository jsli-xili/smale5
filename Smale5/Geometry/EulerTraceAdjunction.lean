/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Smale5.Parametrization.ShearFullDegree
import Smale5.Parametrization.InfinityDivisorParam
import Smale5.Geometry.AlgLinearSystemToInt

/-! # Euler traces and adjunction

The trace calculation yields the adjunction identities for plane curves of degree at
least three, including curves with singularities.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Smale5

open Polynomial MvPolynomial
open scoped Classical

private abbrev QbarE := AlgebraicNumbers
private abbrev QbarFunE := RatFunc AlgebraicNumbers

/-! ### 1. General Euler-Lagrange Trace and Dual-Basis Theorem -/

/-- The `k`-th Euler dual polynomial `b_k(Y) = ∑_{r=0}^{d-1-k} m_{k+1+r} Y^r` associated with a
polynomial `m ∈ R[X]` of degree `d`. -/
noncomputable def eulerDualPoly {R : Type*} [CommRing R] (m : R[X]) (k : ℕ) : R[X] :=
  ∑ r ∈ Finset.range (m.natDegree - k), Polynomial.C (m.coeff (k + 1 + r)) * Polynomial.X ^ r

/-- Pure polynomial telescoping identity:
`(X - C a) * ∑_{k < d} C (eval a (eulerDualPoly m k)) * X^k = m - C (eval a m)`
for any `m ∈ R[X]` of degree `d = m.natDegree`. -/
theorem X_sub_C_mul_eulerDual_eq {R : Type*} [CommRing R] (m : R[X]) (a : R) :
    (Polynomial.X - Polynomial.C a) *
      (∑ k ∈ Finset.range m.natDegree, Polynomial.C ((eulerDualPoly m k).eval a) * Polynomial.X ^ k) =
      m - Polynomial.C (m.eval a) := by
  ext n
  set d := m.natDegree
  have hcoeff_S : ∀ j : ℕ,
      (∑ k ∈ Finset.range d, Polynomial.C ((eulerDualPoly m k).eval a) * Polynomial.X ^ k).coeff j =
        if j < d then (eulerDualPoly m j).eval a else 0 := by
    intro j
    rw [Polynomial.finsetSum_coeff]
    by_cases hj : j < d
    · rw [ite_eq_left hj, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (Ne.symm hkj), mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
    · rw [ite_eq_right hj]
      apply Finset.sum_eq_zero
      intro k hk
      have hkj : k ≠ j := by have := Finset.mem_range.mp hk; omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (Ne.symm hkj), mul_zero]
  have heval_dual : ∀ k : ℕ, k < d →
      (eulerDualPoly m k).eval a =
        ∑ r ∈ Finset.range (d - k), m.coeff (k + 1 + r) * a ^ r := by
    intro k _
    unfold eulerDualPoly
    rw [Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro r _
    simp
  rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_sub]
  cases n with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, zero_sub, Polynomial.coeff_C_zero, hcoeff_S 0]
    by_cases hd0 : 0 < d
    · rw [ite_eq_left hd0, heval_dual 0 hd0]
      have hm_eval : m.eval a = ∑ i ∈ Finset.range (d + 1), m.coeff i * a ^ i :=
        Polynomial.eval_eq_sum_range' (Nat.lt_succ_self d) a
      rw [hm_eval, Finset.sum_range_succ']
      simp only [pow_zero, mul_one, zero_add, Nat.sub_zero]
      rw [Finset.mul_sum]
      have hsum_eq :
          ∑ r ∈ Finset.range d, a * (m.coeff (1 + r) * a ^ r) =
            ∑ r ∈ Finset.range d, m.coeff (r + 1) * a ^ (r + 1) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [Nat.add_comm 1 r, pow_succ]
        ring
      rw [hsum_eq]
      ring
    · have hd_eq : d = 0 := by omega
      rw [ite_eq_right hd0, mul_zero, neg_zero]
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd_eq]
      simp
  | succ n' =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_succ, sub_zero,
      hcoeff_S n', hcoeff_S (n' + 1)]
    by_cases hlt1 : n' + 1 < d
    · have hlt0 : n' < d := by omega
      rw [ite_eq_left hlt0, ite_eq_left hlt1, heval_dual n' hlt0, heval_dual (n' + 1) hlt1]
      have hsub : d - n' = (d - (n' + 1)) + 1 := by omega
      rw [hsub, Finset.sum_range_succ', Finset.mul_sum]
      simp only [add_zero, pow_zero, mul_one]
      have hsum_eq :
          ∑ r ∈ Finset.range (d - (n' + 1)), a * (m.coeff (n' + 1 + 1 + r) * a ^ r) =
            ∑ r ∈ Finset.range (d - (n' + 1)), m.coeff (n' + 1 + (r + 1)) * a ^ (r + 1) := by
        apply Finset.sum_congr rfl
        intro r _
        have hidx : n' + 1 + 1 + r = n' + 1 + (r + 1) := by omega
        rw [hidx, pow_succ]
        ring
      rw [hsum_eq]
      ring
    · by_cases hlt0 : n' < d
      · have hn'_eq : n' + 1 = d := by omega
        rw [ite_eq_left hlt0, ite_eq_right hlt1, mul_zero, sub_zero, heval_dual n' hlt0]
        have hsub : d - n' = 1 := by omega
        rw [hsub, Finset.sum_range_one]
        simp [hn'_eq]
      · rw [ite_eq_right hlt0, ite_eq_right hlt1, mul_zero, sub_zero]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- For a monic polynomial `P = ∏ j ∈ s, (X - C (v j))` over a field `F` with `v` injective on `s`,
and any `i ∈ s`, `P'(v i) = ∏ j ∈ s.erase i, (v i - v j)` and `P'(v i) ≠ 0`. -/
private lemma eval_derivative_prod_X_sub_C {F ι : Type*} [Field F]
    (s : Finset ι) (v : ι → F) {i : ι} (hi : i ∈ s) :
    (Polynomial.derivative (∏ j ∈ s, (Polynomial.X - Polynomial.C (v j)))).eval (v i) =
      ∏ j ∈ s.erase i, (v i - v j) := by
  rw [← Finset.mul_prod_erase s _ hi, Polynomial.derivative_mul,
    Polynomial.derivative_X_sub_C, one_mul, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_self, zero_mul, add_zero, Polynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro j _
  simp

private lemma prod_sub_ne_zero_of_injOn {F ι : Type*} [Field F]
    (s : Finset ι) (v : ι → F) (hvs : Set.InjOn v s) {i : ι} (hi : i ∈ s) :
    (∏ j ∈ s.erase i, (v i - v j)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  rcases Finset.mem_erase.mp hj with ⟨hji, hjs⟩
  exact sub_ne_zero.mpr (fun heq => hji (hvs hjs hi heq.symm))

/-- Relation between `Lagrange.basis s v i` and `eulerDualPoly` of `P = ∏ j ∈ s, (X - C (v j))`:
`(Lagrange.basis s v i).coeff k = (eulerDualPoly P k).eval (v i) / P'(v i)` for all `k < #s`. -/
private lemma coeff_lagrange_basis_eq_eulerDual_div_deriv {F ι : Type*} [Field F]
    (s : Finset ι) (v : ι → F) {i : ι} (hi : i ∈ s) (k : ℕ) (hk : k < s.card) :
    (Lagrange.basis s v i).coeff k =
      (eulerDualPoly (∏ j ∈ s, (Polynomial.X - Polynomial.C (v j))) k).eval (v i) /
        (Polynomial.derivative (∏ j ∈ s, (Polynomial.X - Polynomial.C (v j)))).eval (v i) := by
  set P : F[X] := ∏ j ∈ s, (Polynomial.X - Polynomial.C (v j))
  have hP_deg : P.natDegree = s.card := by
    rw [Polynomial.natDegree_prod _ _ (fun j _ => Polynomial.X_sub_C_ne_zero (v j))]
    simp
  have hP_eval : P.eval (v i) = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hi (by simp)
  have hP_div :
      (Polynomial.X - Polynomial.C (v i)) * (∏ j ∈ s.erase i, (Polynomial.X - Polynomial.C (v j))) =
        (Polynomial.X - Polynomial.C (v i)) *
          (∑ r ∈ Finset.range P.natDegree,
            Polynomial.C ((eulerDualPoly P r).eval (v i)) * Polynomial.X ^ r) := by
    rw [X_sub_C_mul_eulerDual_eq P (v i), hP_eval, map_zero, sub_zero]
    exact Finset.mul_prod_erase s (fun j => Polynomial.X - Polynomial.C (v j)) hi
  have hquot :
      (∏ j ∈ s.erase i, (Polynomial.X - Polynomial.C (v j))) =
        ∑ r ∈ Finset.range P.natDegree,
          Polynomial.C ((eulerDualPoly P r).eval (v i)) * Polynomial.X ^ r :=
    mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (v i)) hP_div
  have hbasis : Lagrange.basis s v i =
      Polynomial.C ((∏ j ∈ s.erase i, (v i - v j))⁻¹) *
        (∏ j ∈ s.erase i, (Polynomial.X - Polynomial.C (v j))) := by
    unfold Lagrange.basis Lagrange.basisDivisor
    rw [Finset.prod_mul_distrib, ← map_prod, ← Finset.prod_inv_distrib]
  rw [hbasis, hquot, eval_derivative_prod_X_sub_C s v hi, Polynomial.coeff_C_mul,
    Polynomial.finsetSum_coeff]
  have hcoeff_sum :
      (∑ r ∈ Finset.range P.natDegree,
        (Polynomial.C ((eulerDualPoly P r).eval (v i)) * Polynomial.X ^ r).coeff k) =
        (eulerDualPoly P k).eval (v i) := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro r _ hrk
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (Ne.symm hrk), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hcoeff_sum]; ring

/-- **Euler-Lagrange Dual-Basis Coefficient Identity**:
Let `K` be a characteristic-zero field and `E / K` a finite extension with `E = K(α)` and
`m = minpoly K α` of degree `d = finrank K E ≥ 1`. Then for every `Q ∈ K[X]` with `Q.natDegree < d`
and every `k < d`:
`Algebra.trace K E (aeval α Q * aeval α (eulerDualPoly m k) / aeval α (derivative m)) = Q.coeff k`. -/
theorem trace_mul_eulerDual_div_derivative_eq_coeff
    {K E : Type*} [Field K] [CharZero K] [Field E] [Algebra K E] [FiniteDimensional K E]
    (α : E) (hgen : IntermediateField.adjoin K ({α} : Set E) = ⊤)
    (Q : K[X]) (hQ : Q.degree < (minpoly K α).natDegree) (k : ℕ) (hk : k < (minpoly K α).natDegree) :
    Algebra.trace K E
      (Polynomial.aeval α Q * Polynomial.aeval α (eulerDualPoly (minpoly K α) k) /
        Polynomial.aeval α (Polynomial.derivative (minpoly K α))) = Q.coeff k := by
  set m : K[X] := minpoly K α
  set d : ℕ := m.natDegree
  have hα_int : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  have hm_monic : m.Monic := minpoly.monic hα_int
  have hm_irred : Irreducible m := minpoly.irreducible hα_int
  have hm_sep : m.Separable := hm_irred.separable
  let Ω := AlgebraicClosure K
  -- Pass to `Ω = AlgebraicClosure K` via `algebraMap K Ω`, which is injective.
  apply FaithfulSMul.algebraMap_injective K Ω
  rw [trace_eq_sum_embeddings Ω]
  -- Let `s = Finset.univ : Finset (E →ₐ[K] Ω)` and `v σ = σ α`.
  let s : Finset (E →ₐ[K] Ω) := Finset.univ
  let v : (E →ₐ[K] Ω) → Ω := fun σ => σ α
  have hvs : Set.InjOn v (s : Set (E →ₐ[K] Ω)) := by
    intro σ₁ _ σ₂ _ hσ
    have hcomp : σ₁.toRingHom = σ₂.toRingHom := by
      have heq_sub : ∀ z ∈ (IntermediateField.adjoin K ({α} : Set E) : Set E), σ₁ z = σ₂ z := by
        intro z hz
        let eqF : IntermediateField K E :=
          { carrier := {w | σ₁ w = σ₂ w}
            add_mem' := fun {a b} ha hb => by change σ₁ (a + b) = σ₂ (a + b); change σ₁ a = σ₂ a at ha; change σ₁ b = σ₂ b at hb; rw [map_add, map_add, ha, hb]
            zero_mem' := by change σ₁ 0 = σ₂ 0; rw [map_zero, map_zero]
            mul_mem' := fun {a b} ha hb => by change σ₁ (a * b) = σ₂ (a * b); change σ₁ a = σ₂ a at ha; change σ₁ b = σ₂ b at hb; rw [map_mul, map_mul, ha, hb]
            one_mem' := by change σ₁ 1 = σ₂ 1; rw [map_one, map_one]
            inv_mem' := fun _ ha => by change σ₁ _⁻¹ = σ₂ _⁻¹; rw [map_inv₀, map_inv₀, ha]
            algebraMap_mem' := fun c => by change σ₁ _ = σ₂ _; rw [AlgHom.commutes, AlgHom.commutes] }
        have hle : IntermediateField.adjoin K ({α} : Set E) ≤ eqF := by
          rw [IntermediateField.adjoin_le_iff]
          intro w hw
          rcases Set.mem_singleton_iff.mp hw with rfl
          exact hσ
        exact hle hz
      ext z
      exact heq_sub z (by rw [hgen]; trivial)
    exact AlgHom.ext (RingHom.congr_fun hcomp)
  -- `m.map (algebraMap K Ω) = ∏ σ ∈ s, (X - C (σ α))`.
  have hm_map_eq : m.map (algebraMap K Ω) = ∏ σ ∈ s, (Polynomial.X - Polynomial.C (v σ)) := by

    have hsplits : (m.map (algebraMap K Ω)).Splits := IsAlgClosed.splits _
    have hnodup : (m.map (algebraMap K Ω)).roots.Nodup :=
      Polynomial.nodup_roots ((Polynomial.separable_map (algebraMap K Ω)).mpr hm_sep)
    have hmonic_map : (m.map (algebraMap K Ω)).Monic := hm_monic.map (algebraMap K Ω)
    have hcard_s : s.card = d := by
      have hcard_emb : Fintype.card (E →ₐ[K] Ω) = Module.finrank K E :=
        AlgHom.card K E Ω
      have hfinrank : Module.finrank K E = d := by
        have h1 := IntermediateField.adjoin.finrank hα_int
        have h2 : Module.finrank K (IntermediateField.adjoin K ({α} : Set E)) = Module.finrank K E := by
          rw [hgen]
          exact LinearEquiv.finrank_eq Submodule.topEquiv
        exact h2.symm.trans h1
      rw [Finset.card_univ, hcard_emb, hfinrank]
    have hsub_roots : s.image v ⊆ (m.map (algebraMap K Ω)).roots.toFinset := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨σ, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hmonic_map.ne_zero, Polynomial.IsRoot.def,
        Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply,
        minpoly.aeval K α, map_zero]
    have hcard_eq : (s.image v).card = (m.map (algebraMap K Ω)).roots.toFinset.card := by
      rw [Finset.card_image_of_injOn hvs, hcard_s, Multiset.toFinset_card_of_nodup hnodup,
        ← hsplits.natDegree_eq_card_roots, hm_monic.natDegree_map]
    have himg_eq : s.image v = (m.map (algebraMap K Ω)).roots.toFinset :=
      Finset.eq_of_subset_of_card_le hsub_roots (le_of_eq hcard_eq.symm)
    have hprod_eq : (m.map (algebraMap K Ω)).roots.map (fun r => Polynomial.X - Polynomial.C r) =
        (s.image v).val.map (fun r => Polynomial.X - Polynomial.C r) := by
      congr 1
      rw [himg_eq, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
    conv_lhs => rw [hsplits.eq_prod_roots, hmonic_map.leadingCoeff, map_one, one_mul]
    rw [hprod_eq]
    change ∏ r ∈ s.image v, (Polynomial.X - Polynomial.C r) =
      ∏ σ ∈ s, (Polynomial.X - Polynomial.C (v σ))
    exact Finset.prod_image (fun a ha b hb h => hvs ha hb h)
  -- Apply `Lagrange.eq_interpolate` to `Q.map (algebraMap K Ω)`.
  have hcard_s : s.card = d := by
    have := congrArg Polynomial.natDegree hm_map_eq
    rw [hm_monic.natDegree_map,
      Polynomial.natDegree_prod _ _ (fun σ _ => Polynomial.X_sub_C_ne_zero (v σ))] at this
    simpa [Polynomial.natDegree_X_sub_C] using this.symm
  have hQ_map_deg : (Q.map (algebraMap K Ω)).degree < s.card := by
    rw [hcard_s, Polynomial.degree_map_eq_of_injective (algebraMap K Ω).injective]
    exact hQ
  have hinterp := Lagrange.eq_interpolate hvs hQ_map_deg
  have hcoeff := congrArg (fun p : Ω[X] => p.coeff k) hinterp
  rw [Polynomial.coeff_map, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff] at hcoeff
  rw [hcoeff]
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [Polynomial.coeff_C_mul, coeff_lagrange_basis_eq_eulerDual_div_deriv s v hσ k (hcard_s ▸ hk)]
  rw [← hm_map_eq, map_div₀, map_mul]
  -- Match each of the three `Polynomial.aeval` evaluations under `σ`.
  have hQ_ev : σ (Polynomial.aeval α Q) = (Q.map (algebraMap K Ω)).eval (v σ) := by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply]
  have hm'_ev : σ (Polynomial.aeval α (Polynomial.derivative m)) =
      (Polynomial.derivative (m.map (algebraMap K Ω))).eval (v σ) := by
    rw [Polynomial.derivative_map,
      Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply]
  have hdual_ev : σ (Polynomial.aeval α (eulerDualPoly m k)) =
      (eulerDualPoly (m.map (algebraMap K Ω)) k).eval (v σ) := by
    have hmap_dual : (eulerDualPoly m k).map (algebraMap K Ω) =
        eulerDualPoly (m.map (algebraMap K Ω)) k := by
      unfold eulerDualPoly
      rw [hm_monic.natDegree_map, Polynomial.map_sum]
      apply Finset.sum_congr rfl
      intro r _
      simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
        Polynomial.coeff_map]
    rw [← hmap_dual, Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply]
  rw [hQ_ev, hm'_ev, hdual_ev, mul_div_assoc]

/-- **Euler's Trace Formula**: for `deg Q < d` (`Q = 0` allowed),
`Tr_{E/K}(Q(α) / m'(α)) = Q.coeff (d - 1)`. -/
theorem trace_div_derivative_eq_coeff
    {K E : Type*} [Field K] [CharZero K] [Field E] [Algebra K E] [FiniteDimensional K E]
    (α : E) (hgen : IntermediateField.adjoin K ({α} : Set E) = ⊤)
    (Q : K[X]) (hQ : Q.degree < (minpoly K α).natDegree) :
    Algebra.trace K E
      (Polynomial.aeval α Q / Polynomial.aeval α (Polynomial.derivative (minpoly K α))) =
      Q.coeff ((minpoly K α).natDegree - 1) := by
  have hα_int : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  have hm_pos : 0 < (minpoly K α).natDegree := minpoly.natDegree_pos hα_int
  have hdual_top : eulerDualPoly (minpoly K α) ((minpoly K α).natDegree - 1) = 1 := by
    unfold eulerDualPoly
    have hsub : (minpoly K α).natDegree - ((minpoly K α).natDegree - 1) = 1 := by omega
    rw [hsub, Finset.sum_range_one]
    have hidx : (minpoly K α).natDegree - 1 + 1 + 0 = (minpoly K α).natDegree := by omega
    rw [hidx, pow_zero, mul_one, ← Polynomial.leadingCoeff, (minpoly.monic hα_int).leadingCoeff, map_one]
  have h := trace_mul_eulerDual_div_derivative_eq_coeff α hgen Q hQ ((minpoly K α).natDegree - 1) (by omega)
  rw [hdual_top, map_one, mul_one] at h
  exact h

/-- **Explicit Dual-Basis Expansion**: for every `u ∈ E = K(α)`,
`u = ∑_{k < d} Tr_{E/K}(u * b_k(α) / m'(α)) * α^k`. -/
theorem dual_basis_expansion_eq
    {K E : Type*} [Field K] [CharZero K] [Field E] [Algebra K E] [FiniteDimensional K E]
    (α : E) (hgen : IntermediateField.adjoin K ({α} : Set E) = ⊤) (u : E) :
    u = ∑ k ∈ Finset.range (minpoly K α).natDegree,
      algebraMap K E
        (Algebra.trace K E
          (u * Polynomial.aeval α (eulerDualPoly (minpoly K α) k) /
            Polynomial.aeval α (Polynomial.derivative (minpoly K α)))) * α ^ k := by
  have hα_int : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  set d := (minpoly K α).natDegree
  -- Express `u` as `aeval α Q` with `Q.degree < d` using `adjoin.powerBasis`.
  let pb := IntermediateField.adjoin.powerBasis hα_int
  let u' : IntermediateField.adjoin K ({α} : Set E) := ⟨u, by rw [hgen]; trivial⟩
  have hdim : pb.dim = d := IntermediateField.adjoin.powerBasis_dim hα_int
  let c : ℕ → K := fun k => if hk : k < d then pb.basis.repr u' ⟨k, hdim ▸ hk⟩ else 0
  let P : K[X] := ∑ k ∈ Finset.range d, Polynomial.C (c k) * Polynomial.X ^ k
  have hP_deg : P.degree < d := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro n hn
    dsimp only [P]
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro k hk
    have hkd : k < d := Finset.mem_range.mp hk
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega : n ≠ k), mul_zero]
  have hP_coeff : ∀ k < d, P.coeff k = c k := by
    intro k hk
    dsimp only [P]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (Ne.symm hjk), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hk) hnot
  have hu_eq : u = Polynomial.aeval α P := by
    have hrepr := pb.basis.sum_repr u'
    have hval : u = ∑ i : Fin pb.dim, algebraMap K E (pb.basis.repr u' i) * α ^ (i : ℕ) := by
      have hsub := congrArg Subtype.val hrepr
      change u'.val = _
      rw [← hsub, AddSubmonoidClass.coe_finsetSum]
      apply Finset.sum_congr rfl
      intro i _
      change (pb.basis.repr u' i • (pb.basis i : E)) = _
      rw [Algebra.smul_def, PowerBasis.coe_basis, SubmonoidClass.coe_pow]
      rfl
    rw [hval]
    dsimp only [P]
    rw [map_sum]
    have hsum_d :
        (∑ i : Fin pb.dim, algebraMap K E (pb.basis.repr u' i) * α ^ (i : ℕ)) =
        ∑ k ∈ Finset.range d, algebraMap K E (c k) * α ^ k := by
      refine Finset.sum_bij (fun (i : Fin pb.dim) _ => (i : ℕ)) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_range.mpr (hdim ▸ i.isLt)
      · intro i _ j _ h; exact Fin.ext h
      · intro k hk
        have hkd : k < d := Finset.mem_range.mp hk
        exact ⟨⟨k, hdim ▸ hkd⟩, Finset.mem_univ _, rfl⟩
      · intro i _
        have hid : (i : ℕ) < d := hdim ▸ i.isLt
        simp only [c, dite_eq_left hid]
    rw [hsum_d]
    apply Finset.sum_congr rfl
    intro k _
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  rw [hu_eq]
  conv_lhs =>
    dsimp only [P]
    rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkd : k < d := Finset.mem_range.mp hk
  rw [trace_mul_eulerDual_div_derivative_eq_coeff α hgen P hP_deg k hkd, hP_coeff k hkd]
  simp [Polynomial.aeval_C, Polynomial.aeval_X]

/-! ### 2. Pure Polynomial Trace Regularity for `M(T) = A(T) - x C(T)` -/

/-- Pure polynomial Bézout + truncated geometric series identity in `ℚ̄[x][T]`:
Given coprime `A, C ∈ ℚ̄[T]` with `C.natDegree = d ≥ 1`, `A.natDegree ≤ d`, any `r : ℕ`,
and any `P ∈ ℚ̄[T]` with `P.natDegree ≤ r * d + (2 * d - 2)`, there exist `Q_M, Q_C ∈ (ℚ̄[X])[T]`
such that:
1. `P_lift = Q_M * C_lift^{r+1} + Q_C * (A_lift - C(X) * C_lift)` in `(ℚ̄[X])[T]`,
2. `Q_M.natDegree < d` (in `T`),
3. `(Q_M.coeff (d - 1)) * C (C.leadingCoeff ^ (r + 1)) = -(Q_C.coeff ((r + 1) * d - 1)) * (C (A.coeff d) - X * C (C.coeff d))`,
4. `(Q_C.coeff ((r + 1) * d - 1)).natDegree ≤ r` (in `x`). -/
theorem poly_partial_fraction_for_trace
    {A C P : Polynomial QbarE} {d r : ℕ}
    (hd : 1 ≤ d) (hC_deg : C.natDegree = d) (hA_deg : A.natDegree ≤ d)
    (hcop : IsCoprime A C)
    (hP_deg : P.natDegree ≤ r * d + (2 * d - 2)) :
    let lift : Polynomial QbarE →+* Polynomial (Polynomial QbarE) :=
      Polynomial.mapRingHom Polynomial.C
    let M : Polynomial (Polynomial QbarE) := lift A - Polynomial.C Polynomial.X * lift C
    ∃ (Q_M Q_C : Polynomial (Polynomial QbarE)),
      lift P = Q_M * (lift C) ^ (r + 1) + Q_C * M ∧
      Q_M.degree < d ∧
      (Q_M.coeff (d - 1)) * Polynomial.C (C.leadingCoeff ^ (r + 1)) =
        -(Q_C.coeff ((r + 1) * d - 1)) *
          (Polynomial.C (A.coeff d) - Polynomial.X * Polynomial.C (C.coeff d)) ∧
      (Q_C.coeff ((r + 1) * d - 1)).natDegree ≤ r := by
  intro lift M
  have hC_ne : C ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hC_deg; omega
  have hlcC_ne : C.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hC_ne
  -- Step 1: `A` and `C^{r+1}` are coprime in `ℚ̄[T]`, so `∃ U V, U * A + V * C^{r+1} = 1`.
  obtain ⟨U, V, hUV⟩ := hcop.pow_right (n := r + 1)
  -- Step 2: Form the truncated geometric series `G = lift (P * U) * ∑_{k=0}^r (C(X) * lift (C * U))^k`
  -- in `(ℚ̄[X])[T]`, and reduce it modulo the monicized polynomial `lift (C^{r+1})`.
  set c_inv : QbarE := (C.leadingCoeff ^ (r + 1))⁻¹
  have hc_inv_mul : c_inv * C.leadingCoeff ^ (r + 1) = 1 :=
    inv_mul_cancel₀ (pow_ne_zero (r + 1) hlcC_ne)
  set C_pow_monic : Polynomial QbarE := Polynomial.C c_inv * C ^ (r + 1)
  have hCpow_monic : C_pow_monic.Monic := by
    dsimp only [C_pow_monic]
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_pow, hc_inv_mul]
  have hCpow_deg : C_pow_monic.natDegree = (r + 1) * d := by
    dsimp only [C_pow_monic]
    rw [Polynomial.natDegree_C_mul (inv_ne_zero (pow_ne_zero (r + 1) hlcC_ne)),
      Polynomial.natDegree_pow, hC_deg]
  -- Define `q_k ∈ ℚ̄[T]` as `(P * U * (C * U)^k) %ₘ C_pow_monic` for each `k ≤ r`.
  -- This keeps `deg_x` manifestly `≤ r` and `deg_T < (r + 1) * d` automatically.
  let qk : ℕ → Polynomial QbarE := fun k => (P * U * (C * U) ^ k) %ₘ C_pow_monic
  let Q_C : Polynomial (Polynomial QbarE) :=
    ∑ k ∈ Finset.range (r + 1), Polynomial.C (Polynomial.X ^ k) * lift (qk k)
  -- Check `Q_C.coeff j` has `natDegree ≤ r` for every `j`, and `Q_C.degree < (r + 1) * d`.
  have hQC_coeff_deg : ∀ j : ℕ, (Q_C.coeff j).natDegree ≤ r := by
    intro j
    dsimp only [Q_C]
    rw [Polynomial.finsetSum_coeff]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_C_mul]
    have hcoeff_lift : (lift (qk k)).coeff j = Polynomial.C ((qk k).coeff j) :=
      Polynomial.coeff_map Polynomial.C j
    rw [hcoeff_lift]
    refine le_trans Polynomial.natDegree_mul_le ?_
    simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_C, add_zero]
    exact hkr
  have hQC_deg : Q_C.degree < ((r + 1) * d : ℕ) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro n hn
    dsimp only [Q_C]
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro k _
    rw [Polynomial.coeff_C_mul]
    have hcoeff_lift : (lift (qk k)).coeff n = Polynomial.C ((qk k).coeff n) :=
      Polynomial.coeff_map Polynomial.C n
    rw [hcoeff_lift]
    have hlt_qk : (qk k).degree < ((r + 1) * d : ℕ) := by
      rw [← hCpow_deg, ← Polynomial.degree_eq_natDegree hCpow_monic.ne_zero]
      exact Polynomial.degree_modByMonic_lt _ hCpow_monic
    have h0 : (qk k).coeff n = 0 := Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hlt_qk (WithBot.coe_le_coe.mpr hn))
    rw [h0, map_zero, mul_zero]
  -- Step 3: Prove `lift (C^{r+1}) ∣ lift P - Q_C * M` in `(ℚ̄[X])[T]`.
  have hdvd_Cpow : (lift C) ^ (r + 1) ∣ lift P - Q_C * M := by
    -- Express `Q_C` as `∑_{k ≤ r} C(X^k) * lift (P * U * (C * U)^k)` modulo `(lift C)^(r+1)`.
    have hqk_mod : ∀ k : ℕ,
        (lift C) ^ (r + 1) ∣ lift (P * U * (C * U) ^ k) - lift (qk k) := by
      intro k
      have hdiv := Polynomial.modByMonic_add_div (P * U * (C * U) ^ k) C_pow_monic
      have hsub : P * U * (C * U) ^ k - qk k =
          C ^ (r + 1) * (Polynomial.C c_inv * ((P * U * (C * U) ^ k) /ₘ C_pow_monic)) := by
        dsimp only [qk, C_pow_monic] at hdiv ⊢
        linear_combination -hdiv
      refine ⟨lift (Polynomial.C c_inv * ((P * U * (C * U) ^ k) /ₘ C_pow_monic)), ?_⟩
      rw [← map_sub, hsub, map_mul, map_pow]
    let G : Polynomial (Polynomial QbarE) :=
      ∑ k ∈ Finset.range (r + 1), Polynomial.C (Polynomial.X ^ k) * lift (P * U * (C * U) ^ k)
    have hG_sub_QC : (lift C) ^ (r + 1) ∣ G - Q_C := by
      dsimp only [G, Q_C]
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun k _ => ?_
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right (hqk_mod k) _
    have hG_mul_M : (lift C) ^ (r + 1) ∣ lift P - G * M := by
      -- Telescope `G * M` using `U * A = 1 - V * C^{r+1}`.
      have hUA : lift U * lift A = 1 - lift V * (lift C) ^ (r + 1) := by
        have := congrArg lift hUV
        rw [map_add, map_mul, map_mul, map_pow, map_one] at this
        linear_combination this
      have hG_eq : G = lift P * lift U *
          ∑ k ∈ Finset.range (r + 1), (Polynomial.C Polynomial.X * lift C * lift U) ^ k := by
        dsimp only [G]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        simp only [map_mul, map_pow, mul_pow]
        ring
      have hUM : lift U * M = (1 - Polynomial.C Polynomial.X * lift C * lift U) -
          lift V * (lift C) ^ (r + 1) := by
        dsimp only [M]
        linear_combination hUA
      have hgeom :
          (∑ k ∈ Finset.range (r + 1), (Polynomial.C Polynomial.X * lift C * lift U) ^ k) *
            (1 - Polynomial.C Polynomial.X * lift C * lift U) =
            1 - (Polynomial.C Polynomial.X * lift C * lift U) ^ (r + 1) := by
        have := geom_sum_mul (Polynomial.C Polynomial.X * lift C * lift U) (r + 1)
        linear_combination -this
      have hGM_eq : lift P - G * M =
          (lift C) ^ (r + 1) *
            (lift P * (Polynomial.C Polynomial.X * lift U) ^ (r + 1) +
              lift P * (∑ k ∈ Finset.range (r + 1), (Polynomial.C Polynomial.X * lift C * lift U) ^ k) * lift V) := by
        rw [hG_eq]
        have hstep :
            lift P * lift U *
              (∑ k ∈ Finset.range (r + 1), (Polynomial.C Polynomial.X * lift C * lift U) ^ k) * M =
            lift P * ((∑ k ∈ Finset.range (r + 1), (Polynomial.C Polynomial.X * lift C * lift U) ^ k) * (lift U * M)) := by
          ring
        rw [hstep, hUM, mul_sub, hgeom]
        have hpow_split : (Polynomial.C Polynomial.X * lift C * lift U) ^ (r + 1) =
            (lift C) ^ (r + 1) * (Polynomial.C Polynomial.X * lift U) ^ (r + 1) := by
          rw [mul_pow, mul_pow]; ring
        rw [hpow_split]
        ring
      exact ⟨_, hGM_eq⟩
    have hsplit : lift P - Q_C * M = (lift P - G * M) + (G - Q_C) * M := by ring
    rw [hsplit]
    exact dvd_add hG_mul_M (dvd_mul_of_dvd_left hG_sub_QC M)
  obtain ⟨Q_M, hQM_eq⟩ := hdvd_Cpow
  have hmain : lift P = Q_M * (lift C) ^ (r + 1) + Q_C * M := by
    linear_combination hQM_eq
  have hlift_natDeg : ∀ f : Polynomial QbarE, (lift f).natDegree = f.natDegree := fun f =>
    Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective f
  have hlift_lc : ∀ f : Polynomial QbarE, (lift f).leadingCoeff = Polynomial.C f.leadingCoeff := fun f =>
    Polynomial.leadingCoeff_map_of_injective Polynomial.C_injective f
  have hlift_ne : ∀ f : Polynomial QbarE, f ≠ 0 → lift f ≠ 0 := fun f hf =>
    (Polynomial.map_ne_zero_iff Polynomial.C_injective).mpr hf
  -- Step 4: Degree bound `Q_M.degree < d` and leading coefficient identity.
  have hCpow_lift_deg : ((lift C) ^ (r + 1)).natDegree = (r + 1) * d := by
    rw [← map_pow, hlift_natDeg, Polynomial.natDegree_pow, hC_deg]
  have hCpow_lift_lc : ((lift C) ^ (r + 1)).leadingCoeff = Polynomial.C (C.leadingCoeff ^ (r + 1)) := by
    rw [← map_pow, hlift_lc, Polynomial.leadingCoeff_pow]
  have hCpow_lift_ne : (lift C) ^ (r + 1) ≠ 0 := by
    rw [← map_pow]
    exact hlift_ne _ (pow_ne_zero (r + 1) hC_ne)
  have hM_deg : M.natDegree ≤ d := by
    dsimp only [M]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · rw [hlift_natDeg]; exact hA_deg
    · refine le_trans (Polynomial.natDegree_C_mul_le Polynomial.X (lift C)) ?_
      rw [hlift_natDeg, hC_deg]
  have hmul_pos : 1 ≤ (r + 1) * d := Nat.mul_le_mul (Nat.succ_pos r) hd
  have hmul_eq_add : (r + 2) * d = (r + 1) * d + d := by ring
  have hQM_deg : Q_M.degree < d := by
    by_cases hQM0 : Q_M = 0
    · rw [hQM0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe d
    · rw [Polynomial.degree_eq_natDegree hQM0]
      norm_cast
      have hmul_deg : (Q_M * (lift C) ^ (r + 1)).natDegree = Q_M.natDegree + (r + 1) * d := by
        rw [Polynomial.natDegree_mul hQM0 hCpow_lift_ne, hCpow_lift_deg]
      have hrhs_deg : (lift P - Q_C * M).natDegree ≤ (r + 2) * d - 1 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · rw [hlift_natDeg]
          have hP_le : r * d + (2 * d - 2) ≤ (r + 2) * d - 1 := by
            have : (r + 2) * d = r * d + 2 * d := by ring
            omega
          omega
        · by_cases hQC0 : Q_C = 0
          · simp [hQC0]
          · have hQC_nd : Q_C.natDegree < (r + 1) * d := by
              rw [Polynomial.degree_eq_natDegree hQC0] at hQC_deg
              exact_mod_cast hQC_deg
            have h1 : (Q_C * M).natDegree ≤ Q_C.natDegree + M.natDegree := Polynomial.natDegree_mul_le
            omega
      have hQM_mul_eq : Q_M * (lift C) ^ (r + 1) = lift P - Q_C * M := by linear_combination -hmain
      rw [hQM_mul_eq] at hmul_deg
      omega
  -- Step 5: Extract coefficient of `T^{(r + 2) * d - 1}` from `Q_M * C^{r+1} = lift P - Q_C * M`.
  have htop_coeff :
      (Q_M.coeff (d - 1)) * Polynomial.C (C.leadingCoeff ^ (r + 1)) =
        -(Q_C.coeff ((r + 1) * d - 1)) *
          (Polynomial.C (A.coeff d) - Polynomial.X * Polynomial.C (C.coeff d)) := by
    have hQM_mul_eq : Q_M * (lift C) ^ (r + 1) = lift P - Q_C * M := by linear_combination -hmain
    have hc := congrArg (fun f : Polynomial (Polynomial QbarE) => f.coeff ((r + 2) * d - 1)) hQM_mul_eq
    have hidx1 : (r + 2) * d - 1 = (d - 1) + (r + 1) * d := by omega
    have hidx2 : (r + 2) * d - 1 = ((r + 1) * d - 1) + d := by omega
    have hQM_nd : Q_M.natDegree ≤ d - 1 := by
      by_cases hQM0 : Q_M = 0
      · simp [hQM0]
      · rw [Polynomial.degree_eq_natDegree hQM0] at hQM_deg
        have : Q_M.natDegree < d := by exact_mod_cast hQM_deg
        omega
    have hQC_nd : Q_C.natDegree ≤ (r + 1) * d - 1 := by
      by_cases hQC0 : Q_C = 0
      · simp [hQC0]
      · rw [Polynomial.degree_eq_natDegree hQC0] at hQC_deg
        have : Q_C.natDegree < (r + 1) * d := by exact_mod_cast hQC_deg
        omega
    have hlhs : (Q_M * (lift C) ^ (r + 1)).coeff ((r + 2) * d - 1) =
        Q_M.coeff (d - 1) * Polynomial.C (C.leadingCoeff ^ (r + 1)) := by
      rw [hidx1, Polynomial.coeff_mul, Finset.sum_eq_single (d - 1, (r + 1) * d)]
      · rw [← hCpow_lift_deg, ← Polynomial.leadingCoeff, hCpow_lift_lc]
      · rintro ⟨a, b⟩ hx hne
        rw [Finset.mem_antidiagonal] at hx
        rcases lt_or_gt_of_ne (show a ≠ d - 1 from fun h1 => hne (Prod.ext h1 (by omega))) with hlt | hgt
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : ((lift C) ^ (r + 1)).natDegree < b),
            mul_zero]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q_M.natDegree < a), zero_mul]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr (rfl : (d - 1) + (r + 1) * d = (d - 1) + (r + 1) * d)) hnot
    have hP_zero : (lift P).coeff ((r + 2) * d - 1) = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [hlift_natDeg]
      have : (r + 2) * d = r * d + 2 * d := by ring
      omega
    have hQCM : (Q_C * M).coeff ((r + 2) * d - 1) =
        Q_C.coeff ((r + 1) * d - 1) *
          (Polynomial.C (A.coeff d) - Polynomial.X * Polynomial.C (C.coeff d)) := by
      rw [hidx2, Polynomial.coeff_mul, Finset.sum_eq_single ((r + 1) * d - 1, d)]
      · dsimp only [M]
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        simp [lift]
      · rintro ⟨a, b⟩ hx hne
        rw [Finset.mem_antidiagonal] at hx
        rcases lt_or_gt_of_ne (show a ≠ (r + 1) * d - 1 from
            fun h1 => hne (Prod.ext h1 (by omega))) with hlt | hgt
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : M.natDegree < b), mul_zero]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q_C.natDegree < a), zero_mul]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr (rfl : ((r + 1) * d - 1) + d = ((r + 1) * d - 1) + d)) hnot
    rw [hlhs, Polynomial.coeff_sub, hP_zero, zero_sub, hQCM] at hc
    simpa [neg_mul] using hc
  exact ⟨Q_M, Q_C, hmain, hQM_deg, htop_coeff, hQC_coeff_deg _⟩



private lemma toRat_inj : Function.Injective (algebraMap (Polynomial QbarE) QbarFunE) :=
  IsFractionRing.injective (Polynomial QbarE) QbarFunE

private lemma toRat_C (c : QbarE) :
    algebraMap (Polynomial QbarE) QbarFunE (Polynomial.C c) = algebraMap QbarE QbarFunE c := by
  rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

private noncomputable def ratFuncXE : QbarFunE :=
  algebraMap (Polynomial QbarE) QbarFunE Polynomial.X

private lemma toRat_eq_aeval_X (p : Polynomial QbarE) :
    algebraMap (Polynomial QbarE) QbarFunE p = Polynomial.aeval ratFuncXE p := by
  have hhom : (algebraMap (Polynomial QbarE) QbarFunE) = (Polynomial.aeval ratFuncXE).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c; simp [toRat_C]
    · simp [ratFuncXE]
  exact RingHom.congr_fun hhom p

private lemma aeval_ratFuncXE_map_K {K : IntermediateField QbarE QbarFunE} (p : Polynomial QbarE) :
    Polynomial.aeval ratFuncXE (p.map (algebraMap QbarE K)) =
      algebraMap (Polynomial QbarE) QbarFunE p := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : (algebraMap K QbarFunE).comp (algebraMap QbarE K) = algebraMap QbarE QbarFunE := by
    ext c; rfl
  rw [hcomp, ← Polynomial.aeval_def, ← toRat_eq_aeval_X]

private lemma adjoin_K_ratFuncXE_eq_top (K : IntermediateField QbarE QbarFunE) :
    IntermediateField.adjoin K ({ratFuncXE} : Set QbarFunE) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hpoly : ∀ p : Polynomial QbarE,
      algebraMap (Polynomial QbarE) QbarFunE p ∈ IntermediateField.adjoin K ({ratFuncXE} : Set QbarFunE) := by
    intro p
    rw [toRat_eq_aeval_X]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a =>
      rw [Polynomial.aeval_monomial]
      have ha : algebraMap QbarE QbarFunE a ∈ IntermediateField.adjoin K ({ratFuncXE} : Set QbarFunE) := by
        have : algebraMap QbarE QbarFunE a = algebraMap K QbarFunE (algebraMap QbarE K a) := rfl
        rw [this]; exact IntermediateField.algebraMap_mem _ _
      exact mul_mem ha (pow_mem (IntermediateField.subset_adjoin K _ (Set.mem_singleton ratFuncXE)) n)
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial QbarE) z
  exact div_mem (hpoly p) (hpoly q)

/-- **Pure Polynomial Trace Regularity**:
For coprime `A, C ∈ ℚ̄[T]` with `C.natDegree = d ≥ 1`, `A.natDegree ≤ d`, `x = A / C ∈ ℚ̄(t)`
transcendental over `ℚ̄`, `K = ℚ̄(x)` with `finrank K ℚ̄(t) = d`, and `W₁ = C A' - A C' ≠ 0`:
for every `r : ℕ` and every `P ∈ ℚ̄[T]` with `P.natDegree ≤ r * d + (2 * d - 2)`,
there exists `S ∈ ℚ̄[X]` with `S.natDegree ≤ r` such that
`(Algebra.trace K ℚ̄(t) (P / (C^r * W₁)) : ℚ̄(t)) = aeval x S`. -/
theorem poly_trace_div_C_pow_mul_W1
    {A C P : Polynomial QbarE} {d r : ℕ}
    (hd : 1 ≤ d) (hC_deg : C.natDegree = d) (hA_deg : A.natDegree ≤ d)
    (hcop : IsCoprime A C)
    (htr : Transcendental QbarE
      (algebraMap (Polynomial QbarE) QbarFunE A / algebraMap (Polynomial QbarE) QbarFunE C))
    (hfin : Module.finrank
      (IntermediateField.adjoin QbarE
        ({algebraMap (Polynomial QbarE) QbarFunE A / algebraMap (Polynomial QbarE) QbarFunE C} :
          Set QbarFunE))
      QbarFunE = d)
    (hW₁_ne : C * Polynomial.derivative A - A * Polynomial.derivative C ≠ 0)
    (hP_deg : P.natDegree ≤ r * d + (2 * d - 2)) :
    let toRat : Polynomial QbarE →+* QbarFunE := algebraMap (Polynomial QbarE) QbarFunE
    let x : QbarFunE := toRat A / toRat C
    let K := IntermediateField.adjoin QbarE ({x} : Set QbarFunE)
    let W₁ := C * Polynomial.derivative A - A * Polynomial.derivative C
    ∃ S : Polynomial QbarE, S.natDegree ≤ r ∧
      (Algebra.trace K QbarFunE (toRat P / (toRat C ^ r * toRat W₁)) : QbarFunE) =
        Polynomial.aeval x S := by
  intro toRat x K W₁
  have hC_ne : C ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hC_deg; omega
  have hC_rat_ne : toRat C ≠ 0 := by
    intro h0; exact hC_ne (toRat_inj (h0.trans (map_zero toRat).symm))
  have hW₁_rat_ne : toRat W₁ ≠ 0 := by
    intro h0; exact hW₁_ne (toRat_inj (h0.trans (map_zero toRat).symm))
  have hlcC_ne : C.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hC_ne
  have hfin_pos : 0 < Module.finrank K QbarFunE := by rw [hfin]; exact hd
  have : FiniteDimensional K QbarFunE := Module.finite_of_finrank_pos hfin_pos
  have hx_mem : x ∈ K := IntermediateField.subset_adjoin QbarE ({x} : Set QbarFunE) (Set.mem_singleton x)
  let xK : K := ⟨x, hx_mem⟩
  set t : QbarFunE := ratFuncXE
  have ht_gen : IntermediateField.adjoin K ({t} : Set QbarFunE) = ⊤ := adjoin_K_ratFuncXE_eq_top K
  -- Define `M_K(T) = A - xK * C ∈ K[T]` and prove `minpoly K t = C lc_M⁻¹ * M_K`.
  let M_K : Polynomial K := A.map (algebraMap QbarE K) - Polynomial.C xK * C.map (algebraMap QbarE K)
  let lc_M : K := algebraMap QbarE K (A.coeff d) - xK * algebraMap QbarE K (C.coeff d)
  have hlc_M_ne : lc_M ≠ 0 := by
    intro h0
    have hval := congrArg Subtype.val h0
    change algebraMap QbarE QbarFunE (A.coeff d) - x * algebraMap QbarE QbarFunE (C.coeff d) = 0 at hval
    have hCd : C.coeff d ≠ 0 := by rw [← hC_deg]; exact hlcC_ne
    apply htr
    refine ⟨Polynomial.C (C.coeff d) * Polynomial.X - Polynomial.C (A.coeff d), ?_, ?_⟩
    · intro hz
      have := congrArg (fun p : Polynomial QbarE => p.coeff 1) hz
      simp [hCd] at this
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      linear_combination -hval
  have hM_K_deg : M_K.natDegree = d := by
    have hle : M_K.natDegree ≤ d := by
      dsimp only [M_K]
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · rw [Polynomial.natDegree_map_eq_of_injective (algebraMap QbarE K).injective]; exact hA_deg
      · refine le_trans (Polynomial.natDegree_C_mul_le xK _) ?_
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap QbarE K).injective, hC_deg]
    have hcoeff : M_K.coeff d = lc_M := by
      dsimp only [M_K, lc_M]
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_map]
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (hcoeff.symm ▸ hlc_M_ne))
  have hM_K_lc : M_K.leadingCoeff = lc_M := by
    rw [Polynomial.leadingCoeff, hM_K_deg]
    dsimp only [M_K, lc_M]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_map]
  have hM_K_aeval : Polynomial.aeval t M_K = 0 := by
    dsimp only [M_K]
    rw [map_sub, map_mul, Polynomial.aeval_C, aeval_ratFuncXE_map_K A, aeval_ratFuncXE_map_K C]
    change toRat A - x * toRat C = 0
    dsimp only [x]
    rw [div_mul_cancel₀ _ hC_rat_ne, sub_self]
  let m_t : Polynomial K := Polynomial.C lc_M⁻¹ * M_K
  have hm_t_monic : m_t.Monic := by
    dsimp only [m_t]
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hM_K_lc,
      inv_mul_cancel₀ hlc_M_ne]
  have hm_t_deg : m_t.natDegree = d := by
    dsimp only [m_t]
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc_M_ne), hM_K_deg]
  have hm_t_aeval : Polynomial.aeval t m_t = 0 := by
    dsimp only [m_t]
    rw [map_mul, hM_K_aeval, mul_zero]
  have ht_int : IsIntegral K t := Algebra.IsIntegral.isIntegral t
  have hminpoly_deg : (minpoly K t).natDegree = d := by
    have h1 := IntermediateField.adjoin.finrank ht_int
    have h2 : Module.finrank K (IntermediateField.adjoin K ({t} : Set QbarFunE)) = Module.finrank K QbarFunE :=
      LinearEquiv.finrank_eq ((IntermediateField.equivOfEq ht_gen).trans IntermediateField.topEquiv).toLinearEquiv
    have hfin' : Module.finrank K QbarFunE = d := hfin
    omega
  have hminpoly_eq : minpoly K t = m_t := by
    obtain ⟨q, hq⟩ := minpoly.dvd K t hm_t_aeval
    have hq_ne : q ≠ 0 := fun h0 => hm_t_monic.ne_zero (by rw [hq, h0, mul_zero])
    have hq_deg : q.natDegree = 0 := by
      have := congrArg Polynomial.natDegree hq
      rw [hm_t_deg, Polynomial.natDegree_mul (minpoly.ne_zero ht_int) hq_ne, hminpoly_deg] at this
      omega
    have hq_lc : q.leadingCoeff = 1 := by
      have := congrArg Polynomial.leadingCoeff hq
      rw [hm_t_monic.leadingCoeff, Polynomial.leadingCoeff_mul,
        (minpoly.monic ht_int).leadingCoeff, one_mul] at this
      exact this.symm
    have hq_one : q = 1 := by
      rw [Polynomial.leadingCoeff, hq_deg] at hq_lc
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg, hq_lc, map_one]
    rw [hq, hq_one, mul_one]
  -- Compute `aeval t (derivative (minpoly K t)) = (lc_M⁻¹ : QbarFunE) * (toRat W₁ / toRat C)`.
  have hderiv_t : Polynomial.aeval t (Polynomial.derivative (minpoly K t)) =
      (algebraMap K QbarFunE lc_M⁻¹) * (toRat W₁ / toRat C) := by
    rw [hminpoly_eq]
    dsimp only [m_t, M_K]
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_C_mul,
      Polynomial.derivative_map, Polynomial.derivative_map]
    rw [map_mul, Polynomial.aeval_C, map_sub, map_mul, Polynomial.aeval_C,
      aeval_ratFuncXE_map_K (Polynomial.derivative A), aeval_ratFuncXE_map_K (Polynomial.derivative C)]
    congr 1
    change toRat (Polynomial.derivative A) - x * toRat (Polynomial.derivative C) = toRat W₁ / toRat C
    dsimp only [x, W₁]
    rw [map_sub, map_mul, map_mul]
    field_simp [hC_rat_ne]
  -- Apply `poly_partial_fraction_for_trace` and map coefficients via `ev_x : QbarE[X] →+* K`.
  obtain ⟨Q_M, Q_C, hpf, hQM_deg, htop_coeff, hQC_deg⟩ :=
    poly_partial_fraction_for_trace hd hC_deg hA_deg hcop hP_deg
  let ev_x : Polynomial QbarE →+* K := (Polynomial.aeval xK).toRingHom
  let Q_M_K : Polynomial K := Q_M.map ev_x
  have hQ_M_K_deg : Q_M_K.degree < (minpoly K t).natDegree := by
    rw [hminpoly_deg]
    exact lt_of_le_of_lt Polynomial.degree_map_le hQM_deg
  -- Evaluating `hpf` via `ev_x` and `aeval t` gives `toRat P = aeval t Q_M_K * toRat C ^ (r + 1)`.
  have hP_eval_eq : toRat P = Polynomial.aeval t Q_M_K * toRat C ^ (r + 1) := by
    have hev_lift : ∀ f : Polynomial QbarE,
        ((Polynomial.mapRingHom Polynomial.C) f).map ev_x = f.map (algebraMap QbarE K) := by
      intro f
      rw [Polynomial.coe_mapRingHom, Polynomial.map_map]
      congr 1
      ext c
      simp [ev_x]
    have hmap_pf := congrArg (Polynomial.map ev_x) hpf
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      hev_lift P, hev_lift C, hev_lift A] at hmap_pf
    have hev_X : ev_x Polynomial.X = xK := by simp [ev_x]
    rw [hev_X] at hmap_pf
    have haev := congrArg (Polynomial.aeval t) hmap_pf
    rw [aeval_ratFuncXE_map_K P, map_add, map_mul, map_pow, aeval_ratFuncXE_map_K C,
      map_mul] at haev
    change toRat P = Polynomial.aeval t Q_M_K * toRat C ^ (r + 1) +
      Polynomial.aeval t (Q_C.map ev_x) * Polynomial.aeval t M_K at haev
    rw [hM_K_aeval, mul_zero, add_zero] at haev
    exact haev
  -- Rewrite the trace argument as `algebraMap K QbarFunE lc_M⁻¹ * (aeval t Q_M_K / aeval t (derivative (minpoly K t)))`.
  have harg_eq :
      toRat P / (toRat C ^ r * toRat W₁) =
        algebraMap K QbarFunE lc_M⁻¹ *
          (Polynomial.aeval t Q_M_K / Polynomial.aeval t (Polynomial.derivative (minpoly K t))) := by
    rw [hP_eval_eq, hderiv_t]
    have hlc_rat_ne : algebraMap K QbarFunE lc_M ≠ 0 :=
      (FaithfulSMul.algebraMap_injective K QbarFunE).ne hlc_M_ne
    rw [map_inv₀]
    field_simp [hC_rat_ne, hW₁_rat_ne, hlc_rat_ne]
    ring
  -- Compute the trace using `trace_div_derivative_eq_coeff`.
  have htr_K :
      Algebra.trace K QbarFunE (toRat P / (toRat C ^ r * toRat W₁)) =
        lc_M⁻¹ * Q_M_K.coeff (d - 1) := by
    rw [harg_eq, ← Algebra.smul_def, LinearMap.map_smul,
      trace_div_derivative_eq_coeff t ht_gen Q_M_K hQ_M_K_deg, hminpoly_deg, smul_eq_mul]
  -- Apply `ev_x` to `htop_coeff` and cancel `lc_M`.
  have htop_K : Q_M_K.coeff (d - 1) * algebraMap QbarE K (C.leadingCoeff ^ (r + 1)) =
      -(ev_x (Q_C.coeff ((r + 1) * d - 1))) * lc_M := by
    have h := congrArg ev_x htop_coeff
    simp only [map_mul, map_neg, map_sub] at h
    have h1 : ev_x (Q_M.coeff (d - 1)) = Q_M_K.coeff (d - 1) := (Polynomial.coeff_map ev_x (d - 1)).symm
    have h2 : ev_x (Polynomial.C (C.leadingCoeff ^ (r + 1))) = algebraMap QbarE K (C.leadingCoeff ^ (r + 1)) := by
      simp [ev_x]
    have h3 : ev_x (Polynomial.C (A.coeff d)) - ev_x Polynomial.X * ev_x (Polynomial.C (C.coeff d)) = lc_M := by
      simp [ev_x, lc_M]
    rw [h1, h2, h3] at h
    exact h
  set c_scale : QbarE := -(C.leadingCoeff ^ (r + 1))⁻¹
  let S : Polynomial QbarE := Polynomial.C c_scale * Q_C.coeff ((r + 1) * d - 1)
  have hS_deg : S.natDegree ≤ r := le_trans (Polynomial.natDegree_C_mul_le c_scale _) hQC_deg
  have htr_eq_S : Algebra.trace K QbarFunE (toRat P / (toRat C ^ r * toRat W₁)) = ev_x S := by
    rw [htr_K]
    have hCpow_K_ne : algebraMap QbarE K (C.leadingCoeff ^ (r + 1)) ≠ 0 :=
      fun h0 => pow_ne_zero (r + 1) hlcC_ne
        (FaithfulSMul.algebraMap_injective QbarE K (h0.trans (map_zero _).symm))
    apply mul_right_cancel₀ hCpow_K_ne
    rw [mul_assoc, htop_K]
    dsimp only [S, c_scale]
    rw [map_mul]
    have hcs : ev_x (Polynomial.C (-(C.leadingCoeff ^ (r + 1))⁻¹)) =
        -(algebraMap QbarE K (C.leadingCoeff ^ (r + 1)))⁻¹ := by
      simp [ev_x]
    rw [hcs]
    field_simp [hlc_M_ne, hCpow_K_ne]
  refine ⟨S, hS_deg, ?_⟩
  rw [htr_eq_S]
  change (IsScalarTower.toAlgHom QbarE K QbarFunE) (Polynomial.aeval xK S) = Polynomial.aeval x S
  rw [← Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom QbarE K QbarFunE) xK S]
  rfl

/-! ### 3. Full `Y`-Degree Parametrization Properties (`IsCoprime A C` and `m = d`) -/

private lemma isCoprime_of_no_common_root_E
    {p q : Polynomial QbarE} (hq : q ≠ 0)
    (hno : ∀ r : QbarE, ¬(p.eval r = 0 ∧ q.eval r = 0)) :
    IsCoprime p q := by
  set g := EuclideanDomain.gcd p q
  have hg_ne : g ≠ 0 := fun h0 => hq (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right p q))
  have hg_deg : g.natDegree = 0 := by
    by_contra hpos
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root g (by
      rw [Polynomial.degree_eq_natDegree hg_ne]; exact_mod_cast (Nat.pos_of_ne_zero hpos).ne')
    have hrp : p.eval r = 0 := by
      rcases EuclideanDomain.gcd_dvd_left p q with ⟨u, hu⟩
      rw [hu, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hr, zero_mul]
    have hrq : q.eval r = 0 := by
      rcases EuclideanDomain.gcd_dvd_right p q with ⟨u, hu⟩
      rw [hu, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hr, zero_mul]
    exact hno r ⟨hrp, hrq⟩
  have hgu : IsUnit g := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h0 =>
      hg_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg, h0, map_zero])))
  obtain ⟨u, hu⟩ := hgu
  refine ⟨EuclideanDomain.gcdA p q * (↑u⁻¹ : Polynomial QbarE),
    EuclideanDomain.gcdB p q * (↑u⁻¹ : Polynomial QbarE), ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab p q
  calc EuclideanDomain.gcdA p q * ↑u⁻¹ * p + EuclideanDomain.gcdB p q * ↑u⁻¹ * q
      = (p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q) * ↑u⁻¹ := by ring
    _ = g * ↑u⁻¹ := by rw [← hbez]
    _ = ↑u * ↑u⁻¹ := by rw [hu]
    _ = 1 := Units.mul_inv u

/-- When `g` has constant nonzero `Y^d` coefficient (`g.coeff (0, d) ≠ 0`), any basepoint-free
parametrization `(A, B, C)` of `g` automatically has `IsCoprime A C`. -/
theorem isCoprime_A_C_of_full_Y_deg
    {g : IntBivPoly} {d : ℕ} (htd : g.totalDegree = d)
    (hYd : g.coeff (Finsupp.single 1 d) ≠ 0)
    {A B C : Polynomial QbarE} (hC_ne : C ≠ 0)
    (hbp : ∀ t : QbarE, ¬(A.eval t = 0 ∧ B.eval t = 0 ∧ C.eval t = 0))
    (hon : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarE) QbarFunE A / algebraMap (Polynomial QbarE) QbarFunE C,
        algebraMap (Polynomial QbarE) QbarFunE B / algebraMap (Polynomial QbarE) QbarFunE C]
      (toAlgClosure g) = 0) :
    IsCoprime A C := by
  apply isCoprime_of_no_common_root_E hC_ne
  rintro α ⟨hAα, hCα⟩
  set F : MvPolynomial (Fin 3) QbarE := (homogBiv g d).map (Int.castRingHom QbarE)
  have hF_ABC : MvPolynomial.aeval ![A, B, C] F = 0 := by
    apply toRat_inj
    rw [map_zero]
    set toRat := algebraMap (Polynomial QbarE) QbarFunE
    have hC_rat_ne : toRat C ≠ 0 := fun h0 => hC_ne (toRat_inj (h0.trans (map_zero toRat).symm))
    have hhomog_id :
        toRat (MvPolynomial.aeval ![A, B, C] F) =
          (toRat C) ^ d * MvPolynomial.aeval ![toRat A / toRat C, toRat B / toRat C] (toAlgClosure g) := by
      dsimp only [F]
      have h1 : toRat (MvPolynomial.aeval ![A, B, C] ((homogBiv g d).map (Int.castRingHom QbarE))) =
          MvPolynomial.aeval ![toRat A, toRat B, toRat C] ((homogBiv g d).map (Int.castRingHom QbarE)) := by
        have hcomp : toRat.comp (MvPolynomial.aeval (R := QbarE) ![A, B, C]).toRingHom =
            (MvPolynomial.aeval (R := QbarE) ![toRat A, toRat B, toRat C]).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro c
            simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
            exact toRat_C c
          · intro i; fin_cases i <;> simp
        exact RingHom.congr_fun hcomp _
      rw [h1]
      unfold homogBiv toAlgClosure
      conv_rhs => rw [MvPolynomial.as_sum (p := g)]
      rw [map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      have hle_td : e 0 + e 1 ≤ d := by
        have := MvPolynomial.le_totalDegree he
        rw [htd, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
        exact this
      have hm0 : monomialExp3 (e 0) (e 1) (d - (e 0 + e 1)) 0 = e 0 := rfl
      have hm1 : monomialExp3 (e 0) (e 1) (d - (e 0 + e 1)) 1 = e 1 := rfl
      have hm2 : monomialExp3 (e 0) (e 1) (d - (e 0 + e 1)) 2 = d - (e 0 + e 1) := rfl
      simp only [MvPolynomial.map_monomial, Int.coe_castRingHom, MvPolynomial.aeval_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three, Fin.prod_univ_two,
        hm0, hm1, hm2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [div_pow, div_pow]
      have hpow_split : (toRat C) ^ d =
          (toRat C) ^ (d - (e 0 + e 1)) * (toRat C) ^ (e 0) * (toRat C) ^ (e 1) := by
        rw [← pow_add, ← pow_add]
        congr 1; omega
      rw [hpow_split]
      have hC_rat_ne' : algebraMap (Polynomial QbarE) QbarFunE C ≠ 0 := hC_rat_ne
      field_simp [hC_rat_ne']
    rw [hhomog_id, hon, mul_zero]
  have hev_α : (MvPolynomial.aeval ![A, B, C] F).eval α = 0 := by rw [hF_ABC, Polynomial.eval_zero]
  have hev_eq : (MvPolynomial.aeval ![A, B, C] F).eval α =
      ((g.coeff (Finsupp.single 1 d) : ℤ) : QbarE) * (B.eval α) ^ d := by
    have hcomp : (Polynomial.evalRingHom α).comp (MvPolynomial.aeval ![A, B, C]).toRingHom =
        MvPolynomial.eval ![A.eval α, B.eval α, C.eval α] := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i; fin_cases i <;> simp
    change ((Polynomial.evalRingHom α).comp (MvPolynomial.aeval ![A, B, C]).toRingHom) F = _
    rw [hcomp, hAα, hCα]
    dsimp only [F]
    unfold homogBiv
    rw [map_sum, map_sum]
    have hmem_d : Finsupp.single (1 : Fin 2) d ∈ g.support := MvPolynomial.mem_support_iff.mpr hYd
    rw [Finset.sum_eq_single (Finsupp.single 1 d)]
    · have hm0 : monomialExp3 ((Finsupp.single (1 : Fin 2) d) 0) ((Finsupp.single (1 : Fin 2) d) 1)
          (d - ((Finsupp.single (1 : Fin 2) d) 0 + (Finsupp.single (1 : Fin 2) d) 1)) 0 = 0 := by simp [monomialExp3]
      have hm1 : monomialExp3 ((Finsupp.single (1 : Fin 2) d) 0) ((Finsupp.single (1 : Fin 2) d) 1)
          (d - ((Finsupp.single (1 : Fin 2) d) 0 + (Finsupp.single (1 : Fin 2) d) 1)) 1 = d := by simp [monomialExp3]
      have hm2 : monomialExp3 ((Finsupp.single (1 : Fin 2) d) 0) ((Finsupp.single (1 : Fin 2) d) 1)
          (d - ((Finsupp.single (1 : Fin 2) d) 0 + (Finsupp.single (1 : Fin 2) d) 1)) 2 = 0 := by simp [monomialExp3]
      simp only [MvPolynomial.map_monomial, Int.coe_castRingHom, MvPolynomial.eval_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three,
        hm0, hm1, hm2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, pow_zero, one_mul, mul_one]
    · intro e he hne
      have hle_td : e 0 + e 1 ≤ d := by
        have := MvPolynomial.le_totalDegree he
        rw [htd, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
        exact this
      have hm0 : monomialExp3 (e 0) (e 1) (d - (e 0 + e 1)) 0 = e 0 := rfl
      have hm1 : monomialExp3 (e 0) (e 1) (d - (e 0 + e 1)) 1 = e 1 := rfl
      have hm2 : monomialExp3 (e 0) (e 1) (d - (e 0 + e 1)) 2 = d - (e 0 + e 1) := rfl
      simp only [MvPolynomial.map_monomial, Int.coe_castRingHom, MvPolynomial.eval_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three,
        hm0, hm1, hm2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      by_cases he0 : e 0 = 0
      · have hne1 : e 1 ≠ d := by
          intro h1; apply hne; ext i; fin_cases i <;> simp [he0, h1]
        have hpos2 : d - (e 0 + e 1) ≠ 0 := by omega
        rw [zero_pow hpos2, mul_zero, mul_zero]
      · rw [zero_pow he0, zero_mul, zero_mul, mul_zero]
    · intro hnot; exact absurd hmem_d hnot
  rw [hev_eq] at hev_α
  have hcd_ne : ((g.coeff (Finsupp.single 1 d) : ℤ) : QbarE) ≠ 0 := by exact_mod_cast hYd
  have hBα : B.eval α = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hev_α).resolve_left hcd_ne)
  exact hbp α ⟨hAα, hBα, hCα⟩

/-- Convert `g : IntBivPoly` into a univariate polynomial in `Y` over `ℚ̄[X]`. -/
noncomputable def toQbarPolyY (g : IntBivPoly) : Polynomial (Polynomial QbarE) :=
  (bivToPolyYHom g).map (Polynomial.mapRingHom (Int.castRingHom QbarE))

/-- Normalized monic polynomial `f(Y) = c_d⁻¹ g(x, Y) ∈ K[Y]` over `K = ℚ̄(x)` when
`g.coeff (0, d) ≠ 0`. -/
noncomputable def monicPolyYOverK (g : IntBivPoly) (d : ℕ)
    (x : QbarFunE) (hx : x ∈ IntermediateField.adjoin QbarE ({x} : Set QbarFunE)) :
    Polynomial (IntermediateField.adjoin QbarE ({x} : Set QbarFunE)) :=
  let K := IntermediateField.adjoin QbarE ({x} : Set QbarFunE)
  let ev_x : Polynomial QbarE →+* K := (Polynomial.aeval (⟨x, hx⟩ : K)).toRingHom
  let c_d : QbarE := ((g.coeff (Finsupp.single 1 d) : ℤ) : QbarE)
  Polynomial.C (algebraMap QbarE K c_d⁻¹) * (toQbarPolyY g).map ev_x

/-- Every coefficient `j` of `toQbarPolyY g` has `X`-degree `≤ d - j` when `g.totalDegree = d`. -/
theorem natDegree_coeff_toQbarPolyY_le {g : IntBivPoly} {d : ℕ} (htd : g.totalDegree = d) (j : ℕ) :
    ((toQbarPolyY g).coeff j).natDegree ≤ d - j := by
  unfold toQbarPolyY
  rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom]
  refine le_trans Polynomial.natDegree_map_le ?_
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro a ha
  have hcoeff_biv : ∀ (e : Fin 2 →₀ ℕ) (c : ℤ),
      ((bivToPolyYHom (MvPolynomial.monomial e c)).coeff j).coeff a =
        if e 1 = j ∧ e 0 = a then c else 0 := by
    intro e c
    rw [bivToPolyYHom_monomial, Polynomial.coeff_monomial]
    by_cases h1 : e 1 = j
    · simp only [h1, ↓reduceIte, Polynomial.coeff_monomial]
      by_cases h0 : e 0 = a <;> simp [h0]
    · simp [h1]
  conv_lhs => rw [MvPolynomial.as_sum (p := g)]
  rw [map_sum, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  simp_rw [hcoeff_biv]
  apply Finset.sum_eq_zero
  intro e he
  split_ifs with hc
  · exfalso
    have hle_td : e 0 + e 1 ≤ d := by
      have := MvPolynomial.le_totalDegree he
      rw [htd, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
      exact this
    omega
  · rfl

/-- When `g` is absolutely irreducible of total degree `d ≥ 2` with constant nonzero `Y^d`
coefficient `g.coeff (0, d) ≠ 0`, any birational parametrization `(A, B, C)` with `1 ≤ m ≤ d`
and `C.natDegree = m` satisfies `m = d`, `finrank K ℚ̄(t) = d`, `K(y) = ⊤`, and
`minpoly K y = monicPolyYOverK g d x hx`. -/
theorem param_deg_eq_totalDegree_of_full_Y_deg
    {g : IntBivPoly} {d m : ℕ}
    (hg : IsAbsIrreducible g) (htd : g.totalDegree = d)
    (hYd : g.coeff (Finsupp.single 1 d) ≠ 0)
    (hm : 1 ≤ m) (hmd : m ≤ d)
    {A B C : Polynomial QbarE}
    (hA_deg : A.natDegree ≤ m) (hC_deg : C.natDegree = m)
    (htr : Transcendental QbarE
      (algebraMap (Polynomial QbarE) QbarFunE A / algebraMap (Polynomial QbarE) QbarFunE C))
    (hadj : IntermediateField.adjoin QbarE
      ({algebraMap (Polynomial QbarE) QbarFunE A / algebraMap (Polynomial QbarE) QbarFunE C,
        algebraMap (Polynomial QbarE) QbarFunE B / algebraMap (Polynomial QbarE) QbarFunE C} :
        Set QbarFunE) = ⊤)
    (hon : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarE) QbarFunE A / algebraMap (Polynomial QbarE) QbarFunE C,
        algebraMap (Polynomial QbarE) QbarFunE B / algebraMap (Polynomial QbarE) QbarFunE C]
      (toAlgClosure g) = 0) :
    let toRat := algebraMap (Polynomial QbarE) QbarFunE
    let x := toRat A / toRat C
    let y := toRat B / toRat C
    let K := IntermediateField.adjoin QbarE ({x} : Set QbarFunE)
    have hx : x ∈ K := IntermediateField.subset_adjoin QbarE ({x} : Set QbarFunE) (Set.mem_singleton x)
    m = d ∧
    FiniteDimensional K QbarFunE ∧
    Module.finrank K QbarFunE = d ∧
    IntermediateField.adjoin K ({y} : Set QbarFunE) = ⊤ ∧
    minpoly K y = monicPolyYOverK g d x hx := by
  intro toRat x y K hx
  have hC_ne : C ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hC_deg; omega
  have hC_rat_ne : toRat C ≠ 0 := fun h0 => hC_ne (toRat_inj (h0.trans (map_zero toRat).symm))
  let xK : K := ⟨x, hx⟩
  set t : QbarFunE := ratFuncXE
  have ht_gen : IntermediateField.adjoin K ({t} : Set QbarFunE) = ⊤ := adjoin_K_ratFuncXE_eq_top K
  let M_K : Polynomial K := A.map (algebraMap QbarE K) - Polynomial.C xK * C.map (algebraMap QbarE K)
  have hM_K_ne : M_K ≠ 0 := by
    intro h0
    have hcm := congrArg (fun p : Polynomial K => p.coeff m) h0
    dsimp only [M_K] at hcm
    rw [Polynomial.coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_map, Polynomial.coeff_map] at hcm
    have hval := congrArg Subtype.val hcm
    change algebraMap QbarE QbarFunE (A.coeff m) - x * algebraMap QbarE QbarFunE (C.coeff m) = 0 at hval
    have hCm : C.coeff m ≠ 0 := by rw [← hC_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hC_ne
    apply htr
    refine ⟨Polynomial.C (C.coeff m) * Polynomial.X - Polynomial.C (A.coeff m), ?_, ?_⟩
    · intro hz
      have := congrArg (fun p : Polynomial QbarE => p.coeff 1) hz
      simp [hCm] at this
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      linear_combination -hval
  have hM_K_deg : M_K.natDegree ≤ m := by
    dsimp only [M_K]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · rw [Polynomial.natDegree_map_eq_of_injective (algebraMap QbarE K).injective]; exact hA_deg
    · refine le_trans (Polynomial.natDegree_C_mul_le xK _) ?_
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap QbarE K).injective, hC_deg]
  have hM_K_aeval : Polynomial.aeval t M_K = 0 := by
    dsimp only [M_K]
    rw [map_sub, map_mul, Polynomial.aeval_C, aeval_ratFuncXE_map_K A, aeval_ratFuncXE_map_K C]
    change toRat A - x * toRat C = 0
    dsimp only [x]
    rw [div_mul_cancel₀ _ hC_rat_ne, sub_self]
  have ht_int : IsIntegral K t := ⟨M_K * Polynomial.C M_K.leadingCoeff⁻¹, by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hM_K_ne)], by
    rw [Polynomial.eval₂_mul, ← Polynomial.aeval_def, hM_K_aeval, zero_mul]⟩
  have hfd : FiniteDimensional K QbarFunE := by
    have : FiniteDimensional K (IntermediateField.adjoin K ({t} : Set QbarFunE)) :=
      IntermediateField.adjoin.finiteDimensional ht_int
    exact Module.Finite.equiv
      ((IntermediateField.equivOfEq ht_gen).trans IntermediateField.topEquiv).toLinearEquiv
  have hfin_le_m : Module.finrank K QbarFunE ≤ m := by
    have h1 := IntermediateField.adjoin.finrank ht_int
    have h2 : Module.finrank K (IntermediateField.adjoin K ({t} : Set QbarFunE)) = Module.finrank K QbarFunE :=
      LinearEquiv.finrank_eq ((IntermediateField.equivOfEq ht_gen).trans IntermediateField.topEquiv).toLinearEquiv
    have h3 : (minpoly K t).natDegree ≤ M_K.natDegree :=
      Polynomial.natDegree_le_of_dvd (minpoly.dvd K t hM_K_aeval) hM_K_ne
    omega
  have hy_gen : IntermediateField.adjoin K ({y} : Set QbarFunE) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hsub : IntermediateField.adjoin QbarE ({x, y} : Set QbarFunE) ≤
        (IntermediateField.adjoin K ({y} : Set QbarFunE)).restrictScalars QbarE := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      rcases hw with rfl | rfl
      · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin K ({y} : Set QbarFunE)) xK
      · exact IntermediateField.subset_adjoin K ({y} : Set QbarFunE) (Set.mem_singleton y)
    exact hsub (by rw [hadj]; trivial)
  set f : Polynomial K := monicPolyYOverK g d x hx
  set ev_x : Polynomial QbarE →+* K := (Polynomial.aeval xK).toRingHom
  have hev_x_inj : Function.Injective ev_x := by
    intro p q hpq
    have h0 : Polynomial.aeval x (p - q) = 0 := by
      have h1 : ev_x (p - q) = 0 := by rw [map_sub, hpq, sub_self]
      have h2 := congrArg Subtype.val h1
      change (IsScalarTower.toAlgHom QbarE K QbarFunE) (Polynomial.aeval xK (p - q)) = 0 at h2
      rw [← Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom QbarE K QbarFunE) xK (p - q)] at h2
      exact h2
    by_contra hne
    exact htr ⟨p - q, sub_ne_zero.mpr hne, h0⟩
  have hQbarY_deg : (toQbarPolyY g).natDegree = d ∧
      (toQbarPolyY g).leadingCoeff = Polynomial.C ((g.coeff (Finsupp.single 1 d) : ℤ) : QbarE) := by
    obtain ⟨_, hnat, hlc⟩ := bivToPolyYHom_leadingCoeff_eq_C_of_full_Y_deg htd hYd
    have hmap_inj : Function.Injective (Polynomial.mapRingHom (Int.castRingHom QbarE)) :=
      Polynomial.map_injective (Int.castRingHom QbarE) Int.cast_injective
    unfold toQbarPolyY
    refine ⟨?_, ?_⟩
    · rw [Polynomial.natDegree_map_eq_of_injective hmap_inj, hnat]
    · rw [Polynomial.leadingCoeff_map_of_injective hmap_inj, hlc]
      simp
  have hf_deg : f.natDegree = d := by
    have hcd_ne : ((g.coeff (Finsupp.single 1 d) : ℤ) : QbarE) ≠ 0 := by exact_mod_cast hYd
    have hinv_ne : algebraMap QbarE K (((g.coeff (Finsupp.single 1 d) : ℤ) : QbarE)⁻¹) ≠ 0 :=
      fun h0 => inv_ne_zero hcd_ne (FaithfulSMul.algebraMap_injective QbarE K (h0.trans (map_zero _).symm))
    dsimp only [f, monicPolyYOverK]
    rw [Polynomial.natDegree_C_mul hinv_ne,
      Polynomial.natDegree_map_eq_of_injective hev_x_inj, hQbarY_deg.1]
  have hf_monic : f.Monic := by
    have hcd_ne : ((g.coeff (Finsupp.single 1 d) : ℤ) : QbarE) ≠ 0 := by exact_mod_cast hYd
    dsimp only [f, monicPolyYOverK]
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_map_of_injective hev_x_inj, hQbarY_deg.2]
    have : ev_x (Polynomial.C ((g.coeff (Finsupp.single 1 d) : ℤ) : QbarE)) =
        algebraMap QbarE K ((g.coeff (Finsupp.single 1 d) : ℤ) : QbarE) := by simp [ev_x]
    rw [this, ← map_mul, inv_mul_cancel₀ hcd_ne, map_one]
  have hQbarY_irred : Irreducible (toQbarPolyY g) := by
    let φ : MvPolynomial (Fin 2) QbarE →+* Polynomial (Polynomial QbarE) :=
      MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) ![Polynomial.C Polynomial.X, Polynomial.X]
    let ψ : Polynomial (Polynomial QbarE) →+* MvPolynomial (Fin 2) QbarE :=
      Polynomial.eval₂RingHom
        (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
        (MvPolynomial.X 1)
    have hψφ : ψ.comp φ = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [φ, ψ]
      · intro i; fin_cases i <;> simp [φ, ψ]
    have hφψ : φ.comp ψ = RingHom.id _ := by
      apply Polynomial.ringHom_ext
      · intro p
        induction p using Polynomial.induction_on' with
        | add a b ha hb =>
          simp only [RingHom.comp_apply, RingHom.id_apply, map_add] at ha hb ⊢
          rw [ha, hb]
        | monomial n c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial]
          simp only [RingHom.comp_apply, RingHom.id_apply, map_mul, map_pow, ψ, φ,
            Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
            MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero]
      · simp [φ, ψ]
    let e : MvPolynomial (Fin 2) QbarE ≃+* Polynomial (Polynomial QbarE) :=
      RingEquiv.ofRingHom φ ψ hφψ hψφ
    have he_eq : e (toAlgClosure g) = toQbarPolyY g := by
      change φ (toAlgClosure g) = toQbarPolyY g
      unfold toQbarPolyY toAlgClosure
      conv_lhs => rw [MvPolynomial.as_sum (p := g)]
      conv_rhs => rw [MvPolynomial.as_sum (p := g)]
      rw [map_sum, map_sum, map_sum, Polynomial.map_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [MvPolynomial.map_monomial, Int.coe_castRingHom, bivToPolyYHom_monomial,
        Polynomial.map_monomial, Polynomial.coe_mapRingHom, Polynomial.map_monomial,
        Int.coe_castRingHom]
      simp only [φ, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, RingHom.comp_apply,
        ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      ring
    rw [← he_eq]
    exact (MulEquiv.irreducible_iff e.toMulEquiv).mpr hg
  have hQbarY_prim : (toQbarPolyY g).IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    have hlc_dvd : r ∣ (toQbarPolyY g).leadingCoeff := by
      rcases hr with ⟨q, hq⟩
      have := congrArg Polynomial.leadingCoeff hq
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C] at this
      exact ⟨q.leadingCoeff, this⟩
    rw [hQbarY_deg.2] at hlc_dvd
    have hcd_ne : ((g.coeff (Finsupp.single 1 d) : ℤ) : QbarE) ≠ 0 := by exact_mod_cast hYd
    exact isUnit_of_dvd_unit hlc_dvd (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hcd_ne))
  have hf_irred : Irreducible f := by
    let toK : QbarFunE →+* K :=
      IsLocalization.lift (M := nonZeroDivisors (Polynomial QbarE)) (g := ev_x)
        (fun ⟨p, hp⟩ => isUnit_iff_ne_zero.mpr fun h0 =>
          mem_nonZeroDivisors_iff_ne_zero.mp hp (hev_x_inj (h0.trans (map_zero ev_x).symm)))
    have htoK_alg : ∀ p : Polynomial QbarE, toK (algebraMap (Polynomial QbarE) QbarFunE p) = ev_x p :=
      fun p => IsLocalization.lift_eq _ p
    have htoK_surj : Function.Surjective toK := by
      intro ⟨z, hz⟩
      let imgF : IntermediateField QbarE QbarFunE :=
        { carrier := {w | ∃ u : QbarFunE, (toK u : QbarFunE) = w}
          add_mem' := by rintro a b ⟨u, rfl⟩ ⟨v, rfl⟩; exact ⟨u + v, by rw [map_add]; rfl⟩
          zero_mem' := ⟨0, by rw [map_zero]; rfl⟩
          mul_mem' := by rintro a b ⟨u, rfl⟩ ⟨v, rfl⟩; exact ⟨u * v, by rw [map_mul]; rfl⟩
          one_mem' := ⟨1, by rw [map_one]; rfl⟩
          inv_mem' := by rintro a ⟨u, rfl⟩; exact ⟨u⁻¹, by rw [map_inv₀]; rfl⟩
          algebraMap_mem' := fun c => ⟨algebraMap QbarE QbarFunE c, by
            rw [← toRat_C c, htoK_alg]
            change ((Polynomial.aeval xK (Polynomial.C c) : K) : QbarFunE) = _
            simpa using (toRat_C c).symm⟩ }
      have hle : K ≤ imgF := by
        rw [IntermediateField.adjoin_le_iff]
        intro w hw
        rcases Set.mem_singleton_iff.mp hw with rfl
        exact ⟨ratFuncXE, by
          dsimp only [ratFuncXE]
          rw [htoK_alg]
          change ((Polynomial.aeval xK Polynomial.X : K) : QbarFunE) = x
          simp [xK]⟩
      obtain ⟨u, hu⟩ := hle hz
      exact ⟨u, Subtype.ext hu⟩
    let eK : QbarFunE ≃+* K := RingEquiv.ofBijective toK ⟨toK.injective, htoK_surj⟩
    have hirr_rat : Irreducible ((toQbarPolyY g).map (algebraMap (Polynomial QbarE) QbarFunE)) :=
      (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hQbarY_prim).mp hQbarY_irred
    have hirr_K : Irreducible ((toQbarPolyY g).map ev_x) := by
      have hmap_eq : ((toQbarPolyY g).map (algebraMap (Polynomial QbarE) QbarFunE)).map eK.toRingHom =
          (toQbarPolyY g).map ev_x := by
        rw [Polynomial.map_map]
        congr 1
        exact RingHom.ext htoK_alg
      rw [← hmap_eq]
      exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv eK).toMulEquiv).mpr hirr_rat
    have hcd_ne : ((g.coeff (Finsupp.single 1 d) : ℤ) : QbarE) ≠ 0 := by exact_mod_cast hYd
    have hinv_ne : algebraMap QbarE K (((g.coeff (Finsupp.single 1 d) : ℤ) : QbarE)⁻¹) ≠ 0 :=
      fun h0 => inv_ne_zero hcd_ne (FaithfulSMul.algebraMap_injective QbarE K (h0.trans (map_zero _).symm))
    have hunit : IsUnit (Polynomial.C (algebraMap QbarE K (((g.coeff (Finsupp.single 1 d) : ℤ) : QbarE)⁻¹))) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hinv_ne)
    dsimp only [f, monicPolyYOverK]
    exact (Associated.irreducible_iff (associated_unit_mul_left _ _ hunit)).mpr hirr_K
  have hf_aeval : Polynomial.aeval y f = 0 := by
    dsimp only [f, monicPolyYOverK]
    rw [map_mul, Polynomial.aeval_C]
    suffices h0 : Polynomial.aeval y ((toQbarPolyY g).map ev_x) = 0 by rw [h0, mul_zero]
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hrel : Polynomial.eval₂ ((algebraMap K QbarFunE).comp ev_x) y (toQbarPolyY g) =
        MvPolynomial.aeval ![x, y] (toAlgClosure g) := by
      unfold toQbarPolyY toAlgClosure
      conv_lhs => rw [MvPolynomial.as_sum (p := g)]
      conv_rhs => rw [MvPolynomial.as_sum (p := g)]
      rw [map_sum, Polynomial.map_sum, Polynomial.eval₂_finsetSum, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [bivToPolyYHom_monomial, Polynomial.map_monomial, Polynomial.coe_mapRingHom,
        Polynomial.map_monomial, Int.coe_castRingHom, Polynomial.eval₂_monomial,
        MvPolynomial.map_monomial, Int.coe_castRingHom, MvPolynomial.aeval_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hev_mon : ((algebraMap K QbarFunE).comp ev_x)
          (Polynomial.monomial (e 0) ((g.coeff e : ℤ) : QbarE)) =
          algebraMap QbarE QbarFunE ((g.coeff e : ℤ) : QbarE) * x ^ (e 0) := by
        simp only [RingHom.comp_apply, ev_x, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_monomial, map_mul, map_pow]
        rfl
      rw [hev_mon, mul_assoc]
      simp only [Matrix.cons_val_zero]
    rw [hrel]
    exact hon
  have hy_int : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  have hminpoly_y : minpoly K y = f :=
    (minpoly.eq_of_irreducible_of_monic hf_irred hf_aeval hf_monic).symm
  have hfin_eq_d : Module.finrank K QbarFunE = d := by
    have h1 := IntermediateField.adjoin.finrank hy_int
    have h2 : Module.finrank K (IntermediateField.adjoin K ({y} : Set QbarFunE)) = Module.finrank K QbarFunE :=
      LinearEquiv.finrank_eq ((IntermediateField.equivOfEq hy_gen).trans IntermediateField.topEquiv).toLinearEquiv
    rw [hminpoly_y, hf_deg] at h1
    omega
  exact ⟨by omega, hfd, hfin_eq_d, hy_gen, hminpoly_y⟩

/-! ### 4. Euler-Trace Adjunction Surjectivity, Conductor Divisor and `finrank ≥ 3` -/

/-- Homogenized polynomial evaluation `C^N * p(A / C)` as a polynomial in `ℚ̄[t]`. -/
private noncomputable def homogPolyEval (p : Polynomial QbarE) (N : ℕ)
    (A C : Polynomial QbarE) : Polynomial QbarE :=
  ∑ i ∈ Finset.range (N + 1), Polynomial.C (p.coeff i) * A ^ i * C ^ (N - i)

private lemma natDegree_homogPolyEval_le (p : Polynomial QbarE) (N d : ℕ)
    {A C : Polynomial QbarE} (hA : A.natDegree ≤ d) (hC : C.natDegree ≤ d) :
    (homogPolyEval p N A C).natDegree ≤ N * d := by
  unfold homogPolyEval
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun i hi => ?_⟩
  have hi_le : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc (Polynomial.C (p.coeff i) * A ^ i * C ^ (N - i)).natDegree
      ≤ (Polynomial.C (p.coeff i) * A ^ i).natDegree + (C ^ (N - i)).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ (Polynomial.C (p.coeff i)).natDegree + (A ^ i).natDegree + (C ^ (N - i)).natDegree := by
        gcongr; exact Polynomial.natDegree_mul_le
    _ ≤ 0 + i * A.natDegree + (N - i) * C.natDegree := by
        rw [Polynomial.natDegree_C]
        gcongr
        · exact Polynomial.natDegree_pow_le
        · exact Polynomial.natDegree_pow_le
    _ ≤ 0 + i * d + (N - i) * d := by gcongr
    _ = N * d := by rw [zero_add, ← add_mul, Nat.add_sub_of_le hi_le]

private lemma toRat_homogPolyEval_eq (p : Polynomial QbarE) (N : ℕ)
    (hp : p.natDegree ≤ N) {A C : Polynomial QbarE} (hC : C ≠ 0) :
    let toRat := algebraMap (Polynomial QbarE) QbarFunE
    toRat (homogPolyEval p N A C) =
      toRat C ^ N * Polynomial.aeval (toRat A / toRat C) p := by
  intro toRat
  have hC_rat_ne : toRat C ≠ 0 := fun h0 => hC (toRat_inj (h0.trans (map_zero toRat).symm))
  unfold homogPolyEval
  rw [map_sum, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi_le : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_mul, map_mul, map_pow, map_pow, toRat_C, div_pow]
  have hsplit : toRat C ^ N = toRat C ^ (N - i) * toRat C ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi_le]
  rw [hsplit, Algebra.smul_def]
  field_simp [hC_rat_ne]

/-- Euler's homogeneous function identity on `MvPolynomial (Fin 3) QbarE`:
if `F` is homogeneous of degree `d`, then `∑ i, X i * ∂_i F = d * F`. -/
private lemma euler_homog_identity_fin3 {F : MvPolynomial (Fin 3) QbarE} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    ∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.pderiv i F = MvPolynomial.C (d : QbarE) * F := by
  conv_lhs => rw [MvPolynomial.as_sum (p := F)]
  conv_rhs => rw [MvPolynomial.as_sum (p := F)]
  simp_rw [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  have hdeg : e 0 + e 1 + e 2 = d := by
    have h := hF (MvPolynomial.mem_support_iff.mp he)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_three] at h
    simpa [add_assoc] using h
  have hterm : ∀ i : Fin 3,
      MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.monomial e (F.coeff e)) =
        MvPolynomial.monomial e (F.coeff e * (e i : QbarE)) := by
    intro i
    rw [MvPolynomial.pderiv_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    by_cases hei : e i = 0
    · simp [hei]
    · have hadd : Finsupp.single i 1 + (e - Finsupp.single i 1) = e := by
        ext j
        by_cases hji : j = i
        · subst hji; simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.tsub_apply]; omega
        · have hne : i ≠ j := Ne.symm hji; simp [hne]
      rw [hadd]
  simp_rw [hterm]
  rw [Fin.sum_univ_three, ← map_add (MvPolynomial.monomial e), ← map_add (MvPolynomial.monomial e),
    MvPolynomial.C_mul_monomial]
  congr 1
  rw [← hdeg]
  push_cast
  ring

/-- Univariate chain rule for `MvPolynomial.aeval ![A, B, C] F`. -/
private lemma derivative_aeval_fin3 (F : MvPolynomial (Fin 3) QbarE) (A B C : Polynomial QbarE) :
    Polynomial.derivative (MvPolynomial.aeval ![A, B, C] F) =
      Polynomial.derivative A * MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv 0 F) +
      Polynomial.derivative B * MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv 1 F) +
      Polynomial.derivative C * MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv 2 F) := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    simp
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Polynomial.derivative_mul, hp,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add]
    fin_cases i <;> simp <;> ring

/-- Evaluating `∂F/∂Y` at `(A, B, C)` matches `C^(d-1) * (toQbarPolyY g)'(x, y)`. -/
private lemma toRat_pderiv1_homogBiv_eq {g : IntBivPoly} {d : ℕ}
    (htd : g.totalDegree = d) (hd : 1 ≤ d) {A B C : Polynomial QbarE} (hC : C ≠ 0) :
    let toRat := algebraMap (Polynomial QbarE) QbarFunE
    let x := toRat A / toRat C
    let y := toRat B / toRat C
    let K := IntermediateField.adjoin QbarE ({x} : Set QbarFunE)
    let hx : x ∈ K := IntermediateField.subset_adjoin QbarE ({x} : Set QbarFunE) (Set.mem_singleton x)
    let ev_x : Polynomial QbarE →+* K := (Polynomial.aeval (⟨x, hx⟩ : K)).toRingHom
    let F : MvPolynomial (Fin 3) QbarE := (homogBiv g d).map (Int.castRingHom QbarE)
    toRat (MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv 1 F)) =
      toRat C ^ (d - 1) * Polynomial.aeval y (Polynomial.derivative ((toQbarPolyY g).map ev_x)) := by
  intro toRat x y K hx ev_x F
  have hC_rat_ne : toRat C ≠ 0 := fun h0 => hC (toRat_inj (h0.trans (map_zero toRat).symm))
  have h1 : toRat (MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv 1 F)) =
      MvPolynomial.aeval ![toRat A, toRat B, toRat C] (MvPolynomial.pderiv 1 F) := by
    have hcomp : toRat.comp (MvPolynomial.aeval (R := QbarE) ![A, B, C]).toRingHom =
        (MvPolynomial.aeval (R := QbarE) ![toRat A, toRat B, toRat C]).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
        exact toRat_C c
      · intro i; fin_cases i <;> simp
    exact RingHom.congr_fun hcomp _
  rw [h1]
  dsimp only [F]
  unfold homogBiv toQbarPolyY
  conv_rhs => rw [MvPolynomial.as_sum (p := g)]
  rw [map_sum, map_sum, map_sum, map_sum, Polynomial.map_sum, Polynomial.map_sum,
    map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hle_td : e 0 + e 1 ≤ d := by
    have := MvPolynomial.le_totalDegree he
    rw [htd, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
    exact this
  rw [MvPolynomial.map_monomial, Int.coe_castRingHom, MvPolynomial.pderiv_monomial,
    bivToPolyYHom_monomial, Polynomial.map_monomial, Polynomial.coe_mapRingHom,
    Polynomial.map_monomial, Polynomial.map_monomial, Int.coe_castRingHom,
    Polynomial.derivative_monomial]
  have hm0 : monomialExp3 (e 0) (e 1) (d - (e 0 + e 1)) 0 = e 0 := rfl
  have hm1 : monomialExp3 (e 0) (e 1) (d - (e 0 + e 1)) 1 = e 1 := rfl
  have hm2 : monomialExp3 (e 0) (e 1) (d - (e 0 + e 1)) 2 = d - (e 0 + e 1) := rfl
  rw [hm1]
  by_cases he1 : e 1 = 0
  · simp [he1]
  · have hsub0 : ((monomialExp3 (e 0) (e 1) (d - (e 0 + e 1)) - Finsupp.single (1 : Fin 3) (1 : ℕ)) : Fin 3 →₀ ℕ) 0 = e 0 := by
      simp [Finsupp.tsub_apply, hm0]
    have hsub1 : ((monomialExp3 (e 0) (e 1) (d - (e 0 + e 1)) - Finsupp.single (1 : Fin 3) (1 : ℕ)) : Fin 3 →₀ ℕ) 1 = e 1 - 1 := by
      simp [Finsupp.tsub_apply, hm1]
    have hsub2 : ((monomialExp3 (e 0) (e 1) (d - (e 0 + e 1)) - Finsupp.single (1 : Fin 3) (1 : ℕ)) : Fin 3 →₀ ℕ) 2 = d - (e 0 + e 1) := by
      simp [Finsupp.tsub_apply, hm2]
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three,
      hsub0, hsub1, hsub2, Polynomial.aeval_monomial]
    have hev_mon : algebraMap K QbarFunE (ev_x (Polynomial.monomial (e 0) ((g.coeff e : ℤ) : QbarE)) * (e 1 : K)) =
        algebraMap QbarE QbarFunE (((g.coeff e : ℤ) : QbarE) * (e 1 : QbarE)) * x ^ (e 0) := by
      rw [map_mul, map_natCast, map_mul, map_natCast]
      have : algebraMap K QbarFunE (ev_x (Polynomial.monomial (e 0) ((g.coeff e : ℤ) : QbarE))) =
          algebraMap QbarE QbarFunE ((g.coeff e : ℤ) : QbarE) * x ^ (e 0) := by
        simp only [ev_x, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_monomial,
          map_mul, map_pow]
        rfl
      rw [this]
      ring
    rw [hev_mon]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    dsimp only [x, y]
    rw [div_pow, div_pow]
    have hpow_split : toRat C ^ (d - 1) =
        toRat C ^ (d - (e 0 + e 1)) * toRat C ^ (e 0) * toRat C ^ (e 1 - 1) := by
      rw [← pow_add, ← pow_add]
      congr 1; omega
    rw [hpow_split]
    field_simp [hC_rat_ne]

/-- **Euler-Trace Adjunction Surjectivity**:
Under full `Y`-degree (`g.coeff (0, d) ≠ 0`, `d ≥ 2`), for every `q ∈ ℚ̄[t]` with
`q.natDegree ≤ 2 * d - 2`, there exists a homogeneous ternary form `P` of degree `d - 1`
such that `P(A, B, C) * W₁ = q * F_Y(A, B, C)`. -/
theorem euler_trace_adjunction_surjective
    {g : IntBivPoly} {d m : ℕ}
    (hg : IsAbsIrreducible g) (htd : g.totalDegree = d) (hd2 : 2 ≤ d)
    (hYd : g.coeff (Finsupp.single 1 d) ≠ 0)
    (hm : 1 ≤ m) (hmd : m ≤ d)
    {A B C : Polynomial QbarE}
    (hA_deg : A.natDegree ≤ m) (hB_deg : B.natDegree ≤ m) (hC_deg : C.natDegree = m)
    (hbp : ∀ t : QbarE, ¬(A.eval t = 0 ∧ B.eval t = 0 ∧ C.eval t = 0))
    (htr : Transcendental QbarE
      (algebraMap (Polynomial QbarE) QbarFunE A / algebraMap (Polynomial QbarE) QbarFunE C))
    (hadj : IntermediateField.adjoin QbarE
      ({algebraMap (Polynomial QbarE) QbarFunE A / algebraMap (Polynomial QbarE) QbarFunE C,
        algebraMap (Polynomial QbarE) QbarFunE B / algebraMap (Polynomial QbarE) QbarFunE C} :
        Set QbarFunE) = ⊤)
    (hon : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarE) QbarFunE A / algebraMap (Polynomial QbarE) QbarFunE C,
        algebraMap (Polynomial QbarE) QbarFunE B / algebraMap (Polynomial QbarE) QbarFunE C]
      (toAlgClosure g) = 0)
    {q : Polynomial QbarE} (hq_deg : q.natDegree ≤ 2 * d - 2) :
    let F : MvPolynomial (Fin 3) QbarE := (homogBiv g d).map (Int.castRingHom QbarE)
    let W₁ := C * Polynomial.derivative A - A * Polynomial.derivative C
    ∃ P : MvPolynomial (Fin 3) QbarE,
      P.IsHomogeneous (d - 1) ∧
      MvPolynomial.aeval ![A, B, C] P * W₁ = q * MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv 1 F) := by
  intro F W₁
  let toRat := algebraMap (Polynomial QbarE) QbarFunE
  let x := toRat A / toRat C
  let y := toRat B / toRat C
  let K := IntermediateField.adjoin QbarE ({x} : Set QbarFunE)
  have hx : x ∈ K := IntermediateField.subset_adjoin QbarE ({x} : Set QbarFunE) (Set.mem_singleton x)
  obtain ⟨hm_eq, hfd, hfin, hy_gen, hmin_y⟩ :=
    param_deg_eq_totalDegree_of_full_Y_deg hg htd hYd hm hmd hA_deg hC_deg htr hadj hon
  subst hm_eq
  have hd1 : 1 ≤ m := by omega
  have hC_ne : C ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hC_deg; omega
  have hC_rat_ne : toRat C ≠ 0 := fun h0 => hC_ne (toRat_inj (h0.trans (map_zero toRat).symm))
  have hcop : IsCoprime A C := isCoprime_A_C_of_full_Y_deg htd hYd hC_ne hbp hon
  have hW₁_ne : W₁ ≠ 0 := by
    intro h0
    have heq : C * Polynomial.derivative A = A * Polynomial.derivative C := sub_eq_zero.mp h0
    have hdvd : C ∣ A * Polynomial.derivative C := ⟨Polynomial.derivative A, heq.symm⟩
    have hdvd' : C ∣ Polynomial.derivative C := hcop.symm.dvd_of_dvd_mul_left hdvd
    have hder_ne : Polynomial.derivative C ≠ 0 := by
      intro hdz
      have := (Polynomial.derivative_eq_zero (p := C)).mp hdz
      omega
    have hle := Polynomial.natDegree_le_of_dvd hdvd' hder_ne
    have hlt : (Polynomial.derivative C).natDegree < C.natDegree :=
      Polynomial.natDegree_derivative_lt (by omega : C.natDegree ≠ 0)
    omega
  have hW₁_rat_ne : toRat W₁ ≠ 0 := fun h0 => hW₁_ne (toRat_inj (h0.trans (map_zero toRat).symm))
  let xK : K := ⟨x, hx⟩
  let ev_x : Polynomial QbarE →+* K := (Polynomial.aeval xK).toRingHom
  let f : Polynomial K := monicPolyYOverK g m x hx
  let c_d : QbarE := ((g.coeff (Finsupp.single 1 m) : ℤ) : QbarE)
  have hcd_ne : c_d ≠ 0 := by dsimp only [c_d]; exact_mod_cast hYd
  have hf_deg : f.natDegree = m := by
    have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := K) y)
    have h2 : Module.finrank K (IntermediateField.adjoin K ({y} : Set QbarFunE)) = Module.finrank K QbarFunE :=
      LinearEquiv.finrank_eq ((IntermediateField.equivOfEq hy_gen).trans IntermediateField.topEquiv).toLinearEquiv
    have hfin' : Module.finrank K QbarFunE = m := hfin
    rw [hmin_y] at h1
    change _ = f.natDegree at h1
    omega
  have hsep : (minpoly K y).Separable :=
    Algebra.IsSeparable.isSeparable K y
  have hderiv_ne : Polynomial.aeval y (Polynomial.derivative f) ≠ 0 := by
    intro h0
    obtain ⟨a, b, hab⟩ := hsep
    have hev := congrArg (Polynomial.aeval y) hab
    rw [map_add, map_mul, map_mul, map_one, minpoly.aeval K y, hmin_y, h0, mul_zero, mul_zero, add_zero] at hev
    exact zero_ne_one hev
  -- Express `aeval y (eulerDualPoly f j)` as `c_d⁻¹ * (toRat Q_j / toRat C^(m - 1 - j))`.
  have heuler_poly : ∀ j : ℕ, j < m →
      ∃ Q_j : Polynomial QbarE, Q_j.natDegree ≤ (m - 1 - j) * m ∧
        Polynomial.aeval y (eulerDualPoly f j) =
          algebraMap QbarE QbarFunE c_d⁻¹ * (toRat Q_j / toRat C ^ (m - 1 - j)) := by
    intro j hj
    let Q_j : Polynomial QbarE :=
      ∑ k ∈ Finset.range (m - j),
        homogPolyEval ((toQbarPolyY g).coeff (j + 1 + k)) (m - (j + 1 + k)) A C * B ^ k
    refine ⟨Q_j, ?_, ?_⟩
    · refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun k hk => ?_⟩
      have hk_lt : k < m - j := Finset.mem_range.mp hk
      calc (homogPolyEval ((toQbarPolyY g).coeff (j + 1 + k)) (m - (j + 1 + k)) A C * B ^ k).natDegree
          ≤ (homogPolyEval ((toQbarPolyY g).coeff (j + 1 + k)) (m - (j + 1 + k)) A C).natDegree +
              (B ^ k).natDegree := Polynomial.natDegree_mul_le
        _ ≤ (m - (j + 1 + k)) * m + k * B.natDegree := by
            gcongr
            · exact natDegree_homogPolyEval_le _ _ _ hA_deg (le_of_eq hC_deg)
            · exact Polynomial.natDegree_pow_le
        _ ≤ (m - (j + 1 + k)) * m + k * m := by gcongr
        _ = (m - 1 - j) * m := by rw [← add_mul]; congr 1; omega
    · unfold eulerDualPoly
      rw [hf_deg, map_sum]
      dsimp only [Q_j]
      rw [map_sum, Finset.sum_div, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk_lt : k < m - j := Finset.mem_range.mp hk
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      have hcoeff_f : f.coeff (j + 1 + k) =
          algebraMap QbarE K c_d⁻¹ * ev_x ((toQbarPolyY g).coeff (j + 1 + k)) := by
        dsimp only [f, monicPolyYOverK]
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
      rw [hcoeff_f, map_mul]
      have halg_c : algebraMap K QbarFunE (algebraMap QbarE K c_d⁻¹) = algebraMap QbarE QbarFunE c_d⁻¹ := rfl
      have hev_x_eq : algebraMap K QbarFunE (ev_x ((toQbarPolyY g).coeff (j + 1 + k))) =
          Polynomial.aeval x ((toQbarPolyY g).coeff (j + 1 + k)) := by
        change (IsScalarTower.toAlgHom QbarE K QbarFunE) (Polynomial.aeval xK ((toQbarPolyY g).coeff (j + 1 + k))) = _
        rw [← Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom QbarE K QbarFunE) xK]
        rfl
      rw [halg_c, hev_x_eq, map_mul, map_pow]
      have hhp := toRat_homogPolyEval_eq (A := A) ((toQbarPolyY g).coeff (j + 1 + k)) (m - (j + 1 + k))
        (natDegree_coeff_toQbarPolyY_le htd (j + 1 + k)) hC_ne
      dsimp only at hhp
      rw [hhp]
      dsimp only [x, y, toRat]
      rw [div_pow]
      have hpow_split : algebraMap (Polynomial QbarE) QbarFunE C ^ (m - 1 - j) =
          algebraMap (Polynomial QbarE) QbarFunE C ^ (m - (j + 1 + k)) *
            algebraMap (Polynomial QbarE) QbarFunE C ^ k := by
        rw [← pow_add]; congr 1; omega
      rw [hpow_split]
      field_simp [hC_rat_ne]
      have hC_rat_ne' : algebraMap (Polynomial QbarE) QbarFunE C ≠ 0 := hC_rat_ne
      rw [mul_div_mul_right _ _ (pow_ne_zero _ hC_rat_ne')]
  -- Define `u = (toRat q * aeval y (derivative f)) / toRat W₁` and apply trace regularity to each coordinate.
  set u : QbarFunE := toRat q * Polynomial.aeval y (Polynomial.derivative f) / toRat W₁
  have hcoord : ∀ j : ℕ, j < m →
      ∃ S_j : Polynomial QbarE, S_j.natDegree ≤ m - 1 - j ∧
        (Algebra.trace K QbarFunE
          (u * Polynomial.aeval y (eulerDualPoly f j) /
            Polynomial.aeval y (Polynomial.derivative f)) : QbarFunE) =
          Polynomial.aeval x S_j := by
    intro j hj
    obtain ⟨Q_j, hQj_deg, hQj_eq⟩ := heuler_poly j hj
    have harg : u * Polynomial.aeval y (eulerDualPoly f j) /
        Polynomial.aeval y (Polynomial.derivative f) =
        algebraMap K QbarFunE (algebraMap QbarE K c_d⁻¹) *
          (toRat (q * Q_j) / (toRat C ^ (m - 1 - j) * toRat W₁)) := by
      dsimp only [u]
      rw [hQj_eq, map_mul]
      have halg_c : algebraMap K QbarFunE (algebraMap QbarE K c_d⁻¹) = algebraMap QbarE QbarFunE c_d⁻¹ := rfl
      rw [halg_c]
      field_simp [hderiv_ne, hW₁_rat_ne, hC_rat_ne]
    have hqQ_deg : (q * Q_j).natDegree ≤ (m - 1 - j) * m + (2 * m - 2) := by
      calc (q * Q_j).natDegree ≤ q.natDegree + Q_j.natDegree := Polynomial.natDegree_mul_le
        _ ≤ (2 * m - 2) + (m - 1 - j) * m := Nat.add_le_add hq_deg hQj_deg
        _ = (m - 1 - j) * m + (2 * m - 2) := Nat.add_comm _ _
    obtain ⟨S₀, hS₀_deg, hS₀_eq⟩ :=
      poly_trace_div_C_pow_mul_W1 hd1 hC_deg hA_deg hcop htr hfin hW₁_ne hqQ_deg
    refine ⟨Polynomial.C c_d⁻¹ * S₀, le_trans (Polynomial.natDegree_C_mul_le _ _) hS₀_deg, ?_⟩
    rw [harg, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
    change algebraMap K QbarFunE (algebraMap QbarE K c_d⁻¹ *
      Algebra.trace K QbarFunE (toRat (q * Q_j) / (toRat C ^ (m - 1 - j) * toRat W₁))) = _
    rw [map_mul]
    change algebraMap K QbarFunE (algebraMap QbarE K c_d⁻¹) *
      (Algebra.trace K QbarFunE (toRat (q * Q_j) / (toRat C ^ (m - 1 - j) * toRat W₁)) : QbarFunE) = _
    rw [hS₀_eq, map_mul, Polynomial.aeval_C]
    rfl
  choose S_fn hS_fn using fun j : Fin m => hcoord j.1 j.2
  -- Build the homogeneous degree-`(m - 1)` ternary form `P₀` from `S_fn`, then scale by `c_d`.
  let P₀ : MvPolynomial (Fin 3) QbarE :=
    ∑ j : Fin m, ∑ i ∈ Finset.range (m - j.1),
      MvPolynomial.monomial (monomialExp3 i j.1 (m - 1 - (i + j.1))) ((S_fn j).coeff i)
  let P : MvPolynomial (Fin 3) QbarE := MvPolynomial.C c_d * P₀
  have hP₀_homog : P₀.IsHomogeneous (m - 1) := by
    dsimp only [P₀]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => ?_
    apply MvPolynomial.isHomogeneous_monomial
    have hi_lt : i < m - j.1 := Finset.mem_range.mp hi
    rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => Finsupp.notMem_support_iff.mp hk), Fin.sum_univ_three]
    have hm0 : monomialExp3 i j.1 (m - 1 - (i + j.1)) 0 = i := rfl
    have hm1 : monomialExp3 i j.1 (m - 1 - (i + j.1)) 1 = j.1 := rfl
    have hm2 : monomialExp3 i j.1 (m - 1 - (i + j.1)) 2 = m - 1 - (i + j.1) := rfl
    rw [hm0, hm1, hm2]
    omega
  have hP_homog : P.IsHomogeneous (m - 1) := by
    simpa [P, zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) c_d).mul hP₀_homog
  refine ⟨P, hP_homog, ?_⟩
  apply toRat_inj
  change toRat (MvPolynomial.aeval ![A, B, C] P * W₁) =
    toRat (q * MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv 1 F))
  rw [toRat.map_mul, toRat.map_mul]
  -- Evaluate `toRat (aeval ![A, B, C] P₀) = toRat C ^ (m - 1) * u`.
  have hP₀_eval : toRat (MvPolynomial.aeval ![A, B, C] P₀) = toRat C ^ (m - 1) * u := by
    have hu_exp := dual_basis_expansion_eq y hy_gen u
    rw [hmin_y, hf_deg] at hu_exp
    have hcomp : toRat.comp (MvPolynomial.aeval (R := QbarE) ![A, B, C]).toRingHom =
        (MvPolynomial.aeval (R := QbarE) ![toRat A, toRat B, toRat C]).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
        exact toRat_C c
      · intro i; fin_cases i <;> simp
    have h1 : toRat (MvPolynomial.aeval ![A, B, C] P₀) =
        MvPolynomial.aeval ![toRat A, toRat B, toRat C] P₀ := RingHom.congr_fun hcomp P₀
    rw [h1]
    dsimp only [P₀]
    rw [map_sum, hu_exp, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_sum]
    have hj_eq : algebraMap K QbarFunE
        (Algebra.trace K QbarFunE
          (u * Polynomial.aeval y (eulerDualPoly f j.1) / Polynomial.aeval y (Polynomial.derivative f))) =
        Polynomial.aeval x (S_fn j) := (hS_fn j).2
    change _ = toRat C ^ (m - 1) *
      (algebraMap K QbarFunE (Algebra.trace K QbarFunE
        (u * Polynomial.aeval y (eulerDualPoly f j.1) / Polynomial.aeval y (Polynomial.derivative f))) * y ^ j.1)
    rw [hj_eq]
    have hS_deg : (S_fn j).natDegree < m - j.1 := by have := (hS_fn j).1; omega
    rw [Polynomial.aeval_eq_sum_range' hS_deg, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi_lt : i < m - j.1 := Finset.mem_range.mp hi
    have hm0 : monomialExp3 i j.1 (m - 1 - (i + j.1)) 0 = i := rfl
    have hm1 : monomialExp3 i j.1 (m - 1 - (i + j.1)) 1 = j.1 := rfl
    have hm2 : monomialExp3 i j.1 (m - 1 - (i + j.1)) 2 = m - 1 - (i + j.1) := rfl
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three,
      hm0, hm1, hm2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    dsimp only [x, y]
    rw [div_pow, div_pow]
    have hpow_split : toRat C ^ (m - 1) =
        toRat C ^ (m - 1 - (i + j.1)) * toRat C ^ i * toRat C ^ j.1 := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [hpow_split]
    rw [Algebra.smul_def]
    field_simp [hC_rat_ne]
  have hderiv_f_eq : Polynomial.aeval y (Polynomial.derivative f) =
      algebraMap QbarE QbarFunE c_d⁻¹ *
        (toRat (MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv 1 F)) / toRat C ^ (m - 1)) := by
    have hp1 := toRat_pderiv1_homogBiv_eq (A := A) (B := B) htd hd1 hC_ne
    dsimp only at hp1
    dsimp only [f, monicPolyYOverK]
    rw [Polynomial.derivative_C_mul, map_mul, Polynomial.aeval_C]
    have halg_c : algebraMap K QbarFunE (algebraMap QbarE K c_d⁻¹) = algebraMap QbarE QbarFunE c_d⁻¹ := rfl
    rw [halg_c, hp1]
    dsimp only [toRat, x, y]
    have hC_rat_ne' : algebraMap (Polynomial QbarE) QbarFunE C ≠ 0 := hC_rat_ne
    field_simp [hC_rat_ne']
  have hP_eval : toRat (MvPolynomial.aeval ![A, B, C] P) =
      algebraMap QbarE QbarFunE c_d * (toRat C ^ (m - 1) * u) := by
    dsimp only [P]
    rw [map_mul, MvPolynomial.aeval_C, map_mul, Polynomial.algebraMap_eq, toRat_C, hP₀_eval]
  rw [hP_eval]
  dsimp only [u]
  rw [hderiv_f_eq]
  have hcd_rat_ne : algebraMap QbarE QbarFunE c_d ≠ 0 :=
    fun h0 => hcd_ne (FaithfulSMul.algebraMap_injective QbarE QbarFunE (h0.trans (map_zero _).symm))
  rw [map_inv₀]
  field_simp [hC_rat_ne, hW₁_rat_ne, hcd_rat_ne]

/-- **Conductor Divisor & Adjunction Surjectivity**:
Under full `Y`-degree (`g.coeff (0, d) ≠ 0`, `d ≥ 2`), there exists a nonzero conductor divisor
`D_cond ∈ ℚ̄[t]` such that:
1. `D_cond * W_i = F_i(A, B, C)` for all `i ∈ {0, 1, 2}` (where `W₀ = B C' - C B'`,
   `W₁ = C A' - A C'`, `W₂ = A B' - B A'`),
2. `D_cond.eval t₀ ≠ 0` at every finite nonsingular lift `t₀`,
3. for every `q ∈ ℚ̄[t]` with `q.natDegree ≤ 2 * d - 2`, there exists a homogeneous form `P`
   of degree `d - 1` with `P(A, B, C) = D_cond * q`. -/
theorem exists_conductor_divisor_with_adjunction
    {g : IntBivPoly} {d m : ℕ}
    (hg : IsAbsIrreducible g) (htd : g.totalDegree = d) (hd2 : 2 ≤ d)
    (hYd : g.coeff (Finsupp.single 1 d) ≠ 0)
    (hm : 1 ≤ m) (hmd : m ≤ d)
    {A B C : Polynomial QbarE}
    (hA_deg : A.natDegree ≤ m) (hB_deg : B.natDegree ≤ m) (hC_deg : C.natDegree = m)
    (hbp : ∀ t : QbarE, ¬(A.eval t = 0 ∧ B.eval t = 0 ∧ C.eval t = 0))
    (htr : Transcendental QbarE
      (algebraMap (Polynomial QbarE) QbarFunE A / algebraMap (Polynomial QbarE) QbarFunE C))
    (hadj : IntermediateField.adjoin QbarE
      ({algebraMap (Polynomial QbarE) QbarFunE A / algebraMap (Polynomial QbarE) QbarFunE C,
        algebraMap (Polynomial QbarE) QbarFunE B / algebraMap (Polynomial QbarE) QbarFunE C} :
        Set QbarFunE) = ⊤)
    (hon : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarE) QbarFunE A / algebraMap (Polynomial QbarE) QbarFunE C,
        algebraMap (Polynomial QbarE) QbarFunE B / algebraMap (Polynomial QbarE) QbarFunE C]
      (toAlgClosure g) = 0) :
    let F : MvPolynomial (Fin 3) QbarE := (homogBiv g d).map (Int.castRingHom QbarE)
    let W₀ := B * Polynomial.derivative C - C * Polynomial.derivative B
    let W₁ := C * Polynomial.derivative A - A * Polynomial.derivative C
    let W₂ := A * Polynomial.derivative B - B * Polynomial.derivative A
    ∃ D_cond : Polynomial QbarE,
      D_cond ≠ 0 ∧
      MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv 0 F) = D_cond * W₀ ∧
      MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv 1 F) = D_cond * W₁ ∧
      MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv 2 F) = D_cond * W₂ ∧
      (∀ q : Polynomial QbarE, q.natDegree ≤ 2 * d - 2 →
        ∃ P : MvPolynomial (Fin 3) QbarE,
          P.IsHomogeneous (d - 1) ∧ MvPolynomial.aeval ![A, B, C] P = D_cond * q) := by
  intro F W₀ W₁ W₂
  obtain ⟨hm_eq, _, _, hy_gen, hmin_y⟩ :=
    param_deg_eq_totalDegree_of_full_Y_deg hg htd hYd hm hmd hA_deg hC_deg htr hadj hon
  subst hm_eq
  have hC_ne : C ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hC_deg; omega
  have hcop : IsCoprime A C := isCoprime_A_C_of_full_Y_deg htd hYd hC_ne hbp hon
  have hW₁_ne : W₁ ≠ 0 := by
    intro h0
    have hdvd' : C ∣ Polynomial.derivative C :=
      hcop.symm.dvd_of_dvd_mul_left ⟨Polynomial.derivative A, (sub_eq_zero.mp h0).symm⟩
    have hder_ne : Polynomial.derivative C ≠ 0 := fun hdz => by
      have := (Polynomial.derivative_eq_zero (p := C)).mp hdz; omega
    have hle := Polynomial.natDegree_le_of_dvd hdvd' hder_ne
    have hlt := Polynomial.natDegree_derivative_lt (by omega : C.natDegree ≠ 0)
    omega
  obtain ⟨P₁, _, hP₁⟩ := euler_trace_adjunction_surjective
    hg htd hd2 hYd hm hmd hA_deg hB_deg hC_deg hbp htr hadj hon (q := 1) (by simp)
  rw [one_mul] at hP₁
  set D_cond : Polynomial QbarE := MvPolynomial.aeval ![A, B, C] P₁
  have hF₁_ne : MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv 1 F) ≠ 0 := by
    intro h0
    have hp1 := toRat_pderiv1_homogBiv_eq (A := A) (B := B) htd (by omega : 1 ≤ m) hC_ne
    dsimp only at hp1
    rw [h0, map_zero] at hp1
    let toRat := algebraMap (Polynomial QbarE) QbarFunE
    have hC_rat_ne : toRat C ≠ 0 := fun hz => hC_ne (toRat_inj (hz.trans (map_zero toRat).symm))
    have hder0 : Polynomial.aeval (toRat B / toRat C)
        (Polynomial.derivative ((toQbarPolyY g).map
          (Polynomial.aeval (⟨toRat A / toRat C,
            IntermediateField.subset_adjoin QbarE _ (Set.mem_singleton _)⟩ :
            IntermediateField.adjoin QbarE ({toRat A / toRat C} : Set QbarFunE))).toRingHom)) = 0 :=
      (mul_eq_zero.mp hp1.symm).resolve_left (pow_ne_zero _ hC_rat_ne)
    let x := toRat A / toRat C
    let y := toRat B / toRat C
    let K := IntermediateField.adjoin QbarE ({x} : Set QbarFunE)
    have hsep : (minpoly K y).Separable := Algebra.IsSeparable.isSeparable K y
    obtain ⟨a, b, hab⟩ := hsep
    have hev := congrArg (Polynomial.aeval y) hab
    rw [map_add, map_mul, map_mul, map_one, minpoly.aeval K y, hmin_y] at hev
    dsimp only [monicPolyYOverK] at hev
    rw [Polynomial.derivative_C_mul, map_mul, hder0, mul_zero, mul_zero, mul_zero, add_zero] at hev
    exact zero_ne_one hev
  have hD_ne : D_cond ≠ 0 := fun h0 => hF₁_ne (by rw [← hP₁, h0, zero_mul])
  -- Prove `F(A, B, C) = 0`, Euler identity, and chain rule to get `F₀ = D_cond * W₀` and `F₂ = D_cond * W₂`.
  have hF_ABC : MvPolynomial.aeval ![A, B, C] F = 0 := by
    apply toRat_inj
    rw [map_zero]
    set toRat := algebraMap (Polynomial QbarE) QbarFunE
    have hC_rat_ne : toRat C ≠ 0 := fun h0 => hC_ne (toRat_inj (h0.trans (map_zero toRat).symm))
    have h1 : toRat (MvPolynomial.aeval ![A, B, C] F) =
        MvPolynomial.aeval ![toRat A, toRat B, toRat C] F := by
      have hcomp : toRat.comp (MvPolynomial.aeval (R := QbarE) ![A, B, C]).toRingHom =
          (MvPolynomial.aeval (R := QbarE) ![toRat A, toRat B, toRat C]).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
          exact toRat_C c
        · intro i; fin_cases i <;> simp
      exact RingHom.congr_fun hcomp F
    rw [h1]
    have hhomog_id : MvPolynomial.aeval ![toRat A, toRat B, toRat C] F =
        toRat C ^ m * MvPolynomial.aeval ![toRat A / toRat C, toRat B / toRat C] (toAlgClosure g) := by
      dsimp only [F]
      unfold homogBiv toAlgClosure
      conv_rhs => rw [MvPolynomial.as_sum (p := g)]
      rw [map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      have hle_td : e 0 + e 1 ≤ m := by
        have := MvPolynomial.le_totalDegree he
        rw [htd, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
        exact this
      have hm0 : monomialExp3 (e 0) (e 1) (m - (e 0 + e 1)) 0 = e 0 := rfl
      have hm1 : monomialExp3 (e 0) (e 1) (m - (e 0 + e 1)) 1 = e 1 := rfl
      have hm2 : monomialExp3 (e 0) (e 1) (m - (e 0 + e 1)) 2 = m - (e 0 + e 1) := rfl
      simp only [MvPolynomial.map_monomial, Int.coe_castRingHom, MvPolynomial.aeval_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three, Fin.prod_univ_two,
        hm0, hm1, hm2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [div_pow, div_pow]
      have hpow_split : toRat C ^ m = toRat C ^ (m - (e 0 + e 1)) * toRat C ^ (e 0) * toRat C ^ (e 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hpow_split]
      field_simp [hC_rat_ne]
    rw [hhomog_id, hon, mul_zero]
  have hF_homog : F.IsHomogeneous m :=
    (isHomogeneous_homogBiv (le_of_eq htd)).map (Int.castRingHom QbarE)
  have heuler := congrArg (MvPolynomial.aeval ![A, B, C]) (euler_homog_identity_fin3 hF_homog)
  rw [map_sum, Fin.sum_univ_three, map_mul, map_mul, map_mul, map_mul,
    MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hF_ABC, mul_zero] at heuler
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at heuler
  have hchain := derivative_aeval_fin3 F A B C
  rw [hF_ABC, Polynomial.derivative_zero] at hchain
  have hF₀ : MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv 0 F) = D_cond * W₀ := by
    apply mul_right_cancel₀ hW₁_ne
    have hrel : W₁ * MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv 0 F) =
        W₀ * MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv 1 F) := by
      dsimp only [W₀, W₁]
      linear_combination -C * hchain - Polynomial.derivative C * heuler
    rw [mul_comm _ W₁, hrel, ← hP₁]
    ring
  have hF₂ : MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv 2 F) = D_cond * W₂ := by
    apply mul_right_cancel₀ hW₁_ne
    have hrel : W₁ * MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv 2 F) =
        W₂ * MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv 1 F) := by
      dsimp only [W₁, W₂]
      linear_combination A * hchain + Polynomial.derivative A * heuler
    rw [mul_comm _ W₁, hrel, ← hP₁]
    ring
  refine ⟨D_cond, hD_ne, hF₀, hP₁.symm, hF₂, fun q hq => ?_⟩
  obtain ⟨P, hP_homog, hP_eq⟩ := euler_trace_adjunction_surjective
    hg htd hd2 hYd hm hmd hA_deg hB_deg hC_deg hbp htr hadj hon hq
  refine ⟨P, hP_homog, ?_⟩
  apply mul_right_cancel₀ hW₁_ne
  rw [hP_eq, ← hP₁]
  ring

/-- **`finrank ≥ 3` for the Adjoint Subspace `V_{d-1}(D_cond * D_inf)`**:
For any `d ≥ 3` with `g.coeff (0, d) ≠ 0` and any nonzero infinity divisor `D_inf ∈ ℚ̄[t]`
of degree `≤ 2 * d - 4`, the `ℚ̄`-subspace of homogeneous ternary forms `P` of degree `d - 1`
such that `D_cond * D_inf ∣ P(A, B, C)` has dimension at least `3` — unconditionally for
arbitrary singularities (nodes, cusps, higher-multiplicity points). -/
theorem finrank_qbar_adjoint_subspace_ge_three
    {g : IntBivPoly} {d m : ℕ}
    (hg : IsAbsIrreducible g) (htd : g.totalDegree = d) (hd3 : 3 ≤ d)
    (hYd : g.coeff (Finsupp.single 1 d) ≠ 0)
    (hm : 1 ≤ m) (hmd : m ≤ d)
    {A B C D_inf : Polynomial QbarE}
    (hA_deg : A.natDegree ≤ m) (hB_deg : B.natDegree ≤ m) (hC_deg : C.natDegree = m)
    (hbp : ∀ t : QbarE, ¬(A.eval t = 0 ∧ B.eval t = 0 ∧ C.eval t = 0))
    (htr : Transcendental QbarE
      (algebraMap (Polynomial QbarE) QbarFunE A / algebraMap (Polynomial QbarE) QbarFunE C))
    (hadj : IntermediateField.adjoin QbarE
      ({algebraMap (Polynomial QbarE) QbarFunE A / algebraMap (Polynomial QbarE) QbarFunE C,
        algebraMap (Polynomial QbarE) QbarFunE B / algebraMap (Polynomial QbarE) QbarFunE C} :
        Set QbarFunE) = ⊤)
    (hon : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarE) QbarFunE A / algebraMap (Polynomial QbarE) QbarFunE C,
        algebraMap (Polynomial QbarE) QbarFunE B / algebraMap (Polynomial QbarE) QbarFunE C]
      (toAlgClosure g) = 0)
    (hDinf_ne : D_inf ≠ 0) (hDinf_deg : D_inf.natDegree ≤ 2 * d - 4) :
    ∃ D_cond : Polynomial QbarE,
      D_cond ≠ 0 ∧
      (∀ i : Fin 3, D_cond ∣ MvPolynomial.aeval ![A, B, C]
        (MvPolynomial.pderiv i ((homogBiv g d).map (Int.castRingHom QbarE)))) ∧
      ∃ P : Fin 3 → MvPolynomial (Fin 3) QbarE,
        LinearIndependent QbarE P ∧
        ∀ k : Fin 3,
          (P k).IsHomogeneous (d - 1) ∧
          D_cond * D_inf ∣ MvPolynomial.aeval ![A, B, C] (P k) := by
  obtain ⟨D_cond, hD_ne, hF₀, hF₁, hF₂, hsurj⟩ :=
    exists_conductor_divisor_with_adjunction hg htd (by omega) hYd hm hmd
      hA_deg hB_deg hC_deg hbp htr hadj hon
  have hdeg_k : ∀ k : Fin 3, (D_inf * Polynomial.X ^ k.1).natDegree ≤ 2 * d - 2 := fun k => by
    calc (D_inf * Polynomial.X ^ k.1).natDegree
        ≤ D_inf.natDegree + (Polynomial.X ^ k.1 : Polynomial QbarE).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ (2 * d - 4) + k.1 := by
          rw [Polynomial.natDegree_X_pow]; exact Nat.add_le_add_right hDinf_deg _
      _ ≤ 2 * d - 2 := by omega
  choose P hP using fun k : Fin 3 => hsurj (D_inf * Polynomial.X ^ k.1) (hdeg_k k)
  refine ⟨D_cond, hD_ne, fun i => ?_, P, ?_, fun k => ⟨(hP k).1, ?_⟩⟩
  · fin_cases i
    · exact ⟨_, hF₀⟩
    · exact ⟨_, hF₁⟩
    · exact ⟨_, hF₂⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have hev := congrArg (MvPolynomial.aeval ![A, B, C]) hc
    rw [map_sum, map_zero] at hev
    have hsum_eq : ∑ k : Fin 3, MvPolynomial.aeval ![A, B, C] (c k • P k) =
        D_cond * D_inf * (∑ k : Fin 3, Polynomial.C (c k) * Polynomial.X ^ k.1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Algebra.smul_def, map_mul, AlgHom.commutes, (hP k).2]
      change Polynomial.C (c k) * (D_cond * (D_inf * Polynomial.X ^ k.1)) = _
      ring
    rw [hsum_eq] at hev
    have hpoly0 : ∑ k : Fin 3, Polynomial.C (c k) * Polynomial.X ^ k.1 = 0 :=
      (mul_eq_zero.mp hev).resolve_left (mul_ne_zero hD_ne hDinf_ne)
    intro k
    have hck := congrArg (fun p : Polynomial QbarE => p.coeff k.1) hpoly0
    rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hck
    simp only [Polynomial.coeff_C_mul_X_pow] at hck
    rw [Finset.sum_eq_single k] at hck
    · simpa using hck
    · intro j _ hj; simp [Fin.val_ne_of_ne hj.symm]
    · intro hnot; exact absurd (Finset.mem_univ k) hnot
  · exact ⟨Polynomial.X ^ k.1, by rw [(hP k).2, mul_assoc]⟩

end Smale5
