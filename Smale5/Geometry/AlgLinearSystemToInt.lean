/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Arithmetic.SectionModMatrix
import Smale5.Geometry.AdjointKernelDimension

/-! # Integer matrices for algebraic linear systems

Writing the coefficients in a number field basis and clearing denominators yields an
integer matrix with controlled entry heights.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Smale5

open Polynomial Matrix
open scoped Classical

private abbrev QbarA := AlgebraicNumbers

/-! ### 1. Uniformly Scaled Polynomial Pseudo-Remainder `polyRemMod` -/

/-- Uniformly scaled integer pseudo-remainder of `p ∈ ℤ[X]` (of degree `≤ degP`) modulo `f ∈ ℤ[X]`:
represents `f.leadingCoeff ^ degP * p mod f` with degree `< f.natDegree`. -/
noncomputable def polyRemMod (degP : ℕ) (f p : ℤ[X]) : ℤ[X] :=
  ∑ b ∈ Finset.range (degP + 1),
    Polynomial.C (p.coeff b * f.leadingCoeff ^ (degP - b)) * powRem f b

lemma coeff_polyRemMod_eq_zero_of_ge {degP : ℕ} {f p : ℤ[X]} (hf : 1 ≤ f.natDegree)
    {r : ℕ} (hr : f.natDegree ≤ r) :
    (polyRemMod degP f p).coeff r = 0 := by
  unfold polyRemMod
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro b _
  rw [Polynomial.coeff_C_mul, coeff_powRem_eq_zero_of_ge hf b r hr, mul_zero]

/-- Exact divisibility in `ℤ[X]`:
`f ∣ C (f.leadingCoeff ^ degP) * p - polyRemMod degP f p` whenever `p.natDegree ≤ degP`. -/
theorem dvd_polyRemMod_sub {degP : ℕ} {f p : ℤ[X]} (hp : p.natDegree ≤ degP) :
    f ∣ Polynomial.C (f.leadingCoeff ^ degP) * p - polyRemMod degP f p := by
  have hp_sum : p = ∑ b ∈ Finset.range (degP + 1), Polynomial.C (p.coeff b) * Polynomial.X ^ b := by
    calc p = ∑ b ∈ Finset.range (degP + 1), Polynomial.monomial b (p.coeff b) :=
          Polynomial.as_sum_range' p (degP + 1) (Nat.lt_succ_of_le hp)
      _ = ∑ b ∈ Finset.range (degP + 1), Polynomial.C (p.coeff b) * Polynomial.X ^ b := by
          apply Finset.sum_congr rfl
          intro b _
          exact (Polynomial.C_mul_X_pow_eq_monomial (n := b) (a := p.coeff b)).symm
  have hdiff : Polynomial.C (f.leadingCoeff ^ degP) * p - polyRemMod degP f p =
      ∑ b ∈ Finset.range (degP + 1),
        Polynomial.C (p.coeff b * f.leadingCoeff ^ (degP - b)) *
          (Polynomial.C (f.leadingCoeff ^ b) * Polynomial.X ^ b - powRem f b) := by
    conv_lhs => arg 1; arg 2; rw [hp_sum]
    unfold polyRemMod
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    have hb_le : b ≤ degP := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hpow : f.leadingCoeff ^ degP = f.leadingCoeff ^ (degP - b) * f.leadingCoeff ^ b := by
      rw [← pow_add, Nat.sub_add_cancel hb_le]
    rw [hpow, map_mul, map_mul]
    ring
  rw [hdiff]
  exact Finset.dvd_sum fun b _ => dvd_mul_of_dvd_right (dvd_powRem_sub f b) _

/-- Explicit coefficient bound for `polyRemMod`:
`|(polyRemMod degP f p).coeff r| ≤ (degP + 1) * H_P * (2 * (max 1 H_f) ^ 2) ^ degP`. -/
def algBlockEntryBound (degP H_f H_P : ℕ) : ℕ :=
  (degP + 1) * H_P * (2 * (max 1 H_f) ^ 2) ^ degP

private lemma natAbs_sum_le' {ι : Type*} (s : Finset ι) (u : ι → ℤ) :
    (∑ i ∈ s, u i).natAbs ≤ ∑ i ∈ s, (u i).natAbs := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

theorem natAbs_coeff_polyRemMod_le {degP H_f H_P : ℕ} {f p : ℤ[X]}
    (hHf : maxCoeff1 f ≤ H_f)
    (hHp : ∀ b, (p.coeff b).natAbs ≤ H_P) (r : ℕ) :
    ((polyRemMod degP f p).coeff r).natAbs ≤ algBlockEntryBound degP H_f H_P := by
  unfold polyRemMod algBlockEntryBound
  rw [Polynomial.finsetSum_coeff]
  refine le_trans (natAbs_sum_le' _ _) ?_
  have hterm : ∀ b ∈ Finset.range (degP + 1),
      ((Polynomial.C (p.coeff b * f.leadingCoeff ^ (degP - b)) * powRem f b).coeff r).natAbs ≤
        H_P * (2 * (max 1 H_f) ^ 2) ^ degP := by
    intro b hb
    have hb_le : b ≤ degP := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    rw [Polynomial.coeff_C_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
    have hlc : f.leadingCoeff.natAbs ≤ max 1 H_f :=
      le_trans (le_trans (natAbs_coeff_le_maxCoeff1 f f.natDegree) hHf) (le_max_right 1 H_f)
    have hrem : ((powRem f b).coeff r).natAbs ≤ (2 * max 1 H_f) ^ b := by
      refine le_trans (natAbs_coeff_powRem_le f b r) ?_
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (max_le_max_left 1 hHf)) b
    have h1 : (p.coeff b).natAbs * f.leadingCoeff.natAbs ^ (degP - b) *
        ((powRem f b).coeff r).natAbs ≤
        H_P * (max 1 H_f) ^ (degP - b) * (2 * max 1 H_f) ^ b :=
      Nat.mul_le_mul (Nat.mul_le_mul (hHp b) (Nat.pow_le_pow_left hlc _)) hrem
    refine le_trans h1 ?_
    rw [mul_assoc]
    apply Nat.mul_le_mul_left H_P
    have h2 : (max 1 H_f) ^ (degP - b) ≤ (max 1 H_f) ^ degP :=
      Nat.pow_le_pow_right (le_max_left 1 H_f) (Nat.sub_le degP b)
    have h3 : (2 * max 1 H_f) ^ b ≤ (2 * max 1 H_f) ^ degP :=
      Nat.pow_le_pow_right (by have := le_max_left 1 H_f; omega) hb_le
    refine le_trans (Nat.mul_le_mul h2 h3) ?_
    rw [← mul_pow]
    apply Nat.pow_le_pow_left
    have : max 1 H_f * (2 * max 1 H_f) = 2 * (max 1 H_f) ^ 2 := by ring
    rw [this]
  calc ∑ b ∈ Finset.range (degP + 1),
        ((Polynomial.C (p.coeff b * f.leadingCoeff ^ (degP - b)) * powRem f b).coeff r).natAbs
      ≤ ∑ _b ∈ Finset.range (degP + 1), H_P * (2 * (max 1 H_f) ^ 2) ^ degP :=
        Finset.sum_le_sum hterm
    _ = (degP + 1) * (H_P * (2 * (max 1 H_f) ^ 2) ^ degP) := by simp
    _ = (degP + 1) * H_P * (2 * (max 1 H_f) ^ 2) ^ degP := by ring

/-- Explicit bit-size bound on `algBlockEntryBound degP H_f H_P`:
linear in `degP`, `H_f.size`, and `H_P.size`. -/
theorem size_algBlockEntryBound_le (degP H_f H_P : ℕ) :
    (algBlockEntryBound degP H_f H_P).size ≤
      (degP + 1).size + H_P.size + degP * (2 * (max 1 H_f).size + 3) + 1 := by
  unfold algBlockEntryBound
  have h1 := nat_size_mul_le ((degP + 1) * H_P) ((2 * (max 1 H_f) ^ 2) ^ degP)
  have h2 := nat_size_mul_le (degP + 1) H_P
  have h3 := nat_size_pow_le (2 * (max 1 H_f) ^ 2) degP
  have h4 := nat_size_mul_le 2 ((max 1 H_f) ^ 2)
  have h5 := nat_size_pow_le (max 1 H_f) 2
  have h6 : (2 : ℕ).size = 2 := by decide
  have h7 : degP * (2 * (max 1 H_f) ^ 2).size ≤ degP * (2 * (max 1 H_f).size + 3) :=
    Nat.mul_le_mul_left degP (by omega)
  omega

/-! ### 2. Single-Field Algebraic Block → Integer Matrix -/

/-- Expand an `M × N` algebraic linear system `P : Fin M → Fin N → ℤ[X]` modulo `f : ℤ[X]`
(with degree bound `degP`) into an `(M * f.natDegree) × N` integer matrix. -/
noncomputable def algBlockToIntMatrix {M N : ℕ} (degP : ℕ) (f : ℤ[X])
    (P : Fin M → Fin N → ℤ[X]) : Matrix (Fin (M * f.natDegree)) (Fin N) ℤ :=
  fun idx j =>
    let ir := finProdFinEquiv.symm idx
    (polyRemMod degP f (P ir.1 j)).coeff ir.2.val

theorem algBlockToIntMatrix_entry_bound {M N degP H_f H_P : ℕ} {f : ℤ[X]}
    (hHf : maxCoeff1 f ≤ H_f)
    (P : Fin M → Fin N → ℤ[X])
    (hHp : ∀ i j b, ((P i j).coeff b).natAbs ≤ H_P)
    (idx : Fin (M * f.natDegree)) (j : Fin N) :
    (algBlockToIntMatrix degP f P idx j).natAbs ≤ algBlockEntryBound degP H_f H_P := by
  unfold algBlockToIntMatrix
  exact natAbs_coeff_polyRemMod_le hHf (hHp _ j) _

/-- Row polynomial `Q_i(X) = ∑ j, C (w j) * (polyRemMod degP f (P i j))` in `K[X]`. -/
private noncomputable def rowRemPoly {K : Type*} [CommRing K] {M N : ℕ}
    (degP : ℕ) (f : ℤ[X]) (P : Fin M → Fin N → ℤ[X]) (w : Fin N → K) (i : Fin M) :
    Polynomial K :=
  ∑ j : Fin N, Polynomial.C (w j) * (polyRemMod degP f (P i j)).map (Int.castRingHom K)

private lemma coeff_rowRemPoly {K : Type*} [CommRing K] {M N : ℕ}
    (degP : ℕ) (f : ℤ[X]) (P : Fin M → Fin N → ℤ[X]) (w : Fin N → K)
    (i : Fin M) (r : ℕ) :
    (rowRemPoly degP f P w i).coeff r =
      ∑ j : Fin N, (((polyRemMod degP f (P i j)).coeff r : ℤ) : K) * w j := by
  unfold rowRemPoly
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, Int.coe_castRingHom, mul_comm]

private lemma coeff_rowRemPoly_eq_zero_of_ge {K : Type*} [CommRing K] {M N : ℕ}
    {degP : ℕ} {f : ℤ[X]} (hf : 1 ≤ f.natDegree)
    (P : Fin M → Fin N → ℤ[X]) (w : Fin N → K) (i : Fin M) {r : ℕ} (hr : f.natDegree ≤ r) :
    (rowRemPoly degP f P w i).coeff r = 0 := by
  rw [coeff_rowRemPoly]
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_polyRemMod_eq_zero_of_ge hf hr, Int.cast_zero, zero_mul]

private lemma rowRemPoly_eq_zero_iff_mulVec {K : Type*} [CommRing K] {M N : ℕ}
    {degP : ℕ} {f : ℤ[X]} (hf : 1 ≤ f.natDegree)
    (P : Fin M → Fin N → ℤ[X]) (w : Fin N → K) :
    (algBlockToIntMatrix degP f P).map (Int.castRingHom K) *ᵥ w = 0 ↔
      ∀ i : Fin M, rowRemPoly degP f P w i = 0 := by
  constructor
  · intro hmul i
    ext r
    rw [Polynomial.coeff_zero]
    by_cases hr : r < f.natDegree
    · rw [coeff_rowRemPoly]
      have hidx := congrFun hmul (finProdFinEquiv (i, ⟨r, hr⟩))
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
        algBlockToIntMatrix, Equiv.symm_apply_apply, Pi.zero_apply] at hidx
      exact hidx
    · exact coeff_rowRemPoly_eq_zero_of_ge hf P w i (Nat.le_of_not_lt hr)
  · intro hzero
    ext idx
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
      algBlockToIntMatrix, Pi.zero_apply]
    set ir := finProdFinEquiv.symm idx
    have hcoeff := congrArg (fun q : Polynomial K => q.coeff ir.2.val) (hzero ir.1)
    rw [coeff_rowRemPoly, Polynomial.coeff_zero] at hcoeff
    exact hcoeff

private lemma eval_rowRemPoly_eq_of_root {K : Type*} [Field K] [CharZero K] {M N : ℕ}
    {degP : ℕ} {f : ℤ[X]} (P : Fin M → Fin N → ℤ[X])
    (hP_deg : ∀ i j, (P i j).natDegree ≤ degP) (w : Fin N → K)
    {θ : K} (hθ : (f.map (Int.castRingHom K)).eval θ = 0) (i : Fin M) :
    (rowRemPoly degP f P w i).eval θ =
      ((f.leadingCoeff : K) ^ degP) *
        ∑ j : Fin N, ((P i j).map (Int.castRingHom K)).eval θ * w j := by
  unfold rowRemPoly
  rw [Polynomial.eval_finsetSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  rcases dvd_polyRemMod_sub (f := f) (hP_deg i j) with ⟨u, hu⟩
  have hmap := congrArg (Polynomial.map (Int.castRingHom K)) hu
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
    Int.coe_castRingHom] at hmap
  have hev := congrArg (Polynomial.eval θ) hmap
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hθ, zero_mul] at hev
  have hrem : ((polyRemMod degP f (P i j)).map (Int.castRingHom K)).eval θ =
      (f.leadingCoeff : K) ^ degP * ((P i j).map (Int.castRingHom K)).eval θ := by
    rw [sub_eq_zero] at hev
    rw [← hev, Int.cast_pow]
  rw [hrem]
  ring

/-- **Exact `ℚ̄`-Kernel Equivalence for a Single Algebraic Block**:
When `f ∈ ℤ[X]` has `1 ≤ f.natDegree` and `f` is squarefree over `ℚ̄` (in particular, whenever
`f` is irreducible over `ℚ`), a vector `w : Fin N → ℚ̄` lies in the kernel of
`algBlockToIntMatrix degP f P` if and only if `w` satisfies every row of `P` at every root `θ`
of `f` in `ℚ̄`. -/
theorem algBlockToIntMatrix_mulVec_eq_zero_iff_qbar {M N degP : ℕ} {f : ℤ[X]}
    (hf_deg : 1 ≤ f.natDegree)
    (hf_sqf : Squarefree (f.map (Int.castRingHom QbarA)))
    (P : Fin M → Fin N → ℤ[X])
    (hP_deg : ∀ i j, (P i j).natDegree ≤ degP)
    (w : Fin N → QbarA) :
    (algBlockToIntMatrix degP f P).map (Int.castRingHom QbarA) *ᵥ w = 0 ↔
      ∀ θ : QbarA, (f.map (Int.castRingHom QbarA)).eval θ = 0 →
        ∀ i : Fin M, ∑ j : Fin N, ((P i j).map (Int.castRingHom QbarA)).eval θ * w j = 0 := by
  have hf_ne : f ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hf_deg; omega
  have hlc_ne : (f.leadingCoeff : QbarA) ≠ 0 := by
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  have hlc_pow_ne : (f.leadingCoeff : QbarA) ^ degP ≠ 0 := pow_ne_zero degP hlc_ne
  rw [rowRemPoly_eq_zero_iff_mulVec hf_deg]
  constructor
  · intro hzero θ hθ i
    have hev := eval_rowRemPoly_eq_of_root P hP_deg w hθ i
    rw [hzero i, Polynomial.eval_zero] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left hlc_pow_ne
  · intro hroots i
    set Q : Polynomial QbarA := rowRemPoly degP f P w i
    by_contra hQ_ne
    have hQ_deg : Q.natDegree < f.natDegree := by
      have hne_coeff : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
      by_contra hge
      exact hne_coeff (coeff_rowRemPoly_eq_zero_of_ge hf_deg P w i (Nat.le_of_not_lt hge))
    set fQ : Polynomial QbarA := f.map (Int.castRingHom QbarA)
    have hfQ_deg : fQ.natDegree = f.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (Int.cast_injective) f
    have hfQ_ne : fQ ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hfQ_deg; omega
    have hfQ_nodup : fQ.roots.Nodup :=
      Polynomial.nodup_roots (PerfectField.separable_iff_squarefree.mpr hf_sqf)
    have hfQ_splits : fQ.Splits := IsAlgClosed.splits fQ
    have hcard_f : fQ.roots.toFinset.card = f.natDegree := by
      rw [Multiset.toFinset_card_of_nodup hfQ_nodup, ← hfQ_splits.natDegree_eq_card_roots, hfQ_deg]
    have hsub : fQ.roots.toFinset ⊆ Q.roots.toFinset := by
      intro θ hθ
      have hθ_root : fQ.eval θ = 0 :=
        Polynomial.IsRoot.def.mp ((Polynomial.mem_roots hfQ_ne).mp (Multiset.mem_toFinset.mp hθ))
      have hQ_ev : Q.eval θ = 0 := by
        rw [eval_rowRemPoly_eq_of_root P hP_deg w hθ_root i, hroots θ hθ_root i, mul_zero]
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr (Polynomial.IsRoot.def.mpr hQ_ev))
    have hle1 : fQ.roots.toFinset.card ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
    have hle2 : Q.roots.toFinset.card ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
    have hle3 : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
    omega

/-- **Exact `ℚ`-Kernel Equivalence for a Single Root of an Irreducible Polynomial**:
When `f ∈ ℤ[X]` is irreducible over `ℚ` and `θ ∈ ℚ̄` is any single root of `f`, a rational vector
`v : Fin N → ℚ` lies in the kernel of `algBlockToIntMatrix degP f P` if and only if `v` satisfies
every row of `P` at `θ`. -/
theorem algBlockToIntMatrix_mulVec_eq_zero_iff_rat {M N degP : ℕ} {f : ℤ[X]}
    (hf_irred : Irreducible (f.map (Int.castRingHom ℚ)))
    {θ : QbarA} (hθ : (f.map (Int.castRingHom QbarA)).eval θ = 0)
    (P : Fin M → Fin N → ℤ[X])
    (hP_deg : ∀ i j, (P i j).natDegree ≤ degP)
    (v : Fin N → ℚ) :
    (algBlockToIntMatrix degP f P).map (Int.castRingHom ℚ) *ᵥ v = 0 ↔
      ∀ i : Fin M, ∑ j : Fin N, ((P i j).map (Int.castRingHom QbarA)).eval θ * (v j : QbarA) = 0 := by
  have hfQ_deg_pos : 1 ≤ (f.map (Int.castRingHom ℚ)).natDegree := by
    by_contra h0
    have hdeg0 : (f.map (Int.castRingHom ℚ)).natDegree = 0 := by omega
    have hne : f.map (Int.castRingHom ℚ) ≠ 0 := hf_irred.ne_zero
    have hu : IsUnit (f.map (Int.castRingHom ℚ)) := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun hc => hne (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc, map_zero])))
    exact hf_irred.not_isUnit hu
  have hf_deg_eq : (f.map (Int.castRingHom ℚ)).natDegree = f.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (Int.cast_injective) f
  have hf_deg : 1 ≤ f.natDegree := by omega
  have hf_ne : f ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hf_deg; omega
  have hlc_ne : (f.leadingCoeff : QbarA) ≠ 0 := by
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  have hlc_pow_ne : (f.leadingCoeff : QbarA) ^ degP ≠ 0 := pow_ne_zero degP hlc_ne
  rw [rowRemPoly_eq_zero_iff_mulVec hf_deg]
  have hring : (algebraMap ℚ QbarA).comp (Int.castRingHom ℚ) = Int.castRingHom QbarA := by
    ext; simp
  have hmap_row : ∀ i : Fin M,
      (rowRemPoly degP f P v i).map (algebraMap ℚ QbarA) =
        rowRemPoly degP f P (fun j => (v j : QbarA)) i := by
    intro i
    unfold rowRemPoly
    rw [Polynomial.map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map, hring]
    rfl
  constructor
  · intro hzero i
    have h0 : (rowRemPoly degP f P (fun j => (v j : QbarA)) i).eval θ = 0 := by
      rw [← hmap_row i, hzero i, Polynomial.map_zero, Polynomial.eval_zero]
    rw [eval_rowRemPoly_eq_of_root P hP_deg (fun j => (v j : QbarA)) hθ i] at h0
    exact (mul_eq_zero.mp h0).resolve_left hlc_pow_ne
  · intro hroots i
    set Q : Polynomial ℚ := rowRemPoly degP f P v i
    by_contra hQ_ne
    have hQ_deg : Q.natDegree < (f.map (Int.castRingHom ℚ)).natDegree := by
      rw [hf_deg_eq]
      have hne_coeff : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
      by_contra hge
      exact hne_coeff (coeff_rowRemPoly_eq_zero_of_ge hf_deg P v i (Nat.le_of_not_lt hge))
    have hQ_ev : (Q.map (algebraMap ℚ QbarA)).eval θ = 0 := by
      rw [hmap_row i, eval_rowRemPoly_eq_of_root P hP_deg (fun j => (v j : QbarA)) hθ i,
        hroots i, mul_zero]
    have hQ_aeval : Polynomial.aeval θ Q = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hQ_ev
    have hf_aeval : Polynomial.aeval θ (f.map (Int.castRingHom ℚ)) = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_map, hring]
      exact hθ
    have hcop : IsCoprime (f.map (Int.castRingHom ℚ)) Q := by
      refine hf_irred.coprime_iff_not_dvd.mpr ?_
      intro hdvd
      have hle := Polynomial.natDegree_le_of_dvd hdvd hQ_ne
      omega
    rcases hcop with ⟨a, b, hab⟩
    have h1 := congrArg (Polynomial.aeval θ) hab
    simp only [map_add, map_mul, map_one, hf_aeval, hQ_aeval, mul_zero, add_zero] at h1
    exact zero_ne_one h1

/-! ### 3. Multi-Field Stacking and Rational Kernel Dimension Transfer -/

/-- Stack `T` algebraic linear systems `(f_t, P_t)` (with `M_t ≤ M_max` rows and `f_t.natDegree ≤ D_max`
over independent number fields `ℚ(θ_t)`) into a single integer matrix of uniform dimensions
`(T * (M_max * D_max)) × N`, padding unused row/degree indices with zeros. -/
noncomputable def stackAlgBlocksToIntMatrix {T M_max D_max N : ℕ} (degP : ℕ)
    (f_fam : Fin T → ℤ[X])
    (P_fam : Fin T → Fin M_max → Fin N → ℤ[X]) :
    Matrix (Fin (T * (M_max * D_max))) (Fin N) ℤ :=
  fun idx j =>
    let t_ir := finProdFinEquiv.symm idx
    let ir := finProdFinEquiv.symm t_ir.2
    if ir.2.val < (f_fam t_ir.1).natDegree then
      (polyRemMod degP (f_fam t_ir.1) (P_fam t_ir.1 ir.1 j)).coeff ir.2.val
    else 0

theorem stackAlgBlocks_entry_bound {T M_max D_max N degP H_f H_P : ℕ}
    (f_fam : Fin T → ℤ[X]) (hHf : ∀ t, maxCoeff1 (f_fam t) ≤ H_f)
    (P_fam : Fin T → Fin M_max → Fin N → ℤ[X])
    (hHp : ∀ t i j b, ((P_fam t i j).coeff b).natAbs ≤ H_P)
    (idx : Fin (T * (M_max * D_max))) (j : Fin N) :
    (stackAlgBlocksToIntMatrix (D_max := D_max) degP f_fam P_fam idx j).natAbs ≤
      algBlockEntryBound degP H_f H_P := by
  unfold stackAlgBlocksToIntMatrix
  dsimp only
  split_ifs
  · exact natAbs_coeff_polyRemMod_le (hHf _) (hHp _ _ j) _
  · simp

private lemma stackAlgBlocks_mulVec_eq_zero_iff_blocks {K : Type*} [CommRing K]
    {T M_max D_max N degP : ℕ}
    (f_fam : Fin T → ℤ[X])
    (hf_deg_le : ∀ t, (f_fam t).natDegree ≤ D_max)
    (P_fam : Fin T → Fin M_max → Fin N → ℤ[X])
    (w : Fin N → K) :
    (stackAlgBlocksToIntMatrix (D_max := D_max) degP f_fam P_fam).map (Int.castRingHom K) *ᵥ w = 0 ↔
      ∀ t : Fin T, (algBlockToIntMatrix degP (f_fam t) (P_fam t)).map (Int.castRingHom K) *ᵥ w = 0 := by
  constructor
  · intro hmul t
    ext idx_t
    set ir := finProdFinEquiv.symm idx_t
    have hr_lt : ir.2.val < D_max := lt_of_lt_of_le ir.2.isLt (hf_deg_le t)
    have hrow := congrFun hmul (finProdFinEquiv (t, finProdFinEquiv (ir.1, ⟨ir.2.val, hr_lt⟩)))
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
      stackAlgBlocksToIntMatrix, algBlockToIntMatrix, Equiv.symm_apply_apply,
      Pi.zero_apply] at hrow ⊢
    simp only [ir.2.isLt, ↓reduceIte] at hrow
    exact hrow
  · intro hall
    ext idx
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
      stackAlgBlocksToIntMatrix, Pi.zero_apply]
    generalize finProdFinEquiv.symm idx = t_ir
    generalize finProdFinEquiv.symm t_ir.2 = ir
    by_cases hr : ir.2.val < (f_fam t_ir.1).natDegree
    · simp only [hr, ↓reduceIte]
      have hrow := congrFun (hall t_ir.1) (finProdFinEquiv (ir.1, ⟨ir.2.val, hr⟩))
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
        algBlockToIntMatrix, Equiv.symm_apply_apply, Pi.zero_apply] at hrow
      exact hrow
    · simp only [hr, ↓reduceIte, Int.cast_zero, zero_mul, Finset.sum_const_zero]

/-- **Exact `ℚ̄`-Kernel Equivalence for Stacked Multi-Field Algebraic Blocks**:
A vector `w : Fin N → ℚ̄` lies in the kernel of `stackAlgBlocksToIntMatrix` if and only if
for every block `t` and every root `θ` of `f_fam t` in `ℚ̄`, `w` satisfies all rows of `P_fam t`
at `θ`. -/
theorem stackAlgBlocks_mulVec_eq_zero_iff_qbar {T M_max D_max N degP : ℕ}
    (f_fam : Fin T → ℤ[X])
    (hf_deg_pos : ∀ t, 1 ≤ (f_fam t).natDegree)
    (hf_deg_le : ∀ t, (f_fam t).natDegree ≤ D_max)
    (hf_sqf : ∀ t, Squarefree ((f_fam t).map (Int.castRingHom QbarA)))
    (P_fam : Fin T → Fin M_max → Fin N → ℤ[X])
    (hP_deg : ∀ t i j, (P_fam t i j).natDegree ≤ degP)
    (w : Fin N → QbarA) :
    (stackAlgBlocksToIntMatrix (D_max := D_max) degP f_fam P_fam).map (Int.castRingHom QbarA) *ᵥ w = 0 ↔
      ∀ t : Fin T, ∀ θ : QbarA, ((f_fam t).map (Int.castRingHom QbarA)).eval θ = 0 →
        ∀ i : Fin M_max, ∑ j : Fin N, ((P_fam t i j).map (Int.castRingHom QbarA)).eval θ * w j = 0 := by
  rw [stackAlgBlocks_mulVec_eq_zero_iff_blocks f_fam hf_deg_le P_fam w]
  constructor
  · intro h t
    exact (algBlockToIntMatrix_mulVec_eq_zero_iff_qbar (hf_deg_pos t) (hf_sqf t) (P_fam t) (hP_deg t) w).mp (h t)
  · intro h t
    exact (algBlockToIntMatrix_mulVec_eq_zero_iff_qbar (hf_deg_pos t) (hf_sqf t) (P_fam t) (hP_deg t) w).mpr (h t)

/-- **Exact `ℚ`-Kernel Equivalence for Stacked Multi-Field Irreducible Blocks**:
For `v : Fin N → ℚ`, vanishing of `stackAlgBlocksToIntMatrix` is equivalent to vanishing at a
single root `θ_t` of each irreducible polynomial `f_fam t`. -/
theorem stackAlgBlocks_mulVec_eq_zero_iff_rat {T M_max D_max N degP : ℕ}
    (f_fam : Fin T → ℤ[X])
    (hf_irred : ∀ t, Irreducible ((f_fam t).map (Int.castRingHom ℚ)))
    (hf_deg_le : ∀ t, (f_fam t).natDegree ≤ D_max)
    (θ_fam : Fin T → QbarA)
    (hθ : ∀ t, ((f_fam t).map (Int.castRingHom QbarA)).eval (θ_fam t) = 0)
    (P_fam : Fin T → Fin M_max → Fin N → ℤ[X])
    (hP_deg : ∀ t i j, (P_fam t i j).natDegree ≤ degP)
    (v : Fin N → ℚ) :
    (stackAlgBlocksToIntMatrix (D_max := D_max) degP f_fam P_fam).map (Int.castRingHom ℚ) *ᵥ v = 0 ↔
      ∀ t : Fin T, ∀ i : Fin M_max,
        ∑ j : Fin N, ((P_fam t i j).map (Int.castRingHom QbarA)).eval (θ_fam t) * (v j : QbarA) = 0 := by
  rw [stackAlgBlocks_mulVec_eq_zero_iff_blocks f_fam hf_deg_le P_fam v]
  constructor
  · intro h t
    exact (algBlockToIntMatrix_mulVec_eq_zero_iff_rat (hf_irred t) (hθ t) (P_fam t) (hP_deg t) v).mp (h t)
  · intro h t
    exact (algBlockToIntMatrix_mulVec_eq_zero_iff_rat (hf_irred t) (hθ t) (P_fam t) (hP_deg t) v).mpr (h t)

/-- **Rational Kernel Dimension Lower Bound from a `ℚ̄`-Subspace**:
If a `ℚ̄`-subspace `W ⊆ (Fin N → ℚ̄)` of dimension `≥ k` satisfies all stacked algebraic
equations at every root of every `f_fam t` in `ℚ̄`, then the rational kernel of
`stackAlgBlocksToIntMatrix` has `finrank ℚ ≥ k` (by `finrank_ker_intMap_qbar_eq_rat`). -/
theorem finrank_ker_stackAlgBlocks_ge_of_qbar_subspace {T M_max D_max N degP k : ℕ}
    (f_fam : Fin T → ℤ[X])
    (hf_deg_pos : ∀ t, 1 ≤ (f_fam t).natDegree)
    (hf_deg_le : ∀ t, (f_fam t).natDegree ≤ D_max)
    (hf_sqf : ∀ t, Squarefree ((f_fam t).map (Int.castRingHom QbarA)))
    (P_fam : Fin T → Fin M_max → Fin N → ℤ[X])
    (hP_deg : ∀ t i j, (P_fam t i j).natDegree ≤ degP)
    (W : Submodule QbarA (Fin N → QbarA))
    (hW_dim : k ≤ Module.finrank QbarA W)
    (hW_sub : ∀ w ∈ W, ∀ t : Fin T, ∀ θ : QbarA,
      ((f_fam t).map (Int.castRingHom QbarA)).eval θ = 0 →
      ∀ i : Fin M_max, ∑ j : Fin N, ((P_fam t i j).map (Int.castRingHom QbarA)).eval θ * w j = 0) :
    k ≤ Module.finrank ℚ
      (LinearMap.ker (Matrix.mulVecLin
        ((stackAlgBlocksToIntMatrix (D_max := D_max) degP f_fam P_fam).map (Int.castRingHom ℚ)))) := by
  rw [← finrank_ker_intMap_qbar_eq_rat]
  refine le_trans hW_dim (Submodule.finrank_mono ?_)
  intro w hw
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact (stackAlgBlocks_mulVec_eq_zero_iff_qbar f_fam hf_deg_pos hf_deg_le hf_sqf P_fam hP_deg w).mpr
    (hW_sub w hw)

end Smale5
