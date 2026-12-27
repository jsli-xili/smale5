/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Geometry.AdjointConductorBridge
import Smale5.Geometry.SmoothSectionAndConductor

/-! # Integer matrices for vertical sections

Remainders from pseudo-division encode the conditions imposed by a vertical section as
integer linear equations.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Smale5

open scoped Polynomial Matrix

/-- Algebraic closure of `ℚ` used in this module (`AlgebraicNumbers`). -/
abbrev QbarM := AlgebraicNumbers

/-! ### 1. Integer Pseudo-Remainder of Monomial Powers `lc^b * X^b mod h` -/

/-- One pseudo-division reduction step for `X * q` modulo `h : ℤ[X]`:
`stepRem h q = C h.leadingCoeff * (X * q) - C (q.coeff (h.natDegree - 1)) * h`.
When `1 ≤ h.natDegree` and `q.coeff j = 0` for all `j ≥ h.natDegree`, the leading `X^(h.natDegree)`
term cancels, so `(stepRem h q).coeff j = 0` for all `j ≥ h.natDegree`. -/
def stepRem (h q : ℤ[X]) : ℤ[X] :=
  Polynomial.C h.leadingCoeff * (Polynomial.X * q) -
    Polynomial.C (q.coeff (h.natDegree - 1)) * h

/-- Recursive integer pseudo-remainder `powRem h b` representing `h.leadingCoeff ^ b * X ^ b mod h`
of degree strictly less than `h.natDegree` (for `1 ≤ h.natDegree`). -/
def powRem (h : ℤ[X]) : ℕ → ℤ[X]
  | 0 => 1
  | b + 1 => stepRem h (powRem h b)

lemma coeff_stepRem_eq_zero_of_ge {h q : ℤ[X]} (hr : 1 ≤ h.natDegree)
    (hq : ∀ j, h.natDegree ≤ j → q.coeff j = 0)
    {j : ℕ} (hj : h.natDegree ≤ j) :
    (stepRem h q).coeff j = 0 := by
  cases j with
  | zero => omega
  | succ j' =>
    unfold stepRem
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    by_cases hjeq : j' + 1 = h.natDegree
    · have hj' : j' = h.natDegree - 1 := by omega
      rw [hjeq, hj', Polynomial.coeff_natDegree]
      ring
    · have hgt : h.natDegree < j' + 1 := lt_of_le_of_ne hj (Ne.symm hjeq)
      have hq0 : q.coeff j' = 0 := hq j' (by omega)
      have hh0 : h.coeff (j' + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
      simp [hq0, hh0]

lemma coeff_powRem_eq_zero_of_ge {h : ℤ[X]} (hr : 1 ≤ h.natDegree) :
    ∀ b j, h.natDegree ≤ j → (powRem h b).coeff j = 0
  | 0, j, hj => by
    simp only [powRem, Polynomial.coeff_one]
    rw [ite_eq_right]
    omega
  | b + 1, j, hj =>
    coeff_stepRem_eq_zero_of_ge hr (coeff_powRem_eq_zero_of_ge hr b) hj

/-- Exact congruence in `ℤ[X]`: `h ∣ C (h.leadingCoeff ^ b) * X ^ b - powRem h b`. -/
lemma dvd_powRem_sub (h : ℤ[X]) :
    ∀ b : ℕ, h ∣ Polynomial.C (h.leadingCoeff ^ b) * Polynomial.X ^ b - powRem h b
  | 0 => by
    simp [powRem]
  | b + 1 => by
    rcases dvd_powRem_sub h b with ⟨u, hu⟩
    refine ⟨Polynomial.C h.leadingCoeff * Polynomial.X * u +
        Polynomial.C ((powRem h b).coeff (h.natDegree - 1)), ?_⟩
    simp only [powRem, stepRem, pow_succ, map_mul]
    have h1 : Polynomial.C (h.leadingCoeff ^ b) * Polynomial.X ^ b =
        powRem h b + h * u := by linear_combination hu
    calc
      Polynomial.C (h.leadingCoeff ^ b) * Polynomial.C h.leadingCoeff *
          (Polynomial.X ^ b * Polynomial.X) -
          (Polynomial.C h.leadingCoeff * (Polynomial.X * powRem h b) -
            Polynomial.C ((powRem h b).coeff (h.natDegree - 1)) * h)
        = Polynomial.C h.leadingCoeff * Polynomial.X *
            (Polynomial.C (h.leadingCoeff ^ b) * Polynomial.X ^ b - powRem h b) +
            Polynomial.C ((powRem h b).coeff (h.natDegree - 1)) * h := by ring
      _ = Polynomial.C h.leadingCoeff * Polynomial.X * (h * u) +
            Polynomial.C ((powRem h b).coeff (h.natDegree - 1)) * h := by rw [hu]
      _ = h * (Polynomial.C h.leadingCoeff * Polynomial.X * u +
            Polynomial.C ((powRem h b).coeff (h.natDegree - 1))) := by ring

/-- Coefficient height bound for `stepRem`:
`|(stepRem h q).coeff j| ≤ 2 * max 1 (maxCoeff1 h) * B` whenever `|q.coeff i| ≤ B` for all `i`. -/
lemma natAbs_coeff_stepRem_le (h q : ℤ[X]) (B : ℕ)
    (hq : ∀ i, (q.coeff i).natAbs ≤ B) (j : ℕ) :
    ((stepRem h q).coeff j).natAbs ≤ 2 * max 1 (maxCoeff1 h) * B := by
  unfold stepRem
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  have hlc : h.leadingCoeff.natAbs ≤ max 1 (maxCoeff1 h) :=
    le_trans (natAbs_coeff_le_maxCoeff1 h h.natDegree) (le_max_right 1 _)
  have hhj : (h.coeff j).natAbs ≤ max 1 (maxCoeff1 h) :=
    le_trans (natAbs_coeff_le_maxCoeff1 h j) (le_max_right 1 _)
  have hq1 : ((Polynomial.X * q).coeff j).natAbs ≤ B := by
    cases j with
    | zero => simp
    | succ j' => rw [Polynomial.coeff_X_mul]; exact hq j'
  have hq2 : (q.coeff (h.natDegree - 1)).natAbs ≤ B := hq (h.natDegree - 1)
  calc
    (h.leadingCoeff * (Polynomial.X * q).coeff j -
        q.coeff (h.natDegree - 1) * h.coeff j).natAbs
      ≤ (h.leadingCoeff * (Polynomial.X * q).coeff j).natAbs +
          (q.coeff (h.natDegree - 1) * h.coeff j).natAbs := Int.natAbs_sub_le _ _
    _ = h.leadingCoeff.natAbs * ((Polynomial.X * q).coeff j).natAbs +
          (q.coeff (h.natDegree - 1)).natAbs * (h.coeff j).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_mul]
    _ ≤ max 1 (maxCoeff1 h) * B + B * max 1 (maxCoeff1 h) :=
        Nat.add_le_add (Nat.mul_le_mul hlc hq1) (Nat.mul_le_mul hq2 hhj)
    _ = 2 * max 1 (maxCoeff1 h) * B := by ring

/-- Coefficient height bound for `powRem h b`:
`|(powRem h b).coeff j| ≤ (2 * max 1 (maxCoeff1 h)) ^ b`. -/
lemma natAbs_coeff_powRem_le (h : ℤ[X]) :
    ∀ b j, ((powRem h b).coeff j).natAbs ≤ (2 * max 1 (maxCoeff1 h)) ^ b
  | 0, j => by
    simp only [powRem, Polynomial.coeff_one, pow_zero]
    split_ifs <;> decide
  | b + 1, j => by
    rw [powRem, pow_succ']
    exact natAbs_coeff_stepRem_le h (powRem h b) ((2 * max 1 (maxCoeff1 h)) ^ b)
      (natAbs_coeff_powRem_le h b) j

/-! ### 2. Single-Section Integer Evaluation Matrix `sectionModMatrix` -/

/-- Scaled pseudo-remainder of the monomial `X^(e 0) * Y^(e 1) * Z^(e 2)` restricted to
`(c, Y, 1)` modulo `h(Y)`:
`monomSectionRem k c h e = C (c ^ e 0 * h.leadingCoeff ^ (k - e 1)) * powRem h (e 1)`. -/
def monomSectionRem (k : ℕ) (c : ℤ) (h : ℤ[X]) (e : Fin 3 →₀ ℕ) : ℤ[X] :=
  Polynomial.C (c ^ e 0 * h.leadingCoeff ^ (k - e 1)) * powRem h (e 1)

lemma coeff_monomSectionRem_eq_zero_of_ge {k : ℕ} {c : ℤ} {h : ℤ[X]}
    (hr : 1 ≤ h.natDegree) (e : Fin 3 →₀ ℕ) {j : ℕ} (hj : h.natDegree ≤ j) :
    (monomSectionRem k c h e).coeff j = 0 := by
  unfold monomSectionRem
  rw [Polynomial.coeff_C_mul, coeff_powRem_eq_zero_of_ge hr (e 1) j hj, mul_zero]

lemma dvd_monomSectionRem_sub {k : ℕ} {c : ℤ} {h : ℤ[X]} {e : Fin 3 →₀ ℕ}
    (he : e ∈ ternMonoms k) :
    h ∣ Polynomial.C (h.leadingCoeff ^ k) * (Polynomial.C (c ^ e 0) * Polynomial.X ^ e 1) -
      monomSectionRem k c h e := by
  have hsum : e 0 + e 1 + e 2 = k := mem_ternMonoms_iff.mp he
  have he1 : e 1 ≤ k := by omega
  rcases dvd_powRem_sub h (e 1) with ⟨u, hu⟩
  refine ⟨Polynomial.C (c ^ e 0 * h.leadingCoeff ^ (k - e 1)) * u, ?_⟩
  unfold monomSectionRem
  have hpow : h.leadingCoeff ^ k = h.leadingCoeff ^ (k - e 1) * h.leadingCoeff ^ e 1 := by
    rw [← pow_add, Nat.sub_add_cancel he1]
  calc
    Polynomial.C (h.leadingCoeff ^ k) * (Polynomial.C (c ^ e 0) * Polynomial.X ^ e 1) -
        Polynomial.C (c ^ e 0 * h.leadingCoeff ^ (k - e 1)) * powRem h (e 1)
      = Polynomial.C (c ^ e 0 * h.leadingCoeff ^ (k - e 1)) *
          (Polynomial.C (h.leadingCoeff ^ e 1) * Polynomial.X ^ e 1 - powRem h (e 1)) := by
        rw [hpow]; simp only [map_mul]; ring
    _ = Polynomial.C (c ^ e 0 * h.leadingCoeff ^ (k - e 1)) * (h * u) := by rw [hu]
    _ = h * (Polynomial.C (c ^ e 0 * h.leadingCoeff ^ (k - e 1)) * u) := by ring

lemma natAbs_coeff_monomSectionRem_le {k : ℕ} {c : ℤ} {h : ℤ[X]} {e : Fin 3 →₀ ℕ}
    (he : e ∈ ternMonoms k) (j : ℕ) :
    ((monomSectionRem k c h e).coeff j).natAbs ≤
      (max 1 c.natAbs) ^ k * (2 * max 1 (maxCoeff1 h)) ^ k := by
  have hsum : e 0 + e 1 + e 2 = k := mem_ternMonoms_iff.mp he
  have he0 : e 0 ≤ k := by omega
  have he1 : e 1 ≤ k := by omega
  unfold monomSectionRem
  rw [Polynomial.coeff_C_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
  have hc_le : c.natAbs ^ e 0 ≤ (max 1 c.natAbs) ^ k :=
    le_trans (Nat.pow_le_pow_left (le_max_right 1 _) _)
      (Nat.pow_le_pow_right (le_max_left 1 _) he0)
  have hlc_le : h.leadingCoeff.natAbs ^ (k - e 1) ≤ (2 * max 1 (maxCoeff1 h)) ^ (k - e 1) := by
    apply Nat.pow_le_pow_left
    have h1 : h.leadingCoeff.natAbs ≤ max 1 (maxCoeff1 h) :=
      le_trans (natAbs_coeff_le_maxCoeff1 h h.natDegree) (le_max_right 1 _)
    omega
  have hrem_le := natAbs_coeff_powRem_le h (e 1) j
  calc
    c.natAbs ^ e 0 * h.leadingCoeff.natAbs ^ (k - e 1) * ((powRem h (e 1)).coeff j).natAbs
      ≤ (max 1 c.natAbs) ^ k * (2 * max 1 (maxCoeff1 h)) ^ (k - e 1) *
          (2 * max 1 (maxCoeff1 h)) ^ e 1 :=
        Nat.mul_le_mul (Nat.mul_le_mul hc_le hlc_le) hrem_le
    _ = (max 1 c.natAbs) ^ k *
          ((2 * max 1 (maxCoeff1 h)) ^ (k - e 1) * (2 * max 1 (maxCoeff1 h)) ^ e 1) := by ring
    _ = (max 1 c.natAbs) ^ k * (2 * max 1 (maxCoeff1 h)) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel he1]

/-- **Vertical-Line Section Integer Evaluation Matrix**:
The `h.natDegree × (ternMonoms k).card` integer matrix whose `(i, j)`-th entry is the `Y^i`
coefficient of `monomSectionRem k c h (ternMonomEquiv k j).1`. -/
def sectionModMatrix (k : ℕ) (c : ℤ) (h : ℤ[X]) :
    Matrix (Fin h.natDegree) (Fin (ternMonoms k).card) ℤ :=
  Matrix.of fun i j => (monomSectionRem k c h (ternMonomEquiv k j).1).coeff i.1

/-- **Explicit Entry Bound for `sectionModMatrix`**:
Every entry satisfies `natAbs ≤ (max 1 c.natAbs) ^ k * (2 * max 1 (maxCoeff1 h)) ^ k`. -/
theorem sectionModMatrix_entry_bound (k : ℕ) (c : ℤ) (h : ℤ[X]) :
    ∀ i j, (sectionModMatrix k c h i j).natAbs ≤
      (max 1 c.natAbs) ^ k * (2 * max 1 (maxCoeff1 h)) ^ k := fun i j =>
  natAbs_coeff_monomSectionRem_le (ternMonomEquiv k j).2 i.1

/-- The polynomial remainder assembled from a homogeneous degree-`k` ternary form `P` modulo `h`:
`sectionRemPoly k c h P = ∑ e ∈ ternMonoms k, C (P.coeff e) * monomSectionRem k c h e`. -/
def sectionRemPoly (k : ℕ) (c : ℤ) (h : ℤ[X]) (P : IntTernPoly) : ℤ[X] :=
  ∑ e ∈ ternMonoms k, Polynomial.C (P.coeff e) * monomSectionRem k c h e

lemma sectionModMatrix_mulVec_apply (k : ℕ) (c : ℤ) (h : ℤ[X]) (P : IntTernPoly)
    (i : Fin h.natDegree) :
    (sectionModMatrix k c h *ᵥ vecOfTernPoly k P) i = (sectionRemPoly k c h P).coeff i.1 := by
  unfold sectionModMatrix sectionRemPoly vecOfTernPoly
  rw [Matrix.mulVec, dotProduct, Polynomial.finsetSum_coeff]
  simp only [Matrix.of_apply, Polynomial.coeff_C_mul]
  rw [Equiv.sum_comp (ternMonomEquiv k)
    (fun x : {e // e ∈ ternMonoms k} => (monomSectionRem k c h x.1).coeff i.1 * P.coeff x.1)]
  rw [Finset.sum_coe_sort (ternMonoms k)
    (fun e => (monomSectionRem k c h e).coeff i.1 * P.coeff e)]
  refine Finset.sum_congr rfl fun e _ => mul_comm _ _

lemma sectionModMatrix_mulVec_eq_zero_iff_rem_zero (k : ℕ) (c : ℤ) {h : ℤ[X]}
    (hr : 1 ≤ h.natDegree) (P : IntTernPoly) :
    sectionModMatrix k c h *ᵥ vecOfTernPoly k P = 0 ↔ sectionRemPoly k c h P = 0 := by
  constructor
  · intro hv
    ext j
    rw [Polynomial.coeff_zero]
    by_cases hj : j < h.natDegree
    · have hi := congrFun hv ⟨j, hj⟩
      rw [sectionModMatrix_mulVec_apply] at hi
      exact hi
    · unfold sectionRemPoly
      rw [Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro e _
      rw [Polynomial.coeff_C_mul, coeff_monomSectionRem_eq_zero_of_ge hr e (by omega), mul_zero]
  · intro h0
    ext i
    rw [sectionModMatrix_mulVec_apply, h0, Polynomial.coeff_zero, Pi.zero_apply]

/-- Restriction of a homogeneous degree-`k` ternary integer form `P` to `(c, Y, 1)` in `ℤ[Y]`. -/
def restrictSectionPoly (c : ℤ) (P : IntTernPoly) : ℤ[X] :=
  MvPolynomial.aeval ![Polynomial.C c, Polynomial.X, 1] P

lemma dvd_restrictSectionPoly_sub_rem {k : ℕ} {c : ℤ} {h : ℤ[X]}
    {P : IntTernPoly} (hP : P.IsHomogeneous k) :
    h ∣ Polynomial.C (h.leadingCoeff ^ k) * restrictSectionPoly c P - sectionRemPoly k c h P := by
  have hsub : P.support ⊆ ternMonoms k := by
    intro e he
    rw [mem_ternMonoms_iff]
    have hw := hP (MvPolynomial.mem_support_iff.mp he)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at hw
    simpa using hw
  have hrest : restrictSectionPoly c P =
      ∑ e ∈ ternMonoms k, Polynomial.C (P.coeff e) * (Polynomial.C (c ^ e 0) * Polynomial.X ^ e 1) := by
    unfold restrictSectionPoly
    conv_lhs => rw [P.as_sum, map_sum]
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow, mul_one,
        Polynomial.algebraMap_eq, ← Polynomial.C_pow]
    · intro e _ hnot
      simp [MvPolynomial.notMem_support_iff.mp hnot]
  rw [hrest, sectionRemPoly, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun e he => ?_
  have hmul : Polynomial.C (h.leadingCoeff ^ k) *
      (Polynomial.C (P.coeff e) * (Polynomial.C (c ^ e 0) * Polynomial.X ^ e 1)) -
      Polynomial.C (P.coeff e) * monomSectionRem k c h e =
      Polynomial.C (P.coeff e) *
        (Polynomial.C (h.leadingCoeff ^ k) * (Polynomial.C (c ^ e 0) * Polynomial.X ^ e 1) -
          monomSectionRem k c h e) := by ring
  rw [hmul]
  exact dvd_mul_of_dvd_right (dvd_monomSectionRem_sub he) _

lemma map_restrictSectionPoly (c : ℤ) (P : IntTernPoly) :
    (restrictSectionPoly c P).map (Int.castRingHom QbarM) =
      MvPolynomial.aeval ![Polynomial.C (c : QbarM), Polynomial.X, 1]
        (P.map (Int.castRingHom QbarM)) := by
  unfold restrictSectionPoly
  let lhs : IntTernPoly →+* Polynomial QbarM :=
    (Polynomial.mapRingHom (Int.castRingHom QbarM)).comp
      (MvPolynomial.aeval ![Polynomial.C c, Polynomial.X, 1]).toRingHom
  let rhs : IntTernPoly →+* Polynomial QbarM :=
    (MvPolynomial.aeval ![Polynomial.C (c : QbarM), Polynomial.X, 1]).toRingHom.comp
      (MvPolynomial.map (Int.castRingHom QbarM))
  change lhs P = rhs P
  have hEq : lhs = rhs := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [lhs, rhs]
    · intro i; fin_cases i <;> simp [lhs, rhs]
  exact RingHom.congr_fun hEq P

/-- **Exact Kernel Characterization of `sectionModMatrix`**:
For `h : ℤ[X]` with `1 ≤ h.natDegree` and homogeneous degree-`k` form `P : IntTernPoly`,
`sectionModMatrix k c h *ᵥ vecOfTernPoly k P = 0` iff `h.map (ℤ → ℚ̄)` divides `P(c, Y, 1)` in
`ℚ̄[Y]`. -/
theorem sectionModMatrix_mulVec_eq_zero_iff {k : ℕ} {c : ℤ} {h : ℤ[X]}
    (hr : 1 ≤ h.natDegree) {P : IntTernPoly} (hP : P.IsHomogeneous k) :
    sectionModMatrix k c h *ᵥ vecOfTernPoly k P = 0 ↔
      h.map (Int.castRingHom QbarM) ∣
        MvPolynomial.aeval ![Polynomial.C (c : QbarM), Polynomial.X, 1]
          (P.map (Int.castRingHom QbarM)) := by
  have hne : h ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hr; omega
  have hlc_ne : (h.leadingCoeff : QbarM) ≠ 0 := by
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hne
  have hlc_pow_ne : ((h.leadingCoeff ^ k : ℤ) : QbarM) ≠ 0 := by
    push_cast; exact pow_ne_zero k hlc_ne
  rw [sectionModMatrix_mulVec_eq_zero_iff_rem_zero k c hr P, ← map_restrictSectionPoly]
  have hdvd_z := dvd_restrictSectionPoly_sub_rem (c := c) (h := h) hP
  have hdvd_q : h.map (Int.castRingHom QbarM) ∣
      Polynomial.C ((h.leadingCoeff ^ k : ℤ) : QbarM) *
        (restrictSectionPoly c P).map (Int.castRingHom QbarM) -
      (sectionRemPoly k c h P).map (Int.castRingHom QbarM) := by
    rcases hdvd_z with ⟨u, hu⟩
    refine ⟨u.map (Int.castRingHom QbarM), ?_⟩
    have hm := congrArg (Polynomial.map (Int.castRingHom QbarM)) hu
    simpa only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom] using hm
  constructor
  · intro hrem0
    rw [hrem0, Polynomial.map_zero, sub_zero] at hdvd_q
    rcases hdvd_q with ⟨q, hq⟩
    refine ⟨Polynomial.C (((h.leadingCoeff ^ k : ℤ) : QbarM)⁻¹) * q, ?_⟩
    have hmul := congrArg (Polynomial.C (((h.leadingCoeff ^ k : ℤ) : QbarM)⁻¹) * ·) hq
    simp only [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hlc_pow_ne, map_one, one_mul] at hmul
    rw [hmul]; ring
  · intro hdvd_rest
    have hdvd_rem : h.map (Int.castRingHom QbarM) ∣
        (sectionRemPoly k c h P).map (Int.castRingHom QbarM) := by
      have h1 : h.map (Int.castRingHom QbarM) ∣
          Polynomial.C ((h.leadingCoeff ^ k : ℤ) : QbarM) *
            (restrictSectionPoly c P).map (Int.castRingHom QbarM) :=
        dvd_mul_of_dvd_right hdvd_rest _
      have h2 := dvd_sub h1 hdvd_q
      simpa only [sub_sub_cancel] using h2
    have hdeg_h : (h.map (Int.castRingHom QbarM)).natDegree = h.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom QbarM) from Int.cast_injective) h
    have hrem_zero_q : (sectionRemPoly k c h P).map (Int.castRingHom QbarM) = 0 := by
      by_contra hrem_ne
      have hle := Polynomial.natDegree_le_of_dvd hdvd_rem hrem_ne
      rw [hdeg_h] at hle
      have hlc_rem : ((sectionRemPoly k c h P).map (Int.castRingHom QbarM)).coeff
          ((sectionRemPoly k c h P).map (Int.castRingHom QbarM)).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr hrem_ne
      rw [Polynomial.coeff_map] at hlc_rem
      set N_deg := ((sectionRemPoly k c h P).map (Int.castRingHom QbarM)).natDegree
      have h0 : (sectionRemPoly k c h P).coeff N_deg = 0 := by
        unfold sectionRemPoly
        rw [Polynomial.finsetSum_coeff]
        apply Finset.sum_eq_zero
        intro e _
        rw [Polynomial.coeff_C_mul, coeff_monomSectionRem_eq_zero_of_ge hr e hle, mul_zero]
      exact hlc_rem (by rw [h0, map_zero])
    exact Polynomial.map_injective (Int.castRingHom QbarM) Int.cast_injective
      (by rw [hrem_zero_q, Polynomial.map_zero])

/-- **Root Vanishing Corollary**: if `sectionModMatrix k c h *ᵥ vecOfTernPoly k P = 0` and
`β ∈ ℚ̄` is a root of `h`, then `P(c, β, 1) = 0`. -/
theorem sectionModMatrix_eval_eq_zero_of_root {k : ℕ} {c : ℤ} {h : ℤ[X]}
    (hr : 1 ≤ h.natDegree) {P : IntTernPoly} (hP : P.IsHomogeneous k)
    (hker : sectionModMatrix k c h *ᵥ vecOfTernPoly k P = 0)
    {β : QbarM} (hβ : Polynomial.aeval β h = 0) :
    MvPolynomial.eval ![(c : QbarM), β, 1] (P.map (Int.castRingHom QbarM)) = 0 := by
  have hdvd := (sectionModMatrix_mulVec_eq_zero_iff hr hP).mp hker
  rcases hdvd with ⟨q, hq⟩
  have hβ' : (h.map (Int.castRingHom QbarM)).eval β = 0 := by
    have halg : algebraMap ℤ QbarM = Int.castRingHom QbarM := by ext; simp
    rw [Polynomial.aeval_def, halg, Polynomial.eval₂_eq_eval_map] at hβ
    exact hβ
  have hev := congrArg (Polynomial.eval β) hq
  rw [Polynomial.eval_mul, hβ', zero_mul] at hev
  have hcomp : (Polynomial.evalRingHom β).comp
      (MvPolynomial.aeval ![Polynomial.C (c : QbarM), Polynomial.X, 1]).toRingHom =
      MvPolynomial.eval ![(c : QbarM), β, 1] := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro i; fin_cases i <;> simp
  rw [← RingHom.congr_fun hcomp (P.map (Int.castRingHom QbarM))]
  exact hev

/-- **Pullback Divisibility Corollary**: if `sectionModMatrix k c h *ᵥ vecOfTernPoly k P = 0` and
`r₀ ∈ ℚ̄` maps via `(A, B, C)` to `(c, β)` where `h(β) = 0`, then
`(X - C r₀) ∣ P(A, B, C)`. -/
theorem sectionModMatrix_dvd_pullback {k : ℕ} {c : ℤ} {h : ℤ[X]}
    (hr : 1 ≤ h.natDegree) {P : IntTernPoly} (hP : P.IsHomogeneous k)
    (hker : sectionModMatrix k c h *ᵥ vecOfTernPoly k P = 0)
    {A B C : Polynomial QbarM} {r₀ β : QbarM}
    (hCr : C.eval r₀ ≠ 0)
    (hα : A.eval r₀ / C.eval r₀ = (c : QbarM))
    (hβ_eq : B.eval r₀ / C.eval r₀ = β)
    (hβ_root : Polynomial.aeval β h = 0) :
    Polynomial.X - Polynomial.C r₀ ∣
      MvPolynomial.aeval ![A, B, C] (P.map (Int.castRingHom QbarM)) := by
  apply X_sub_C_dvd_aeval_of_affine_eval_eq_zero P hP A B C r₀ hCr
  rw [hα, hβ_eq]
  exact sectionModMatrix_eval_eq_zero_of_root hr hP hker hβ_root

/-! ### 3. Stacking `q` Vertical-Line Sections into a Single Integer Matrix -/

/-- Stack `q` vertical-line section matrices `sectionModMatrix k (cs t) (hs t)`, each of common
degree `r` (`∀ t, (hs t).natDegree = r`), into a single `(q * r) × (ternMonoms k).card` integer
matrix. -/
def multiSectionModMatrix (k q r : ℕ) (cs : Fin q → ℤ) (hs : Fin q → ℤ[X])
    (hdeg : ∀ t : Fin q, (hs t).natDegree = r) :
    Matrix (Fin (q * r)) (Fin (ternMonoms k).card) ℤ :=
  Matrix.of fun idx j =>
    let p := finProdFinEquiv.symm idx
    sectionModMatrix k (cs p.1) (hs p.1) ⟨p.2.1, by rw [hdeg p.1]; exact p.2.2⟩ j

/-- Uniform entry bound for `multiSectionModMatrix`. -/
theorem multiSectionModMatrix_entry_bound (k q r C_max H_max : ℕ)
    (cs : Fin q → ℤ) (hs : Fin q → ℤ[X])
    (hdeg : ∀ t : Fin q, (hs t).natDegree = r)
    (hcs : ∀ t : Fin q, (cs t).natAbs ≤ C_max)
    (hhs : ∀ t : Fin q, maxCoeff1 (hs t) ≤ H_max) :
    ∀ idx j, (multiSectionModMatrix k q r cs hs hdeg idx j).natAbs ≤
      (max 1 C_max) ^ k * (2 * max 1 H_max) ^ k := by
  intro idx j
  unfold multiSectionModMatrix
  simp only [Matrix.of_apply]
  set p := finProdFinEquiv.symm idx
  have h1 := sectionModMatrix_entry_bound k (cs p.1) (hs p.1)
    ⟨p.2.1, by rw [hdeg p.1]; exact p.2.2⟩ j
  have hc : max 1 (cs p.1).natAbs ≤ max 1 C_max := max_le_max_left 1 (hcs p.1)
  have hh : 2 * max 1 (maxCoeff1 (hs p.1)) ≤ 2 * max 1 H_max :=
    Nat.mul_le_mul_left 2 (max_le_max_left 1 (hhs p.1))
  exact le_trans h1 (Nat.mul_le_mul (Nat.pow_le_pow_left hc k) (Nat.pow_le_pow_left hh k))

/-- If `multiSectionModMatrix` annihilates `vecOfTernPoly k P`, then every constituent section
matrix `sectionModMatrix k (cs t) (hs t)` annihilates `vecOfTernPoly k P`. -/
theorem sectionModMatrix_mulVec_eq_zero_of_multi {k q r : ℕ}
    {cs : Fin q → ℤ} {hs : Fin q → ℤ[X]}
    (hdeg : ∀ t : Fin q, (hs t).natDegree = r)
    {P : IntTernPoly}
    (hker : multiSectionModMatrix k q r cs hs hdeg *ᵥ vecOfTernPoly k P = 0)
    (t : Fin q) :
    sectionModMatrix k (cs t) (hs t) *ᵥ vecOfTernPoly k P = 0 := by
  ext i
  have hi_lt : i.1 < r := by rw [← hdeg t]; exact i.2
  have hidx := congrFun hker (finProdFinEquiv (t, ⟨i.1, hi_lt⟩))
  simp only [multiSectionModMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Pi.zero_apply] at hidx ⊢
  rw [← hidx]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have hsymm : finProdFinEquiv.symm (finProdFinEquiv (t, ⟨i.1, hi_lt⟩)) = (t, ⟨i.1, hi_lt⟩) :=
    Equiv.symm_apply_apply _ _
  have h1 : (finProdFinEquiv.symm (finProdFinEquiv (t, ⟨i.1, hi_lt⟩))).1 = t :=
    congrArg Prod.fst hsymm
  have h2 : (finProdFinEquiv.symm (finProdFinEquiv (t, ⟨i.1, hi_lt⟩))).2.1 = i.1 :=
    congrArg (fun p => p.2.1) hsymm
  simp only [sectionModMatrix, Matrix.of_apply, h1, h2]

/-- Bit-size bound for `(max 1 C_max) ^ k * (2 * max 1 H_max) ^ k` in polynomial form. -/
theorem size_sectionModMatrix_bound_le (k C_max H_max : ℕ) :
    ((max 1 C_max) ^ k * (2 * max 1 H_max) ^ k).size ≤
      k * (C_max.size + H_max.size + 4) + 2 := by
  have h1 := nat_size_mul_le ((max 1 C_max) ^ k) ((2 * max 1 H_max) ^ k)
  have h2 := nat_size_pow_le (max 1 C_max) k
  have h3 := nat_size_pow_le (2 * max 1 H_max) k
  have hC : (max 1 C_max).size ≤ C_max.size + 1 := by
    rcases le_total 1 C_max with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; norm_num
  have hH3 : (2 * max 1 H_max).size ≤ H_max.size + 3 := by
    have hmul := nat_size_mul_le 2 (max 1 H_max)
    have h2sz : (2 : ℕ).size = 2 := by decide
    have hmaxH : (max 1 H_max).size ≤ H_max.size + 1 := by
      rcases le_total 1 H_max with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; norm_num
    omega
  have hmulC : k * (max 1 C_max).size ≤ k * (C_max.size + 1) := Nat.mul_le_mul_left k hC
  have hmulH : k * (2 * max 1 H_max).size ≤ k * (H_max.size + 3) := Nat.mul_le_mul_left k hH3
  calc
    ((max 1 C_max) ^ k * (2 * max 1 H_max) ^ k).size
      ≤ ((max 1 C_max) ^ k).size + ((2 * max 1 H_max) ^ k).size := h1
    _ ≤ (k * (max 1 C_max).size + 1) + (k * (2 * max 1 H_max).size + 1) := Nat.add_le_add h2 h3
    _ ≤ (k * (C_max.size + 1) + 1) + (k * (H_max.size + 3) + 1) :=
        Nat.add_le_add (Nat.add_le_add_right hmulC 1) (Nat.add_le_add_right hmulH 1)
    _ = k * (C_max.size + H_max.size + 4) + 2 := by ring

end Smale5
