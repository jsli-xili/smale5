/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Local.LocalPrefixSingular

/-! # Integral Hensel factorization

Coprime factors in the residue field lift through finite powers of the series parameter.
The resulting factorization separates clusters of roots.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Polynomial

namespace Smale5

/-- `RingHom` commutes with `Polynomial.resultant` for fixed degree bounds `m, n`. -/
private lemma map_resultant_hom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p q : R[X]) (m n : ℕ) :
    f (Polynomial.resultant p q m n) = Polynomial.resultant (p.map f) (q.map f) m n := by
  rw [Polynomial.resultant, Polynomial.resultant, RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply]
  simp only [Polynomial.sylvester, Matrix.of_apply]
  refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
  · simp only [Fin.addCases_left, apply_ite f, map_zero, Polynomial.coeff_map]
  · simp only [Fin.addCases_right, apply_ite f, map_zero, Polynomial.coeff_map]

section LocalHenselFactor

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

/-! ### 1. Univariate `O_v`-Integral Lift and Bézout Solver -/

/-- Lift a univariate polynomial over `K` with `v`-integral coefficients to `v.integer[X]`. -/
private def liftUniToValInt (p : Polynomial K) (hp : ∀ j, v (p.coeff j) ≤ 1) :
    Polynomial v.integer :=
  ∑ j ∈ Finset.range (p.natDegree + 1),
    Polynomial.monomial j ⟨p.coeff j, hp j⟩

private lemma map_liftUniToValInt (p : Polynomial K) (hp : ∀ j, v (p.coeff j) ≤ 1) :
    (liftUniToValInt v p hp).map v.integer.subtype = p := by
  ext j
  rw [Polynomial.coeff_map]
  simp only [liftUniToValInt, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hj : j ≤ p.natDegree
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  · rw [Finset.sum_eq_zero]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j)]
    · intro i hi
      have hi_lt : i < p.natDegree + 1 := Finset.mem_range.mp hi
      simp [show i ≠ j by omega]

private lemma natDegree_liftUniToValInt (p : Polynomial K) (hp : ∀ j, v (p.coeff j) ≤ 1) :
    (liftUniToValInt v p hp).natDegree = p.natDegree := by
  have h := Polynomial.natDegree_map_eq_of_injective (show Function.Injective v.integer.subtype from Subtype.val_injective) (liftUniToValInt v p hp)
  rw [map_liftUniToValInt] at h
  exact h.symm

private lemma monic_liftUniToValInt {p : Polynomial K} (hmon : p.Monic)
    (hp : ∀ j, v (p.coeff j) ≤ 1) : (liftUniToValInt v p hp).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_liftUniToValInt]
  apply Subtype.val_injective
  change v.integer.subtype ((liftUniToValInt v p hp).coeff p.natDegree) = 1
  rw [← Polynomial.coeff_map (f := v.integer.subtype), map_liftUniToValInt]
  exact hmon.leadingCoeff

/-- **`v`-Integral Univariate Bézout Identity**:
If `F₀, H₀ ∈ O_v[Y]` have `F₀.natDegree ≤ m`, `H₀.natDegree ≤ n` (`1 ≤ m`, `1 ≤ n`), and
`v (F₀.resultant H₀ m n) = 1`, then there exist `A, B ∈ O_v[Y]` with `A.natDegree < n`,
`B.natDegree < m`, and `A * F₀ + B * H₀ = 1`. -/
theorem univariate_bezout_of_val_resultant_eq_one {F₀ H₀ : Polynomial K} {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hFd : F₀.natDegree ≤ m) (hHd : H₀.natDegree ≤ n)
    (hFv : ∀ j, v (F₀.coeff j) ≤ 1) (hHv : ∀ j, v (H₀.coeff j) ≤ 1)
    (hres : v (F₀.resultant H₀ m n) = 1) :
    ∃ A B : Polynomial K,
      A.natDegree < n ∧
      B.natDegree < m ∧
      (∀ j, v (A.coeff j) ≤ 1) ∧
      (∀ j, v (B.coeff j) ≤ 1) ∧
      A * F₀ + B * H₀ = 1 := by
  let F_int := liftUniToValInt v F₀ hFv
  let H_int := liftUniToValInt v H₀ hHv
  have hFi_deg : F_int.natDegree ≤ m := by rw [natDegree_liftUniToValInt]; exact hFd
  have hHi_deg : H_int.natDegree ≤ n := by rw [natDegree_liftUniToValInt]; exact hHd
  obtain ⟨U_int, V_int, hU_deg, hV_deg, hbez_int⟩ :=
    sylvester_bezout_identity (by omega : 1 ≤ m + n) hFi_deg hHi_deg
  let r : K := F₀.resultant H₀ m n
  have hr_ne : r ≠ 0 := by
    intro h0
    have : v r = 0 := by rw [h0, map_zero]
    rw [hres] at this
    exact one_ne_zero this
  have hres_map : (v.integer.subtype) (F_int.resultant H_int m n) = r := by
    change v.integer.subtype (F_int.resultant H_int m n) = F₀.resultant H₀ m n
    rw [map_resultant_hom v.integer.subtype F_int H_int m n,
      map_liftUniToValInt, map_liftUniToValInt]
  let U : Polynomial K := U_int.map v.integer.subtype
  let V : Polynomial K := V_int.map v.integer.subtype
  have hbez_K : U * F₀ + V * H₀ = Polynomial.C r := by
    have h := congrArg (Polynomial.map v.integer.subtype) hbez_int
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      map_liftUniToValInt, map_liftUniToValInt, hres_map] at h
    exact h
  let A : Polynomial K := Polynomial.C r⁻¹ * U
  let B : Polynomial K := Polynomial.C r⁻¹ * V
  have hr_inv_val : v r⁻¹ = 1 := by rw [map_inv₀, hres, inv_one]
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_⟩
  · have hU_lt : U.natDegree < n := by
      have h1 : U.natDegree = U_int.natDegree :=
        Polynomial.natDegree_map_eq_of_injective (show Function.Injective v.integer.subtype from Subtype.val_injective) U_int
      omega
    exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le r⁻¹ U) hU_lt
  · have hV_lt : V.natDegree < m := by
      have h1 : V.natDegree = V_int.natDegree :=
        Polynomial.natDegree_map_eq_of_injective (show Function.Injective v.integer.subtype from Subtype.val_injective) V_int
      omega
    exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le r⁻¹ V) hV_lt
  · intro j
    rw [Polynomial.coeff_C_mul, map_mul, hr_inv_val, one_mul, Polynomial.coeff_map]
    exact (U_int.coeff j).2
  · intro j
    rw [Polynomial.coeff_C_mul, map_mul, hr_inv_val, one_mul, Polynomial.coeff_map]
    exact (V_int.coeff j).2
  · calc A * F₀ + B * H₀
        = Polynomial.C r⁻¹ * (U * F₀ + V * H₀) := by simp only [A, B]; ring
      _ = Polynomial.C r⁻¹ * Polynomial.C r := by rw [hbez_K]
      _ = Polynomial.C (r⁻¹ * r) := by rw [← map_mul]
      _ = 1 := by rw [inv_mul_cancel₀ hr_ne, map_one]

/-- **`v`-Integral Degree-Bounded Bézout Solver**:
For monic `F₀, H₀ ∈ O_v[Y]` of degrees `m, n ≥ 1` with `v (F₀.resultant H₀ m n) = 1`,
every `R ∈ O_v[Y]` with `R.natDegree < m + n` admits `P, Q ∈ O_v[Y]` with
`P.natDegree < m`, `Q.natDegree < n`, and `P * H₀ + Q * F₀ = R`. -/
theorem univariate_bezout_solve {F₀ H₀ R : Polynomial K} {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hFm : F₀.Monic) (hHm : H₀.Monic)
    (hFd : F₀.natDegree = m) (hHd : H₀.natDegree = n)
    (hFv : ∀ j, v (F₀.coeff j) ≤ 1) (hHv : ∀ j, v (H₀.coeff j) ≤ 1)
    (hres : v (F₀.resultant H₀ m n) = 1)
    (hRd : R.natDegree < m + n) (hRv : ∀ j, v (R.coeff j) ≤ 1) :
    ∃ P Q : Polynomial K,
      P.natDegree < m ∧
      Q.natDegree < n ∧
      (∀ j, v (P.coeff j) ≤ 1) ∧
      (∀ j, v (Q.coeff j) ≤ 1) ∧
      P * H₀ + Q * F₀ = R := by
  obtain ⟨A, B, _, _, hAv, hBv, hbez⟩ :=
    univariate_bezout_of_val_resultant_eq_one v hm hn (le_of_eq hFd) (le_of_eq hHd) hFv hHv hres
  let F_int := liftUniToValInt v F₀ hFv
  let H_int := liftUniToValInt v H₀ hHv
  let R_int := liftUniToValInt v R hRv
  let A_int := liftUniToValInt v A hAv
  let B_int := liftUniToValInt v B hBv
  have hF_int_mon : F_int.Monic := monic_liftUniToValInt v hFm hFv
  let Qdiv_int : Polynomial v.integer := (R_int * B_int) /ₘ F_int
  let P_int : Polynomial v.integer := (R_int * B_int) %ₘ F_int
  let Q_int : Polynomial v.integer := R_int * A_int + Qdiv_int * H_int
  let P : Polynomial K := P_int.map v.integer.subtype
  let Q : Polynomial K := Q_int.map v.integer.subtype
  have hdiv_int : P_int + F_int * Qdiv_int = R_int * B_int :=
    Polynomial.modByMonic_add_div (R_int * B_int) F_int
  have hdiv_K : P + F₀ * Qdiv_int.map v.integer.subtype = R * B := by
    have h := congrArg (Polynomial.map v.integer.subtype) hdiv_int
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      map_liftUniToValInt, map_liftUniToValInt, map_liftUniToValInt] at h
    exact h
  have hQ_K : Q = R * A + Qdiv_int.map v.integer.subtype * H₀ := by
    simp only [Q, Q_int, Polynomial.map_add, Polynomial.map_mul]
    rw [map_liftUniToValInt, map_liftUniToValInt, map_liftUniToValInt]
  have hP_eq : P = R * B - F₀ * Qdiv_int.map v.integer.subtype := eq_sub_of_add_eq hdiv_K
  have heq : P * H₀ + Q * F₀ = R := by
    rw [hP_eq, hQ_K]
    calc (R * B - F₀ * Qdiv_int.map v.integer.subtype) * H₀ +
          (R * A + Qdiv_int.map v.integer.subtype * H₀) * F₀
        = R * (A * F₀ + B * H₀) := by ring
      _ = R * 1 := by rw [hbez]
      _ = R := mul_one R
  have hP_lt : P.natDegree < m := by
    rcases eq_or_ne P 0 with hP0 | hPne
    · rw [hP0, Polynomial.natDegree_zero]; omega
    · have hPi_ne : P_int ≠ 0 := by
        intro h0; apply hPne; simp [P, h0]
      have hdeg_lt := Polynomial.degree_modByMonic_lt (R_int * B_int) hF_int_mon
      change P_int.degree < F_int.degree at hdeg_lt
      rw [Polynomial.degree_eq_natDegree hPi_ne,
        Polynomial.degree_eq_natDegree hF_int_mon.ne_zero,
        natDegree_liftUniToValInt, hFd] at hdeg_lt
      have hP_deg : P.natDegree = P_int.natDegree :=
        Polynomial.natDegree_map_eq_of_injective (show Function.Injective v.integer.subtype from Subtype.val_injective) P_int
      rw [hP_deg]
      exact_mod_cast hdeg_lt
  have hQ_lt : Q.natDegree < n := by
    rcases eq_or_ne Q 0 with hQ0 | hQne
    · rw [hQ0, Polynomial.natDegree_zero]; omega
    · have hQF_eq : Q * F₀ = R - P * H₀ := eq_sub_of_add_eq' heq
      have hQF_deg : (Q * F₀).natDegree = Q.natDegree + m := by
        rw [Polynomial.natDegree_mul hQne hFm.ne_zero, hFd]
      have hPH_lt : (P * H₀).natDegree < m + n := by
        rcases eq_or_ne P 0 with hP0 | hPne
        · rw [hP0, zero_mul, Polynomial.natDegree_zero]; omega
        · rw [Polynomial.natDegree_mul hPne hHm.ne_zero, hHd]; omega
      have hsub_lt : (R - P * H₀).natDegree < m + n :=
        lt_of_le_of_lt (Polynomial.natDegree_sub_le R (P * H₀)) (max_lt hRd hPH_lt)
      rw [← hQF_eq, hQF_deg] at hsub_lt
      omega
  refine ⟨P, Q, hP_lt, hQ_lt, ?_, ?_, heq⟩
  · intro j; rw [Polynomial.coeff_map]; exact (P_int.coeff j).2
  · intro j; rw [Polynomial.coeff_map]; exact (Q_int.coeff j).2

/-! ### 2. `O_v`-Integral Mod-`T^M` Hensel Factorization -/

/-- Helper: `T = 0` specialization of a bivariate polynomial `G : K[T][Y]` equals
`G.map (Polynomial.evalRingHom 0)`. -/
private lemma coeff_map_evalRingHom_zero (G : Polynomial (Polynomial K)) (j : ℕ) :
    (G.map (Polynomial.evalRingHom 0)).coeff j = (G.coeff j).coeff 0 := by
  rw [Polynomial.coeff_map]
  exact Polynomial.coeff_zero_eq_eval_zero (G.coeff j) |>.symm

/-- **`O_v`-Integral Mod-`T^M` Hensel Factorization**:
Let `G ∈ O_v[T][Y]` be monic of `Y`-degree `m + n` (`1 ≤ m`, `1 ≤ n`). If its `T = 0`
specialization splits as `G(0, Y) = F₀ * H₀` with monic `F₀, H₀ ∈ O_v[Y]` of degrees `m, n`
and `v (F₀.resultant H₀ m n) = 1`, then for every `M ≥ 1` there exist monic `F, H ∈ O_v[T][Y]`
of degrees `m, n` lifting `F₀, H₀` such that `X^M ∣ G.coeff j - (F * H).coeff j` for all `j`. -/
theorem hensel_lift_mod_X_pow {G : Polynomial (Polynomial K)} {F₀ H₀ : Polynomial K}
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hGmon : G.Monic) (hGdeg : G.natDegree = m + n)
    (hGv : ∀ j k, v ((G.coeff j).coeff k) ≤ 1)
    (hF₀m : F₀.Monic) (hH₀m : H₀.Monic)
    (hF₀d : F₀.natDegree = m) (hH₀d : H₀.natDegree = n)
    (hF₀v : ∀ j, v (F₀.coeff j) ≤ 1) (hH₀v : ∀ j, v (H₀.coeff j) ≤ 1)
    (hsplit : G.map (Polynomial.evalRingHom 0) = F₀ * H₀)
    (hres : v (F₀.resultant H₀ m n) = 1) :
    ∀ M ≥ 1, ∃ F H : Polynomial (Polynomial K),
      F.Monic ∧ F.natDegree = m ∧
      H.Monic ∧ H.natDegree = n ∧
      (∀ j k, v ((F.coeff j).coeff k) ≤ 1) ∧
      (∀ j k, v ((H.coeff j).coeff k) ≤ 1) ∧
      F.map (Polynomial.evalRingHom 0) = F₀ ∧
      H.map (Polynomial.evalRingHom 0) = H₀ ∧
      ∀ j, (Polynomial.X : Polynomial K) ^ M ∣ G.coeff j - (F * H).coeff j := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base =>
    let F : Polynomial (Polynomial K) := F₀.map Polynomial.C
    let H : Polynomial (Polynomial K) := H₀.map Polynomial.C
    have hF_mon : F.Monic := hF₀m.map Polynomial.C
    have hH_mon : H.Monic := hH₀m.map Polynomial.C
    have hF_deg : F.natDegree = m := by
      rw [Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective, hF₀d]
    have hH_deg : H.natDegree = n := by
      rw [Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective, hH₀d]
    have hF_val : ∀ j k, v ((F.coeff j).coeff k) ≤ 1 := by
      intro j k
      rw [Polynomial.coeff_map, Polynomial.coeff_C]
      split_ifs
      · exact hF₀v j
      · rw [map_zero]; exact zero_le
    have hH_val : ∀ j k, v ((H.coeff j).coeff k) ≤ 1 := by
      intro j k
      rw [Polynomial.coeff_map, Polynomial.coeff_C]
      split_ifs
      · exact hH₀v j
      · rw [map_zero]; exact zero_le
    have hF_0 : F.map (Polynomial.evalRingHom 0) = F₀ := by
      ext j
      rw [coeff_map_evalRingHom_zero, Polynomial.coeff_map, Polynomial.coeff_C_zero]
    have hH_0 : H.map (Polynomial.evalRingHom 0) = H₀ := by
      ext j
      rw [coeff_map_evalRingHom_zero, Polynomial.coeff_map, Polynomial.coeff_C_zero]
    refine ⟨F, H, hF_mon, hF_deg, hH_mon, hH_deg, hF_val, hH_val, hF_0, hH_0, ?_⟩
    intro j
    rw [pow_one, Polynomial.X_dvd_iff, Polynomial.coeff_sub]
    have h0 := congrArg (fun p : Polynomial K => p.coeff j) hsplit
    rw [coeff_map_evalRingHom_zero] at h0
    have hFH0 : ((F * H).coeff j).coeff 0 = (F₀ * H₀).coeff j := by
      rw [← coeff_map_evalRingHom_zero, Polynomial.map_mul, hF_0, hH_0]
    rw [h0, hFH0, sub_self]
  | succ M hM ih =>
    obtain ⟨F, H, hFm, hFd, hHm, hHd, hFv, hHv, hF0, hH0, hcongr⟩ := ih
    -- Extract the `T^M` remainder `R_poly(Y) = coeff_M(G - F * H)`.
    let R_poly : Polynomial K :=
      ∑ j ∈ Finset.range (m + n), Polynomial.monomial j (((G - F * H).coeff j).coeff M)
    have hR_coeff : ∀ j, R_poly.coeff j =
        if j < m + n then ((G - F * H).coeff j).coeff M else 0 := by
      intro j
      simp only [R_poly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      split_ifs with hj
      · rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hi; simp [hi]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hj))
      · rw [Finset.sum_eq_zero]
        intro i hi
        have hi_lt : i < m + n := Finset.mem_range.mp hi
        simp [show i ≠ j by omega]
    have hR_all : ∀ j, R_poly.coeff j = ((G - F * H).coeff j).coeff M := by
      intro j
      rw [hR_coeff]
      split_ifs with hj
      · rfl
      · have hFH_mon : (F * H).Monic := hFm.mul hHm
        have hFH_deg : (F * H).natDegree = m + n := by
          rw [hFm.natDegree_mul hHm, hFd, hHd]
        by_cases hjeq : j = m + n
        · subst hjeq
          rw [Polynomial.coeff_sub]
          have hG_lc : G.coeff (m + n) = 1 := by rw [← hGdeg]; exact hGmon.leadingCoeff
          have hFH_lc : (F * H).coeff (m + n) = 1 := by rw [← hFH_deg]; exact hFH_mon.leadingCoeff
          rw [hG_lc, hFH_lc, sub_self, Polynomial.coeff_zero]
        · have hjgt : m + n < j := by omega
          rw [Polynomial.coeff_sub,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < j),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (F * H).natDegree < j),
            sub_self, Polynomial.coeff_zero]
    have hR_deg : R_poly.natDegree < m + n := by
      rcases eq_or_ne R_poly 0 with hR0 | hRne
      · rw [hR0, Polynomial.natDegree_zero]; omega
      · by_contra hge
        have hnz := Polynomial.leadingCoeff_ne_zero.mpr hRne
        rw [Polynomial.leadingCoeff, hR_coeff, ite_eq_right (by omega : ¬ R_poly.natDegree < m + n)] at hnz
        exact hnz rfl
    have hFHv : ∀ j k, v (((F * H).coeff j).coeff k) ≤ 1 := by
      intro j k
      rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
      refine val_finset_sum_le v _ _ fun x _ => ?_
      exact val_poly_mul_le_one v (hFv x.1) (hHv x.2) k
    have hRv : ∀ j, v (R_poly.coeff j) ≤ 1 := by
      intro j
      rw [hR_all, Polynomial.coeff_sub, Polynomial.coeff_sub]
      exact le_trans (v.map_sub _ _) (max_le (hGv j M) (hFHv j M))
    obtain ⟨P, Q, hP_lt, hQ_lt, hPv, hQv, hPQ_eq⟩ :=
      univariate_bezout_solve v hm hn hF₀m hH₀m hF₀d hH₀d hF₀v hH₀v hres hR_deg hRv
    let dF : Polynomial (Polynomial K) :=
      Polynomial.C ((Polynomial.X : Polynomial K) ^ M) * P.map Polynomial.C
    let dH : Polynomial (Polynomial K) :=
      Polynomial.C ((Polynomial.X : Polynomial K) ^ M) * Q.map Polynomial.C
    let F' : Polynomial (Polynomial K) := F + dF
    let H' : Polynomial (Polynomial K) := H + dH
    have hdF_coeff : ∀ j, dF.coeff j = Polynomial.C (P.coeff j) * (Polynomial.X : Polynomial K) ^ M := by
      intro j
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, mul_comm]
    have hdH_coeff : ∀ j, dH.coeff j = Polynomial.C (Q.coeff j) * (Polynomial.X : Polynomial K) ^ M := by
      intro j
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, mul_comm]
    have hdF_deg_lt : dF.degree < F.degree := by
      rcases eq_or_ne dF 0 with h0 | hne
      · rw [h0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hFm.ne_zero]
        exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hFm.ne_zero, hFd]
        have hlt : dF.natDegree < m := by
          have h1 : dF.natDegree ≤ (P.map Polynomial.C).natDegree :=
            Polynomial.natDegree_C_mul_le _ _
          have h2 : (P.map Polynomial.C).natDegree = P.natDegree :=
            Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective P
          omega
        exact_mod_cast hlt
    have hdH_deg_lt : dH.degree < H.degree := by
      rcases eq_or_ne dH 0 with h0 | hne
      · rw [h0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hHm.ne_zero]
        exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hHm.ne_zero, hHd]
        have hlt : dH.natDegree < n := by
          have h1 : dH.natDegree ≤ (Q.map Polynomial.C).natDegree :=
            Polynomial.natDegree_C_mul_le _ _
          have h2 : (Q.map Polynomial.C).natDegree = Q.natDegree :=
            Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective Q
          omega
        exact_mod_cast hlt
    have hF'm : F'.Monic := hFm.add_of_left hdF_deg_lt
    have hH'm : H'.Monic := hHm.add_of_left hdH_deg_lt
    have hF'd : F'.natDegree = m := by
      rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdF_deg_lt, hFd]
    have hH'd : H'.natDegree = n := by
      rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdH_deg_lt, hHd]
    have hF'v : ∀ j k, v ((F'.coeff j).coeff k) ≤ 1 := by
      intro j k
      rw [Polynomial.coeff_add, Polynomial.coeff_add, hdF_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      refine le_trans (v.map_add _ _) (max_le (hFv j k) ?_)
      split_ifs
      · rw [mul_one]; exact hPv j
      · rw [mul_zero, map_zero]; exact zero_le
    have hH'v : ∀ j k, v ((H'.coeff j).coeff k) ≤ 1 := by
      intro j k
      rw [Polynomial.coeff_add, Polynomial.coeff_add, hdH_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      refine le_trans (v.map_add _ _) (max_le (hHv j k) ?_)
      split_ifs
      · rw [mul_one]; exact hQv j
      · rw [mul_zero, map_zero]; exact zero_le
    have hF'0 : F'.map (Polynomial.evalRingHom 0) = F₀ := by
      ext j
      rw [coeff_map_evalRingHom_zero, Polynomial.coeff_add, Polynomial.coeff_add, hdF_coeff,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega : 0 ≠ M),
        mul_zero, add_zero, ← coeff_map_evalRingHom_zero, hF0]
    have hH'0 : H'.map (Polynomial.evalRingHom 0) = H₀ := by
      ext j
      rw [coeff_map_evalRingHom_zero, Polynomial.coeff_add, Polynomial.coeff_add, hdH_coeff,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega : 0 ≠ M),
        mul_zero, add_zero, ← coeff_map_evalRingHom_zero, hH0]
    refine ⟨F', H', hF'm, hF'd, hH'm, hH'd, hF'v, hH'v, hF'0, hH'0, ?_⟩
    intro j
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    -- Expand `G - F' * H' = (G - F * H) - (dF * H + F * dH) - dF * dH`.
    have hexpand : G - F' * H' = (G - F * H) - (dF * H + F * dH) - dF * dH := by
      simp only [F', H']; ring
    change ((G - F' * H').coeff j).coeff k = 0
    rw [hexpand, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_sub,
      Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_add]
    -- `dF * dH` is a multiple of `C(X^(2M))`, which vanishes at `k < M + 1` since `M ≥ 1`.
    have hdFdH0 : ((dF * dH).coeff j).coeff k = 0 := by
      have hmul : dF * dH = Polynomial.C ((Polynomial.X : Polynomial K) ^ (M + M)) *
          ((P.map Polynomial.C) * (Q.map Polynomial.C)) := by
        simp only [dF, dH, pow_add, map_mul]; ring
      rw [hmul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      rw [ite_eq_right (by omega : ¬ M + M ≤ k)]
    rw [hdFdH0, sub_zero]
    -- Compute `((dF * H).coeff j).coeff k` and `((F * dH).coeff j).coeff k`.
    have hdFH : ((dF * H).coeff j).coeff k =
        if k = M then (P * H₀).coeff j else 0 := by
      have hmul : dF * H = Polynomial.C ((Polynomial.X : Polynomial K) ^ M) *
          (P.map Polynomial.C * H) := by simp only [dF]; ring
      rw [hmul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      by_cases hkM : M ≤ k
      · have hkeq : k = M := by omega
        subst hkeq
        rw [ite_eq_left (le_refl _), ite_eq_left rfl, Nat.sub_self, ← coeff_map_evalRingHom_zero,
          Polynomial.map_mul, hH0]
        have hP0 : (P.map Polynomial.C).map (Polynomial.evalRingHom 0) = P := by
          ext i; rw [coeff_map_evalRingHom_zero, Polynomial.coeff_map, Polynomial.coeff_C_zero]
        rw [hP0]
      · rw [ite_eq_right hkM, ite_eq_right (by omega : k ≠ M)]
    have hFdH : ((F * dH).coeff j).coeff k =
        if k = M then (F₀ * Q).coeff j else 0 := by
      have hmul : F * dH = Polynomial.C ((Polynomial.X : Polynomial K) ^ M) *
          (F * Q.map Polynomial.C) := by simp only [dH]; ring
      rw [hmul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      by_cases hkM : M ≤ k
      · have hkeq : k = M := by omega
        subst hkeq
        rw [ite_eq_left (le_refl _), ite_eq_left rfl, Nat.sub_self, ← coeff_map_evalRingHom_zero,
          Polynomial.map_mul, hF0]
        have hQ0 : (Q.map Polynomial.C).map (Polynomial.evalRingHom 0) = Q := by
          ext i; rw [coeff_map_evalRingHom_zero, Polynomial.coeff_map, Polynomial.coeff_C_zero]
        rw [hQ0]
      · rw [ite_eq_right hkM, ite_eq_right (by omega : k ≠ M)]
    rw [hdFH, hFdH]
    by_cases hkM : k = M
    · subst hkM
      rw [ite_eq_left rfl, ite_eq_left rfl, ← hR_all j, ← hPQ_eq, Polynomial.coeff_add, mul_comm Q F₀, sub_self]
    · rw [ite_eq_right hkM, ite_eq_right hkM, add_zero, sub_zero]
      have hklt : k < M := by omega
      exact (Polynomial.X_pow_dvd_iff.mp (hcongr j)) k hklt

/-! ### 3. Coprime Splitting Descent (Root Inheritance and Discriminant Valuation Descent) -/

/-- Helper: if `p, q : Polynomial K` satisfy `X^M ∣ p * q` and `q.coeff 0 ≠ 0`, then `X^M ∣ p`. -/
lemma X_pow_dvd_left_of_mul_of_coeff_zero_ne {p q : Polynomial K} {M : ℕ}
    (hdvd : (Polynomial.X : Polynomial K) ^ M ∣ p * q) (hq0 : q.coeff 0 ≠ 0) :
    (Polynomial.X : Polynomial K) ^ M ∣ p := by
  rw [Polynomial.X_pow_dvd_iff] at hdvd ⊢
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have h0 := hdvd k hk
    rw [Polynomial.coeff_mul] at h0
    rw [Finset.sum_eq_single (k, 0)] at h0
    · exact (mul_eq_zero.mp h0).resolve_right hq0
    · intro x hx hne
      have hxsum := Finset.mem_antidiagonal.mp hx
      have hx1_lt : x.1 < k := by
        by_contra hge
        have hx1 : x.1 = k := by omega
        have hx2 : x.2 = 0 := by omega
        exact hne (Prod.ext hx1 hx2)
      rw [ih x.1 hx1_lt (by omega), zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr (add_zero k)))

/-- Helper: minimal index `≤ ν` where a polynomial has a nonzero coefficient. -/
private lemma exists_min_coeff_ne_zero {p : Polynomial K} {ν : ℕ}
    (h : ∃ k ≤ ν, p.coeff k ≠ 0) :
    ∃ r ≤ ν, p.coeff r ≠ 0 ∧ ∀ k < r, p.coeff k = 0 := by
  classical
  let r := Nat.find h
  have hr : r ≤ ν ∧ p.coeff r ≠ 0 := Nat.find_spec h
  refine ⟨r, hr.1, hr.2, fun k hk => ?_⟩
  by_contra hne
  exact Nat.find_min h hk ⟨by omega, hne⟩

/-- **Coprime Splitting Descent**:
Let `G ∈ O_v[T][Y]` be monic of degree `d = m + n` (`1 ≤ m`, `1 ≤ n`) with exact discriminant
order `ν` (`Δ(G).coeff ν ≠ 0` and `∀ k < ν, Δ(G).coeff k = 0`), and let `y : ℕ → K` be a formal
root of `G`. Suppose `G(0, Y) = F₀ * H₀` with monic `F₀, H₀ ∈ O_v[Y]` of degrees `m, n`,
`v (F₀.resultant H₀ m n) = 1`, and `F₀.eval (y 0) = 0`.
Then for any `M ≥ ν + 1`, there exist monic `F, H ∈ O_v[T][Y]` of degrees `m, n` lifting
`F₀, H₀` modulo `X^M`, and an exact discriminant order `ν_F ≤ ν` of `F`, such that:
1. `∀ M' ≤ M, X^M' ∣ F.eval (seqTrunc y M')` (the root `y` descends to `F` mod `X^M`),
2. `∀ k < ν_F, (F.resultant F.derivative m (m - 1)).coeff k = 0`,
3. `(F.resultant F.derivative m (m - 1)).coeff ν_F ≠ 0`,
4. `v ((G.resultant G.derivative (m + n) (m + n - 1)).coeff ν) ≤ v ((F.resultant F.derivative m (m - 1)).coeff ν_F)`. -/
theorem local_coprime_splitting_descent {G : Polynomial (Polynomial K)} {F₀ H₀ : Polynomial K}
    {y : ℕ → K} {m n ν M : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hM : ν + 1 ≤ M)
    (hGmon : G.Monic) (hGdeg : G.natDegree = m + n)
    (hGv : ∀ j k, v ((G.coeff j).coeff k) ≤ 1)
    (hΔ_ne : (G.resultant G.derivative (m + n) (m + n - 1)).coeff ν ≠ 0)
    (hΔ_lt : ∀ k < ν, (G.resultant G.derivative (m + n) (m + n - 1)).coeff k = 0)
    (hroot : ∀ M', (Polynomial.X : Polynomial K) ^ M' ∣ G.eval (seqTrunc y M'))
    (hF₀m : F₀.Monic) (hH₀m : H₀.Monic)
    (hF₀d : F₀.natDegree = m) (hH₀d : H₀.natDegree = n)
    (hF₀v : ∀ j, v (F₀.coeff j) ≤ 1) (hH₀v : ∀ j, v (H₀.coeff j) ≤ 1)
    (hsplit : G.map (Polynomial.evalRingHom 0) = F₀ * H₀)
    (hres : v (F₀.resultant H₀ m n) = 1)
    (hF₀_y0 : F₀.eval (y 0) = 0) :
    ∃ F : Polynomial (Polynomial K), ∃ ν_F ≤ ν,
      F.Monic ∧ F.natDegree = m ∧
      (∀ j k, v ((F.coeff j).coeff k) ≤ 1) ∧
      F.map (Polynomial.evalRingHom 0) = F₀ ∧
      (∀ M' ≤ M, (Polynomial.X : Polynomial K) ^ M' ∣ F.eval (seqTrunc y M')) ∧
      (∀ k < ν_F, (F.resultant F.derivative m (m - 1)).coeff k = 0) ∧
      (F.resultant F.derivative m (m - 1)).coeff ν_F ≠ 0 ∧
      v ((G.resultant G.derivative (m + n) (m + n - 1)).coeff ν) ≤
        v ((F.resultant F.derivative m (m - 1)).coeff ν_F) := by
  -- Step 1: Lift `G ≡ F * H (mod X^M)`.
  obtain ⟨F, H, hFm, hFd, hHm, hHd, hFv, hHv, hF0, hH0, hcongr⟩ :=
    hensel_lift_mod_X_pow v hm hn hGmon hGdeg hGv hF₀m hH₀m hF₀d hH₀d hF₀v hH₀v hsplit hres M (by omega)
  -- Step 2: `H₀.eval (y 0) ≠ 0` from Bézout `A * F₀ + B * H₀ = 1` at `y 0`.
  have hH₀_y0_ne : H₀.eval (y 0) ≠ 0 := by
    obtain ⟨A, B, _, _, _, _, hbez⟩ :=
      univariate_bezout_of_val_resultant_eq_one v hm hn (le_of_eq hF₀d) (le_of_eq hH₀d) hF₀v hH₀v hres
    intro h0
    have hev := congrArg (Polynomial.eval (y 0)) hbez
    simp [hF₀_y0, h0] at hev
  -- Step 3: For every `M' ≤ M`, `X^M' ∣ F.eval (seqTrunc y M')`.
  have hF_root : ∀ M' ≤ M, (Polynomial.X : Polynomial K) ^ M' ∣ F.eval (seqTrunc y M') := by
    intro M' hM'
    rcases eq_or_ne M' 0 with rfl | hM'pos
    · simp
    · have hcongr' : ∀ j, (Polynomial.X : Polynomial K) ^ M' ∣ G.coeff j - (F * H).coeff j :=
        fun j => dvd_trans (pow_dvd_pow Polynomial.X hM') (hcongr j)
      have hdiff : (Polynomial.X : Polynomial K) ^ M' ∣
          G.eval (seqTrunc y M') - (F * H).eval (seqTrunc y M') := by
        rw [← Polynomial.eval_sub, Polynomial.eval_eq_sum_range]
        refine Finset.dvd_sum fun j _ => ?_
        rw [Polynomial.coeff_sub]
        exact dvd_mul_of_dvd_left (hcongr' j) _
      have hFH_dvd : (Polynomial.X : Polynomial K) ^ M' ∣
          F.eval (seqTrunc y M') * H.eval (seqTrunc y M') := by
        rw [← Polynomial.eval_mul]
        have h1 : (F * H).eval (seqTrunc y M') =
            G.eval (seqTrunc y M') - (G.eval (seqTrunc y M') - (F * H).eval (seqTrunc y M')) := by ring
        rw [h1]
        exact dvd_sub (hroot M') hdiff
      have hH_c0 : (H.eval (seqTrunc y M')).coeff 0 = H₀.eval (y 0) := by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        change (Polynomial.evalRingHom 0) (H.eval (seqTrunc y M')) = H₀.eval (y 0)
        rw [← Polynomial.eval_map_apply,
          show (Polynomial.evalRingHom 0) (seqTrunc y M') = y 0 by
            change (seqTrunc y M').eval 0 = y 0
            rw [← Polynomial.coeff_zero_eq_eval_zero, seqTrunc_coeff, ite_eq_left (by omega)]]
        exact congrArg (fun p : Polynomial K => p.eval (y 0)) hH0
      exact X_pow_dvd_left_of_mul_of_coeff_zero_ne hFH_dvd (by rw [hH_c0]; exact hH₀_y0_ne)
  -- Step 4: Product discriminant identity modulo `X^(ν + 1)`.
  set ΔG := G.resultant G.derivative (m + n) (m + n - 1)
  set ΔF := F.resultant F.derivative m (m - 1)
  set ΔH := H.resultant H.derivative n (n - 1)
  set R_FH := F.resultant H m n
  have hprod : (F * H).resultant (F * H).derivative (m + n) (m + n - 1) =
      Polynomial.C ((-1 : K) ^ (m * n)) * ΔF * ΔH * R_FH ^ 2 := by
    have h := resultant_mul_deriv hm hFm hHm hFd hHd
    simpa [ΔF, ΔH, R_FH] using h
  have hΔ_congr : ∀ k ≤ ν, ΔG.coeff k =
      (Polynomial.C ((-1 : K) ^ (m * n)) * ΔF * ΔH * R_FH ^ 2).coeff k := by
    intro k hk
    have hdvd := resultant_congr_mod_X_pow (m := m + n) (n := m + n - 1) (M := M) hcongr
    have h0 := (Polynomial.X_pow_dvd_iff.mp hdvd) k (by omega)
    rw [Polynomial.coeff_sub, hprod] at h0
    exact sub_eq_zero.mp h0
  -- Constant term of `R_FH` is `F₀.resultant H₀ m n` (valuation `1`, hence nonzero).
  have hR_FH_c0 : R_FH.coeff 0 = F₀.resultant H₀ m n := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    change (Polynomial.evalRingHom 0) (F.resultant H m n) = F₀.resultant H₀ m n
    rw [map_resultant_hom (Polynomial.evalRingHom 0) F H m n, hF0, hH0]
  have hR_FH_ne : R_FH.coeff 0 ≠ 0 := by
    rw [hR_FH_c0]
    intro h0
    have : v (F₀.resultant H₀ m n) = 0 := by rw [h0, map_zero]
    rw [hres] at this
    exact one_ne_zero this
  -- Both `ΔF` and `ΔH` must have a nonzero coefficient at some index `≤ ν`.
  have hF_ex : ∃ k ≤ ν, ΔF.coeff k ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hΔ_ne
    rw [hΔ_congr ν (le_refl ν)]
    have hmul : Polynomial.C ((-1 : K) ^ (m * n)) * ΔF * ΔH * R_FH ^ 2 =
        ΔF * (Polynomial.C ((-1 : K) ^ (m * n)) * ΔH * R_FH ^ 2) := by ring
    rw [hmul, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxsum := Finset.mem_antidiagonal.mp hx
    rw [hall x.1 (by omega), zero_mul]
  have hH_ex : ∃ k ≤ ν, ΔH.coeff k ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hΔ_ne
    rw [hΔ_congr ν (le_refl ν)]
    have hmul : Polynomial.C ((-1 : K) ^ (m * n)) * ΔF * ΔH * R_FH ^ 2 =
        ΔH * (Polynomial.C ((-1 : K) ^ (m * n)) * ΔF * R_FH ^ 2) := by ring
    rw [hmul, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxsum := Finset.mem_antidiagonal.mp hx
    rw [hall x.1 (by omega), zero_mul]
  obtain ⟨ν_F, hνF_le, hνF_ne, hνF_lt⟩ := exists_min_coeff_ne_zero hF_ex
  obtain ⟨ν_H, hνH_le, hνH_ne, hνH_lt⟩ := exists_min_coeff_ne_zero hH_ex
  -- Compute `(ΔF * ΔH).coeff k` for `k ≤ ν_F + ν_H`.
  have hFH_prod_lt : ∀ k < ν_F + ν_H, (ΔF * ΔH).coeff k = 0 := by
    intro k hk
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxsum := Finset.mem_antidiagonal.mp hx
    by_cases hx1 : x.1 < ν_F
    · rw [hνF_lt x.1 hx1, zero_mul]
    · rw [hνH_lt x.2 (by omega), mul_zero]
  have hFH_prod_eq : (ΔF * ΔH).coeff (ν_F + ν_H) = ΔF.coeff ν_F * ΔH.coeff ν_H := by
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (ν_F, ν_H)]
    · intro x hx hne
      have hxsum := Finset.mem_antidiagonal.mp hx
      by_cases hx1 : x.1 < ν_F
      · rw [hνF_lt x.1 hx1, zero_mul]
      · have hx2 : x.2 < ν_H := by
          by_contra hge
          exact hne (Prod.ext (by omega) (by omega))
        rw [hνH_lt x.2 hx2, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))
  -- Therefore `ν_F + ν_H = ν`.
  have hsum_eq : ν_F + ν_H = ν := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- `ν_F + ν_H < ν` contradicts `ΔG.coeff (ν_F + ν_H) = 0`.
      have h0 := hΔ_lt (ν_F + ν_H) hlt
      rw [hΔ_congr (ν_F + ν_H) (le_of_lt hlt)] at h0
      have hrew : Polynomial.C ((-1 : K) ^ (m * n)) * ΔF * ΔH * R_FH ^ 2 =
          Polynomial.C ((-1 : K) ^ (m * n)) * ((ΔF * ΔH) * R_FH ^ 2) := by ring
      rw [hrew, Polynomial.coeff_C_mul, Polynomial.coeff_mul] at h0
      rw [Finset.sum_eq_single (ν_F + ν_H, 0)] at h0
      · rw [hFH_prod_eq, sq, Polynomial.mul_coeff_zero] at h0
        have hnz : (-1 : K) ^ (m * n) * (ΔF.coeff ν_F * ΔH.coeff ν_H * (R_FH.coeff 0 * R_FH.coeff 0)) ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ (by norm_num))
            (mul_ne_zero (mul_ne_zero hνF_ne hνH_ne) (mul_ne_zero hR_FH_ne hR_FH_ne))
        exact hnz h0
      · intro x hx hne'
        have hxsum := Finset.mem_antidiagonal.mp hx
        have hx1 : x.1 < ν_F + ν_H := by
          by_contra hge
          exact hne' (Prod.ext (by omega) (by omega))
        rw [hFH_prod_lt x.1 hx1, zero_mul]
      · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr (add_zero _)))
    · -- `ν < ν_F + ν_H` contradicts `ΔG.coeff ν ≠ 0`.
      apply hΔ_ne
      rw [hΔ_congr ν (le_refl ν)]
      have hrew : Polynomial.C ((-1 : K) ^ (m * n)) * ΔF * ΔH * R_FH ^ 2 =
          Polynomial.C ((-1 : K) ^ (m * n)) * ((ΔF * ΔH) * R_FH ^ 2) := by ring
      rw [hrew, Polynomial.coeff_C_mul, Polynomial.coeff_mul]
      have hsum0 : ∑ x ∈ Finset.antidiagonal ν, (ΔF * ΔH).coeff x.1 * (R_FH ^ 2).coeff x.2 = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxsum := Finset.mem_antidiagonal.mp hx
        rw [hFH_prod_lt x.1 (by omega), zero_mul]
      rw [hsum0, mul_zero]
  -- Exact formula for `ΔG.coeff ν` and valuation inequality `v (ΔG.coeff ν) ≤ v (ΔF.coeff ν_F)`.
  have hΔG_eq : ΔG.coeff ν =
      (-1 : K) ^ (m * n) * (ΔF.coeff ν_F * ΔH.coeff ν_H * (R_FH.coeff 0) ^ 2) := by
    rw [hΔ_congr ν (le_refl ν)]
    have hrew : Polynomial.C ((-1 : K) ^ (m * n)) * ΔF * ΔH * R_FH ^ 2 =
        Polynomial.C ((-1 : K) ^ (m * n)) * ((ΔF * ΔH) * R_FH ^ 2) := by ring
    rw [hrew, Polynomial.coeff_C_mul, Polynomial.coeff_mul]
    rw [Finset.sum_eq_single (ν, 0)]
    · rw [← hsum_eq, hFH_prod_eq, sq, Polynomial.mul_coeff_zero, sq]
    · intro x hx hne'
      have hxsum := Finset.mem_antidiagonal.mp hx
      have hx1 : x.1 < ν_F + ν_H := by
        by_contra hge
        exact hne' (Prod.ext (by omega) (by omega))
      rw [hFH_prod_lt x.1 hx1, zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr (add_zero ν)))
  have hval_le : v (ΔG.coeff ν) ≤ v (ΔF.coeff ν_F) := by
    rw [hΔG_eq, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul,
      map_mul, map_mul, map_pow, hR_FH_c0, hres, one_pow, mul_one]
    have hΔH_le : v (ΔH.coeff ν_H) ≤ 1 :=
      val_resultant_le_one v hHv (val_deriv_biv_le_one v hHv) ν_H
    calc v (ΔF.coeff ν_F) * v (ΔH.coeff ν_H)
        ≤ v (ΔF.coeff ν_F) * 1 := mul_le_mul_of_nonneg_left hΔH_le zero_le
      _ = v (ΔF.coeff ν_F) := mul_one _
  exact ⟨F, ν_F, hνF_le, hFm, hFd, hFv, hF0, hF_root, hνF_lt, hνF_ne, hval_le⟩

/-! ### 4. Unit-Derivative All-`n` Integrality Corollary -/

/-- **Unit-Derivative Integrality**:
Whenever `v ((G.derivative.eval (seqTrunc y 1)).coeff 0) = 1`, every formal power series
coefficient `y n` is `v`-integral: `∀ n : ℕ, v (y n) ≤ 1`. -/
theorem local_val_y_le_one_of_unit_deriv {d : ℕ} {G : Polynomial (Polynomial K)} {y : ℕ → K}
    (hmon : G.Monic) (hdeg : G.natDegree = d)
    (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M))
    (hc0 : v ((G.derivative.eval (seqTrunc y 1)).coeff 0) = 1) :
    ∀ n : ℕ, v (y n) ≤ 1 := by
  intro n
  have h := local_r_zero_all_n_bound v hmon hdeg hG hroot n
  rw [map_mul, map_pow, hc0, one_pow, one_mul] at h
  exact h

end LocalHenselFactor

end Smale5
