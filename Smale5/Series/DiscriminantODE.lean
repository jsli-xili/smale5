/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.HenselAndIntegrality

/-! # A differential equation for a formal root

The discriminant supplies the denominator in a differential equation for the root.
Estimates for the coefficients give a positive radius of convergence.
-/

open scoped BigOperators
open NumberField IsDedekindDomain

namespace Smale5

/-! ### 1. Power-Series Truncation Transfer and Companion-Matrix / Iterated ODE -/

section SeriesODE

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- For any formal root `y` of `c`, `X ^ M ∣ (bivTrunc c N d).eval (seqTrunc y M)` whenever
`M ≤ N`. -/
lemma bivTrunc_eval_dvd_of_le {R : Type*} [CommRing R]
    {c : ℕ → ℕ → R} {y : ℕ → R} {d M N : ℕ} (hMN : M ≤ N)
    (hroot : ∀ M', (Polynomial.X : Polynomial R) ^ M' ∣ (bivTrunc c M' d).eval (seqTrunc y M')) :
    (Polynomial.X : Polynomial R) ^ M ∣ (bivTrunc c N d).eval (seqTrunc y M) := by
  have h1 := hroot M
  have hdiff : (Polynomial.X : Polynomial R) ^ M ∣
      (bivTrunc c N d).eval (seqTrunc y M) - (bivTrunc c M d).eval (seqTrunc y M) := by
    rw [← Polynomial.eval_sub,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_trans (Polynomial.natDegree_sub_le _ _)
        (max_le (bivTrunc_natDegree_le c N d) (bivTrunc_natDegree_le c M d))))]
    refine Finset.dvd_sum fun j _ => ?_
    refine dvd_mul_of_dvd_left ?_ _
    rw [Polynomial.coeff_sub]
    exact bivTrunc_sub_dvd_of_le c hMN j
  have hrew : (bivTrunc c N d).eval (seqTrunc y M) =
      (bivTrunc c M d).eval (seqTrunc y M) +
        ((bivTrunc c N d).eval (seqTrunc y M) - (bivTrunc c M d).eval (seqTrunc y M)) := by ring
  rw [hrew]
  exact dvd_add h1 hdiff

/-- Private helper: lift a `v`-integral bivariate polynomial `G` to `v.integer`, apply
`sylvester_bezout_identity` over `Polynomial v.integer`, and map back to `Polynomial (Polynomial K)`. -/
private lemma sylvester_bezout_val (v : Valuation K Γ₀)
    {d : ℕ} (hd : 1 ≤ d) {G : Polynomial (Polynomial K)}
    (hdeg : G.natDegree = d)
    (hG_val : ∀ j k, v ((G.coeff j).coeff k) ≤ 1) :
    ∃ U V : Polynomial (Polynomial K),
      (∀ j k, v ((U.coeff j).coeff k) ≤ 1) ∧
      (∀ j k, v ((V.coeff j).coeff k) ≤ 1) ∧
      U * G + V * G.derivative = Polynomial.C (G.resultant G.derivative d (d - 1)) := by
  let G₀ : Polynomial (Polynomial v.integer) :=
    ∑ j ∈ Finset.range (d + 1),
      Polynomial.monomial j (∑ k ∈ Finset.range ((G.coeff j).natDegree + 1),
        Polynomial.monomial k (⟨(G.coeff j).coeff k, hG_val j k⟩ : v.integer))
  have hG₀_map : mapBivPoly v.integer.subtype G₀ = G := by
    ext j k
    rw [mapBivPoly_coeff]
    simp only [G₀, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hj : j < d + 1
    · rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        by_cases hk : k < (G.coeff j).natDegree + 1
        · rw [Finset.sum_eq_single k]
          · simp
          · intro t _ ht; simp [ht]
          · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hk))
        · rw [Finset.sum_eq_zero]
          · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (G.coeff j).natDegree < k)]
          · intro t ht; simp [show t ≠ k by have := Finset.mem_range.mp ht; omega]
      · intro i _ hi; simp [hi]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hj))
    · rw [Finset.sum_eq_zero]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < j)]
      · intro i hi; simp [show i ≠ j by have := Finset.mem_range.mp hi; omega]
  have hmap_inj : Function.Injective (Polynomial.mapRingHom v.integer.subtype) :=
    fun p q hpq => Polynomial.map_injective _ Subtype.val_injective hpq
  have hG₀_deg : G₀.natDegree = d := by
    have h1 : (mapBivPoly v.integer.subtype G₀).natDegree = G₀.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hmap_inj G₀
    rw [hG₀_map, hdeg] at h1
    exact h1.symm
  have hG₀d_deg : G₀.derivative.natDegree ≤ d - 1 := by
    rw [← hG₀_deg]; exact Polynomial.natDegree_derivative_le G₀
  obtain ⟨U₀, V₀, _, _, hbez₀⟩ := sylvester_bezout_identity
    (f := G₀) (g := G₀.derivative) (m := d) (n := d - 1)
    (by omega) (le_of_eq hG₀_deg) hG₀d_deg
  refine ⟨mapBivPoly v.integer.subtype U₀, mapBivPoly v.integer.subtype V₀, ?_, ?_, ?_⟩
  · intro j k; rw [mapBivPoly_coeff]; exact ((U₀.coeff j).coeff k).2
  · intro j k; rw [mapBivPoly_coeff]; exact ((V₀.coeff j).coeff k).2
  · have hmap := congrArg (mapBivPoly v.integer.subtype) hbez₀
    change (U₀ * G₀ + V₀ * G₀.derivative).map (Polynomial.mapRingHom v.integer.subtype) =
      (Polynomial.C (G₀.resultant G₀.derivative d (d - 1))).map
        (Polynomial.mapRingHom v.integer.subtype) at hmap
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C] at hmap
    have hG₀_map' : G₀.map (Polynomial.mapRingHom v.integer.subtype) = G := hG₀_map
    have hG₀d_map' : G₀.derivative.map (Polynomial.mapRingHom v.integer.subtype) = G.derivative := by
      rw [← Polynomial.derivative_map, hG₀_map']
    have hres_map : Polynomial.mapRingHom v.integer.subtype (G₀.resultant G₀.derivative d (d - 1)) =
        G.resultant G.derivative d (d - 1) := by
      have hr := mapBivPoly_resultant v.integer.subtype G₀ G₀.derivative d (d - 1)
      rw [hG₀_map] at hr
      change G.resultant (G₀.derivative.map (Polynomial.mapRingHom v.integer.subtype)) d (d - 1) =
        Polynomial.mapRingHom v.integer.subtype (G₀.resultant G₀.derivative d (d - 1)) at hr
      rw [hG₀d_map'] at hr
      exact hr.symm
    rw [hG₀_map', hG₀d_map', hres_map] at hmap
    exact hmap

/-- **Power-Series Companion-Matrix ODE**: for any monic `v`-integral series `c` of degree
`d ≥ 1`, any formal root `y`, and any truncation level `N ≥ 1`, there exists a `v`-integral
`d × d` polynomial matrix `A` such that for all `M` with `M + 1 ≤ N` and all `i : Fin d`,
`X ^ M ∣ Δ_N * (seqTrunc y (M + 1) ^ (i : ℕ)).derivative - ∑ j, A i j * seqTrunc y (M + 1) ^ (j : ℕ)`. -/
theorem series_companion_matrix_ode (v : Valuation K Γ₀)
    {d N : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hd : 1 ≤ d) (hN : 1 ≤ N)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    let G := bivTrunc c N d
    ∃ A : Matrix (Fin d) (Fin d) (Polynomial K),
      (∀ i j n, v ((A i j).coeff n) ≤ 1) ∧
      (∀ (i : Fin d) (M : ℕ), M + 1 ≤ N →
        (Polynomial.X : Polynomial K) ^ M ∣
          (G.resultant G.derivative d (d - 1)) * ((seqTrunc y (M + 1)) ^ (i : ℕ)).derivative -
            ∑ j : Fin d, A i j * (seqTrunc y (M + 1)) ^ (j : ℕ)) := by
  intro G
  have hmon : G.Monic := bivTrunc_monic hc_mon hN
  have hdeg : G.natDegree = d := bivTrunc_natDegree hc_mon hN
  have hG_val : ∀ j k, v ((G.coeff j).coeff k) ≤ 1 := bivTrunc_val_le_one v hc_val N d
  set Δ : Polynomial K := G.resultant G.derivative d (d - 1)
  obtain ⟨U, V, _hU_val, hV_val, hbez⟩ := sylvester_bezout_val v hd hdeg hG_val
  let G_T : Polynomial (Polynomial K) :=
    ∑ j ∈ Finset.range (d + 1), Polynomial.monomial j (G.coeff j).derivative
  have hGT_val : ∀ j k, v ((G_T.coeff j).coeff k) ≤ 1 := by
    intro j k
    simp only [G_T, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hj : j < d + 1
    · rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, Polynomial.coeff_derivative, map_mul, ← Nat.cast_succ]
        calc v ((G.coeff j).coeff (k + 1)) * v ((k + 1 : ℕ) : K)
            ≤ 1 * 1 := mul_le_mul' (hG_val j (k + 1)) (val_natCast_le_one v (k + 1))
          _ = 1 := mul_one 1
      · intro i _ hi; simp [hi]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hj))
    · rw [Finset.sum_eq_zero]
      · simp
      · intro i hi
        have hi_lt : i < d + 1 := Finset.mem_range.mp hi
        simp [show i ≠ j by omega]
  let R_poly : Fin d → Polynomial (Polynomial K) := fun i =>
    if (i : ℕ) = 0 then 0
    else (-Polynomial.C (Polynomial.C ((i : ℕ) : K)) * Polynomial.X ^ ((i : ℕ) - 1) * V * G_T) %ₘ G
  let A : Matrix (Fin d) (Fin d) (Polynomial K) := fun i j => (R_poly i).coeff (j : ℕ)
  have hmod_val : ∀ P : Polynomial (Polynomial K),
      (∀ j k, v ((P.coeff j).coeff k) ≤ 1) →
      ∀ j k, v (((P %ₘ G).coeff j).coeff k) ≤ 1 := by
    intro P hP
    induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
    | h n ih =>
      by_cases hlt : P.natDegree < G.natDegree
      · rw [(Polynomial.modByMonic_eq_self_iff hmon).mpr (Polynomial.degree_lt_degree hlt)]
        exact hP
      · push Not at hlt
        by_cases hP0 : P = 0
        · subst hP0; simp
        · let Q := P - Polynomial.C P.leadingCoeff * Polynomial.X ^ (P.natDegree - G.natDegree) * G
          have hmod_eq : P %ₘ G = Q %ₘ G := by
            have hPQ : P = Q + (Polynomial.C P.leadingCoeff * Polynomial.X ^ (P.natDegree - G.natDegree)) * G := by
              simp only [Q]; ring
            rw [hPQ, Polynomial.add_modByMonic,
              (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mpr (dvd_mul_left G _), add_zero]
          have hQ_deg : Q.natDegree < n := by
            subst hn
            have hcoeff_ge : ∀ m, P.natDegree ≤ m → Q.coeff m = 0 := by
              intro m hm
              simp only [Q, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_pow_mul']
              have hge : P.natDegree - G.natDegree ≤ m := by omega
              rw [ite_eq_left hge]
              by_cases heq : m = P.natDegree
              · subst heq
                have hsub : P.natDegree - (P.natDegree - G.natDegree) = G.natDegree := by omega
                rw [hsub, ← Polynomial.leadingCoeff, ← Polynomial.leadingCoeff, hmon.leadingCoeff,
                  mul_one, sub_self]
              · have hgt1 : P.natDegree < m := by omega
                have hgt2 : G.natDegree < m - (P.natDegree - G.natDegree) := by omega
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt1,
                  Polynomial.coeff_eq_zero_of_natDegree_lt hgt2, mul_zero, sub_zero]
            by_cases hQ0 : Q = 0
            · rw [hQ0, Polynomial.natDegree_zero]; omega
            · by_contra hge
              push Not at hge
              exact Polynomial.leadingCoeff_ne_zero.mpr hQ0 (hcoeff_ge Q.natDegree hge)
          have hQ_val : ∀ j k, v ((Q.coeff j).coeff k) ≤ 1 := by
            intro j k
            have hterm_val : ∀ j k,
                v (((Polynomial.C P.leadingCoeff * Polynomial.X ^ (P.natDegree - G.natDegree) * G).coeff j).coeff k) ≤ 1 := by
              intro j k
              rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
              split_ifs
              · exact val_poly_mul_le_one v (hP P.natDegree) (hG_val _) k
              · simp
            simp only [Q, Polynomial.coeff_sub]
            exact le_trans (v.map_sub _ _) (max_le (hP j k) (hterm_val j k))
          rw [hmod_eq]
          exact ih Q.natDegree hQ_deg Q hQ_val rfl
  have hbiv_mul_val : ∀ (P Q : Polynomial (Polynomial K)),
      (∀ j k, v ((P.coeff j).coeff k) ≤ 1) →
      (∀ j k, v ((Q.coeff j).coeff k) ≤ 1) →
      ∀ j k, v (((P * Q).coeff j).coeff k) ≤ 1 := by
    intro P Q hP hQ j k
    rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
    refine val_finset_sum_le v _ _ fun x _ => ?_
    exact val_poly_mul_le_one v (hP x.1) (hQ x.2) k
  have hA_val : ∀ i j n, v ((A i j).coeff n) ≤ 1 := by
    intro i j n
    simp only [A, R_poly]
    split_ifs with hi
    · simp
    · refine hmod_val _ ?_ (j : ℕ) n
      refine hbiv_mul_val _ _ (hbiv_mul_val _ _ (hbiv_mul_val _ _ ?_ ?_) hV_val) hGT_val
      · intro r s
        rw [Polynomial.coeff_neg, Polynomial.coeff_C]
        split_ifs
        · rw [Polynomial.coeff_neg, Valuation.map_neg, Polynomial.coeff_C]
          split_ifs
          · exact val_natCast_le_one v (i : ℕ)
          · simp
        · simp
      · intro r s
        rw [Polynomial.coeff_X_pow]
        split_ifs
        · rw [Polynomial.coeff_one]; split_ifs <;> simp
        · simp
  refine ⟨A, hA_val, fun i M hMN => ?_⟩
  set yM : Polynomial K := seqTrunc y (M + 1)
  by_cases hi0 : (i : ℕ) = 0
  · simp only [hi0, pow_zero, Polynomial.derivative_one, mul_zero, A, R_poly, ↓reduceIte,
      Polynomial.coeff_zero, zero_mul, Finset.sum_const_zero, sub_zero, dvd_zero]
  · have hchain : (G.eval yM).derivative =
        G_T.eval yM + G.derivative.eval yM * yM.derivative := by
      have hG_sum : G = ∑ j ∈ Finset.range (d + 1), Polynomial.monomial j (G.coeff j) :=
        Polynomial.as_sum_range' G (d + 1) (by omega)
      conv_lhs => rw [hG_sum]
      conv_rhs => rw [hG_sum]
      simp only [G_T, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
        Polynomial.derivative_sum, Polynomial.derivative_mul, Polynomial.derivative_pow,
        Polynomial.derivative_monomial]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases j with
      | zero => simp
      | succ j =>
        simp only [Nat.add_sub_cancel, Polynomial.C_eq_natCast]
        ring
    have hG_dvd : (Polynomial.X : Polynomial K) ^ (M + 1) ∣ G.eval yM :=
      bivTrunc_eval_dvd_of_le hMN hroot
    have hGd_dvd : (Polynomial.X : Polynomial K) ^ M ∣ (G.eval yM).derivative := by
      obtain ⟨q, hq⟩ := hG_dvd
      rw [hq, Polynomial.derivative_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel]
      exact dvd_add ⟨Polynomial.C ((M + 1 : ℕ) : K) * q, by ring⟩
        ⟨Polynomial.X * q.derivative, by ring⟩
    have hbez_eval : U.eval yM * G.eval yM + V.eval yM * G.derivative.eval yM = Δ := by
      have := congrArg (Polynomial.eval yM) hbez
      simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using this
    have hΔ_y' : (Polynomial.X : Polynomial K) ^ M ∣
        Δ * yM.derivative + V.eval yM * G_T.eval yM := by
      have h1 : Δ * yM.derivative + V.eval yM * G_T.eval yM =
          U.eval yM * yM.derivative * G.eval yM + V.eval yM * (G.eval yM).derivative := by
        rw [← hbez_eval, hchain]; ring
      rw [h1]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (Nat.le_succ M)) hG_dvd) _)
        (dvd_mul_of_dvd_right hGd_dvd _)
    have hΔ_yi' : (Polynomial.X : Polynomial K) ^ M ∣
        Δ * (yM ^ (i : ℕ)).derivative -
          (-Polynomial.C (Polynomial.C ((i : ℕ) : K)) * Polynomial.X ^ ((i : ℕ) - 1) * V * G_T).eval yM := by
      have hpow_d : (yM ^ (i : ℕ)).derivative =
          Polynomial.C ((i : ℕ) : K) * yM ^ ((i : ℕ) - 1) * yM.derivative := by
        cases hi : (i : ℕ) with
        | zero => exact False.elim (hi0 hi)
        | succ k =>
          rw [Polynomial.derivative_pow, Nat.add_sub_cancel, Polynomial.C_eq_natCast]
      have heval_rhs :
          (-Polynomial.C (Polynomial.C ((i : ℕ) : K)) * Polynomial.X ^ ((i : ℕ) - 1) * V * G_T).eval yM =
            -(Polynomial.C ((i : ℕ) : K) * yM ^ ((i : ℕ) - 1) * (V.eval yM * G_T.eval yM)) := by
        simp [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_X]
        ring
      rw [hpow_d, heval_rhs]
      have hrew : Δ * (Polynomial.C ((i : ℕ) : K) * yM ^ ((i : ℕ) - 1) * yM.derivative) -
          -(Polynomial.C ((i : ℕ) : K) * yM ^ ((i : ℕ) - 1) * (V.eval yM * G_T.eval yM)) =
          Polynomial.C ((i : ℕ) : K) * yM ^ ((i : ℕ) - 1) *
            (Δ * yM.derivative + V.eval yM * G_T.eval yM) := by ring
      rw [hrew]
      exact dvd_mul_of_dvd_right hΔ_y' _
    set P := -Polynomial.C (Polynomial.C ((i : ℕ) : K)) * Polynomial.X ^ ((i : ℕ) - 1) * V * G_T
    have hdiv_eq : P.eval yM - (P %ₘ G).eval yM = (P /ₘ G).eval yM * G.eval yM := by
      have hdm := (Polynomial.modByMonic_add_div P G).symm
      have hev := congrArg (Polynomial.eval yM) hdm
      simp only [Polynomial.eval_add, Polynomial.eval_mul] at hev
      rw [hev]; ring
    have hrem_sum : (P %ₘ G).eval yM = ∑ j : Fin d, A i j * yM ^ (j : ℕ) := by
      have hdeg_rem : (P %ₘ G).natDegree < d := by
        by_cases h0 : P %ₘ G = 0
        · rw [h0, Polynomial.natDegree_zero]; omega
        · have hlt := Polynomial.degree_modByMonic_lt P hmon
          rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hmon.ne_zero,
            hdeg] at hlt
          exact WithBot.coe_lt_coe.mp hlt
      rw [Polynomial.eval_eq_sum_range' hdeg_rem,
        Fin.sum_univ_eq_sum_range (fun j => (R_poly i).coeff j * yM ^ j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [R_poly, hi0, ↓reduceIte, P]
    have hrew_final : Δ * (yM ^ (i : ℕ)).derivative - ∑ j : Fin d, A i j * yM ^ (j : ℕ) =
        (Δ * (yM ^ (i : ℕ)).derivative - P.eval yM) + (P /ₘ G).eval yM * G.eval yM := by
      rw [← hrem_sum, ← hdiv_eq]; ring
    rw [hrew_final]
    exact dvd_add hΔ_yi' (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (Nat.le_succ M)) hG_dvd) _)

/-- **Power-Series Iterated Discriminant ODE**: for any monic `v`-integral series `c` of degree
`d ≥ 1`, any formal root `y`, and any truncation level `N ≥ 1`, there exists a sequence of
`v`-integral `d × d` polynomial matrices `M_iter : ℕ → Matrix (Fin d) (Fin d) (Polynomial K)`
such that for all `k, M_ord` with `M_ord + k ≤ N` and all `i : Fin d`,
`X ^ M_ord ∣ Δ_N ^ k * (derivative^[k] (seqTrunc y (M_ord + k) ^ (i : ℕ))) - ∑ j, M_iter k i j * seqTrunc y (M_ord + k) ^ (j : ℕ)`. -/
theorem series_iterated_discriminant_ode (v : Valuation K Γ₀)
    {d N : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hd : 1 ≤ d) (hN : 1 ≤ N)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    let G := bivTrunc c N d
    ∃ M_iter : ℕ → Matrix (Fin d) (Fin d) (Polynomial K),
      (∀ k i j n, v ((M_iter k i j).coeff n) ≤ 1) ∧
      (∀ (k : ℕ) (i : Fin d) (M_ord : ℕ), M_ord + k ≤ N →
        (Polynomial.X : Polynomial K) ^ M_ord ∣
          (G.resultant G.derivative d (d - 1)) ^ k *
              (Polynomial.derivative^[k] ((seqTrunc y (M_ord + k)) ^ (i : ℕ))) -
            ∑ j : Fin d, M_iter k i j * (seqTrunc y (M_ord + k)) ^ (j : ℕ)) := by
  intro G
  obtain ⟨A, hA_val, hA_ode⟩ := series_companion_matrix_ode v hd hN hc_mon hc_val hroot
  set Δ : Polynomial K := G.resultant G.derivative d (d - 1)
  have hG_val : ∀ j k, v ((G.coeff j).coeff k) ≤ 1 := bivTrunc_val_le_one v hc_val N d
  have hΔ_val : ∀ n, v (Δ.coeff n) ≤ 1 :=
    val_resultant_le_one v hG_val (val_deriv_biv_le_one v hG_val)
  have hΔ'_val : ∀ n, v (Δ.derivative.coeff n) ≤ 1 := by
    intro n
    rw [Polynomial.coeff_derivative, map_mul, ← Nat.cast_succ]
    calc v (Δ.coeff (n + 1)) * v ((n + 1 : ℕ) : K)
        ≤ 1 * 1 := mul_le_mul' (hΔ_val (n + 1)) (val_natCast_le_one v (n + 1))
      _ = 1 := mul_one 1
  let step : ℕ → Matrix (Fin d) (Fin d) (Polynomial K) → Matrix (Fin d) (Fin d) (Polynomial K) :=
    fun k B i l =>
      Δ * (B i l).derivative - Polynomial.C (k : K) * Δ.derivative * B i l +
        ∑ j : Fin d, B i j * A j l
  let M_iter : ℕ → Matrix (Fin d) (Fin d) (Polynomial K) :=
    Nat.rec (1 : Matrix (Fin d) (Fin d) (Polynomial K)) step
  have hM_iter_val : ∀ k i j n, v ((M_iter k i j).coeff n) ≤ 1 := by
    intro k
    induction k with
    | zero =>
      intro i j n
      change v (((1 : Matrix (Fin d) (Fin d) (Polynomial K)) i j).coeff n) ≤ 1
      rw [Matrix.one_apply]
      split_ifs
      · rw [Polynomial.coeff_one]; split_ifs <;> simp
      · simp
    | succ k ih =>
      intro i l n
      change v ((Δ * (M_iter k i l).derivative -
        Polynomial.C (k : K) * Δ.derivative * M_iter k i l +
        ∑ j : Fin d, M_iter k i j * A j l).coeff n) ≤ 1
      rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
      refine le_trans (v.map_add _ _) (max_le ?_ ?_)
      · refine le_trans (v.map_sub _ _) (max_le ?_ ?_)
        · have hderiv_val : ∀ r, v (((M_iter k i l).derivative).coeff r) ≤ 1 := by
            intro r
            rw [Polynomial.coeff_derivative, map_mul, ← Nat.cast_succ]
            calc v ((M_iter k i l).coeff (r + 1)) * v ((r + 1 : ℕ) : K)
                ≤ 1 * 1 := mul_le_mul' (ih i l (r + 1)) (val_natCast_le_one v (r + 1))
              _ = 1 := mul_one 1
          exact val_poly_mul_le_one v hΔ_val hderiv_val n
        · have hCΔ' : ∀ r, v ((Polynomial.C (k : K) * Δ.derivative).coeff r) ≤ 1 := by
            intro r
            rw [Polynomial.coeff_C_mul, map_mul]
            calc v (k : K) * v (Δ.derivative.coeff r)
                ≤ 1 * 1 := mul_le_mul' (val_natCast_le_one v k) (hΔ'_val r)
              _ = 1 := mul_one 1
          exact val_poly_mul_le_one v hCΔ' (ih i l) n
      · refine val_finset_sum_le v _ _ fun j _ => ?_
        exact val_poly_mul_le_one v (ih i j) (hA_val j l) n
  refine ⟨M_iter, hM_iter_val, fun k => ?_⟩
  induction k with
  | zero =>
    intro i M_ord _
    simp only [pow_zero, one_mul, Function.iterate_zero, id_eq, Nat.add_zero]
    have hsum : ∑ j : Fin d, M_iter 0 i j * (seqTrunc y M_ord) ^ (j : ℕ) =
        (seqTrunc y M_ord) ^ (i : ℕ) := by
      change ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) (Polynomial K)) i j *
        (seqTrunc y M_ord) ^ (j : ℕ) = _
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hsum, sub_self]
    exact dvd_zero _
  | succ k ih =>
    intro i M_ord hle
    have hord_eq : M_ord + (k + 1) = (M_ord + 1) + k := by omega
    rw [hord_eq]
    set a : Polynomial K := seqTrunc y ((M_ord + 1) + k)
    have hih := ih i (M_ord + 1) (by omega)
    have hih_d : (Polynomial.X : Polynomial K) ^ M_ord ∣
        (Δ ^ k * (Polynomial.derivative^[k] (a ^ (i : ℕ))) -
          ∑ j : Fin d, M_iter k i j * a ^ (j : ℕ)).derivative := by
      obtain ⟨q, hq⟩ := hih
      rw [hq, Polynomial.derivative_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel]
      exact dvd_add ⟨Polynomial.C ((M_ord + 1 : ℕ) : K) * q, by ring⟩
        ⟨Polynomial.X * q.derivative, by ring⟩
    have hA_a : ∀ j : Fin d, (Polynomial.X : Polynomial K) ^ M_ord ∣
        Δ * (a ^ (j : ℕ)).derivative - ∑ l : Fin d, A j l * a ^ (l : ℕ) := by
      intro j
      have h1 := hA_ode j M_ord (by omega)
      have hsub_a : (Polynomial.X : Polynomial K) ^ (M_ord + 1) ∣ a - seqTrunc y (M_ord + 1) := by
        rw [Polynomial.X_pow_dvd_iff]
        intro t ht
        rw [Polynomial.coeff_sub, seqTrunc_coeff, seqTrunc_coeff,
          ite_eq_left (by omega : t < (M_ord + 1) + k), ite_eq_left ht, sub_self]
      have hpow_sub : ∀ (m : ℕ), (Polynomial.X : Polynomial K) ^ (M_ord + 1) ∣
          a ^ m - (seqTrunc y (M_ord + 1)) ^ m := fun m =>
        dvd_trans hsub_a (sub_dvd_pow_sub_pow a (seqTrunc y (M_ord + 1)) m)
      have hpow_d_sub : (Polynomial.X : Polynomial K) ^ M_ord ∣
          (a ^ (j : ℕ)).derivative - ((seqTrunc y (M_ord + 1)) ^ (j : ℕ)).derivative := by
        rw [← Polynomial.derivative_sub]
        obtain ⟨q, hq⟩ := hpow_sub (j : ℕ)
        rw [hq, Polynomial.derivative_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel]
        exact dvd_add ⟨Polynomial.C ((M_ord + 1 : ℕ) : K) * q, by ring⟩
          ⟨Polynomial.X * q.derivative, by ring⟩
      have hsum_eq : ∑ l : Fin d, A j l * (a ^ (l : ℕ) - (seqTrunc y (M_ord + 1)) ^ (l : ℕ)) =
          ∑ l : Fin d, A j l * a ^ (l : ℕ) -
            ∑ l : Fin d, A j l * (seqTrunc y (M_ord + 1)) ^ (l : ℕ) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      have hrew : Δ * (a ^ (j : ℕ)).derivative - ∑ l : Fin d, A j l * a ^ (l : ℕ) =
          (Δ * ((seqTrunc y (M_ord + 1)) ^ (j : ℕ)).derivative -
            ∑ l : Fin d, A j l * (seqTrunc y (M_ord + 1)) ^ (l : ℕ)) +
          Δ * ((a ^ (j : ℕ)).derivative - ((seqTrunc y (M_ord + 1)) ^ (j : ℕ)).derivative) -
          ∑ l : Fin d, A j l * (a ^ (l : ℕ) - (seqTrunc y (M_ord + 1)) ^ (l : ℕ)) := by
        rw [hsum_eq]; ring
      rw [hrew]
      refine dvd_sub (dvd_add h1 (dvd_mul_of_dvd_right hpow_d_sub _)) ?_
      refine Finset.dvd_sum fun l _ => ?_
      exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (Nat.le_succ M_ord)) (hpow_sub (l : ℕ))) _
    have hcomb : (Polynomial.X : Polynomial K) ^ M_ord ∣
        Δ * (Δ ^ k * (Polynomial.derivative^[k] (a ^ (i : ℕ))) -
          ∑ j : Fin d, M_iter k i j * a ^ (j : ℕ)).derivative -
        Polynomial.C (k : K) * Δ.derivative *
          (Δ ^ k * (Polynomial.derivative^[k] (a ^ (i : ℕ))) -
            ∑ j : Fin d, M_iter k i j * a ^ (j : ℕ)) +
        ∑ j : Fin d, M_iter k i j *
          (Δ * (a ^ (j : ℕ)).derivative - ∑ l : Fin d, A j l * a ^ (l : ℕ)) := by
      refine dvd_add (dvd_sub (dvd_mul_of_dvd_right hih_d _)
        (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (Nat.le_succ M_ord)) hih) _)) ?_
      exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hA_a j) _
    have halg : Δ ^ (k + 1) * (Polynomial.derivative^[k + 1] (a ^ (i : ℕ))) -
        ∑ l : Fin d, M_iter (k + 1) i l * a ^ (l : ℕ) =
        Δ * (Δ ^ k * (Polynomial.derivative^[k] (a ^ (i : ℕ))) -
          ∑ j : Fin d, M_iter k i j * a ^ (j : ℕ)).derivative -
        Polynomial.C (k : K) * Δ.derivative *
          (Δ ^ k * (Polynomial.derivative^[k] (a ^ (i : ℕ))) -
            ∑ j : Fin d, M_iter k i j * a ^ (j : ℕ)) +
        ∑ j : Fin d, M_iter k i j *
          (Δ * (a ^ (j : ℕ)).derivative - ∑ l : Fin d, A j l * a ^ (l : ℕ)) := by
      rw [Function.iterate_succ_apply', Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_pow, Polynomial.derivative_sum]
      simp only [Polynomial.derivative_mul, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
      have hswap : ∑ j : Fin d, ∑ l : Fin d, M_iter k i j * (A j l * a ^ (l : ℕ)) =
          ∑ l : Fin d, (∑ j : Fin d, M_iter k i j * A j l) * a ^ (l : ℕ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hMsucc : ∑ l : Fin d, M_iter (k + 1) i l * a ^ (l : ℕ) =
          ∑ l : Fin d, (Δ * (M_iter k i l).derivative) * a ^ (l : ℕ) -
          ∑ l : Fin d, (Polynomial.C (k : K) * Δ.derivative * M_iter k i l) * a ^ (l : ℕ) +
          ∑ l : Fin d, (∑ j : Fin d, M_iter k i j * A j l) * a ^ (l : ℕ) := by
        change ∑ l : Fin d, (Δ * (M_iter k i l).derivative -
          Polynomial.C (k : K) * Δ.derivative * M_iter k i l +
          ∑ j : Fin d, M_iter k i j * A j l) * a ^ (l : ℕ) = _
        simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hMsucc, ← hswap]
      have h1 : ∑ x : Fin d, Δ * ((M_iter k i x).derivative * a ^ (x : ℕ) +
          M_iter k i x * (a ^ (x : ℕ)).derivative) =
          ∑ x : Fin d, Δ * (M_iter k i x).derivative * a ^ (x : ℕ) +
          ∑ x : Fin d, M_iter k i x * (Δ * (a ^ (x : ℕ)).derivative) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      have h2 : ∑ x : Fin d, Polynomial.C (k : K) * Δ.derivative * (M_iter k i x * a ^ (x : ℕ)) =
          ∑ x : Fin d, Polynomial.C (k : K) * Δ.derivative * M_iter k i x * a ^ (x : ℕ) :=
        Finset.sum_congr rfl fun x _ => by ring
      rw [h1, h2]
      cases k with
      | zero => simp; ring
      | succ k' =>
        simp only [Nat.add_sub_cancel, pow_succ]
        ring
    rw [halg]
    exact hcomb

end SeriesODE

/-! ### 2. Exact Taylor Coefficient Identity and `ν = 0` ODE Valuation Bound -/

section TaylorODEBound

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- Exact Taylor coefficient identity:
`(Polynomial.derivative^[k] (seqTrunc y (k + 1))).coeff 0 = (k.factorial : K) * y k`. -/
theorem iterate_derivative_seqTrunc_coeff_zero {R : Type*} [CommRing R] (y : ℕ → R) (k : ℕ) :
    (Polynomial.derivative^[k] (seqTrunc y (k + 1))).coeff 0 = (k.factorial : R) * y k := by
  have hgen : ∀ (m : ℕ) (p : Polynomial R) (n : ℕ),
      (Polynomial.derivative^[m] p).coeff n =
        ((n + m).descFactorial m : R) * p.coeff (n + m) := by
    intro m
    induction m with
    | zero =>
      intro p n; simp
    | succ m ih =>
      intro p n
      rw [Function.iterate_succ_apply', Polynomial.coeff_derivative, ih p (n + 1)]
      have hdf : (n + (m + 1)).descFactorial (m + 1) =
          ((n + 1) + m).descFactorial m * (n + 1) := by
        rw [show n + (m + 1) = (n + 1) + m by omega, Nat.descFactorial_succ,
          show (n + 1) + m - m = n + 1 by omega, mul_comm]
      rw [hdf, Nat.cast_mul, show n + (m + 1) = (n + 1) + m by omega, Nat.cast_add, Nat.cast_one]
      ring
  rw [hgen k (seqTrunc y (k + 1)) 0, zero_add, Nat.descFactorial_self,
    seqTrunc_coeff, ite_eq_left (Nat.lt_succ_self k)]

/-- **Universal `ν = 0` Taylor-ODE Valuation Bound** (all `d ≥ 1`, all places including wild):
for any monic `v`-integral series `c` of degree `d ≥ 1` and any formal root `y`,
`∀ k, v (seriesDiscCoeff c d 0) ^ k * v (k.factorial : K) * v (y k) ≤ 1`. -/
theorem series_ode_taylor_bound_nu_zero (v : Valuation K Γ₀)
    {d : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hd : 1 ≤ d)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    ∀ k : ℕ, v (seriesDiscCoeff c d 0) ^ k * v (k.factorial : K) * v (y k) ≤ 1 := by
  intro k
  by_cases hd1 : d = 1
  · subst hd1
    have hyk : v (y k) ≤ 1 := series_unitDisc_radius_bound_deg_one v hc_mon hc_val hroot k
    have hΔ0 : v (seriesDiscCoeff c 1 0) ≤ 1 := val_seriesDiscCoeff_le_one v hc_val 1 0
    calc v (seriesDiscCoeff c 1 0) ^ k * v (k.factorial : K) * v (y k)
        ≤ 1 * 1 * 1 :=
          mul_le_mul' (mul_le_mul' (pow_le_one' hΔ0 k) (val_natCast_le_one v k.factorial)) hyk
      _ = 1 := by simp
  · have hd2 : 2 ≤ d := by omega
    obtain ⟨M_iter, hM_val, hM_ode⟩ :=
      series_iterated_discriminant_ode v (N := k + 1) hd (by omega) hc_mon hc_val hroot
    set G := bivTrunc c (k + 1) d
    set Δ := G.resultant G.derivative d (d - 1)
    let i1 : Fin d := ⟨1, by omega⟩
    have h1 : (Polynomial.X : Polynomial K) ^ 1 ∣
        Δ ^ k * (Polynomial.derivative^[k] ((seqTrunc y (1 + k)) ^ (i1 : ℕ))) -
          ∑ j : Fin d, M_iter k i1 j * (seqTrunc y (1 + k)) ^ (j : ℕ) :=
      hM_ode k i1 1 (by omega)
    rw [pow_one, Polynomial.X_dvd_iff, Polynomial.coeff_sub, sub_eq_zero] at h1
    have hΔ_coeff0 : Δ.coeff 0 = seriesDiscCoeff c d 0 :=
      seriesDiscCoeff_eq_trunc c (d := d) (M := k + 1) (k := 0) (by omega)
    have hseq : seqTrunc y (1 + k) = seqTrunc y (k + 1) := by rw [Nat.add_comm]
    have hlhs : (Δ ^ k * (Polynomial.derivative^[k] ((seqTrunc y (1 + k)) ^ (i1 : ℕ)))).coeff 0 =
        seriesDiscCoeff c d 0 ^ k * ((k.factorial : K) * y k) := by
      rw [Polynomial.mul_coeff_zero]
      have hpow0 : (Δ ^ k).coeff 0 = Δ.coeff 0 ^ k := by
        simp only [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow]
      rw [hpow0, hΔ_coeff0]
      simp only [i1, pow_one, hseq, iterate_derivative_seqTrunc_coeff_zero]
    rw [hlhs] at h1
    have hval_eq : v (seriesDiscCoeff c d 0) ^ k * v (k.factorial : K) * v (y k) =
        v (∑ j : Fin d, M_iter k i1 j * (seqTrunc y (1 + k)) ^ (j : ℕ) |>.coeff 0) := by
      rw [← h1, map_mul, map_mul, map_pow, mul_assoc]
    rw [hval_eq, Polynomial.finsetSum_coeff]
    have hy0 : v (y 0) ≤ 1 := val_series_root_const_le_one v hd hc_mon hc_val hroot
    refine val_finset_sum_le v _ _ fun j _ => ?_
    have hpow_y0 : ((seqTrunc y (1 + k)) ^ (j : ℕ)).coeff 0 = (seqTrunc y (1 + k)).coeff 0 ^ (j : ℕ) := by
      simp only [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow]
    rw [Polynomial.mul_coeff_zero, hpow_y0, seqTrunc_coeff,
      ite_eq_left (by omega : 0 < 1 + k), map_mul, map_pow]
    calc v ((M_iter k i1 j).coeff 0) * v (y 0) ^ (j : ℕ)
        ≤ 1 * 1 := mul_le_mul' (hM_val k i1 j 0) (pow_le_one' hy0 _)
      _ = 1 := mul_one 1

end TaylorODEBound

/-! ### 3. Explicit General-Degree Eisenstein Radius Bound -/

section GeneralEisensteinBound

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

private lemma pow_le_pow_of_ge_one {a : Γ₀} (ha : 1 ≤ a) {m n : ℕ} (hmn : m ≤ n) :
    a ^ m ≤ a ^ n :=
  pow_le_pow_right₀ ha hmn

private lemma pow_le_pow_of_le_one_g0 {a : Γ₀} (ha : a ≤ 1) {m n : ℕ} (hmn : m ≤ n) :
    a ^ n ≤ a ^ m := by
  have hdiff : n = m + (n - m) := by omega
  rw [hdiff, pow_add]
  calc a ^ m * a ^ (n - m)
      ≤ a ^ m * 1 := mul_le_mul_of_nonneg_left (pow_le_one' ha _) zero_le
    _ = a ^ m := mul_one _

/-- **Explicit General-Degree Eisenstein Radius Bound** (all `d ≥ 1`, all `ν : ℕ`,
all non-archimedean places `v` including wild primes):
for any monic `v`-integral series `c` of degree `d ≥ 1` with `seriesDiscCoeff c d ν ≠ 0` and
`∀ k < ν, seriesDiscCoeff c d k = 0`, and any formal root `y`, let `M_pref` be any upper bound
with `1 ≤ M_pref` and `∀ k ≤ ν, v (y k) ≤ M_pref`. Then for **every** `n : ℕ`,
`v (y n) * v (seriesDiscCoeff c d ν) ^ (2 * n) ≤ M_pref ^ ((2 * d - 1) * (2 * n) + 1)`. -/
theorem series_general_eisenstein_radius_bound (v : Valuation K Γ₀)
    {d ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K} {M_pref : Γ₀}
    (hd : 1 ≤ d)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hΔ_ne : seriesDiscCoeff c d ν ≠ 0)
    (hΔ_lt : ∀ k < ν, seriesDiscCoeff c d k = 0)
    (hroot : ∀ M', (Polynomial.X : Polynomial K) ^ M' ∣ (bivTrunc c M' d).eval (seqTrunc y M'))
    (hM_ge : 1 ≤ M_pref)
    (hy_pre : ∀ k ≤ ν, v (y k) ≤ M_pref) :
    ∀ n : ℕ,
      v (y n) * v (seriesDiscCoeff c d ν) ^ (2 * n) ≤
        M_pref ^ ((2 * d - 1) * (2 * n) + 1) := by
  obtain ⟨r, hr_le, hderiv_zero, hcr_ne⟩ :=
    series_deriv_ord_le_nu hd hc_mon hΔ_ne hroot
  set c_r : K := ((bivTrunc c (r + 1) d).derivative.eval (seqTrunc y (r + 1))).coeff r
  have hcr_lb : v (seriesDiscCoeff c d ν) ≤ M_pref ^ (d - 1) * v c_r :=
    series_deriv_leading_val_ge v hd hc_mon hc_val hΔ_lt hroot hr_le hderiv_zero hcr_ne hM_ge
      (fun k hk => hy_pre k (by omega))
  have htail := series_hensel_tail_bound v hd hc_mon hc_val hroot hderiv_zero hM_ge
    (fun k hk => hy_pre k (by omega))
  have hΔ_le1 : v (seriesDiscCoeff c d ν) ≤ 1 := val_seriesDiscCoeff_le_one v hc_val d ν
  intro n
  by_cases hnr : n ≤ r
  · calc v (y n) * v (seriesDiscCoeff c d ν) ^ (2 * n)
        ≤ M_pref * 1 := mul_le_mul' (hy_pre n (by omega)) (pow_le_one' hΔ_le1 _)
      _ = M_pref ^ 1 := by rw [mul_one, pow_one]
      _ ≤ M_pref ^ ((2 * d - 1) * (2 * n) + 1) :=
          pow_le_pow_of_ge_one hM_ge (by omega)
  · push Not at hnr
    set k : ℕ := n - (r + 1)
    have hn_eq : n = r + 1 + k := by omega
    have h2k_le : 2 * k + 1 ≤ 2 * n := by omega
    have hΔ_pow : v (seriesDiscCoeff c d ν) ^ (2 * k + 1) ≤
        M_pref ^ ((d - 1) * (2 * k + 1)) * v c_r ^ (2 * k + 1) := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left' hcr_lb (2 * k + 1)
    have htail_k : v c_r ^ (2 * k + 1) * v (y n) ≤ M_pref ^ (d * (2 * k + 1)) := by
      have hk := htail k
      rw [← hn_eq, map_mul, map_pow] at hk
      exact hk
    calc v (y n) * v (seriesDiscCoeff c d ν) ^ (2 * n)
        ≤ v (y n) * v (seriesDiscCoeff c d ν) ^ (2 * k + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one_g0 hΔ_le1 h2k_le) zero_le
      _ ≤ v (y n) * (M_pref ^ ((d - 1) * (2 * k + 1)) * v c_r ^ (2 * k + 1)) :=
          mul_le_mul_of_nonneg_left hΔ_pow zero_le
      _ = M_pref ^ ((d - 1) * (2 * k + 1)) * (v c_r ^ (2 * k + 1) * v (y n)) := by
          rw [mul_left_comm, mul_comm (v (y n)) (v c_r ^ (2 * k + 1))]
      _ ≤ M_pref ^ ((d - 1) * (2 * k + 1)) * M_pref ^ (d * (2 * k + 1)) :=
          mul_le_mul_of_nonneg_left htail_k zero_le
      _ = M_pref ^ ((d - 1) * (2 * k + 1) + d * (2 * k + 1)) := (pow_add _ _ _).symm
      _ ≤ M_pref ^ ((2 * d - 1) * (2 * n) + 1) := by
          refine pow_le_pow_of_ge_one hM_ge ?_
          have hadd_eq : (d - 1) * (2 * k + 1) + d * (2 * k + 1) = (2 * d - 1) * (2 * k + 1) := by
            have : (d - 1) + d = 2 * d - 1 := by omega
            rw [← add_mul, this]
          rw [hadd_eq]
          exact le_trans (Nat.mul_le_mul_left (2 * d - 1) h2k_le) (Nat.le_succ _)

/-- **Explicit Strictly Positive `v`-Adic Radius of Convergence** (all `d ≥ 1`, all `ν : ℕ`,
all finite places `v` of any number field `K`):
every formal root `y` of a monic `v`-integral series `c` with `seriesDiscCoeff c d ν ≠ 0` and
`∀ k < ν, seriesDiscCoeff c d k = 0` has a strictly positive `v`-adic radius of convergence. -/
theorem series_positive_radius_of_disc_ne_zero
    {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {d ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hd : 1 ≤ d)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v.valuation K (c j k) ≤ 1)
    (hΔ_ne : seriesDiscCoeff c d ν ≠ 0)
    (hΔ_lt : ∀ k < ν, seriesDiscCoeff c d k = 0)
    (hroot : ∀ M', (Polynomial.X : Polynomial K) ^ M' ∣ (bivTrunc c M' d).eval (seqTrunc y M')) :
    ∃ (ρ B : WithZero (Multiplicative ℤ)),
      0 < ρ ∧ ∀ n : ℕ, v.valuation K (y n) * ρ ^ n ≤ B := by
  let M_pref : WithZero (Multiplicative ℤ) :=
    max 1 ((Finset.range (ν + 1)).sup (fun k => v.valuation K (y k)))
  have hM_ge : 1 ≤ M_pref := le_max_left _ _
  have hy_pre : ∀ k ≤ ν, v.valuation K (y k) ≤ M_pref := fun k hk =>
    le_trans (Finset.le_sup (f := fun k => v.valuation K (y k)) (Finset.mem_range.mpr (by omega)))
      (le_max_right _ _)
  have hM_ne : M_pref ≠ 0 := ne_of_gt (lt_of_lt_of_le (WithZero.zero_lt_coe 1) hM_ge)
  have hΔ_pos : 0 < v.valuation K (seriesDiscCoeff c d ν) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff (v.valuation K)).mpr hΔ_ne)
  let ρ : WithZero (Multiplicative ℤ) :=
    v.valuation K (seriesDiscCoeff c d ν) ^ 2 * (M_pref⁻¹) ^ (4 * d - 2)
  refine ⟨ρ, M_pref, mul_pos (pow_pos hΔ_pos 2) (pow_pos (inv_pos.mpr (lt_of_lt_of_le (WithZero.zero_lt_coe 1) hM_ge)) _),
    fun n => ?_⟩
  have hbound := series_general_eisenstein_radius_bound (v.valuation K) hd hc_mon hc_val
    hΔ_ne hΔ_lt hroot hM_ge hy_pre n
  have hexp : (4 * d - 2) * n = (2 * d - 1) * (2 * n) := by
    rw [show 4 * d - 2 = (2 * d - 1) * 2 by omega, mul_assoc]
  have hmul : v.valuation K (y n) * ρ ^ n =
      (v.valuation K (y n) * v.valuation K (seriesDiscCoeff c d ν) ^ (2 * n)) *
        (M_pref⁻¹) ^ ((2 * d - 1) * (2 * n)) := by
    simp only [ρ, mul_pow, ← pow_mul, hexp, mul_assoc]
  rw [hmul]
  calc (v.valuation K (y n) * v.valuation K (seriesDiscCoeff c d ν) ^ (2 * n)) *
          (M_pref⁻¹) ^ ((2 * d - 1) * (2 * n))
      ≤ M_pref ^ ((2 * d - 1) * (2 * n) + 1) * (M_pref⁻¹) ^ ((2 * d - 1) * (2 * n)) :=
        mul_le_mul_of_nonneg_right hbound zero_le
    _ = M_pref * (M_pref * M_pref⁻¹) ^ ((2 * d - 1) * (2 * n)) := by
        rw [pow_succ, mul_pow, mul_comm (M_pref ^ ((2 * d - 1) * (2 * n))) M_pref, mul_assoc]
    _ = M_pref := by rw [mul_inv_cancel₀ hM_ne, one_pow, mul_one]

end GeneralEisensteinBound

end Smale5
