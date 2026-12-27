/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.CornerDecay
import Smale5.Series.Cubic.Rigidity
import Smale5.Series.GaussIntegrality

/-!
# A split cubic corner must have zero reduced discriminant

This uses neither a bound on the growth of the root nor geometric decay.
The unit-leading case is excluded even for the older weak corner model.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.ResidueNewton
open Polynomial
variable {d : ℕ} (M : StrictUnitLeadingCornerModel d)

/-- Only the coefficient of index ν can survive in the reduced resultant. -/
theorem corner_reduced_resultant_monomial :
    ∃ G : Polynomial (Polynomial (Constants M)), ReducesTo M G ∧
      ∃ D : Constants M, (D = 0 ↔ M.w.valuation M.L (seriesDiscCoeff M.c₁ d M.ν) < 1) ∧
        G.resultant G.derivative d (d - 1) = C D * X^M.ν := by
  obtain ⟨G, hg, hres⟩ := exists_residueBivPolynomial_seriesDiscCoeff_of_fixed_tail
    (d := d) (M.w.valuation M.L) (d*M.a) M.hc₁_val
    (cornerModel_all_coeffs_eventuallyValLt_one_explicit M)
  let v := M.w.valuation M.L
  let x : ℕ → CoeffRing M := fun k =>
    ⟨seriesDiscCoeff M.c₁ d k, (Valuation.mem_valuationSubring_iff _ _).mpr
      (val_seriesDiscCoeff_le_one v M.hc₁_val d k)⟩
  let r := IsLocalRing.residue (CoeffRing M)
  have hz (k : ℕ) : r (x k) = 0 ↔ v (seriesDiscCoeff M.c₁ d k) < 1 :=
    (IsLocalRing.residue_eq_zero_iff (x k)).trans (Valuation.mem_maximalIdeal_iff _ v)
  refine ⟨G, hg, r (x M.ν), hz M.ν, ?_⟩
  apply Polynomial.ext
  intro k
  rw [← hres k, coeff_C_mul_X_pow]
  by_cases hk : k = M.ν
  · subst k
    simp only
    rfl
  · rw [ite_eq_right (by omega)]
    apply (hz k).mpr
    rcases lt_or_gt_of_ne hk with h | h
    · rw [M.hΔ₁_str.2.1 k h, map_zero]
      exact zero_lt_one
    · exact lt_of_lt_of_le (M.hΔ₁_str.2.2 k h)
        (val_seriesDiscCoeff_le_one v M.hc₁_val d M.ν)

theorem corner_cast_ne_zero (n : ℕ) (hn : 0 < n) (hnd : n ≤ d) :
    (n : Constants M) ≠ 0 := by
  obtain ⟨x, hx, hr⟩ :=
    residue_natCast_ne_zero_of_factorial_unit (M.w.valuation M.L) hn hnd M.hwfac
  have he : x = (n : CoeffRing M) := by
    apply Subtype.ext
    simpa using hx
  simpa [he, CoeffRing, Constants] using hr

variable (N : StrictUnitLeadingCornerModel 3)

theorem reduced_cubic_form {G : Polynomial (Polynomial (Constants N))}
    (hg : ReducesTo N G) :
    G = X^3 + C (G.coeff 1) * X + C (G.coeff 0) := by
  obtain ⟨hm, hd, ht⟩ := reduction_monic_depressed N hg
  have htop : G.coeff 3 = 1 := (congrArg G.coeff hd.symm).trans hm.coeff_natDegree
  have h2 : G.coeff 2 = 0 := ht
  apply Polynomial.ext
  intro i
  rw [coeff_add, coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
  rcases i with _ | _ | _ | _ | i
  · simp
  · simp
  · simp [h2]
  · simp [htop]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < i + 4)]
    simp

theorem reduced_cubic_nonconstant {G : Polynomial (Polynomial (Constants N))}
    (hg : ReducesTo N G) : 0 < (G.coeff 1).natDegree + (G.coeff 0).natDegree := by
  obtain ⟨j, hj, k, hk, hu⟩ := N.htop_unit
  have hpos : 0 < k := by
    by_contra h
    have h' : k = 0 := by omega
    rw [h', mul_zero] at hk
    exact (Nat.mul_pos (Nat.sub_pos_of_lt hj) N.ha).ne hk
  have hn := (coeff_nonzero_iff_unit N hg hj k).mpr hu
  have hle := le_natDegree_of_ne_zero hn
  interval_cases j
  · omega
  · omega
  · have h2 : G.coeff 2 = 0 := (reduction_monic_depressed N hg).2.2
    exact (hn (by rw [h2, coeff_zero])).elim

theorem cubic_discriminant_nonunit (hs : SplitCorner N) :
    N.w.valuation N.L (seriesDiscCoeff N.c₁ 3 N.ν) < 1 := by
  obtain ⟨G, hg, D, hz, he⟩ := corner_reduced_resultant_monomial N
  let P := G.coeff 1
  let Q := G.coeff 0
  have hres : C (4 : Constants N) * P^3 + C (27 : Constants N) * Q^2 = C D * X^N.ν := by
    have hform : G = X^3 + C P * X + C Q := reduced_cubic_form N hg
    rw [hform] at he
    rw [map_ofNat, map_ofNat]
    exact (resultant_depressed_cubic P Q).symm.trans he
  have h0 : P.eval 0 ≠ 0 ∨ Q.eval 0 ≠ 0 := by
    obtain ⟨j,hj,hu⟩ := hs.2
    have hn := (coeff_nonzero_iff_unit N hg hj 0).mpr hu
    rw [coeff_zero_eq_eval_zero] at hn
    interval_cases j
    · exact Or.inr hn
    · exact Or.inl hn
    · have h2 : G.coeff 2 = 0 := (reduction_monic_depressed N hg).2.2
      exact (hn (by rw [h2, eval_zero])).elim
  have h2 : (2 : Constants N) ≠ 0 := by simpa using corner_cast_ne_zero N 2 (by decide) (by decide)
  have h3 : (3 : Constants N) ≠ 0 := by simpa using corner_cast_ne_zero N 3 (by decide) le_rfl
  have h4 : (4 : Constants N) ≠ 0 := by
    rw [show (4 : Constants N) = 2^2 by norm_num]
    exact pow_ne_zero _ h2
  have h27 : (27 : Constants N) ≠ 0 := by
    rw [show (27 : Constants N) = 3^3 by norm_num]
    exact pow_ne_zero _ h3
  apply hz.mp
  by_contra hD
  exact (reduced_cubic_nonconstant N hg).ne'
    (CubicRigidity.degree_sum_zero h2 h3 h4 h27 hD h0 hres)

/-- In a split corner both the degree-zero row and the highest face
must be visible in the coefficient of Y. -/
theorem cubic_linear_units (hs : SplitCorner N) :
    N.w.valuation N.L (N.c₁ 1 0) = 1 ∧
    ∃ k : ℕ, 0 < k ∧ N.w.valuation N.L (N.c₁ 1 k) = 1 := by
  obtain ⟨G, hg, D, hz, he⟩ := corner_reduced_resultant_monomial N
  let P := G.coeff 1
  let Q := G.coeff 0
  have hres : C (4 : Constants N) * P^3 + C (27 : Constants N) * Q^2 = C D * X^N.ν := by
    have hform : G = X^3 + C P * X + C Q := reduced_cubic_form N hg
    rw [hform] at he
    rw [map_ofNat, map_ofNat]
    exact (resultant_depressed_cubic P Q).symm.trans he
  have h0 : P.eval 0 ≠ 0 ∨ Q.eval 0 ≠ 0 := by
    obtain ⟨j,hj,hu⟩ := hs.2
    have hn := (coeff_nonzero_iff_unit N hg hj 0).mpr hu
    rw [coeff_zero_eq_eval_zero] at hn
    interval_cases j
    · exact Or.inr hn
    · exact Or.inl hn
    · have h2 : G.coeff 2 = 0 := (reduction_monic_depressed N hg).2.2
      exact (hn (by rw [h2, eval_zero])).elim
  have h2 : (2 : Constants N) ≠ 0 := by simpa using corner_cast_ne_zero N 2 (by decide) (by decide)
  have h3 : (3 : Constants N) ≠ 0 := by simpa using corner_cast_ne_zero N 3 (by decide) le_rfl
  have h4 : (4 : Constants N) ≠ 0 := by
    rw [show (4 : Constants N) = 2^2 by norm_num]
    exact pow_ne_zero _ h2
  have h27 : (27 : Constants N) ≠ 0 := by
    rw [show (27 : Constants N) = 3^3 by norm_num]
    exact pow_ne_zero _ h3
  have hd : D = 0 := hz.mpr (cubic_discriminant_nonunit N hs)
  rw [hd, map_zero, zero_mul] at hres
  have hp0 : P.eval 0 ≠ 0 := by
    intro hp
    have hq := h0.resolve_left (not_not.mpr hp)
    have h := congrArg (eval (0 : Constants N)) hres
    simp [hp, h27, hq] at h
  have hpdeg : 0 < P.natDegree := by
    have heq := congrArg natDegree (eq_neg_of_add_eq_zero_left hres)
    rw [natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr h4), natDegree_neg,
      natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr h27), natDegree_pow, natDegree_pow] at heq
    have hpos : 0 < P.natDegree + Q.natDegree := reduced_cubic_nonconstant N hg
    omega
  constructor
  · apply (coeff_nonzero_iff_unit N hg (by decide : 1 < 3) 0).mp
    rw [coeff_zero_eq_eval_zero]
    exact hp0
  · refine ⟨P.natDegree, hpdeg, (coeff_nonzero_iff_unit N hg (by decide : 1 < 3) _).mp ?_⟩
    exact leadingCoeff_ne_zero.mpr (fun h => hp0 (by unfold P; rw [h, eval_zero]))

end Smale5.ResidueNewton
