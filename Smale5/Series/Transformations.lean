import Smale5.Series.UnitDiscDescent
import Smale5.Local.GeneralRootAndODEBounds

/-! # Changes of variables in a power series equation

Translations and rescalings control the discriminant and the formal roots in the
low-degree and Newton polygon arguments.
-/

namespace Smale5

section SeriesScaleY

variable {K : Type*} [Field K]

/-- Power-series `Y`-scaling `G₁(T, Z) = π^(-d) * G(T, π * Z)` at the coefficient level. -/
noncomputable def seriesScaleY (π : K) (d : ℕ) (c : ℕ → ℕ → K) : ℕ → ℕ → K :=
  fun j k => if j ≤ d then π⁻¹ ^ (d - j) * c j k else 0

lemma bivTrunc_seriesScaleY (π : K) {d M : ℕ} {c : ℕ → ℕ → K}
    (hc_mon : IsMonicSeries c d) (hM : 1 ≤ M) :
    bivTrunc (seriesScaleY π d c) M d = scaleY π d (bivTrunc c M d) := by
  ext j k
  rw [bivTrunc_coeff_coeff, scaleY, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.finsetSum_coeff, Polynomial.coeff_add]
  by_cases hj : j < d
  · rw [ite_eq_right (by omega : j ≠ d), Polynomial.coeff_zero, zero_add, Finset.sum_eq_single j]
    · simp only [Polynomial.coeff_monomial, ↓reduceIte, Polynomial.coeff_C_mul,
        bivTrunc_coeff_coeff, seriesScaleY, show j ≤ d by omega, true_and]
      by_cases hk : k < M <;> simp [hk]
    · intro i _ hi
      rw [Polynomial.coeff_monomial, ite_eq_right hi]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr hj))
  · by_cases hjeq : j = d
    · subst hjeq
      rw [ite_eq_left rfl, Polynomial.coeff_one, Finset.sum_eq_zero]
      · rw [Polynomial.coeff_zero, add_zero]
        by_cases hk : k < M
        · rw [ite_eq_left ⟨le_refl _, hk⟩]
          simp only [seriesScaleY, le_refl, ↓reduceIte, Nat.sub_self, pow_zero, one_mul, hc_mon.1 k]
        · rw [ite_eq_right (fun h => hk h.2), ite_eq_right (by omega : k ≠ 0)]
      · intro i hi
        have hi_lt : i < j := Finset.mem_range.mp hi
        rw [Polynomial.coeff_monomial, ite_eq_right (by omega : i ≠ j)]
    · rw [ite_eq_right (fun h => hj (by omega)), ite_eq_right hjeq, Polynomial.coeff_zero,
        zero_add, Finset.sum_eq_zero]
      · rw [Polynomial.coeff_zero]
      · intro i hi
        have hi_lt : i < d := Finset.mem_range.mp hi
        rw [Polynomial.coeff_monomial, ite_eq_right (by omega : i ≠ j)]

lemma isMonicSeries_seriesScaleY {π : K} {d : ℕ} {c : ℕ → ℕ → K}
    (hc_mon : IsMonicSeries c d) :
    IsMonicSeries (seriesScaleY π d c) d := by
  refine ⟨fun k => ?_, fun j hj k => ?_⟩
  · simp only [seriesScaleY, le_refl, ↓reduceIte, Nat.sub_self, pow_zero, one_mul, hc_mon.1 k]
  · simp only [seriesScaleY, show ¬ j ≤ d by omega, ↓reduceIte]

/-- Power-series `Y`-scaling preserves `IsMonicSeries`, scales `seriesDiscCoeff` by
`π ^ (-d * (d - 1))`, preserves the unit-discriminant condition with the same order `ν`,
and maps formal roots `y` to `fun n => π⁻¹ * y n`. -/
theorem seriesScaleY_unitDisc {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {d ν : ℕ} {π : K} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hd : 1 ≤ d) (hπ : π ≠ 0)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j < d, ∀ k, v (c j k) ≤ v π ^ (d - j))
    (hΔ_ne : seriesDiscCoeff c d ν ≠ 0)
    (hΔ_lt : ∀ k < ν, seriesDiscCoeff c d k = 0)
    (hΔ_unit : ∀ k, v (seriesDiscCoeff c d k) ≤ v (seriesDiscCoeff c d ν))
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    let c₁ := seriesScaleY π d c
    let y₁ := fun n => π⁻¹ * y n
    IsMonicSeries c₁ d ∧
    (∀ j k, v (c₁ j k) ≤ 1) ∧
    (∀ k, seriesDiscCoeff c₁ d k = π⁻¹ ^ (d * (d - 1)) * seriesDiscCoeff c d k) ∧
    seriesDiscCoeff c₁ d ν ≠ 0 ∧
    (∀ k < ν, seriesDiscCoeff c₁ d k = 0) ∧
    (∀ k, v (seriesDiscCoeff c₁ d k) ≤ v (seriesDiscCoeff c₁ d ν)) ∧
    (∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c₁ M d).eval (seqTrunc y₁ M)) := by
  intro c₁ y₁
  have hc₁_mon : IsMonicSeries c₁ d := isMonicSeries_seriesScaleY hc_mon
  have hc₁_val : ∀ j k, v (c₁ j k) ≤ 1 := by
    intro j k
    simp only [c₁, seriesScaleY]
    split_ifs with hj
    · by_cases hjeq : j = d
      · subst hjeq
        simp only [Nat.sub_self, pow_zero, one_mul, hc_mon.1 k]
        split_ifs <;> simp
      · have hjlt : j < d := by omega
        rw [map_mul, map_pow, map_inv₀]
        have hvπ_ne : v π ≠ 0 := (Valuation.ne_zero_iff v).mpr hπ
        have h1 := mul_le_mul_of_nonneg_left (hc_val j hjlt k)
          (zero_le : 0 ≤ (v π)⁻¹ ^ (d - j))
        rwa [← mul_pow, inv_mul_cancel₀ hvπ_ne, one_pow] at h1
    · simp
  have hdisc_eq : ∀ k, seriesDiscCoeff c₁ d k = π⁻¹ ^ (d * (d - 1)) * seriesDiscCoeff c d k := by
    intro k
    unfold seriesDiscCoeff
    dsimp only
    rw [bivTrunc_seriesScaleY π hc_mon (by omega)]
    set G := bivTrunc c (k + 1) d
    have hG_mon : G.Monic := bivTrunc_monic hc_mon (by omega)
    have hG_deg : G.natDegree = d := bivTrunc_natDegree hc_mon (by omega)
    have hG_val : ∀ j < d, ∀ t, v ((G.coeff j).coeff t) ≤ v π ^ (d - j) := by
      intro j hj t
      rw [bivTrunc_coeff_coeff]
      split_ifs
      · exact hc_val j hj t
      · simp
    have hG1_eq : scaleY π d G =
        Polynomial.C (Polynomial.C (π⁻¹ ^ d)) * G.comp (Polynomial.C (Polynomial.C π) * Polynomial.X) := by
      refine Polynomial.ext fun j => ?_
      rw [scaleY, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul, Polynomial.comp, Polynomial.eval₂_eq_sum_range,
        Polynomial.finsetSum_coeff]
      by_cases hj : j < d
      · rw [ite_eq_right (by omega : j ≠ d), zero_add, Finset.sum_eq_single j]
        · simp only [Polynomial.coeff_monomial, ↓reduceIte]
          rw [Finset.sum_eq_single j]
          · rw [mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one, ← mul_assoc, mul_right_comm,
              ← Polynomial.C_pow, ← map_mul]
            congr 2
            have hsplit : π⁻¹ ^ d * π ^ j = π⁻¹ ^ (d - j) * (π⁻¹ ^ j * π ^ j) := by
              rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_of_lt hj)]
            rw [hsplit, ← mul_pow, inv_mul_cancel₀ hπ, one_pow, mul_one]
          · intro i _ hi
            rw [mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow, ite_eq_right hi.symm, mul_zero, mul_zero]
          · intro hnot
            exact False.elim (hnot (Finset.mem_range.mpr (by rw [hG_deg]; omega)))
        · intro i _ hi; rw [Polynomial.coeff_monomial, ite_eq_right hi]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hj))
      · by_cases hjeq : j = d
        · subst hjeq
          rw [ite_eq_left rfl, Finset.sum_eq_zero, add_zero]
          · rw [Finset.sum_eq_single j]
            · rw [mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
              have htop : G.coeff j = 1 := by
                rw [← hG_deg, ← Polynomial.leadingCoeff, hG_mon.leadingCoeff]
              rw [htop, one_mul, ← Polynomial.C_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ hπ,
                one_pow, map_one]
            · intro i _ hi
              rw [mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_pow, ite_eq_right hi.symm, mul_zero, mul_zero]
            · intro hnot
              exact False.elim (hnot (Finset.mem_range.mpr (by rw [hG_deg]; omega)))
          · intro i hi
            have hi_lt : i < j := Finset.mem_range.mp hi
            rw [Polynomial.coeff_monomial, ite_eq_right (by omega : i ≠ j)]
        · rw [ite_eq_right hjeq, zero_add, Finset.sum_eq_zero, Finset.sum_eq_zero, mul_zero]
          · intro i hi
            have hi_lt : i < G.natDegree + 1 := Finset.mem_range.mp hi
            rw [mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow, ite_eq_right (by omega : j ≠ i), mul_zero, mul_zero]
          · intro i hi
            have hi_lt : i < d := Finset.mem_range.mp hi
            rw [Polynomial.coeff_monomial, ite_eq_right (by omega : i ≠ j)]
    -- The chain rule gives the derivative after rescaling. Apply the resultant scaling
    -- identities to the two factors.
    have hG1_deriv : (scaleY π d G).derivative =
        Polynomial.C (Polynomial.C (π⁻¹ ^ (d - 1))) *
          G.derivative.comp (Polynomial.C (Polynomial.C π) * Polynomial.X) := by
      rw [hG1_eq, Polynomial.derivative_C_mul, Polynomial.derivative_comp,
        Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one]
      have hpow : Polynomial.C (Polynomial.C (π⁻¹ ^ d)) * Polynomial.C (Polynomial.C π) =
          Polynomial.C (Polynomial.C (π⁻¹ ^ (d - 1))) := by
        rw [← map_mul, ← map_mul]
        congr 2
        have h1 : d = (d - 1) + 1 := by omega
        conv_lhs => rw [h1, pow_succ, mul_assoc, inv_mul_cancel₀ hπ, mul_one]
      rw [← mul_assoc, hpow]
    -- Prove `(scaleY π d G).resultant (scaleY π d G).derivative d (d - 1) = C (π⁻¹ ^ (d * (d - 1))) * G.resultant G.derivative d (d - 1)`.
    have hres_poly : (scaleY π d G).resultant (scaleY π d G).derivative d (d - 1) =
        Polynomial.C (π⁻¹ ^ (d * (d - 1))) * G.resultant G.derivative d (d - 1) := by
      -- Prove the exact Sylvester matrix conjugation identity:
      -- `sylvester (scaleY π d G) (scaleY π d G)' d (d - 1) = D_row * sylvester G G' d (d - 1) * D_col`.
      rw [Polynomial.resultant, Polynomial.resultant]
      set A := Polynomial.sylvester (scaleY π d G) (scaleY π d G).derivative d (d - 1)
      set B := Polynomial.sylvester G G.derivative d (d - 1)
      let rowScale : Fin (d + (d - 1)) → Polynomial K := fun i => Polynomial.C (π ^ i.1)
      let colScale : Fin (d + (d - 1)) → Polynomial K := fun j =>
        Fin.addCases (fun c => Polynomial.C (π⁻¹ ^ (d - 1 + c.1)))
          (fun c => Polynomial.C (π⁻¹ ^ (d + c.1))) j
      have hAB : A = Matrix.diagonal rowScale * B * Matrix.diagonal colScale := by
        funext i j
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · rw [Matrix.diagonal_apply_eq, Matrix.mul_apply, Finset.sum_eq_single i]
          · rw [Matrix.diagonal_apply_eq]
            refine Fin.addCases (fun c => ?_) (fun c => ?_) j
            · simp only [A, B, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left,
                Set.mem_Icc, rowScale, colScale]
              split_ifs with h
              · have hc_eq : ((scaleY π d G).derivative).coeff (i.1 - c.1) =
                    Polynomial.C (π⁻¹ ^ (d - 1 - (i.1 - c.1))) * G.derivative.coeff (i.1 - c.1) := by
                  rw [hG1_deriv, Polynomial.coeff_C_mul, Polynomial.comp, Polynomial.eval₂_eq_sum_range,
                    Polynomial.finsetSum_coeff]
                  by_cases hlt : i.1 - c.1 < G.derivative.natDegree + 1
                  · rw [Finset.sum_eq_single (i.1 - c.1)]
                    · rw [mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
                        Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one, ← mul_assoc, mul_right_comm,
                        ← Polynomial.C_pow, ← map_mul]
                      congr 2
                      have hsub : i.1 - c.1 ≤ d - 1 := by omega
                      have hsplit : π⁻¹ ^ (d - 1) * π ^ (i.1 - c.1) =
                          π⁻¹ ^ (d - 1 - (i.1 - c.1)) * (π⁻¹ ^ (i.1 - c.1) * π ^ (i.1 - c.1)) := by
                        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hsub]
                      rw [hsplit, ← mul_pow, inv_mul_cancel₀ hπ, one_pow, mul_one]
                    · intro r _ hr
                      rw [mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
                        Polynomial.coeff_X_pow, ite_eq_right hr.symm, mul_zero, mul_zero]
                    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hlt))
                  · rw [Finset.sum_eq_zero, mul_zero,
                      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G.derivative.natDegree < i.1 - c.1),
                      mul_zero]
                    intro r hr
                    have hr_lt := Finset.mem_range.mp hr
                    rw [mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
                      Polynomial.coeff_X_pow, ite_eq_right (by omega : i.1 - c.1 ≠ r), mul_zero, mul_zero]
                rw [hc_eq]
                have hpow_eq : Polynomial.C (π ^ i.1) * G.derivative.coeff (i.1 - c.1) *
                    Polynomial.C (π⁻¹ ^ (d - 1 + c.1)) =
                    Polynomial.C (π⁻¹ ^ (d - 1 - (i.1 - c.1))) * G.derivative.coeff (i.1 - c.1) := by
                  rw [mul_right_comm, ← map_mul]
                  congr 2
                  have hle : i.1 ≤ d - 1 + c.1 := by omega
                  have hsub : d - 1 + c.1 - i.1 = d - 1 - (i.1 - c.1) := by omega
                  rw [← hsub]
                  have hsplit : π⁻¹ ^ (d - 1 + c.1) = π⁻¹ ^ i.1 * π⁻¹ ^ (d - 1 + c.1 - i.1) := by
                    rw [← pow_add, Nat.add_sub_of_le hle]
                  rw [hsplit, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hπ, one_pow, one_mul]
                exact hpow_eq.symm
              · ring
            · simp only [A, B, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right,
                Set.mem_Icc, rowScale, colScale]
              split_ifs with h
              · have hc_eq : (scaleY π d G).coeff (i.1 - c.1) =
                    Polynomial.C (π⁻¹ ^ (d - (i.1 - c.1))) * G.coeff (i.1 - c.1) := by
                  rw [scaleY, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
                  by_cases hlt : i.1 - c.1 < d
                  · rw [ite_eq_right (by omega : i.1 - c.1 ≠ d), zero_add, Finset.sum_eq_single (i.1 - c.1)]
                    · simp
                    · intro r _ hr; rw [Polynomial.coeff_monomial, ite_eq_right hr]
                    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hlt))
                  · have heq : i.1 - c.1 = d := by omega
                    rw [heq, ite_eq_left rfl, Finset.sum_eq_zero, add_zero, Nat.sub_self, pow_zero,
                      map_one, one_mul, ← hG_deg, ← Polynomial.leadingCoeff, hG_mon.leadingCoeff]
                    intro r hr
                    have hr_lt : r < d := Finset.mem_range.mp hr
                    rw [Polynomial.coeff_monomial, ite_eq_right (by omega : r ≠ d)]
                rw [hc_eq]
                have hpow_eq : Polynomial.C (π ^ i.1) * G.coeff (i.1 - c.1) *
                    Polynomial.C (π⁻¹ ^ (d + c.1)) =
                    Polynomial.C (π⁻¹ ^ (d - (i.1 - c.1))) * G.coeff (i.1 - c.1) := by
                  rw [mul_right_comm, ← map_mul]
                  congr 2
                  have hle : i.1 ≤ d + c.1 := by omega
                  have hsub : d + c.1 - i.1 = d - (i.1 - c.1) := by omega
                  rw [← hsub]
                  have hsplit : π⁻¹ ^ (d + c.1) = π⁻¹ ^ i.1 * π⁻¹ ^ (d + c.1 - i.1) := by
                    rw [← pow_add, Nat.add_sub_of_le hle]
                  rw [hsplit, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hπ, one_pow, one_mul]
                exact hpow_eq.symm
              · ring
          · intro r _ hr; rw [Matrix.diagonal_apply_ne _ (Ne.symm hr), zero_mul]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
        · intro r _ hr; rw [Matrix.diagonal_apply_ne _ hr, mul_zero]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      rw [hAB, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
      have hprod_row : ∏ i : Fin (d + (d - 1)), rowScale i =
          Polynomial.C (π ^ (∑ i : Fin (d + (d - 1)), i.1)) := by
        simp only [rowScale, ← map_prod, Finset.prod_pow_eq_pow_sum]
      have hprod_col : ∏ j : Fin (d + (d - 1)), colScale j =
          Polynomial.C (π⁻¹ ^ ((∑ c : Fin d, (d - 1 + c.1)) + (∑ c : Fin (d - 1), (d + c.1)))) := by
        rw [Fin.prod_univ_add]
        simp only [colScale, Fin.addCases_left, Fin.addCases_right, ← map_prod,
          Finset.prod_pow_eq_pow_sum, ← map_mul, ← pow_add]
      rw [hprod_row, hprod_col]
      have hsum_eq : (∑ c : Fin d, (d - 1 + c.1)) + (∑ c : Fin (d - 1), (d + c.1)) =
          (∑ i : Fin (d + (d - 1)), i.1) + d * (d - 1) := by
        rw [Fin.sum_univ_add]
        have h1 : ∑ c : Fin d, (d - 1 + c.1) = d * (d - 1) + ∑ c : Fin d, c.1 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have h2 : ∑ c : Fin (d - 1), (d + c.1) = ∑ c : Fin (d - 1), (d + c.1) := rfl
        have h3 : ∑ c : Fin (d - 1), ((Fin.natAdd d c : Fin (d + (d - 1))).1) =
            ∑ c : Fin (d - 1), (d + c.1) := by
          refine Finset.sum_congr rfl fun c _ => rfl
        have h4 : ∑ c : Fin d, ((Fin.castAdd (d - 1) c : Fin (d + (d - 1))).1) =
            ∑ c : Fin d, c.1 := by
          refine Finset.sum_congr rfl fun c _ => rfl
        rw [h1, h3, h4]; omega
      rw [hsum_eq, pow_add, mul_right_comm, ← map_mul]
      have hcancel : π ^ (∑ i : Fin (d + (d - 1)), i.1) *
          (π⁻¹ ^ (∑ i : Fin (d + (d - 1)), i.1) * π⁻¹ ^ (d * (d - 1))) = π⁻¹ ^ (d * (d - 1)) := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hπ, one_pow, one_mul]
      rw [hcancel]
    rw [hres_poly, Polynomial.coeff_C_mul]
  have hΔ₁_ne : seriesDiscCoeff c₁ d ν ≠ 0 := by
    rw [hdisc_eq ν]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hπ)) hΔ_ne
  have hΔ₁_lt : ∀ k < ν, seriesDiscCoeff c₁ d k = 0 := by
    intro k hk; rw [hdisc_eq k, hΔ_lt k hk, mul_zero]
  have hΔ₁_unit : ∀ k, v (seriesDiscCoeff c₁ d k) ≤ v (seriesDiscCoeff c₁ d ν) := by
    intro k
    rw [hdisc_eq k, hdisc_eq ν, map_mul, map_mul]
    exact mul_le_mul_of_nonneg_left (hΔ_unit k) zero_le
  have hroot₁ : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c₁ M d).eval (seqTrunc y₁ M) := by
    intro M
    have htrunc : seqTrunc y₁ M = Polynomial.C π⁻¹ * seqTrunc y M := by
      ext k
      rw [Polynomial.coeff_C_mul, seqTrunc_coeff, seqTrunc_coeff]
      split_ifs <;> simp [y₁]
    by_cases hM : M = 0
    · subst hM; simp
    rw [htrunc, bivTrunc_seriesScaleY π hc_mon (by omega)]
    have hev : (scaleY π d (bivTrunc c M d)).eval (Polynomial.C π⁻¹ * seqTrunc y M) =
        Polynomial.C (π⁻¹ ^ d) * (bivTrunc c M d).eval (seqTrunc y M) := by
      rw [scaleY, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_finsetSum,
        Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (bivTrunc_natDegree_le c M d)),
        Finset.sum_range_succ, bivTrunc_coeff_top hc_mon (by omega), one_mul,
        mul_add, Finset.mul_sum, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj_le : j ≤ d := le_of_lt (Finset.mem_range.mp hj)
        rw [Polynomial.eval_monomial, mul_pow, ← Polynomial.C_pow]
        have h1 : Polynomial.C (π⁻¹ ^ (d - j)) * Polynomial.C (π⁻¹ ^ j) =
            Polynomial.C (π⁻¹ ^ d) := by
          rw [← map_mul, ← pow_add, Nat.sub_add_cancel hj_le]
        rw [← h1]; ring
      · rw [mul_pow, ← Polynomial.C_pow]
    rw [hev]
    exact dvd_mul_of_dvd_right (hroot M) _
  exact ⟨hc₁_mon, hc₁_val, hdisc_eq, hΔ₁_ne, hΔ₁_lt, hΔ₁_unit, hroot₁⟩

end SeriesScaleY

section SeriesRamifyT

variable {R : Type*} [CommRing R]

private lemma seqTrunc_natDegree_le_st {R : Type*} [Semiring R] (f : ℕ → R) (M : ℕ) :
    (seqTrunc f M).natDegree ≤ M :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
    rw [seqTrunc_coeff, ite_eq_right (by omega)]

private lemma map_resultant_hom_st {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f g : Polynomial R) (m n : ℕ) :
    φ (f.resultant g m n) = (f.map φ).resultant (g.map φ) m n := by
  rw [Polynomial.resultant, Polynomial.resultant, RingHom.map_det]
  congr 1
  funext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.sylvester, Matrix.of_apply]
  refine Fin.addCases (fun c => ?_) (fun c => ?_) j <;>
    simp only [Fin.addCases_left, Fin.addCases_right] <;>
    split_ifs <;> simp [Polynomial.coeff_map]

/-- Power-series `T`-ramification `G₁(U, Y) = G(U ^ e, Y)` at the coefficient level (`e ≥ 1`). -/
def seriesRamifyT (e : ℕ) (c : ℕ → ℕ → R) : ℕ → ℕ → R :=
  fun j k => if e ∣ k then c j (k / e) else 0

lemma bivTrunc_seriesRamifyT {e : ℕ} (he : 1 ≤ e) (c : ℕ → ℕ → R) (M d : ℕ) :
    bivTrunc (seriesRamifyT e c) (e * M) d =
      (bivTrunc c M d).map (Polynomial.compRingHom (Polynomial.X ^ e)) := by
  ext j k
  rw [Polynomial.coeff_map, bivTrunc_coeff_coeff]
  change (if j ≤ d ∧ k < e * M then seriesRamifyT e c j k else 0) =
    (((bivTrunc c M d).coeff j).comp (Polynomial.X ^ e)).coeff k
  rw [bivTrunc_coeff]
  by_cases hj : j ≤ d
  · rw [ite_eq_left hj]
    have hcomp : ((seqTrunc (c j) M).comp (Polynomial.X ^ e)).coeff k =
        if e ∣ k ∧ k / e < M then c j (k / e) else 0 := by
      rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range' (f := Polynomial.C) (Nat.lt_succ_of_le (seqTrunc_natDegree_le_st (c j) M)),
        Polynomial.finsetSum_coeff]
      by_cases hdvd : e ∣ k
      · obtain ⟨r, rfl⟩ := hdvd
        have hr_div : e * r / e = r := Nat.mul_div_cancel_left r (by omega)
        by_cases hr : r < M
        · rw [ite_eq_left ⟨dvd_mul_right e r, by rwa [hr_div]⟩, Finset.sum_eq_single r]
          · rw [Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow,
              ite_eq_left rfl, mul_one, seqTrunc_coeff, ite_eq_left hr, hr_div]
          · intro i _ hi
            rw [Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow,
              ite_eq_right (by intro h; exact hi (Nat.eq_of_mul_eq_mul_left (by omega : 0 < e) (by linarith))),
              mul_zero]
          · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
        · rw [ite_eq_right (fun h => hr (by simpa [hr_div] using h.2)), Finset.sum_eq_zero]
          intro i hi
          rw [Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow]
          split_ifs with hmul
          · have hir : i = r := Nat.eq_of_mul_eq_mul_left (by omega : 0 < e) (by linarith)
            subst hir
            rw [seqTrunc_coeff, ite_eq_right hr, zero_mul]
          · simp
      · rw [ite_eq_right (fun h => hdvd h.1), Finset.sum_eq_zero]
        intro i _
        rw [Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow,
          ite_eq_right (fun h => hdvd ⟨i, by linarith⟩), mul_zero]
    rw [hcomp]
    simp only [seriesRamifyT]
    by_cases hdvd : e ∣ k
    · obtain ⟨r, rfl⟩ := hdvd
      have hr_div : e * r / e = r := Nat.mul_div_cancel_left r (by omega)
      have hlt_iff : e * r < e * M ↔ r < M := Nat.mul_lt_mul_left (by omega : 0 < e)
      by_cases hr : r < M
      · rw [ite_eq_left ⟨hj, hlt_iff.mpr hr⟩, ite_eq_left (dvd_mul_right e r),
          ite_eq_left ⟨dvd_mul_right e r, by rwa [hr_div]⟩]
      · rw [ite_eq_right (fun h => hr (hlt_iff.mp h.2)),
          ite_eq_right (fun h => hr (by simpa [hr_div] using h.2))]
    · by_cases hk : k < e * M
      · rw [ite_eq_left ⟨hj, hk⟩, ite_eq_right hdvd, ite_eq_right (fun h => hdvd h.1)]
      · rw [ite_eq_right (fun h => hk h.2), ite_eq_right (fun h => hdvd h.1)]
  · rw [ite_eq_right (fun h => hj h.1), ite_eq_right hj, Polynomial.zero_comp, Polynomial.coeff_zero]

lemma isMonicSeries_seriesRamifyT {e d : ℕ} (he : 1 ≤ e) {c : ℕ → ℕ → R}
    (hc_mon : IsMonicSeries c d) :
    IsMonicSeries (seriesRamifyT e c) d := by
  refine ⟨fun k => ?_, fun j hj k => ?_⟩
  · simp only [seriesRamifyT]
    by_cases hk : k = 0
    · subst hk
      simp [hc_mon.1 0]
    · split_ifs with hdvd
      · obtain ⟨r, rfl⟩ := hdvd
        have hr : r ≠ 0 := fun h0 => hk (by simp [h0])
        rw [Nat.mul_div_cancel_left r (by omega), hc_mon.1 r, ite_eq_right hr]
      · simp
  · simp only [seriesRamifyT, hc_mon.2 j hj, ite_self]

/-- Power-series `T`-ramification `T = U ^ e` (`e ≥ 1`) preserves monicity, `v`-integrality,
the unit-discriminant condition (shifting `ν` to `e * ν`), and formal roots. -/
theorem seriesRamifyT_unitDisc {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    {e d ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (he : 1 ≤ e)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hΔ_ne : seriesDiscCoeff c d ν ≠ 0)
    (hΔ_lt : ∀ k < ν, seriesDiscCoeff c d k = 0)
    (hΔ_unit : ∀ k, v (seriesDiscCoeff c d k) ≤ v (seriesDiscCoeff c d ν))
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    let c₁ := seriesRamifyT e c
    let y₁ : ℕ → K := fun n => if e ∣ n then y (n / e) else 0
    IsMonicSeries c₁ d ∧
    (∀ j k, v (c₁ j k) ≤ 1) ∧
    (∀ k, seriesDiscCoeff c₁ d k = if e ∣ k then seriesDiscCoeff c d (k / e) else 0) ∧
    seriesDiscCoeff c₁ d (e * ν) ≠ 0 ∧
    (∀ k < e * ν, seriesDiscCoeff c₁ d k = 0) ∧
    (∀ k, v (seriesDiscCoeff c₁ d k) ≤ v (seriesDiscCoeff c₁ d (e * ν))) ∧
    (∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c₁ M d).eval (seqTrunc y₁ M)) := by
  intro c₁ y₁
  have hc₁_mon : IsMonicSeries c₁ d := isMonicSeries_seriesRamifyT he hc_mon
  have hc₁_val : ∀ j k, v (c₁ j k) ≤ 1 := by
    intro j k; simp only [c₁, seriesRamifyT]; split_ifs
    · exact hc_val j (k / e)
    · simp
  have hdisc_eq : ∀ k, seriesDiscCoeff c₁ d k = if e ∣ k then seriesDiscCoeff c d (k / e) else 0 := by
    intro k
    have hk_lt : k < e * (k + 1) := by nlinarith
    rw [← seriesDiscCoeff_eq_trunc c₁ hk_lt, bivTrunc_seriesRamifyT he c (k + 1) d]
    set φ : Polynomial K →+* Polynomial K := Polynomial.compRingHom (Polynomial.X ^ e)
    rw [Polynomial.derivative_map, ← map_resultant_hom_st φ]
    set P := (bivTrunc c (k + 1) d).resultant (bivTrunc c (k + 1) d).derivative d (d - 1)
    change (P.comp (Polynomial.X ^ e)).coeff k = _
    rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range, Polynomial.finsetSum_coeff]
    by_cases hdvd : e ∣ k
    · obtain ⟨r, rfl⟩ := hdvd
      have hr_div : e * r / e = r := Nat.mul_div_cancel_left r (by omega)
      have hr_lt : r < e * r + 1 := by nlinarith
      rw [ite_eq_left (dvd_mul_right e r), hr_div, ← seriesDiscCoeff_eq_trunc c hr_lt]
      by_cases hrt : r < P.natDegree + 1
      · rw [Finset.sum_eq_single r]
        · rw [Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow,
            ite_eq_left rfl, mul_one]
        · intro i _ hi
          rw [Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow,
            ite_eq_right (fun h => hi (Nat.eq_of_mul_eq_mul_left (by omega : 0 < e) (by linarith))),
            mul_zero]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hrt))
      · rw [Finset.sum_eq_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < r)]
        intro i hi
        have hi_lt := Finset.mem_range.mp hi
        rw [Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow,
          ite_eq_right (fun h => by
            have hir : r = i := Nat.eq_of_mul_eq_mul_left (by omega : 0 < e) h
            omega), mul_zero]
    · rw [ite_eq_right hdvd, Finset.sum_eq_zero]
      intro i _
      rw [Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow,
        ite_eq_right (fun h => hdvd ⟨i, by linarith⟩), mul_zero]
  have hΔ₁_ne : seriesDiscCoeff c₁ d (e * ν) ≠ 0 := by
    rw [hdisc_eq (e * ν), ite_eq_left (dvd_mul_right e ν), Nat.mul_div_cancel_left ν (by omega)]
    exact hΔ_ne
  have hΔ₁_lt : ∀ k < e * ν, seriesDiscCoeff c₁ d k = 0 := by
    intro k hk
    rw [hdisc_eq k]
    split_ifs with hdvd
    · obtain ⟨r, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left r (by omega)]
      exact hΔ_lt r (Nat.lt_of_mul_lt_mul_left hk)
    · rfl
  have hΔ₁_unit : ∀ k, v (seriesDiscCoeff c₁ d k) ≤ v (seriesDiscCoeff c₁ d (e * ν)) := by
    intro k
    rw [hdisc_eq k, hdisc_eq (e * ν), ite_eq_left (dvd_mul_right e ν),
      Nat.mul_div_cancel_left ν (by omega)]
    split_ifs
    · exact hΔ_unit (k / e)
    · simp
  have hroot₁ : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c₁ M d).eval (seqTrunc y₁ M) := by
    intro M
    have hM_le : M ≤ e * M := Nat.le_mul_of_pos_left M (by omega)
    have htrunc_y : seqTrunc y₁ (e * M) = (seqTrunc y M).comp (Polynomial.X ^ e) := by
      ext k
      rw [seqTrunc_coeff, Polynomial.comp,
        Polynomial.eval₂_eq_sum_range' (f := Polynomial.C) (Nat.lt_succ_of_le (seqTrunc_natDegree_le_st y M)),
        Polynomial.finsetSum_coeff]
      by_cases hdvd : e ∣ k
      · obtain ⟨r, rfl⟩ := hdvd
        have hr_div : e * r / e = r := Nat.mul_div_cancel_left r (by omega)
        have hlt_iff : e * r < e * M ↔ r < M := Nat.mul_lt_mul_left (by omega : 0 < e)
        by_cases hr : r < M
        · rw [ite_eq_left (hlt_iff.mpr hr), Finset.sum_eq_single r]
          · simp only [y₁, dvd_mul_right, ↓reduceIte, hr_div, Polynomial.coeff_C_mul, ← pow_mul,
              Polynomial.coeff_X_pow, mul_one, seqTrunc_coeff, hr]
          · intro i _ hi
            rw [Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow,
              ite_eq_right (fun h => hi (Nat.eq_of_mul_eq_mul_left (by omega : 0 < e) (by linarith))),
              mul_zero]
          · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
        · rw [ite_eq_right (fun h => hr (hlt_iff.mp h)), Finset.sum_eq_zero]
          intro i hi
          rw [Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow]
          split_ifs with hmul
          · have hir : i = r := Nat.eq_of_mul_eq_mul_left (by omega : 0 < e) (by linarith)
            subst hir
            rw [seqTrunc_coeff, ite_eq_right hr, zero_mul]
          · simp
      · by_cases hk : k < e * M
        · rw [ite_eq_left hk, Finset.sum_eq_zero]
          · simp [y₁, hdvd]
          · intro i _
            rw [Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow,
              ite_eq_right (fun h => hdvd ⟨i, by linarith⟩), mul_zero]
        · rw [ite_eq_right hk, Finset.sum_eq_zero]
          intro i _
          rw [Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow,
            ite_eq_right (fun h => hdvd ⟨i, by linarith⟩), mul_zero]
    have hbig : (Polynomial.X : Polynomial K) ^ (e * M) ∣
        (bivTrunc c₁ (e * M) d).eval (seqTrunc y₁ (e * M)) := by
      rw [bivTrunc_seriesRamifyT he c M d, htrunc_y]
      change (Polynomial.X : Polynomial K) ^ (e * M) ∣
        ((bivTrunc c M d).map (Polynomial.compRingHom (Polynomial.X ^ e))).eval
          ((Polynomial.compRingHom (Polynomial.X ^ e)) (seqTrunc y M))
      rw [Polynomial.eval_map_apply]
      obtain ⟨q, hq⟩ := hroot M
      refine ⟨(Polynomial.compRingHom (Polynomial.X ^ e)) q, ?_⟩
      rw [hq, map_mul, map_pow]
      have hX : (Polynomial.compRingHom (Polynomial.X ^ e)) (Polynomial.X : Polynomial K) =
          Polynomial.X ^ e := by simp [Polynomial.compRingHom]
      rw [hX, ← pow_mul]
    have hbigM : (Polynomial.X : Polynomial K) ^ M ∣
        (bivTrunc c₁ (e * M) d).eval (seqTrunc y₁ (e * M)) :=
      dvd_trans (pow_dvd_pow Polynomial.X hM_le) hbig
    have hdiff_c : (Polynomial.X : Polynomial K) ^ M ∣
        (bivTrunc c₁ (e * M) d).eval (seqTrunc y₁ (e * M)) -
          (bivTrunc c₁ M d).eval (seqTrunc y₁ (e * M)) := by
      rw [← Polynomial.eval_sub, Polynomial.eval_eq_sum_range]
      refine Finset.dvd_sum fun j _ => ?_
      rw [Polynomial.coeff_sub]
      exact dvd_mul_of_dvd_left (bivTrunc_sub_dvd_of_le c₁ (d := d) hM_le j) _
    have hdiff_y : (Polynomial.X : Polynomial K) ^ M ∣
        (bivTrunc c₁ M d).eval (seqTrunc y₁ (e * M)) -
          (bivTrunc c₁ M d).eval (seqTrunc y₁ M) := by
      refine X_pow_dvd_eval_sub_of_dvd_sub (bivTrunc c₁ M d) ?_
      rw [Polynomial.X_pow_dvd_iff]
      intro k hk
      rw [Polynomial.coeff_sub, seqTrunc_coeff, seqTrunc_coeff,
        ite_eq_left (by omega), ite_eq_left hk, sub_self]
    have hid : (bivTrunc c₁ M d).eval (seqTrunc y₁ M) =
        (bivTrunc c₁ (e * M) d).eval (seqTrunc y₁ (e * M)) -
          ((bivTrunc c₁ (e * M) d).eval (seqTrunc y₁ (e * M)) -
            (bivTrunc c₁ M d).eval (seqTrunc y₁ (e * M))) -
          ((bivTrunc c₁ M d).eval (seqTrunc y₁ (e * M)) -
            (bivTrunc c₁ M d).eval (seqTrunc y₁ M)) := by ring
    rw [hid]
    exact dvd_sub (dvd_sub hbigM hdiff_c) hdiff_y
  exact ⟨hc₁_mon, hc₁_val, hdisc_eq, hΔ₁_ne, hΔ₁_lt, hΔ₁_unit, hroot₁⟩

end SeriesRamifyT

section SeriesBlowupY

variable {R : Type*} [CommRing R]

/-- Power-series `T`-blowup `G₁(T, Z) = T^(-d * a) * G(T, T^a * Z)` at the coefficient level. -/
def seriesBlowupY (a d : ℕ) (c : ℕ → ℕ → R) : ℕ → ℕ → R :=
  fun j k => if j ≤ d then c j (k + (d - j) * a) else 0

lemma isMonicSeries_seriesBlowupY {a d : ℕ} {c : ℕ → ℕ → R} (hc_mon : IsMonicSeries c d) :
    IsMonicSeries (seriesBlowupY a d c) d := by
  refine ⟨fun k => ?_, fun j hj k => ?_⟩
  · simp only [seriesBlowupY, le_refl, ↓reduceIte, Nat.sub_self, zero_mul, add_zero, hc_mon.1 k]
  · simp only [seriesBlowupY, show ¬ j ≤ d by omega, ↓reduceIte]

/-- Power-series `T`-blowup `Y = T^a * Z` when `∀ j < d, ∀ k < (d - j) * a, c j k = 0`.
Preserves monicity, `v`-integrality, formal roots (`y(T) = T^a * z(T)`), and shifts the
unit discriminant order strictly down from `ν` to `ν - d * (d - 1) * a`. -/
theorem seriesBlowupY_unitDisc {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    {a d ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hd : 1 ≤ d)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hvan : ∀ j < d, ∀ k < (d - j) * a, c j k = 0)
    (hΔ_ne : seriesDiscCoeff c d ν ≠ 0)
    (hΔ_lt : ∀ k < ν, seriesDiscCoeff c d k = 0)
    (hΔ_unit : ∀ k, v (seriesDiscCoeff c d k) ≤ v (seriesDiscCoeff c d ν))
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    let c₁ := seriesBlowupY a d c
    let y₁ := fun n => y (n + a)
    d * (d - 1) * a ≤ ν ∧
    IsMonicSeries c₁ d ∧
    (∀ j k, v (c₁ j k) ≤ 1) ∧
    (∀ k, seriesDiscCoeff c₁ d k = seriesDiscCoeff c d (k + d * (d - 1) * a)) ∧
    seriesDiscCoeff c₁ d (ν - d * (d - 1) * a) ≠ 0 ∧
    (∀ k < ν - d * (d - 1) * a, seriesDiscCoeff c₁ d k = 0) ∧
    (∀ k, v (seriesDiscCoeff c₁ d k) ≤ v (seriesDiscCoeff c₁ d (ν - d * (d - 1) * a))) ∧
    (∀ n < a, y n = 0) ∧
    (∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c₁ M d).eval (seqTrunc y₁ M)) := by
  intro c₁ y₁
  have hc₁_mon : IsMonicSeries c₁ d := isMonicSeries_seriesBlowupY hc_mon
  have hc₁_val : ∀ j k, v (c₁ j k) ≤ 1 := by
    intro j k; simp only [c₁, seriesBlowupY]; split_ifs
    · exact hc_val j (k + (d - j) * a)
    · simp
  -- Step 1: Polynomial identity between `bivTrunc c (M + d * a) d` and `bivTrunc c₁ (M + d * a) d`.
  have hpoly_exact : ∀ M j, (Polynomial.X : Polynomial K) ^ (M + d * a) ∣
      (bivTrunc c (M + d * a) d).coeff j -
        (Polynomial.X : Polynomial K) ^ ((d - j) * a) * (bivTrunc c₁ (M + d * a) d).coeff j := by
    intro M j
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    rw [Polynomial.coeff_sub, bivTrunc_coeff_coeff, Polynomial.coeff_X_pow_mul']
    by_cases hj : j ≤ d
    · rw [ite_eq_left ⟨hj, hk⟩]
      by_cases hk2 : (d - j) * a ≤ k
      · rw [ite_eq_left hk2, bivTrunc_coeff_coeff, ite_eq_left ⟨hj, by omega⟩]
        simp only [c₁, seriesBlowupY, hj, ↓reduceIte, Nat.sub_add_cancel hk2, sub_self]
      · rw [ite_eq_right hk2, sub_zero]
        by_cases hjeq : j = d
        · subst hjeq; simp at hk2
        · exact hvan j (by omega) k (by omega)
    · rw [ite_eq_right (fun h => hj h.1)]
      split_ifs
      · rw [bivTrunc_coeff_coeff, ite_eq_right (fun h => hj h.1), sub_self]
      · simp
  -- Step 2: Exact discriminant shift `seriesDiscCoeff c₁ d k = seriesDiscCoeff c d (k + d * (d - 1) * a)`
  -- and `∀ k < d * (d - 1) * a, seriesDiscCoeff c d k = 0`.
  have hdisc_shift_all : ∀ N,
      let M := N + d * (d - 1) * a + 1
      let G := bivTrunc c (M + d * a) d
      let G₁ := bivTrunc c₁ (M + d * a) d
      (Polynomial.X : Polynomial K) ^ (M + d * a) ∣
        G.resultant G.derivative d (d - 1) -
          (Polynomial.X : Polynomial K) ^ (d * (d - 1) * a) *
            G₁.resultant G₁.derivative d (d - 1) := by
    intro N M G G₁
    -- Let `H := ∑ j ∈ range (d + 1), monomial j (X^((d - j) * a) * G₁.coeff j)`.
    -- Then `X^(M + d*a) ∣ G.coeff j - H.coeff j` for all `j`, and
    -- `H.resultant H.derivative d (d - 1) = X^(d*(d-1)*a) * G₁.resultant G₁.derivative d (d - 1)`.
    let H : Polynomial (Polynomial K) :=
      ∑ j ∈ Finset.range (d + 1),
        Polynomial.monomial j ((Polynomial.X : Polynomial K) ^ ((d - j) * a) * G₁.coeff j)
    have hH_coeff : ∀ j, H.coeff j =
        if j ≤ d then (Polynomial.X : Polynomial K) ^ ((d - j) * a) * G₁.coeff j else 0 := by
      intro j
      simp only [H, Polynomial.finsetSum_coeff]
      by_cases hj : j ≤ d
      · rw [ite_eq_left hj, Finset.sum_eq_single j]
        · simp
        · intro i _ hi; rw [Polynomial.coeff_monomial, ite_eq_right hi]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
      · rw [ite_eq_right hj, Finset.sum_eq_zero]
        intro i hi
        have hi_lt : i < d + 1 := Finset.mem_range.mp hi
        rw [Polynomial.coeff_monomial, ite_eq_right (by omega : i ≠ j)]
    have hGH : ∀ j, (Polynomial.X : Polynomial K) ^ (M + d * a) ∣ G.coeff j - H.coeff j := by
      intro j
      rw [hH_coeff]
      by_cases hj : j ≤ d
      · rw [ite_eq_left hj]; exact hpoly_exact M j
      · rw [ite_eq_right hj, sub_zero, bivTrunc_coeff, ite_eq_right hj]; exact dvd_zero _
    have hcongr := resultant_congr_mod_X_pow (m := d) (n := d - 1) (M := M + d * a) hGH
    -- Prove `H.resultant H.derivative d (d - 1) = X^(d*(d-1)*a) * G₁.resultant G₁.derivative d (d - 1)`
    -- via the Sylvester matrix diagonal conjugation identity.
    have hH_res : H.resultant H.derivative d (d - 1) =
        (Polynomial.X : Polynomial K) ^ (d * (d - 1) * a) *
          G₁.resultant G₁.derivative d (d - 1) := by
      rw [Polynomial.resultant, Polynomial.resultant]
      set A := Polynomial.sylvester H H.derivative d (d - 1)
      set B := Polynomial.sylvester G₁ G₁.derivative d (d - 1)
      let rS : Fin (d + (d - 1)) → Polynomial K := fun i => (Polynomial.X : Polynomial K) ^ (i.1 * a)
      let cS : Fin (d + (d - 1)) → Polynomial K := fun j =>
        Fin.addCases (fun c => (Polynomial.X : Polynomial K) ^ ((d - 1 + c.1) * a))
          (fun c => (Polynomial.X : Polynomial K) ^ ((d + c.1) * a)) j
      -- Scale the rows and columns separately to avoid negative exponents.
      have hdet_eq : (Matrix.diagonal rS * A).det = (B * Matrix.diagonal cS).det := by
        congr 1
        funext i j
        rw [Matrix.mul_apply, Finset.sum_eq_single i, Matrix.diagonal_apply_eq]
        · rw [Matrix.mul_apply, Finset.sum_eq_single j, Matrix.diagonal_apply_eq]
          · refine Fin.addCases (fun c => ?_) (fun c => ?_) j
            · simp only [A, B, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left,
                Set.mem_Icc, rS, cS]
              split_ifs with h
              · rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative,
                  hH_coeff (i.1 - c.1 + 1), ite_eq_left (by omega)]
                have hexp : i.1 * a + (d - (i.1 - c.1 + 1)) * a = (d - 1 + c.1) * a := by
                  have h1 : i.1 + (d - (i.1 - c.1 + 1)) = d - 1 + c.1 := by omega
                  rw [← add_mul, h1]
                calc (Polynomial.X : Polynomial K) ^ (i.1 * a) *
                      ((Polynomial.X : Polynomial K) ^ ((d - (i.1 - c.1 + 1)) * a) *
                        G₁.coeff (i.1 - c.1 + 1) * ((i.1 - c.1 : ℕ) + 1))
                    = (Polynomial.X : Polynomial K) ^ (i.1 * a + (d - (i.1 - c.1 + 1)) * a) *
                        (G₁.coeff (i.1 - c.1 + 1) * ((i.1 - c.1 : ℕ) + 1)) := by
                        rw [pow_add]; ring
                  _ = G₁.coeff (i.1 - c.1 + 1) * ((i.1 - c.1 : ℕ) + 1) *
                        (Polynomial.X : Polynomial K) ^ ((d - 1 + c.1) * a) := by
                        rw [hexp]; ring
              · ring
            · simp only [A, B, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right,
                Set.mem_Icc, rS, cS]
              split_ifs with h
              · rw [hH_coeff (i.1 - c.1), ite_eq_left (by omega)]
                have hexp : i.1 * a + (d - (i.1 - c.1)) * a = (d + c.1) * a := by
                  have h1 : i.1 + (d - (i.1 - c.1)) = d + c.1 := by omega
                  rw [← add_mul, h1]
                calc (Polynomial.X : Polynomial K) ^ (i.1 * a) *
                      ((Polynomial.X : Polynomial K) ^ ((d - (i.1 - c.1)) * a) *
                        G₁.coeff (i.1 - c.1))
                    = (Polynomial.X : Polynomial K) ^ (i.1 * a + (d - (i.1 - c.1)) * a) *
                        G₁.coeff (i.1 - c.1) := by rw [pow_add]; ring
                  _ = G₁.coeff (i.1 - c.1) * (Polynomial.X : Polynomial K) ^ ((d + c.1) * a) := by
                        rw [hexp]; ring
              · ring
          · intro r _ hr; rw [Matrix.diagonal_apply_ne _ hr, mul_zero]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
        · intro r _ hr; rw [Matrix.diagonal_apply_ne _ (Ne.symm hr), zero_mul]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal] at hdet_eq
      have hprod_r : ∏ i : Fin (d + (d - 1)), rS i =
          (Polynomial.X : Polynomial K) ^ (∑ i : Fin (d + (d - 1)), i.1 * a) := by
        simp only [rS, Finset.prod_pow_eq_pow_sum]
      have hprod_c : ∏ j : Fin (d + (d - 1)), cS j =
          (Polynomial.X : Polynomial K) ^
            ((∑ c : Fin d, (d - 1 + c.1) * a) + (∑ c : Fin (d - 1), (d + c.1) * a)) := by
        rw [Fin.prod_univ_add]
        simp only [cS, Fin.addCases_left, Fin.addCases_right, Finset.prod_pow_eq_pow_sum, ← pow_add]
      rw [hprod_r, hprod_c] at hdet_eq
      have hsum_eq : (∑ c : Fin d, (d - 1 + c.1) * a) + (∑ c : Fin (d - 1), (d + c.1) * a) =
          (∑ i : Fin (d + (d - 1)), i.1 * a) + d * (d - 1) * a := by
        rw [Fin.sum_univ_add]
        have h1 : ∑ c : Fin d, (d - 1 + c.1) * a = d * (d - 1) * a + ∑ c : Fin d, c.1 * a := by
          simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
          ring
        have h3 : ∑ c : Fin (d - 1), ((Fin.natAdd d c : Fin (d + (d - 1))).1) * a =
            ∑ c : Fin (d - 1), (d + c.1) * a :=
          Finset.sum_congr rfl fun _ _ => rfl
        have h4 : ∑ c : Fin d, ((Fin.castAdd (d - 1) c : Fin (d + (d - 1))).1) * a =
            ∑ c : Fin d, c.1 * a :=
          Finset.sum_congr rfl fun _ _ => rfl
        rw [h1, h3, h4]; omega
      rw [hsum_eq, pow_add] at hdet_eq
      have hcancel : (Polynomial.X : Polynomial K) ^ (∑ i : Fin (d + (d - 1)), i.1 * a) * A.det =
          (Polynomial.X : Polynomial K) ^ (∑ i : Fin (d + (d - 1)), i.1 * a) *
            ((Polynomial.X : Polynomial K) ^ (d * (d - 1) * a) * B.det) := by
        linear_combination hdet_eq
      exact mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) hcancel
    rwa [hH_res] at hcongr
  have hdisc_zero_low : ∀ k < d * (d - 1) * a, seriesDiscCoeff c d k = 0 := by
    intro k hk
    have hdvd := hdisc_shift_all 0
    have hM_lt : k < 0 + d * (d - 1) * a + 1 + d * a := by omega
    have h0 := (Polynomial.X_pow_dvd_iff.mp hdvd) k hM_lt
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', ite_eq_right (by omega), sub_zero,
      seriesDiscCoeff_eq_trunc c hM_lt] at h0
    exact h0
  have hν_ge : d * (d - 1) * a ≤ ν := by
    by_contra hlt
    exact hΔ_ne (hdisc_zero_low ν (by omega))
  have hdisc_eq : ∀ k, seriesDiscCoeff c₁ d k = seriesDiscCoeff c d (k + d * (d - 1) * a) := by
    intro k
    have hdvd := hdisc_shift_all k
    have hM_lt : k + d * (d - 1) * a < k + d * (d - 1) * a + 1 + d * a := by omega
    have h0 := (Polynomial.X_pow_dvd_iff.mp hdvd) (k + d * (d - 1) * a) hM_lt
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', ite_eq_left (by omega),
      Nat.add_sub_cancel, seriesDiscCoeff_eq_trunc c hM_lt,
      seriesDiscCoeff_eq_trunc c₁ (by omega)] at h0
    exact (sub_eq_zero.mp h0).symm
  have hΔ₁_ne : seriesDiscCoeff c₁ d (ν - d * (d - 1) * a) ≠ 0 := by
    rw [hdisc_eq, Nat.sub_add_cancel hν_ge]; exact hΔ_ne
  have hΔ₁_lt : ∀ k < ν - d * (d - 1) * a, seriesDiscCoeff c₁ d k = 0 := by
    intro k hk; rw [hdisc_eq]; exact hΔ_lt (k + d * (d - 1) * a) (by omega)
  have hΔ₁_unit : ∀ k, v (seriesDiscCoeff c₁ d k) ≤
      v (seriesDiscCoeff c₁ d (ν - d * (d - 1) * a)) := by
    intro k; rw [hdisc_eq, hdisc_eq, Nat.sub_add_cancel hν_ge]; exact hΔ_unit _
  -- Step 3: `∀ n < a, y n = 0` by strong induction on `n`.
  have hy_low : ∀ n < a, y n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_contra hyn
      set M := d * n + 1
      have hrootM := (Polynomial.X_pow_dvd_iff.mp (hroot M)) (d * n) (by omega)
      -- Split `(bivTrunc c M d).eval (seqTrunc y M)` into `j = d` and `j < d`.
      have hev_split : ((bivTrunc c M d).eval (seqTrunc y M)).coeff (d * n) =
          ((seqTrunc y M) ^ d).coeff (d * n) +
            ∑ j ∈ Finset.range d, ((bivTrunc c M d).coeff j * (seqTrunc y M) ^ j).coeff (d * n) := by
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (bivTrunc_natDegree_le c M d)),
          Finset.sum_range_succ, Polynomial.coeff_add, bivTrunc_coeff_top hc_mon (by omega),
          one_mul, add_comm, Polynomial.finsetSum_coeff]
      -- First: `seqTrunc y M = X ^ n * q` with `q.coeff 0 = y n`.
      have hX_dvd_y : (Polynomial.X : Polynomial K) ^ n ∣ seqTrunc y M := by
        rw [Polynomial.X_pow_dvd_iff]
        intro k hk
        have hk_lt_M : k < M := by
          have : n ≤ d * n := Nat.le_mul_of_pos_left n hd
          omega
        rw [seqTrunc_coeff, ite_eq_left hk_lt_M]
        exact ih k hk (by omega)
      obtain ⟨q, hq⟩ := hX_dvd_y
      have hq0 : q.coeff 0 = y n := by
        have h1 := congrArg (fun p : Polynomial K => p.coeff n) hq
        have hn_lt_M : n < M := by
          have : n ≤ d * n := Nat.le_mul_of_pos_left n hd
          omega
        rw [seqTrunc_coeff, ite_eq_left hn_lt_M, Polynomial.coeff_X_pow_mul'] at h1
        simpa using h1.symm
      have htop_coeff : ((seqTrunc y M) ^ d).coeff (d * n) = (y n) ^ d := by
        rw [hq, mul_pow, ← pow_mul, mul_comm n d, Polynomial.coeff_X_pow_mul',
          ite_eq_left (le_refl _), Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero,
          Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero, hq0]
      have hlow_zero : ∀ j ∈ Finset.range d,
          ((bivTrunc c M d).coeff j * (seqTrunc y M) ^ j).coeff (d * n) = 0 := by
        intro j hj
        have hj_lt : j < d := Finset.mem_range.mp hj
        have hcj_dvd : (Polynomial.X : Polynomial K) ^ ((d - j) * a) ∣ (bivTrunc c M d).coeff j := by
          rw [Polynomial.X_pow_dvd_iff]
          intro k hk
          rw [bivTrunc_coeff_coeff]
          split_ifs
          · exact hvan j hj_lt k hk
          · rfl
        have hyj_dvd : (Polynomial.X : Polynomial K) ^ (j * n) ∣ (seqTrunc y M) ^ j := by
          rw [hq, mul_pow, ← pow_mul, mul_comm n j]
          exact dvd_mul_right _ _
        have hprod_dvd : (Polynomial.X : Polynomial K) ^ ((d - j) * a + j * n) ∣
            (bivTrunc c M d).coeff j * (seqTrunc y M) ^ j := by
          rw [pow_add]; exact mul_dvd_mul hcj_dvd hyj_dvd
        have hgt : d * n < (d - j) * a + j * n := by
          have hsplit : d * n = (d - j) * n + j * n := by
            rw [← add_mul, Nat.sub_add_cancel (le_of_lt hj_lt)]
          have hlt_mul : (d - j) * n < (d - j) * a := Nat.mul_lt_mul_of_pos_left hn (by omega)
          omega
        exact (Polynomial.X_pow_dvd_iff.mp hprod_dvd) (d * n) hgt
      rw [hev_split, htop_coeff, Finset.sum_eq_zero hlow_zero, add_zero] at hrootM
      exact pow_ne_zero d hyn hrootM
  -- Step 4: Formal root `∀ M, X^M ∣ (bivTrunc c₁ M d).eval (seqTrunc y₁ M)`.
  have hroot₁ : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c₁ M d).eval (seqTrunc y₁ M) := by
    intro M
    have htrunc_y : seqTrunc y (M + d * a) =
        (Polynomial.X : Polynomial K) ^ a * seqTrunc y₁ (M + d * a - a) := by
      ext k
      rw [seqTrunc_coeff, Polynomial.coeff_X_pow_mul']
      by_cases hk : a ≤ k
      · rw [ite_eq_left hk, seqTrunc_coeff]
        by_cases hlt : k < M + d * a
        · rw [ite_eq_left hlt, ite_eq_left (by omega)]
          simp only [y₁, Nat.sub_add_cancel hk]
        · rw [ite_eq_right hlt, ite_eq_right (by omega)]
      · rw [ite_eq_right hk]
        split_ifs
        · exact hy_low k (by omega)
        · rfl
    have hM_big : (Polynomial.X : Polynomial K) ^ (M + d * a) ∣
        (Polynomial.X : Polynomial K) ^ (d * a) *
          (bivTrunc c₁ (M + d * a) d).eval (seqTrunc y₁ (M + d * a - a)) := by
      have hev_eq : (Polynomial.X : Polynomial K) ^ (d * a) *
            (bivTrunc c₁ (M + d * a) d).eval (seqTrunc y₁ (M + d * a - a)) =
          ∑ j ∈ Finset.range (d + 1),
            ((Polynomial.X : Polynomial K) ^ ((d - j) * a) * (bivTrunc c₁ (M + d * a) d).coeff j) *
              (seqTrunc y (M + d * a)) ^ j := by
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (bivTrunc_natDegree_le c₁ (M + d * a) d)),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [htrunc_y, mul_pow, ← pow_mul]
        have hexp : d * a = (d - j) * a + a * j := by
          have : d * a = (d - j) * a + j * a := by rw [← add_mul, Nat.sub_add_cancel hj_le]
          linarith
        rw [hexp, pow_add]; ring
      have hdiff : (Polynomial.X : Polynomial K) ^ (M + d * a) ∣
          (bivTrunc c (M + d * a) d).eval (seqTrunc y (M + d * a)) -
            (Polynomial.X : Polynomial K) ^ (d * a) *
              (bivTrunc c₁ (M + d * a) d).eval (seqTrunc y₁ (M + d * a - a)) := by
        rw [hev_eq, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (bivTrunc_natDegree_le c (M + d * a) d)),
          ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun j _ => ?_
        rw [← sub_mul]
        exact dvd_mul_of_dvd_left (hpoly_exact M j) _
      have hid : (Polynomial.X : Polynomial K) ^ (d * a) *
            (bivTrunc c₁ (M + d * a) d).eval (seqTrunc y₁ (M + d * a - a)) =
          (bivTrunc c (M + d * a) d).eval (seqTrunc y (M + d * a)) -
            ((bivTrunc c (M + d * a) d).eval (seqTrunc y (M + d * a)) -
              (Polynomial.X : Polynomial K) ^ (d * a) *
                (bivTrunc c₁ (M + d * a) d).eval (seqTrunc y₁ (M + d * a - a))) := by ring
      rw [hid]
      exact dvd_sub (hroot (M + d * a)) hdiff
    have hM_div : (Polynomial.X : Polynomial K) ^ M ∣
        (bivTrunc c₁ (M + d * a) d).eval (seqTrunc y₁ (M + d * a - a)) := by
      obtain ⟨q, hq⟩ := hM_big
      refine ⟨q, ?_⟩
      apply mul_left_cancel₀ (pow_ne_zero (d * a) Polynomial.X_ne_zero)
      rw [hq, ← mul_assoc, ← pow_add, add_comm (d * a) M]
    have hdiff_c : (Polynomial.X : Polynomial K) ^ M ∣
        (bivTrunc c₁ (M + d * a) d).eval (seqTrunc y₁ (M + d * a - a)) -
          (bivTrunc c₁ M d).eval (seqTrunc y₁ (M + d * a - a)) := by
      rw [← Polynomial.eval_sub, Polynomial.eval_eq_sum_range]
      refine Finset.dvd_sum fun j _ => ?_
      rw [Polynomial.coeff_sub]
      exact dvd_mul_of_dvd_left (bivTrunc_sub_dvd_of_le c₁ (d := d) (by omega) j) _
    have hdiff_y : (Polynomial.X : Polynomial K) ^ M ∣
        (bivTrunc c₁ M d).eval (seqTrunc y₁ (M + d * a - a)) -
          (bivTrunc c₁ M d).eval (seqTrunc y₁ M) := by
      refine X_pow_dvd_eval_sub_of_dvd_sub (bivTrunc c₁ M d) ?_
      rw [Polynomial.X_pow_dvd_iff]
      intro k hk
      have hk_lt : k < M + d * a - a := by
        have : a ≤ d * a := Nat.le_mul_of_pos_left a hd
        omega
      rw [Polynomial.coeff_sub, seqTrunc_coeff, seqTrunc_coeff,
        ite_eq_left hk_lt, ite_eq_left hk, sub_self]
    have hid : (bivTrunc c₁ M d).eval (seqTrunc y₁ M) =
        (bivTrunc c₁ (M + d * a) d).eval (seqTrunc y₁ (M + d * a - a)) -
          ((bivTrunc c₁ (M + d * a) d).eval (seqTrunc y₁ (M + d * a - a)) -
            (bivTrunc c₁ M d).eval (seqTrunc y₁ (M + d * a - a))) -
          ((bivTrunc c₁ M d).eval (seqTrunc y₁ (M + d * a - a)) -
            (bivTrunc c₁ M d).eval (seqTrunc y₁ M)) := by ring
    rw [hid]
    exact dvd_sub (dvd_sub hM_div hdiff_c) hdiff_y
  exact ⟨hν_ge, hc₁_mon, hc₁_val, hdisc_eq, hΔ₁_ne, hΔ₁_lt, hΔ₁_unit, hy_low, hroot₁⟩

end SeriesBlowupY

section SeriesTschirnhaus

variable {K : Type*} [Field K] [CharZero K]

/-- Power-series Tschirnhaus shift `Y ↦ Y - (1 / d) * c_{d - 1}(T)` killing the `Y^(d - 1)`
coefficient series identically. -/
noncomputable def seriesTschirnhaus (d : ℕ) (c : ℕ → ℕ → K) : ℕ → ℕ → K :=
  fun j k =>
    let shift : Polynomial K := Polynomial.C (-(d : K)⁻¹) * seqTrunc (c (d - 1)) (k + 1)
    (((bivTrunc c (k + 1) d).comp (Polynomial.X + Polynomial.C shift)).coeff j).coeff k

/-- Power-series Tschirnhaus shift preserves `IsMonicSeries`, kills `c₁ (d - 1) k = 0` for all `k`,
preserves `seriesDiscCoeff` identically, preserves formal roots (`y₁ n = y n + (d⁻¹) * c (d - 1) n`),
and preserves `v`-integrality whenever `v(d) = 1`. -/
theorem seriesTschirnhaus_unitDisc {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {d ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hd : 1 ≤ d) (hvd : v (d : K) = 1)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hΔ_ne : seriesDiscCoeff c d ν ≠ 0)
    (hΔ_lt : ∀ k < ν, seriesDiscCoeff c d k = 0)
    (hΔ_unit : ∀ k, v (seriesDiscCoeff c d k) ≤ v (seriesDiscCoeff c d ν))
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    let c₁ := seriesTschirnhaus d c
    let y₁ := fun n => y n + (d : K)⁻¹ * c (d - 1) n
    IsMonicSeries c₁ d ∧
    (∀ k, c₁ (d - 1) k = 0) ∧
    (∀ j k, v (c₁ j k) ≤ 1) ∧
    (∀ k, seriesDiscCoeff c₁ d k = seriesDiscCoeff c d k) ∧
    seriesDiscCoeff c₁ d ν ≠ 0 ∧
    (∀ k < ν, seriesDiscCoeff c₁ d k = 0) ∧
    (∀ k, v (seriesDiscCoeff c₁ d k) ≤ v (seriesDiscCoeff c₁ d ν)) ∧
    (∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c₁ M d).eval (seqTrunc y₁ M)) := by
  intro c₁ y₁
  let sh : ℕ → Polynomial K := fun M => Polynomial.C (-(d : K)⁻¹) * seqTrunc (c (d - 1)) M
  have hsh_val : ∀ M k, v ((sh M).coeff k) ≤ 1 := by
    intro M k
    simp only [sh, Polynomial.coeff_C_mul, seqTrunc_coeff]
    split_ifs
    · rw [map_mul, Valuation.map_neg, map_inv₀, hvd, inv_one, one_mul]
      exact hc_val (d - 1) k
    · simp
  have hsh_sub_dvd : ∀ {M₁ M₂}, M₁ ≤ M₂ → (Polynomial.X : Polynomial K) ^ M₁ ∣ sh M₂ - sh M₁ := by
    intro M₁ M₂ hle
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      seqTrunc_coeff, seqTrunc_coeff, ite_eq_left (by omega), ite_eq_left hk, sub_self]
  have hcomp_congr : ∀ {M₁ M₂} (hle : M₁ ≤ M₂) (j : ℕ),
      (Polynomial.X : Polynomial K) ^ M₁ ∣
        ((bivTrunc c M₂ d).comp (Polynomial.X + Polynomial.C (sh M₂))).coeff j -
          ((bivTrunc c M₁ d).comp (Polynomial.X + Polynomial.C (sh M₁))).coeff j := by
    intro M₁ M₂ hle j
    -- Split into changing `G` and changing `sh`.
    have h1 : (Polynomial.X : Polynomial K) ^ M₁ ∣
        ((bivTrunc c M₂ d).comp (Polynomial.X + Polynomial.C (sh M₂))).coeff j -
          ((bivTrunc c M₁ d).comp (Polynomial.X + Polynomial.C (sh M₂))).coeff j := by
      rw [← Polynomial.coeff_sub, ← Polynomial.sub_comp, Polynomial.comp, Polynomial.eval₂_eq_sum_range,
        Polynomial.finsetSum_coeff]
      refine Finset.dvd_sum fun i _ => ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub]
      exact dvd_mul_of_dvd_left (bivTrunc_sub_dvd_of_le c (d := d) hle i) _
    have h2 : (Polynomial.X : Polynomial K) ^ M₁ ∣
        ((bivTrunc c M₁ d).comp (Polynomial.X + Polynomial.C (sh M₂))).coeff j -
          ((bivTrunc c M₁ d).comp (Polynomial.X + Polynomial.C (sh M₁))).coeff j := by
      rw [← Polynomial.coeff_sub, Polynomial.comp, Polynomial.comp,
        Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range,
        ← Finset.sum_sub_distrib, Polynomial.finsetSum_coeff]
      refine Finset.dvd_sum fun i _ => ?_
      rw [← mul_sub, Polynomial.coeff_C_mul]
      refine dvd_mul_of_dvd_right ?_ _
      have hpow_dvd : (Polynomial.X : Polynomial K) ^ M₁ ∣
          (((Polynomial.X + Polynomial.C (sh M₂) : Polynomial (Polynomial K)) ^ i -
            (Polynomial.X + Polynomial.C (sh M₁)) ^ i).coeff j) := by
        have hsub_fac : (Polynomial.X + Polynomial.C (sh M₂) : Polynomial (Polynomial K)) -
            (Polynomial.X + Polynomial.C (sh M₁)) = Polynomial.C (sh M₂ - sh M₁) := by
          rw [map_sub]; ring
        obtain ⟨Q, hQ⟩ : (Polynomial.X + Polynomial.C (sh M₂) - (Polynomial.X + Polynomial.C (sh M₁))) ∣
            ((Polynomial.X + Polynomial.C (sh M₂)) ^ i - (Polynomial.X + Polynomial.C (sh M₁)) ^ i) :=
          sub_dvd_pow_sub_pow _ _ i
        rw [hQ, hsub_fac, Polynomial.coeff_C_mul]
        exact dvd_mul_of_dvd_left (hsh_sub_dvd hle) _
      simpa [Polynomial.coeff_sub] using hpow_dvd
    have hid : ((bivTrunc c M₂ d).comp (Polynomial.X + Polynomial.C (sh M₂))).coeff j -
          ((bivTrunc c M₁ d).comp (Polynomial.X + Polynomial.C (sh M₁))).coeff j =
        (((bivTrunc c M₂ d).comp (Polynomial.X + Polynomial.C (sh M₂))).coeff j -
          ((bivTrunc c M₁ d).comp (Polynomial.X + Polynomial.C (sh M₂))).coeff j) +
        (((bivTrunc c M₁ d).comp (Polynomial.X + Polynomial.C (sh M₂))).coeff j -
          ((bivTrunc c M₁ d).comp (Polynomial.X + Polynomial.C (sh M₁))).coeff j) := by ring
    rw [hid]
    exact dvd_add h1 h2
  have htrunc_congr : ∀ M j, (Polynomial.X : Polynomial K) ^ M ∣
      (bivTrunc c₁ M d).coeff j - ((bivTrunc c M d).comp (Polynomial.X + Polynomial.C (sh M))).coeff j := by
    intro M j
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    rw [Polynomial.coeff_sub, bivTrunc_coeff_coeff]
    by_cases hj : j ≤ d
    · rw [ite_eq_left ⟨hj, hk⟩]
      have h0 := (Polynomial.X_pow_dvd_iff.mp (hcomp_congr (by omega : k + 1 ≤ M) j)) k (Nat.lt_succ_self k)
      rw [Polynomial.coeff_sub] at h0
      exact neg_eq_zero.mp (by rw [neg_sub]; exact h0)
    · have hG_d : (bivTrunc c M d).natDegree ≤ d := bivTrunc_natDegree_le c M d
      have hcomp_d : ((bivTrunc c M d).comp (Polynomial.X + Polynomial.C (sh M))).natDegree ≤ d := by
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]; exact hG_d
      have h0 : ((bivTrunc c M d).comp (Polynomial.X + Polynomial.C (sh M))).coeff j = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [ite_eq_right (fun h => hj h.1), h0, Polynomial.coeff_zero, sub_self]
  have hc₁_mon : IsMonicSeries c₁ d := by
    refine ⟨fun k => ?_, fun j hj k => ?_⟩
    · simp only [c₁, seriesTschirnhaus]
      set Q := (bivTrunc c (k + 1) d).comp (Polynomial.X + Polynomial.C (sh (k + 1)))
      have hG_m := bivTrunc_monic hc_mon (by omega : 1 ≤ k + 1)
      have hG_d := bivTrunc_natDegree hc_mon (by omega : 1 ≤ k + 1)
      have hQ_m : Q.Monic := hG_m.comp (Polynomial.monic_X_add_C _) (by rw [Polynomial.natDegree_X_add_C]; omega)
      have hQ_d : Q.natDegree = d := by rw [Polynomial.natDegree_comp, hG_d, Polynomial.natDegree_X_add_C, mul_one]
      have htop : Q.coeff d = 1 := by rw [← hQ_d]; exact hQ_m.leadingCoeff
      rw [htop, Polynomial.coeff_one]
    · simp only [c₁, seriesTschirnhaus]
      set Q := (bivTrunc c (k + 1) d).comp (Polynomial.X + Polynomial.C (sh (k + 1)))
      have hG_d := bivTrunc_natDegree hc_mon (by omega : 1 ≤ k + 1)
      have hQ_d : Q.natDegree = d := by rw [Polynomial.natDegree_comp, hG_d, Polynomial.natDegree_X_add_C, mul_one]
      have h0 : Q.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0, Polynomial.coeff_zero]
  have hc₁_kill : ∀ k, c₁ (d - 1) k = 0 := by
    intro k
    simp only [c₁, seriesTschirnhaus]
    set G := bivTrunc c (k + 1) d
    set a := sh (k + 1)
    have hG_d := bivTrunc_natDegree hc_mon (by omega : 1 ≤ k + 1)
    have hG_top := bivTrunc_coeff_top hc_mon (by omega : 1 ≤ k + 1)
    have hcoeff_dm1 : (G.comp (Polynomial.X + Polynomial.C a)).coeff (d - 1) =
        G.coeff (d - 1) + (d : Polynomial K) * a := by
      rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range' (f := Polynomial.C) (Nat.lt_succ_of_le (by rw [hG_d])),
        Polynomial.finsetSum_coeff, Finset.sum_range_succ,
        hG_top, Polynomial.C_1, one_mul]
      have hpow_d : ((Polynomial.X + Polynomial.C a : Polynomial (Polynomial K)) ^ d).coeff (d - 1) =
          (d : Polynomial K) * a := by
        rw [add_pow, Polynomial.finsetSum_coeff, Finset.sum_eq_single (d - 1)]
        · have hsub : d - (d - 1) = 1 := by omega
          rw [hsub, pow_one]
          have hchoose : Nat.choose d (d - 1) = d := by
            cases d with
            | zero => omega
            | succ n => simp [Nat.choose_succ_self_right]
          rw [hchoose]
          have hrew : (Polynomial.X : Polynomial (Polynomial K)) ^ (d - 1) * Polynomial.C a * (d : Polynomial (Polynomial K)) =
              Polynomial.C ((d : Polynomial K) * a) * Polynomial.X ^ (d - 1) := by
            rw [← Polynomial.C_eq_natCast, mul_assoc, ← Polynomial.C_mul, mul_comm a, mul_comm]
          rw [hrew, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
        · intro i hi hne
          have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [mul_assoc, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast, ← map_mul,
            mul_comm (Polynomial.X ^ i), Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_right hne.symm, mul_zero]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
      have hsum_low : (∑ i ∈ Finset.range d, (Polynomial.C (G.coeff i) * (Polynomial.X + Polynomial.C a) ^ i).coeff (d - 1)) =
          G.coeff (d - 1) := by
        rw [Finset.sum_eq_single (d - 1)]
        · rw [Polynomial.coeff_C_mul]
          set P : Polynomial (Polynomial K) := (Polynomial.X + Polynomial.C a) ^ (d - 1)
          have hmon : P.Monic := (Polynomial.monic_X_add_C a).pow (d - 1)
          have hdeg : P.natDegree = d - 1 := by
            rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
          have hlc : P.coeff (d - 1) = 1 := by
            rw [← hdeg]; exact hmon.leadingCoeff
          rw [hlc, mul_one]
        · intro i hi hne
          have hi_lt : i < d := Finset.mem_range.mp hi
          rw [Polynomial.coeff_C_mul]
          have hdeg : ((Polynomial.X + Polynomial.C a : Polynomial (Polynomial K)) ^ i).natDegree = i := by
            rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : ((Polynomial.X + Polynomial.C a : Polynomial (Polynomial K)) ^ i).natDegree < d - 1),
            mul_zero]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
      rw [hpow_d, hsum_low, add_comm]
    rw [hcoeff_dm1]
    have hGd1 : G.coeff (d - 1) = seqTrunc (c (d - 1)) (k + 1) := by
      rw [bivTrunc_coeff, ite_eq_left (by omega)]
    rw [hGd1]
    have hzero : seqTrunc (c (d - 1)) (k + 1) + (d : Polynomial K) * a = 0 := by
      simp only [a, sh]
      rw [← mul_assoc, ← Polynomial.C_eq_natCast, ← map_mul, mul_neg,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), map_neg, map_one, neg_one_mul, add_neg_cancel]
    rw [hzero, Polynomial.coeff_zero]
  have hc₁_val : ∀ j k, v (c₁ j k) ≤ 1 := by
    intro j k
    simp only [c₁, seriesTschirnhaus]
    set G := bivTrunc c (k + 1) d
    set a := sh (k + 1)
    have hG_int := bivTrunc_val_le_one v hc_val (k + 1) d
    have ha_val := hsh_val (k + 1)
    have hX_add_pow : ∀ i r s, v ((((Polynomial.X + Polynomial.C a : Polynomial (Polynomial K)) ^ i).coeff r).coeff s) ≤ 1 := by
      intro i
      induction i with
      | zero =>
        intro r s
        rw [pow_zero, Polynomial.coeff_one]
        split_ifs
        · rw [Polynomial.coeff_one]; split_ifs <;> simp
        · simp
      | succ i ih =>
        intro r s
        rw [pow_succ, Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
        refine val_finset_sum_le v _ _ fun x _ => ?_
        refine val_poly_mul_le_one v (ih x.1) (fun t => ?_) s
        rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
        split_ifs
        · rw [Polynomial.coeff_add]
          refine le_trans (v.map_add _ _) (max_le ?_ (ha_val t))
          rw [Polynomial.coeff_one]; split_ifs <;> simp
        · rw [add_zero, Polynomial.coeff_one]; split_ifs <;> simp
        · rw [zero_add]; exact ha_val t
        · simp
    rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range, Polynomial.finsetSum_coeff,
      Polynomial.finsetSum_coeff]
    refine val_finset_sum_le v _ _ fun i _ => ?_
    rw [Polynomial.coeff_C_mul]
    exact val_poly_mul_le_one v (hG_int i) (hX_add_pow i j) k
  have hdisc_eq : ∀ k, seriesDiscCoeff c₁ d k = seriesDiscCoeff c d k := by
    intro k
    unfold seriesDiscCoeff
    dsimp only
    set G := bivTrunc c (k + 1) d
    set a := sh (k + 1)
    set G_sh := G.comp (Polynomial.X + Polynomial.C a)
    have hcongr := resultant_congr_mod_X_pow (m := d) (n := d - 1) (M := k + 1) (htrunc_congr (k + 1))
    have h0 := (Polynomial.X_pow_dvd_iff.mp hcongr) k (Nat.lt_succ_self k)
    rw [Polynomial.coeff_sub] at h0
    rw [sub_eq_zero.mp h0]
    have hG_m := bivTrunc_monic hc_mon (by omega : 1 ≤ k + 1)
    have hG_d := bivTrunc_natDegree hc_mon (by omega : 1 ≤ k + 1)
    have hG_sh_m : G_sh.Monic :=
      hG_m.comp (Polynomial.monic_X_add_C a) (by rw [Polynomial.natDegree_X_add_C]; omega)
    have hG_sh_d : G_sh.natDegree = d := by
      rw [Polynomial.natDegree_comp, hG_d, Polynomial.natDegree_X_add_C, mul_one]
    have hG_sh_taylor : G_sh = G.taylor a := by rw [Polynomial.taylor_apply]
    have hG_sh_deriv : G_sh.derivative = G.derivative.taylor a := by
      change (G.comp (Polynomial.X + Polynomial.C a)).derivative = _
      rw [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
        Polynomial.derivative_C, add_zero, one_mul, Polynomial.taylor_apply]
    have hD_deg : G.derivative.natDegree ≤ d - 1 := by
      rw [← hG_d]; exact Polynomial.natDegree_derivative_le G
    have hD_eq : G_sh.derivative.natDegree = G.derivative.natDegree := by
      rw [hG_sh_deriv, Polynomial.taylor_apply, Polynomial.natDegree_comp,
        Polynomial.natDegree_X_add_C, mul_one]
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hD_deg
    have hr1 : d - 1 = G_sh.derivative.natDegree + r := by omega
    have hL : G_sh.resultant G_sh.derivative d (d - 1) =
        G_sh.leadingCoeff ^ r * G_sh.resultant G_sh.derivative := by
      rw [hr1, ← hG_sh_d, Polynomial.leadingCoeff]
      exact Polynomial.resultant_add_right_deg G_sh G_sh.derivative G_sh.natDegree G_sh.derivative.natDegree r le_rfl
    have hR : G.resultant G.derivative d (d - 1) =
        G.leadingCoeff ^ r * G.resultant G.derivative := by
      rw [hr, ← hG_d, Polynomial.leadingCoeff]
      exact Polynomial.resultant_add_right_deg G G.derivative G.natDegree G.derivative.natDegree r le_rfl
    have ht := Polynomial.resultant_taylor G G.derivative a
    rw [← hG_sh_taylor, ← hG_sh_deriv] at ht
    rw [hL, hR, hG_sh_m.leadingCoeff, hG_m.leadingCoeff, ht]
  have hroot₁ : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c₁ M d).eval (seqTrunc y₁ M) := by
    intro M
    have hsum_y : seqTrunc y₁ M + sh M = seqTrunc y M := by
      ext k
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, seqTrunc_coeff, seqTrunc_coeff, seqTrunc_coeff]
      split_ifs
      · simp only [y₁]; ring
      · simp
    have hev_sh : ((bivTrunc c M d).comp (Polynomial.X + Polynomial.C (sh M))).eval (seqTrunc y₁ M) =
        (bivTrunc c M d).eval (seqTrunc y M) := by
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, hsum_y]
    have hdiff : (Polynomial.X : Polynomial K) ^ M ∣
        (bivTrunc c₁ M d).eval (seqTrunc y₁ M) -
          ((bivTrunc c M d).comp (Polynomial.X + Polynomial.C (sh M))).eval (seqTrunc y₁ M) := by
      rw [← Polynomial.eval_sub, Polynomial.eval_eq_sum_range]
      refine Finset.dvd_sum fun j _ => ?_
      rw [Polynomial.coeff_sub]
      exact dvd_mul_of_dvd_left (htrunc_congr M j) _
    have hid : (bivTrunc c₁ M d).eval (seqTrunc y₁ M) =
        ((bivTrunc c₁ M d).eval (seqTrunc y₁ M) -
          ((bivTrunc c M d).comp (Polynomial.X + Polynomial.C (sh M))).eval (seqTrunc y₁ M)) +
        (bivTrunc c M d).eval (seqTrunc y M) := by rw [hev_sh]; ring
    rw [hid]
    exact dvd_add hdiff (hroot M)
  refine ⟨hc₁_mon, hc₁_kill, hc₁_val, hdisc_eq, ?_, ?_, ?_, hroot₁⟩
  · rw [hdisc_eq ν]; exact hΔ_ne
  · intro k hk; rw [hdisc_eq k]; exact hΔ_lt k hk
  · intro k; rw [hdisc_eq k, hdisc_eq ν]; exact hΔ_unit k

end SeriesTschirnhaus

section LowDegreeSeriesRadius

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- **Degree-1 Series Unit-Discriminant Radius Bound**:
For `d = 1`, `y n = -c 0 n` so `v (y n) ≤ 1` for all `n`. -/
theorem series_unitDisc_radius_bound_deg_one (v : Valuation K Γ₀)
    {c : ℕ → ℕ → K} {y : ℕ → K}
    (hc_mon : IsMonicSeries c 1)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M 1).eval (seqTrunc y M)) :
    ∀ n : ℕ, v (y n) ≤ 1 := by
  intro n
  have hM := (Polynomial.X_pow_dvd_iff.mp (hroot (n + 1))) n (Nat.lt_succ_self n)
  have hev : (bivTrunc c (n + 1) 1).eval (seqTrunc y (n + 1)) =
      seqTrunc y (n + 1) + seqTrunc (c 0) (n + 1) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (bivTrunc_natDegree_le c (n + 1) 1)),
      Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one,
      bivTrunc_coeff_top hc_mon (by omega), one_mul, bivTrunc_coeff, ite_eq_left (by omega), add_comm]
  rw [hev, Polynomial.coeff_add, seqTrunc_coeff, seqTrunc_coeff,
    ite_eq_left (Nat.lt_succ_self n), ite_eq_left (Nat.lt_succ_self n)] at hM
  have hy_eq : y n = -c 0 n := eq_neg_of_add_eq_zero_left hM
  rw [hy_eq, Valuation.map_neg]
  exact hc_val 0 n

/-- **Degree-2 Series Unit-Discriminant Radius Bound** (all `ν : ℕ`, all places `v`
including wild `v(2) < 1`):
`v (y n) * (v 2 ^ 2) ^ n ≤ v 2⁻¹` for all `n : ℕ`. -/
theorem series_unitDisc_radius_bound_deg_two [CharZero K] (v : Valuation K Γ₀)
    {ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hc_mon : IsMonicSeries c 2)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hΔ_ne : seriesDiscCoeff c 2 ν ≠ 0)
    (hΔ_lt : ∀ k < ν, seriesDiscCoeff c 2 k = 0)
    (hΔ_unit : ∀ k, v (seriesDiscCoeff c 2 k) ≤ v (seriesDiscCoeff c 2 ν))
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M 2).eval (seqTrunc y M)) :
    ∀ n : ℕ, v (y n) * (v (2 : K) ^ 2) ^ n ≤ v (2 : K)⁻¹ := by
  classical
  -- Set `z n := 2 * y n + c 1 n`, so `cauchyMul z z k = - seriesDiscCoeff c 2 k`.
  let z : ℕ → K := fun n => 2 * y n + c 1 n
  have hz_sq : ∀ k, cauchyMul z z k = - seriesDiscCoeff c 2 k := by
    intro k
    set M := k + 1
    set G := bivTrunc c M 2
    set p := seqTrunc y M
    have hG_mon : G.Monic := bivTrunc_monic hc_mon (by omega : 1 ≤ M)
    have hG_deg : G.natDegree = 2 := bivTrunc_natDegree hc_mon (by omega : 1 ≤ M)
    have hres2 : G.resultant G.derivative 2 1 = 4 * G.coeff 0 - G.coeff 1 ^ 2 :=
      resultant_deg_two_monic hG_mon hG_deg
    have hev : G.eval p = p ^ 2 + G.coeff 1 * p + G.coeff 0 := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (bivTrunc_natDegree_le c M 2)),
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        pow_zero, mul_one, pow_one, bivTrunc_coeff_top hc_mon (by omega), one_mul]
      ring
    have hsq_id : (2 * p + G.coeff 1) ^ 2 + (4 * G.coeff 0 - G.coeff 1 ^ 2) = 4 * G.eval p := by
      rw [hev]; ring
    have hdvd : (Polynomial.X : Polynomial K) ^ M ∣
        (2 * p + G.coeff 1) ^ 2 + (4 * G.coeff 0 - G.coeff 1 ^ 2) := by
      rw [hsq_id]; exact dvd_mul_of_dvd_right (hroot M) 4
    have hcoeff_z : 2 * p + G.coeff 1 = seqTrunc z M := by
      ext t
      rw [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, seqTrunc_coeff, bivTrunc_coeff_coeff,
        seqTrunc_coeff]
      by_cases ht : t < M
      · simp [ht, z]
      · simp [ht]
    have h0 := (Polynomial.X_pow_dvd_iff.mp hdvd) k (Nat.lt_succ_self k)
    rw [Polynomial.coeff_add, hcoeff_z, pow_two, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (seqTrunc z M).coeff i * (seqTrunc z M).coeff j) k] at h0
    have hlhs : (∑ i ∈ Finset.range (k + 1), (seqTrunc z M).coeff i * (seqTrunc z M).coeff (k - i)) =
        cauchyMul z z k := by
      unfold cauchyMul
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [seqTrunc_coeff, seqTrunc_coeff, ite_eq_left (by omega), ite_eq_left (by omega)]
    rw [hlhs, ← hres2, seriesDiscCoeff_eq_trunc c (Nat.lt_succ_self k)] at h0
    exact eq_neg_of_add_eq_zero_left h0
  -- Deduce `ν` is even (`ν = 2 * m`) and `z n = 0` for `n < m`, `z m ≠ 0`.
  have h2_ne : (2 : K) ≠ 0 := by norm_num
  have hv2_le : v (2 : K) ≤ 1 := by
    have := val_natCast_le_one v 2; simpa using this
  have h_even_and_bound : ∃ m : ℕ, ν = 2 * m ∧ (∀ k < m, z k = 0) ∧ z m ≠ 0 := by
    have hex : ∃ n, z n ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : cauchyMul z z ν = 0 := by
        unfold cauchyMul; exact Finset.sum_eq_zero fun i _ => by rw [hall i, zero_mul]
      rw [hz_sq ν] at h0
      exact hΔ_ne (neg_eq_zero.mp h0)
    let m := Nat.find hex
    have hm_ne : z m ≠ 0 := Nat.find_spec hex
    have hm_lt : ∀ k < m, z k = 0 := fun k hk => of_not_not (Nat.find_min hex hk)
    have h2m_eq : cauchyMul z z (2 * m) = z m * z m := by
      unfold cauchyMul
      rw [Finset.sum_eq_single m]
      · simp [show 2 * m - m = m by omega]
      · intro i hi hne
        have hi_le : i ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_cases hlt : i < m
        · rw [hm_lt i hlt, zero_mul]
        · rw [hm_lt (2 * m - i) (by omega), mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    have h2m_low : ∀ k < 2 * m, cauchyMul z z k = 0 := by
      intro k hk
      unfold cauchyMul
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hlt : i < m
      · rw [hm_lt i hlt, zero_mul]
      · rw [hm_lt (k - i) (by omega), mul_zero]
    have hν_eq : ν = 2 * m := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := h2m_low ν hlt
        rw [hz_sq ν] at this
        exact hΔ_ne (neg_eq_zero.mp this)
      · have h0 := hΔ_lt (2 * m) hgt
        have h1 := hz_sq (2 * m)
        rw [h2m_eq, h0, neg_zero] at h1
        exact mul_ne_zero hm_ne hm_ne h1
    exact ⟨m, hν_eq, hm_lt, hm_ne⟩
  obtain ⟨m, rfl, hm_lt, hm_ne⟩ := h_even_and_bound
  -- Normalize `w n := (z m)⁻¹ * z (n + m)`, so `w 0 = 1` and `cauchyMul w w k = (seriesDiscCoeff c 2 (2 * m))⁻¹ * seriesDiscCoeff c 2 (k + 2 * m)`.
  let w : ℕ → K := fun n => (z m)⁻¹ * z (n + m)
  let u : ℕ → K := fun k => (seriesDiscCoeff c 2 (2 * m))⁻¹ * seriesDiscCoeff c 2 (k + 2 * m)
  have hw0 : w 0 = 1 := by simp [w, inv_mul_cancel₀ hm_ne]
  have hΔ_2m : seriesDiscCoeff c 2 (2 * m) = -(z m * z m) := by
    have h1 := hz_sq (2 * m)
    have h2 : cauchyMul z z (2 * m) = z m * z m := by
      unfold cauchyMul
      rw [Finset.sum_eq_single m]
      · simp [show 2 * m - m = m by omega]
      · intro i hi hne
        have hi_le : i ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_cases hlt : i < m
        · rw [hm_lt i hlt, zero_mul]
        · rw [hm_lt (2 * m - i) (by omega), mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    rw [h2] at h1
    exact neg_eq_iff_eq_neg.mp h1.symm
  have hw_sq : ∀ k, cauchyPow w 2 k = u k := by
    intro k
    have hpow2 : cauchyPow w 2 k = cauchyMul w w k := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, cauchyPow_succ_apply]
      have hpow1 : cauchyPow w 1 = w := by
        funext n
        rw [show (1 : ℕ) = 0 + 1 from rfl, cauchyPow_succ_apply]
        unfold cauchyMul
        rw [Finset.sum_eq_single 0]
        · rw [cauchyPow_zero_apply]; simp
        · intro i _ hi
          rw [cauchyPow_zero_apply, ite_eq_right hi, zero_mul]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
      rw [hpow1]
    rw [hpow2]
    have hneg_k : seriesDiscCoeff c 2 (k + 2 * m) = -cauchyMul z z (k + 2 * m) :=
      neg_eq_iff_eq_neg.mp (hz_sq (k + 2 * m)).symm
    simp only [u, hneg_k, hΔ_2m, inv_neg, neg_mul, mul_neg, neg_neg]
    unfold cauchyMul
    have hshift : ∑ i ∈ Finset.range (k + 2 * m + 1), z i * z (k + 2 * m - i) =
        ∑ j ∈ Finset.range (k + 1), z (j + m) * z (k - j + m) := by
      rw [← Finset.sum_subset (s₁ := Finset.image (fun j => j + m) (Finset.range (k + 1)))
        (s₂ := Finset.range (k + 2 * m + 1))]
      · rw [Finset.sum_image (fun a _ b _ h => by omega)]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        congr 2; omega
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
      · intro x hx hnot
        have hx_le : x ≤ k + 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
        by_cases hlt : x < m
        · rw [hm_lt x hlt, zero_mul]
        · have hgt : k + m < x := by
            by_contra hle
            exact hnot (Finset.mem_image.mpr ⟨x - m, Finset.mem_range.mpr (by omega), by omega⟩)
          rw [hm_lt (k + 2 * m - x) (by omega), mul_zero]
    rw [hshift, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [w]
    rw [mul_inv]
    ring
  have hu_int : ∀ k, v (u k) ≤ 1 := by
    intro k
    simp only [u, map_mul, map_inv₀]
    have hne : v (seriesDiscCoeff c 2 (2 * m)) ≠ 0 := (Valuation.ne_zero_iff v).mpr hΔ_ne
    have h1 := mul_le_mul_of_nonneg_left (hΔ_unit (k + 2 * m))
      (zero_le : 0 ≤ (v (seriesDiscCoeff c 2 (2 * m)))⁻¹)
    rwa [inv_mul_cancel₀ hne] at h1
  have hw_bound := (val_mth_root_series_bound v (m := 2) (by omega) hw0 hu_int hw_sq).2
  have hvzm_le : v (z m) ≤ 1 := by
    have hsq_le : v (z m) ^ 2 ≤ 1 := by
      rw [pow_two, ← map_mul, ← Valuation.map_neg, ← hΔ_2m]
      exact val_seriesDiscCoeff_le_one v hc_val 2 (2 * m)
    by_contra hgt
    push Not at hgt
    have : 1 < v (z m) ^ 2 := by
      rw [pow_two]
      calc (1 : Γ₀) < v (z m) := hgt
        _ = v (z m) * 1 := (mul_one _).symm
        _ ≤ v (z m) * v (z m) := mul_le_mul_of_nonneg_left (le_of_lt hgt) zero_le
    exact not_lt_of_ge hsq_le this
  -- Conclude `v (z n) * (v 2 ^ 2) ^ n ≤ 1`, hence `v (y n) * (v 2 ^ 2) ^ n ≤ v 2⁻¹`.
  have hz_bound : ∀ n, v (z n) * (v (2 : K) ^ 2) ^ n ≤ 1 := by
    intro n
    by_cases hn : n < m
    · rw [hm_lt n hn, map_zero, zero_mul]; exact zero_le
    · have hzn : z n = z m * w (n - m) := by
        simp only [w, Nat.sub_add_cancel (by omega : m ≤ n), ← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul]
      rw [hzn, map_mul]
      have hpow_le : (v (2 : K) ^ 2) ^ n ≤ (v (2 : K) ^ 2) ^ (n - m) := by
        have hsplit : n = (n - m) + m := by omega
        conv_lhs => rw [hsplit, pow_add]
        calc (v (2 : K) ^ 2) ^ (n - m) * (v (2 : K) ^ 2) ^ m
            ≤ (v (2 : K) ^ 2) ^ (n - m) * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one' (pow_le_one' hv2_le 2) m) zero_le
          _ = (v (2 : K) ^ 2) ^ (n - m) := mul_one _
      calc v (z m) * v (w (n - m)) * (v (2 : K) ^ 2) ^ n
          ≤ 1 * (v (w (n - m)) * (v (2 : K) ^ 2) ^ (n - m)) := by
            rw [mul_assoc]
            exact mul_le_mul' hvzm_le (mul_le_mul_of_nonneg_left hpow_le zero_le)
        _ ≤ 1 * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            simpa using hw_bound (n - m)
        _ = 1 := mul_one 1
  intro n
  have hy_eq : y n = (2 : K)⁻¹ * (z n - c 1 n) := by
    simp only [z]; field_simp [h2_ne]; ring
  rw [hy_eq, map_mul, mul_assoc]
  have hinner : v (z n - c 1 n) * (v (2 : K) ^ 2) ^ n ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right (v.map_sub _ _) zero_le) ?_
    rcases le_total (v (z n)) (v (c 1 n)) with hle | hle
    · rw [max_eq_right hle]
      calc v (c 1 n) * (v (2 : K) ^ 2) ^ n
          ≤ 1 * 1 := mul_le_mul' (hc_val 1 n) (pow_le_one' (pow_le_one' hv2_le 2) n)
        _ = 1 := mul_one 1
    · rw [max_eq_left hle]
      exact hz_bound n
  calc v (2 : K)⁻¹ * (v (z n - c 1 n) * (v (2 : K) ^ 2) ^ n)
      ≤ v (2 : K)⁻¹ * 1 := mul_le_mul_of_nonneg_left hinner zero_le
    _ = v (2 : K)⁻¹ := mul_one _

end LowDegreeSeriesRadius

section NewtonBlowup

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- **Newton-Polygon Minimal-Slope Blowup for `G(0, Y) = Y^d`**:
Given any monic `v`-integral power series `c` of degree `d ≥ 2` with `∀ j < d, c j 0 = 0`
and unit discriminant of order `ν`, extracts the minimal coprime Newton slope `a / b`
(`1 ≤ b ≤ d`, `1 ≤ a`, `Nat.Coprime a b`) and constructs the ramified-and-blown-up monic
`v`-integral series `c_blow` such that:
- `c_blow` has a nonzero constant term `∃ j < d, c_blow j 0 ≠ 0`,
- whenever `2 ≤ b`, `c_blow (d - 1) 0 = 0`,
- `c_blow` satisfies the unit-discriminant condition with order `b * ν - d * (d - 1) * a`, and
- `y_blow n = (if b ∣ (n + a) then y ((n + a) / b) else 0)` is a formal root of `c_blow`. -/
theorem series_newton_blowup_exists (v : Valuation K Γ₀)
    {d ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hd : 2 ≤ d)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hconst0 : ∀ j < d, c j 0 = 0)
    (hΔ_ne : seriesDiscCoeff c d ν ≠ 0)
    (hΔ_lt : ∀ k < ν, seriesDiscCoeff c d k = 0)
    (hΔ_unit : ∀ k, v (seriesDiscCoeff c d k) ≤ v (seriesDiscCoeff c d ν))
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    ∃ (a b : ℕ), 1 ≤ a ∧ 1 ≤ b ∧ b ≤ d ∧ Nat.Coprime a b ∧
      d * (d - 1) * a ≤ b * ν ∧
      let c_ram := seriesRamifyT b c
      let c_blow := seriesBlowupY a d c_ram
      let y_blow : ℕ → K := fun n => if b ∣ (n + a) then y ((n + a) / b) else 0
      IsMonicSeries c_blow d ∧
      (∀ j k, v (c_blow j k) ≤ 1) ∧
      (∃ j < d, c_blow j 0 ≠ 0) ∧
      (2 ≤ b → c_blow (d - 1) 0 = 0) ∧
      seriesDiscCoeff c_blow d (b * ν - d * (d - 1) * a) ≠ 0 ∧
      (∀ k < b * ν - d * (d - 1) * a, seriesDiscCoeff c_blow d k = 0) ∧
      (∀ k, v (seriesDiscCoeff c_blow d k) ≤
            v (seriesDiscCoeff c_blow d (b * ν - d * (d - 1) * a))) ∧
      (∀ n < a, (if b ∣ n then y (n / b) else 0) = 0) ∧
      (∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c_blow M d).eval (seqTrunc y_blow M)) := by
  classical
  -- Step 1: Not all lower coefficients `c j k` (`j < d`) vanish, otherwise `Δ_G = 0`.
  have hex_nz : ∃ j ∈ Finset.range d, ∃ k, c j k ≠ 0 := by
    by_contra hall
    push Not at hall
    have hG_eq : bivTrunc c (ν + 1) d = Polynomial.X ^ d := by
      ext j k
      rw [bivTrunc_coeff_coeff, Polynomial.coeff_X_pow]
      by_cases hjeq : j = d
      · subst hjeq
        rw [ite_eq_left rfl, Polynomial.coeff_one]
        by_cases hk : k < ν + 1
        · rw [ite_eq_left ⟨le_refl _, hk⟩, hc_mon.1 k]
        · rw [ite_eq_right (fun h => hk h.2), ite_eq_right (by omega : k ≠ 0)]
      · rw [ite_eq_right hjeq, Polynomial.coeff_zero]
        split_ifs with h
        · exact hall j (Finset.mem_range.mpr (by omega)) k
        · rfl
    have hΔ0 : seriesDiscCoeff c d ν = 0 := by
      unfold seriesDiscCoeff
      dsimp only
      rw [hG_eq, Polynomial.derivative_X_pow]
      have hres0 : ((Polynomial.X : Polynomial (Polynomial K)) ^ d).resultant
          (Polynomial.C (d : Polynomial K) * Polynomial.X ^ (d - 1)) d (d - 1) = 0 := by
        -- Direct evaluation: first row of Sylvester matrix is identically 0.
        rw [Polynomial.resultant]
        refine Matrix.det_eq_zero_of_row_eq_zero ⟨0, by omega⟩ fun j => ?_
        refine Fin.addCases (fun c => ?_) (fun c => ?_) j
        · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc]
          split_ifs with h
          · have hc0 : c.1 = 0 := by omega
            rw [hc0, Nat.sub_zero, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow, ite_eq_right (by omega : 0 ≠ d - 1), mul_zero]
          · rfl
        · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc]
          split_ifs with h
          · have hc0 : c.1 = 0 := by omega
            rw [hc0, Nat.sub_zero, Polynomial.coeff_X_pow, ite_eq_right (by omega : 0 ≠ d)]
          · rfl
      rw [hres0, Polynomial.coeff_zero]
    exact hΔ_ne hΔ0
  -- Step 2: Among `S := { j ∈ range d | ∃ k, c j k ≠ 0 }`, choose `j₀` minimizing `ord_j / (d - j)`.
  let S : Finset ℕ := (Finset.range d).filter (fun j => ∃ k, c j k ≠ 0)
  have hS_ne : S.Nonempty := by
    rcases hex_nz with ⟨j, hj, hk⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hk⟩⟩
  let ordC : ℕ → ℕ := fun j => if h : ∃ k, c j k ≠ 0 then Nat.find h else 0
  have hord_pos : ∀ j ∈ S, 1 ≤ ordC j := by
    intro j hj
    have hj_lt : j < d := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hje : ∃ k, c j k ≠ 0 := (Finset.mem_filter.mp hj).2
    simp only [ordC, dite_eq_left hje]
    have hne := Nat.find_spec hje
    by_contra h0
    have heq0 : Nat.find hje = 0 := by omega
    rw [heq0] at hne
    exact hne (hconst0 j hj_lt)
  have hord_spec : ∀ j ∈ S, c j (ordC j) ≠ 0 := by
    intro j hj
    have hje : ∃ k, c j k ≠ 0 := (Finset.mem_filter.mp hj).2
    simp only [ordC, dite_eq_left hje]
    exact Nat.find_spec hje
  have hord_min : ∀ j ∈ S, ∀ k < ordC j, c j k = 0 := by
    intro j hj k hk
    have hje : ∃ k, c j k ≠ 0 := (Finset.mem_filter.mp hj).2
    simp only [ordC, dite_eq_left hje] at hk
    exact of_not_not (Nat.find_min hje hk)
  -- Minimize `ordC j * (d!) / (d - j)` over `j ∈ S`.
  let score : ℕ → ℕ := fun j => ordC j * (d.factorial / (d - j))
  obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := Finset.exists_min_image S score hS_ne
  have hj₀_lt : j₀ < d := Finset.mem_range.mp (Finset.mem_filter.mp hj₀_mem).1
  have hslope_le : ∀ j ∈ S, ordC j₀ * (d - j) ≤ ordC j * (d - j₀) := by
    intro j hj
    have hj_lt : j < d := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hle := hj₀_min j hj
    have hdvd0 : (d - j₀) ∣ d.factorial := Nat.dvd_factorial (by omega) (by omega)
    have hdvdj : (d - j) ∣ d.factorial := Nat.dvd_factorial (by omega) (by omega)
    have hmul : ordC j₀ * (d - j) * d.factorial ≤ ordC j * (d - j₀) * d.factorial := by
      have h1 : score j₀ * (d - j₀) * (d - j) = ordC j₀ * (d - j) * d.factorial := by
        simp only [score]
        have hmul0 := Nat.div_mul_cancel hdvd0
        calc ordC j₀ * (d.factorial / (d - j₀)) * (d - j₀) * (d - j)
            = ordC j₀ * (d.factorial / (d - j₀) * (d - j₀)) * (d - j) := by ring
          _ = ordC j₀ * d.factorial * (d - j) := by rw [hmul0]
          _ = ordC j₀ * (d - j) * d.factorial := by ring
      have h2 : score j * (d - j₀) * (d - j) = ordC j * (d - j₀) * d.factorial := by
        simp only [score]
        have hmulj := Nat.div_mul_cancel hdvdj
        calc ordC j * (d.factorial / (d - j)) * (d - j₀) * (d - j)
            = ordC j * (d - j₀) * (d.factorial / (d - j) * (d - j)) := by ring
          _ = ordC j * (d - j₀) * d.factorial := by rw [hmulj]
      rw [← h1, ← h2]
      exact Nat.mul_le_mul_right (d - j) (Nat.mul_le_mul_right (d - j₀) hle)
    exact Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos d)
  -- Reduce the slope `ordC j₀ / (d - j₀)` to lowest terms `a / b`.
  let g := Nat.gcd (ordC j₀) (d - j₀)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  let a := ordC j₀ / g
  let b := (d - j₀) / g
  have ha_mul : a * g = ordC j₀ := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hb_mul : b * g = d - j₀ := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero fun ha0 => by
    have := hord_pos j₀ hj₀_mem
    rw [ha0, zero_mul] at ha_mul; omega
  have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero fun hb0 => by
    rw [hb0, zero_mul] at hb_mul; omega
  have hb_le : b ≤ d := by
    have : b ≤ d - j₀ := Nat.div_le_self _ _
    omega
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos
  -- Step 3: Apply `seriesRamifyT_unitDisc` with `b`, then `seriesBlowupY_unitDisc` with `a`.
  obtain ⟨hcR_mon, hcR_val, _, hΔR_ne, hΔR_lt, hΔR_unit, hrootR⟩ :=
    seriesRamifyT_unitDisc v hb_pos hc_mon hc_val hΔ_ne hΔ_lt hΔ_unit hroot
  have hvanR : ∀ j < d, ∀ k < (d - j) * a, seriesRamifyT b c j k = 0 := by
    intro j hj k hk
    simp only [seriesRamifyT]
    split_ifs with hdvd
    · obtain ⟨r, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left r (by omega)]
      by_cases hjS : j ∈ S
      · refine hord_min j hjS r ?_
        have h1 := hslope_le j hjS
        have h2 : b * r * g < (d - j) * a * g := Nat.mul_lt_mul_of_pos_right hk hg_pos
        have h3 : (d - j₀) * r < (d - j) * ordC j₀ := by
          calc (d - j₀) * r = b * g * r := by rw [hb_mul]
            _ = b * r * g := by ring
            _ < (d - j) * a * g := h2
            _ = (d - j) * (a * g) := by ring
            _ = (d - j) * ordC j₀ := by rw [ha_mul]
        nlinarith
      · have hnot : ¬ ∃ t, c j t ≠ 0 := fun h => hjS (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, h⟩)
        push Not at hnot
        exact hnot r
    · rfl
  obtain ⟨hν_ge, hcB_mon, hcB_val, _, hΔB_ne, hΔB_lt, hΔB_unit, hyR_low, hrootB⟩ :=
    seriesBlowupY_unitDisc v (by omega : 1 ≤ d) hcR_mon hcR_val hvanR hΔR_ne hΔR_lt hΔR_unit hrootR
  have hconst_nz : ∃ j < d, seriesBlowupY a d (seriesRamifyT b c) j 0 ≠ 0 := by
    refine ⟨j₀, hj₀_lt, ?_⟩
    simp only [seriesBlowupY, show j₀ ≤ d by omega, ↓reduceIte, zero_add, seriesRamifyT]
    have hmul_eq : (d - j₀) * a = b * ordC j₀ := by
      calc (d - j₀) * a = (b * g) * a := by rw [hb_mul]
        _ = b * (a * g) := by ring
        _ = b * ordC j₀ := by rw [ha_mul]
    rw [hmul_eq, ite_eq_left (dvd_mul_right b (ordC j₀)),
      Nat.mul_div_cancel_left (ordC j₀) (by omega)]
    exact hord_spec j₀ hj₀_mem
  have hdm1_zero : 2 ≤ b → seriesBlowupY a d (seriesRamifyT b c) (d - 1) 0 = 0 := by
    intro hb2
    simp only [seriesBlowupY, show d - 1 ≤ d by omega, ↓reduceIte, zero_add,
      show d - (d - 1) = 1 by omega, one_mul, seriesRamifyT]
    have hnot_dvd : ¬ b ∣ a := by
      intro hdvd
      have h1 : b ∣ Nat.gcd a b := Nat.dvd_gcd hdvd (dvd_refl b)
      rw [hcop.gcd_eq_one] at h1
      have := Nat.le_of_dvd (by omega) h1
      omega
    rw [ite_eq_right hnot_dvd]
  exact ⟨a, b, ha_pos, hb_pos, hb_le, hcop, hν_ge, hcB_mon, hcB_val, hconst_nz, hdm1_zero,
    hΔB_ne, hΔB_lt, hΔB_unit, hyR_low, hrootB⟩

end NewtonBlowup

end Smale5
