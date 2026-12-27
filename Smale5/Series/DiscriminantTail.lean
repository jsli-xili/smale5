/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.StrictUnitLeading

/-! # Stabilization of the discriminant

When each integral coefficient sequence eventually lies in the maximal ideal, the
reduced truncations stabilize. The reduced discriminant then has only finitely many
nonzero coefficients.
-/

namespace Smale5

section ResidueDiscriminantTail

variable {K : Type*} [Field K]
variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- Lift a finite bivariate truncation to the valuation subring coefficientwise. -/
private noncomputable def liftBivTruncToValuationSubring
    (v : Valuation K Γ₀) (c : ℕ → ℕ → K) (M d : ℕ)
    (hc : ∀ j k, v (c j k) ≤ 1) :
    Polynomial (Polynomial (v.valuationSubring)) :=
  bivTrunc
    (fun j k =>
      (⟨c j k, (Valuation.mem_valuationSubring_iff v (c j k)).2 (hc j k)⟩ :
        v.valuationSubring))
    M d

private lemma liftBivTruncToValuationSubring_coeff_coeff
    (v : Valuation K Γ₀) (c : ℕ → ℕ → K) (M d j k : ℕ)
    (hc : ∀ j k, v (c j k) ≤ 1) :
    ((liftBivTruncToValuationSubring v c M d hc).coeff j).coeff k =
      if j ≤ d ∧ k < M then
        (⟨c j k, (Valuation.mem_valuationSubring_iff v (c j k)).2 (hc j k)⟩ :
          v.valuationSubring)
      else 0 := by
  simpa [liftBivTruncToValuationSubring] using
    (bivTrunc_coeff_coeff
      (fun j k =>
        (⟨c j k, (Valuation.mem_valuationSubring_iff v (c j k)).2 (hc j k)⟩ :
          v.valuationSubring))
      M d j k)

/-- Mapping a lifted truncation back to `K` recovers the original truncation. -/
private lemma mapBivPoly_liftBivTruncToValuationSubring
    (v : Valuation K Γ₀) (c : ℕ → ℕ → K) (M d : ℕ)
    (hc : ∀ j k, v (c j k) ≤ 1) :
    mapBivPoly (v.valuationSubring.subtype)
      (liftBivTruncToValuationSubring v c M d hc) =
        bivTrunc c M d := by
  ext j k
  rw [mapBivPoly_coeff,
    liftBivTruncToValuationSubring_coeff_coeff,
    bivTrunc_coeff_coeff]
  by_cases hj : j ≤ d <;> by_cases hk : k < M <;> simp [hj, hk]

/-- Once all coefficient tails lie in the maximal ideal, the residue of the lifted
bivariate truncation is independent of the truncation length. -/
private lemma mapBivPoly_liftBivTrunc_stable
    (v : Valuation K Γ₀) (c : ℕ → ℕ → K) (d N M : ℕ)
    (hc : ∀ j k, v (c j k) ≤ 1)
    (htail : ∀ j k, N < k → v (c j k) < 1)
    (hNM : N + 1 ≤ M) :
    mapBivPoly (IsLocalRing.residue (v.valuationSubring))
        (liftBivTruncToValuationSubring v c M d hc) =
      mapBivPoly (IsLocalRing.residue (v.valuationSubring))
        (liftBivTruncToValuationSubring v c (N + 1) d hc) := by
  let A := v.valuationSubring
  let q : A →+* IsLocalRing.ResidueField A := IsLocalRing.residue A
  ext j k
  rw [mapBivPoly_coeff, mapBivPoly_coeff,
    liftBivTruncToValuationSubring_coeff_coeff,
    liftBivTruncToValuationSubring_coeff_coeff]
  by_cases hj : j ≤ d
  · by_cases hk : k < N + 1
    · have hkM : k < M := lt_of_lt_of_le hk hNM
      simp [hj, hk, hkM]
    · have hNk : N < k := by omega
      by_cases hkM : k < M
      · have hmem :
            (⟨c j k, (Valuation.mem_valuationSubring_iff v (c j k)).2 (hc j k)⟩ :
              A) ∈ IsLocalRing.maximalIdeal A := by
          exact (Valuation.mem_maximalIdeal_iff _ v).2 (htail j k hNk)
        have hzero :
            q (⟨c j k,
              (Valuation.mem_valuationSubring_iff v (c j k)).2 (hc j k)⟩ : A) = 0 :=
          (IsLocalRing.residue_eq_zero_iff _).2 hmem
        rw [ite_eq_left ⟨hj, hkM⟩, ite_eq_right (fun h => hk h.2), map_zero]
        exact hzero
      · simp [hj, hk, hkM]
  · simp [hj]

/-- The residue of the discriminant coefficient sequence is represented by one
ordinary polynomial over the residue field, provided every coefficient sequence has a
uniform tail in the maximal ideal.

More precisely, this exposes the actual reduced bivariate polynomial `Gbar` over
`κ[T]`, its finite coefficient support in `T`, and the coefficient identity
`residue(Δ_k) = coeff_k(resultant_Y(Gbar, ∂_Y Gbar))`. -/
theorem exists_residueBivPolynomial_seriesDiscCoeff_of_fixed_tail
    (v : Valuation K Γ₀) {d : ℕ} {c : ℕ → ℕ → K}
    (N : ℕ)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hc_tail : ∀ j k, N < k → v (c j k) < 1) :
    ∃ Gbar : Polynomial (Polynomial (IsLocalRing.ResidueField (v.valuationSubring))),
        (∀ j k, (Gbar.coeff j).coeff k =
          if j ≤ d ∧ k < N + 1 then
            IsLocalRing.residue (v.valuationSubring)
              (⟨c j k, (Valuation.mem_valuationSubring_iff v (c j k)).2 (hc_val j k)⟩ :
                v.valuationSubring)
          else 0) ∧
        ∀ k,
          IsLocalRing.residue (v.valuationSubring)
            (⟨seriesDiscCoeff c d k,
              (Valuation.mem_valuationSubring_iff v (seriesDiscCoeff c d k)).2
                (val_seriesDiscCoeff_le_one v hc_val d k)⟩ :
                v.valuationSubring) =
            (Gbar.resultant Gbar.derivative d (d - 1)).coeff k := by
  classical
  let A := v.valuationSubring
  let q : A →+* IsLocalRing.ResidueField A := IsLocalRing.residue A
  let G₀ : Polynomial (Polynomial A) :=
    liftBivTruncToValuationSubring v c (N + 1) d hc_val
  let Gbar : Polynomial (Polynomial (IsLocalRing.ResidueField A)) :=
    mapBivPoly q G₀
  let Rbar : Polynomial (IsLocalRing.ResidueField A) :=
    Gbar.resultant Gbar.derivative d (d - 1)
  refine ⟨Gbar, ?_, ?_⟩
  · intro j k
    rw [mapBivPoly_coeff,
      liftBivTruncToValuationSubring_coeff_coeff]
    by_cases hj : j ≤ d <;> by_cases hk : k < N + 1 <;>
      simp [hj, hk, q, A]
  intro k
  let M : ℕ := max (N + 1) (k + 1)
  let GM : Polynomial (Polynomial A) :=
    liftBivTruncToValuationSubring v c M d hc_val
  have hstable : mapBivPoly q GM = Gbar := by
    dsimp only [GM, Gbar, G₀, q, A]
    exact mapBivPoly_liftBivTrunc_stable v c d N M hc_val hc_tail
      (le_max_left (N + 1) (k + 1))
  have hstableDeriv :
      mapBivPoly q GM.derivative = Gbar.derivative := by
    rw [← mapBivPoly_derivative, hstable]
  have hresQ :
      Rbar = (GM.resultant GM.derivative d (d - 1)).map q := by
    change Gbar.resultant Gbar.derivative d (d - 1) = _
    calc
      Gbar.resultant Gbar.derivative d (d - 1) =
          (mapBivPoly q GM).resultant (mapBivPoly q GM.derivative) d (d - 1) := by
            rw [hstable, hstableDeriv]
      _ = (GM.resultant GM.derivative d (d - 1)).map q :=
        mapBivPoly_resultant q GM GM.derivative d (d - 1)
  have hGMK :
      mapBivPoly A.subtype GM = bivTrunc c M d := by
    dsimp only [GM, M, A]
    exact mapBivPoly_liftBivTruncToValuationSubring v c M d hc_val
  have hGMKDeriv :
      mapBivPoly A.subtype GM.derivative = (bivTrunc c M d).derivative := by
    rw [← mapBivPoly_derivative, hGMK]
  have hresK :
      (GM.resultant GM.derivative d (d - 1)).map A.subtype =
        (bivTrunc c M d).resultant (bivTrunc c M d).derivative d (d - 1) := by
    calc
      (GM.resultant GM.derivative d (d - 1)).map A.subtype =
          (mapBivPoly A.subtype GM).resultant
            (mapBivPoly A.subtype GM.derivative) d (d - 1) :=
        (mapBivPoly_resultant A.subtype GM GM.derivative d (d - 1)).symm
      _ = _ := by rw [hGMK, hGMKDeriv]
  let ak : A :=
    ⟨seriesDiscCoeff c d k,
      (Valuation.mem_valuationSubring_iff v (seriesDiscCoeff c d k)).2
        (val_seriesDiscCoeff_le_one v hc_val d k)⟩
  have hcoeffK :
      A.subtype ((GM.resultant GM.derivative d (d - 1)).coeff k) =
        ((bivTrunc c M d).resultant (bivTrunc c M d).derivative d (d - 1)).coeff k := by
    calc
      A.subtype ((GM.resultant GM.derivative d (d - 1)).coeff k) =
          ((GM.resultant GM.derivative d (d - 1)).map A.subtype).coeff k := by
            rw [Polynomial.coeff_map]
      _ = _ := by rw [hresK]
  have hAk : ak = (GM.resultant GM.derivative d (d - 1)).coeff k := by
    apply Subtype.ext
    change seriesDiscCoeff c d k =
      A.subtype ((GM.resultant GM.derivative d (d - 1)).coeff k)
    calc
      seriesDiscCoeff c d k =
          ((bivTrunc c M d).resultant (bivTrunc c M d).derivative d (d - 1)).coeff k :=
        (seriesDiscCoeff_eq_trunc c (M := M) (by dsimp [M]; omega)).symm
      _ = A.subtype ((GM.resultant GM.derivative d (d - 1)).coeff k) :=
        hcoeffK.symm
  have hcoeffQ : q ak = Rbar.coeff k := by
    calc
      q ak = q ((GM.resultant GM.derivative d (d - 1)).coeff k) := by rw [hAk]
      _ = ((GM.resultant GM.derivative d (d - 1)).map q).coeff k := by
        rw [Polynomial.coeff_map]
      _ = Rbar.coeff k := by rw [hresQ]
  simpa [q, ak, A, Rbar] using hcoeffQ


/-- Existential-tail wrapper around the fixed-cutoff residue-polynomial construction. -/
theorem exists_residueBivPolynomial_seriesDiscCoeff_of_coefficient_tail
    (v : Valuation K Γ₀) {d : ℕ} {c : ℕ → ℕ → K}
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hc_tail : ∃ N, ∀ j k, N < k → v (c j k) < 1) :
    ∃ N : ℕ,
      ∃ Gbar : Polynomial (Polynomial (IsLocalRing.ResidueField (v.valuationSubring))),
        (∀ j k, (Gbar.coeff j).coeff k =
          if j ≤ d ∧ k < N + 1 then
            IsLocalRing.residue (v.valuationSubring)
              (⟨c j k, (Valuation.mem_valuationSubring_iff v (c j k)).2 (hc_val j k)⟩ :
                v.valuationSubring)
          else 0) ∧
        ∀ k,
          IsLocalRing.residue (v.valuationSubring)
            (⟨seriesDiscCoeff c d k,
              (Valuation.mem_valuationSubring_iff v (seriesDiscCoeff c d k)).2
                (val_seriesDiscCoeff_le_one v hc_val d k)⟩ :
                v.valuationSubring) =
            (Gbar.resultant Gbar.derivative d (d - 1)).coeff k := by
  obtain ⟨N, hN⟩ := hc_tail
  obtain ⟨Gbar, hGcoeff, hΔcoeff⟩ :=
    exists_residueBivPolynomial_seriesDiscCoeff_of_fixed_tail v N hc_val hN
  exact ⟨N, Gbar, hGcoeff, hΔcoeff⟩


/-- The residue polynomial itself is the resultant of the exposed reduced bivariate
polynomial. This compatibility wrapper keeps the original API used by the tail bound. -/
theorem exists_residuePolynomial_seriesDiscCoeff_of_coefficient_tail
    (v : Valuation K Γ₀) {d : ℕ} {c : ℕ → ℕ → K}
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hc_tail : ∃ N, ∀ j k, N < k → v (c j k) < 1) :
    ∃ Rbar : Polynomial (IsLocalRing.ResidueField (v.valuationSubring)),
      ∀ k,
        IsLocalRing.residue (v.valuationSubring)
          (⟨seriesDiscCoeff c d k,
            (Valuation.mem_valuationSubring_iff v (seriesDiscCoeff c d k)).2
              (val_seriesDiscCoeff_le_one v hc_val d k)⟩ :
            v.valuationSubring) = Rbar.coeff k := by
  obtain ⟨N, Gbar, _, hcoeff⟩ :=
    exists_residueBivPolynomial_seriesDiscCoeff_of_coefficient_tail v hc_val hc_tail
  exact ⟨Gbar.resultant Gbar.derivative d (d - 1), hcoeff⟩


/-- If every coefficient sequence is integral and eventually enters the maximal ideal,
then the discriminant coefficient sequence is eventually strictly below `1`.

The proof is now a corollary of the stronger fixed-residue-polynomial statement above. -/
theorem seriesDiscCoeff_eventuallyValLt_one_of_coefficient_tail
    (v : Valuation K Γ₀) {d : ℕ} {c : ℕ → ℕ → K}
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hc_tail : ∃ N, ∀ j k, N < k → v (c j k) < 1) :
    EventuallyValLt v (seriesDiscCoeff c d) 1 := by
  obtain ⟨Rbar, hRbar⟩ :=
    exists_residuePolynomial_seriesDiscCoeff_of_coefficient_tail v hc_val hc_tail
  refine ⟨Rbar.natDegree, ?_⟩
  intro k hk
  let ak : v.valuationSubring :=
    ⟨seriesDiscCoeff c d k,
      (Valuation.mem_valuationSubring_iff v (seriesDiscCoeff c d k)).2
        (val_seriesDiscCoeff_le_one v hc_val d k)⟩
  have hzero : Rbar.coeff k = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt hk
  have hcoeff : IsLocalRing.residue (v.valuationSubring) ak = Rbar.coeff k := by
    simpa [ak] using hRbar k
  have hqzero : IsLocalRing.residue (v.valuationSubring) ak = 0 := by
    rw [hcoeff, hzero]
  have hmem : ak ∈ IsLocalRing.maximalIdeal (v.valuationSubring) :=
    (IsLocalRing.residue_eq_zero_iff _).1 hqzero
  exact (Valuation.mem_maximalIdeal_iff _ v).1 hmem

/-- In a strict unit-leading corner model, the common coefficient tail begins strictly
after the explicit cutoff `d * a`. -/
theorem cornerModel_all_coeffs_eventuallyValLt_one_explicit
    {d : ℕ} (M : StrictUnitLeadingCornerModel d) :
    ∀ j k, d * M.a < k → M.w.valuation M.L (M.c₁ j k) < 1 := by
  intro j k hk
  by_cases hj : j < d
  · apply M.habove_lt j hj k
    calc
      (d - j) * M.a ≤ d * M.a :=
        Nat.mul_le_mul_right M.a (Nat.sub_le d j)
      _ < k := hk
      _ ≤ M.b * k := by
        calc
          k = 1 * k := by simp
          _ ≤ M.b * k := Nat.mul_le_mul_right k M.hb
  · by_cases hjd : j = d
    · subst j
      have hd : 1 ≤ d := le_trans M.hb M.hbd
      have hNpos : 0 < d * M.a := Nat.mul_pos hd M.ha
      have hk0 : k ≠ 0 := by omega
      rw [M.hc₁_mon.1 k, ite_eq_right hk0, map_zero]
      exact zero_lt_one
    · have hj' : d < j := by omega
      rw [M.hc₁_mon.2 j hj' k, map_zero]
      exact zero_lt_one

/-- In a strict unit-leading corner model, all coefficient sequences have a common
finite tail in the maximal ideal. -/
theorem cornerModel_all_coeffs_eventuallyValLt_one
    {d : ℕ} (M : StrictUnitLeadingCornerModel d) :
    ∃ N, ∀ j k, N < k → M.w.valuation M.L (M.c₁ j k) < 1 :=
  ⟨d * M.a, (cornerModel_all_coeffs_eventuallyValLt_one_explicit M)⟩

/-- The discriminant coefficients of a strict unit-leading corner model are eventually
non-units. The assertion concerns the reduction of the discriminant. -/
theorem cornerModel_seriesDiscCoeff_eventuallyValLt_one
    {d : ℕ} (M : StrictUnitLeadingCornerModel d) :
    EventuallyValLt (M.w.valuation M.L) (seriesDiscCoeff M.c₁ d) 1 := by
  apply seriesDiscCoeff_eventuallyValLt_one_of_coefficient_tail
    (v := M.w.valuation M.L) (c := M.c₁) (d := d) M.hc₁_val
  exact (cornerModel_all_coeffs_eventuallyValLt_one M)


end ResidueDiscriminantTail

end Smale5
