import Smale5.Local.UnitDiscriminantReduction
import Mathlib.Algebra.Polynomial.Expand

/-! # Changes of variables for a monic equation

Tschirnhaus translation, rescaling and ramification control the change in the
discriminant, including in the cubic case.
-/

namespace Smale5

open Polynomial

/-! ### 1. Polynomial `Y`-Shift and Tschirnhaus Depression -/

section TschirnhausShift

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

private lemma natDegree_X_add_C_pow_le {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    ((Polynomial.X + Polynomial.C a) ^ k).natDegree ≤ k := by
  calc ((Polynomial.X + Polynomial.C a) ^ k).natDegree
      ≤ k * (Polynomial.X + Polynomial.C a).natDegree := Polynomial.natDegree_pow_le
    _ ≤ k * 1 := Nat.mul_le_mul_left k (Polynomial.natDegree_add_le _ _ |>.trans
        (max_le Polynomial.natDegree_X_le (by simp)))
    _ = k := mul_one k

private lemma coeff_X_add_C_pow_self {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    ((Polynomial.X + Polynomial.C a) ^ k).coeff k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
      ih, Polynomial.coeff_eq_zero_of_natDegree_lt
        (Nat.lt_succ_of_le (natDegree_X_add_C_pow_le a k)), zero_mul, add_zero]

private lemma coeff_X_add_C_pow_pred {R : Type*} [CommRing R] (a : R) (d : ℕ) (hd : 1 ≤ d) :
    ((Polynomial.X + Polynomial.C a) ^ d).coeff (d - 1) = (d : R) * a := by
  rw [add_pow]
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (d - 1)]
  · rw [show d - (d - 1) = 1 by omega, pow_one, ← Polynomial.C_eq_natCast,
      mul_assoc, ← map_mul, mul_comm (Polynomial.X ^ (d - 1)), Polynomial.coeff_C_mul_X_pow]
    simp only [↓reduceIte, Nat.choose_symm_of_eq_add (show d = (d - 1) + 1 by omega),
      Nat.choose_one_right]
    ring
  · intro i _ hne
    rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul,
      mul_comm (Polynomial.X ^ i), Polynomial.coeff_C_mul_X_pow, ite_eq_right hne.symm]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (by omega)))

private lemma coeff_comp_X_add_C_pred {R : Type*} [CommRing R]
    {G : Polynomial R} {d : ℕ} (hd : 1 ≤ d) (hmon : G.Monic) (hdeg : G.natDegree = d) (a : R) :
    (G.comp (Polynomial.X + Polynomial.C a)).coeff (d - 1) = G.coeff (d - 1) + (d : R) * a := by
  have hG_eq : G = Polynomial.X ^ d + Polynomial.C (G.coeff (d - 1)) * Polynomial.X ^ (d - 1) +
      ∑ j ∈ Finset.range (d - 1), Polynomial.C (G.coeff j) * Polynomial.X ^ j := by
    ext j
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
      Polynomial.finsetSum_coeff]
    by_cases hj : j < d - 1
    · rw [Finset.sum_eq_single j]
      · simp [show j ≠ d by omega, show j ≠ d - 1 by omega]
      · intro i _ hi; simp [hi.symm]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hj))
    · rw [Finset.sum_eq_zero]
      · by_cases hjeq : j = d - 1
        · rw [hjeq]; simp [show d - 1 ≠ d by omega]
        · by_cases hjd : j = d
          · rw [hjd]
            have hcd : G.coeff d = 1 := by rw [← hdeg, ← Polynomial.leadingCoeff, hmon.leadingCoeff]
            simp [hcd, show d ≠ d - 1 by omega]
          · simp [hjeq, hjd, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < j)]
      · intro i hi
        have hi_lt : i < d - 1 := Finset.mem_range.mp hi
        simp [show j ≠ i by omega]
  conv_lhs => rw [hG_eq]
  rw [Polynomial.add_comp, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Smale5.finsetSum_comp]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  have hsum0 : ∑ x ∈ Finset.range (d - 1),
      ((Polynomial.C (G.coeff x) * Polynomial.X ^ x).comp (Polynomial.X + Polynomial.C a)).coeff (d - 1) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx_lt : x < d - 1 := Finset.mem_range.mp hx
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.coeff_C_mul]
    have hdeg_lt : ((Polynomial.X + Polynomial.C a) ^ x).natDegree < d - 1 :=
      lt_of_le_of_lt (natDegree_X_add_C_pow_le a x) hx_lt
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
  rw [hsum0, add_zero, coeff_X_add_C_pow_self a (d - 1), mul_one,
    coeff_X_add_C_pow_pred a d hd, add_comm]

private noncomputable def liftBivToValInt (v : Valuation K Γ₀)
    (G : Polynomial (Polynomial K)) (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1) :
    Polynomial (Polynomial v.integer) :=
  ∑ j ∈ Finset.range (G.natDegree + 1),
    Polynomial.monomial j
      (∑ k ∈ Finset.range ((G.coeff j).natDegree + 1),
        Polynomial.monomial k (⟨(G.coeff j).coeff k, hG j k⟩ : v.integer))

private lemma map_liftBivToValInt (v : Valuation K Γ₀)
    (G : Polynomial (Polynomial K)) (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1) :
    (liftBivToValInt v G hG).map (Polynomial.mapRingHom v.integer.subtype) = G := by
  ext j k
  rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
  simp only [liftBivToValInt, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hj : j ≤ G.natDegree
  · rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hk : k ≤ (G.coeff j).natDegree
      · rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hi; simp [hi]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
      · rw [Finset.sum_eq_zero]
        · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (G.coeff j).natDegree < k)]
        · intro i hi
          have hi_lt : i < (G.coeff j).natDegree + 1 := Finset.mem_range.mp hi
          simp [show i ≠ k by omega]
    · intro i _ hi; simp [hi]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  · rw [Finset.sum_eq_zero]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < j)]
    · intro i hi
      have hi_lt : i < G.natDegree + 1 := Finset.mem_range.mp hi
      simp [show i ≠ j by omega]

/-- **Polynomial `Y`-Shift Invariance (`Y ↦ Y + a(T)`)**:
Shifting `G(T, Y)` by any `v`-integral polynomial `a ∈ O_v[T]` preserves monicity, `Y`-degree,
`v`-integrality, exact discriminant `Δ_G`, unit-discriminant condition, and formal roots. -/
theorem biv_poly_y_shift_unitDisc (v : Valuation K Γ₀)
    {d ν : ℕ} {G : Polynomial (Polynomial K)} {a : Polynomial K} {y : ℕ → K}
    (hmon : G.Monic) (hdeg : G.natDegree = d)
    (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1)
    (ha : ∀ k, v (a.coeff k) ≤ 1)
    (hδ_ne : (G.resultant G.derivative d (d - 1)).coeff ν ≠ 0)
    (hδ_lt : ∀ k < ν, (G.resultant G.derivative d (d - 1)).coeff k = 0)
    (hunit : ∀ k, v ((G.resultant G.derivative d (d - 1)).coeff k) ≤
                  v ((G.resultant G.derivative d (d - 1)).coeff ν))
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M)) :
    let G₁ := G.comp (Polynomial.X + Polynomial.C a)
    let y₁ : ℕ → K := fun n => y n - a.coeff n
    G₁.Monic ∧ G₁.natDegree = d ∧
    (∀ j k, v ((G₁.coeff j).coeff k) ≤ 1) ∧
    G₁.resultant G₁.derivative d (d - 1) = G.resultant G.derivative d (d - 1) ∧
    (G₁.resultant G₁.derivative d (d - 1)).coeff ν ≠ 0 ∧
    (∀ k < ν, (G₁.resultant G₁.derivative d (d - 1)).coeff k = 0) ∧
    (∀ k, v ((G₁.resultant G₁.derivative d (d - 1)).coeff k) ≤
          v ((G₁.resultant G₁.derivative d (d - 1)).coeff ν)) ∧
    (∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G₁.eval (seqTrunc y₁ M)) := by
  intro G₁ y₁
  have hlin_mon : (Polynomial.X + Polynomial.C a : Polynomial (Polynomial K)).Monic :=
    Polynomial.monic_X_add_C a
  have hlin_deg : (Polynomial.X + Polynomial.C a : Polynomial (Polynomial K)).natDegree = 1 :=
    Polynomial.natDegree_X_add_C a
  have hG₁_mon : G₁.Monic := hmon.comp hlin_mon (by rw [hlin_deg]; omega)
  have hG₁_deg : G₁.natDegree = d := by
    rw [Polynomial.natDegree_comp, hdeg, hlin_deg, mul_one]
  have hG₁_taylor : G₁ = G.taylor a := by rw [Polynomial.taylor_apply]
  have hG₁_deriv_taylor : G₁.derivative = G.derivative.taylor a := by
    rw [show G₁ = G.comp (Polynomial.X + Polynomial.C a) from rfl,
      Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_C, add_zero, one_mul, Polynomial.taylor_apply]
  have hG₁_val : ∀ j k, v ((G₁.coeff j).coeff k) ≤ 1 := by
    let G₀ := liftBivToValInt v G hG
    let a₀ : Polynomial v.integer :=
      ∑ k ∈ Finset.range (a.natDegree + 1), Polynomial.monomial k (⟨a.coeff k, ha k⟩ : v.integer)
    have ha₀_map : a₀.map v.integer.subtype = a := by
      ext k
      rw [Polynomial.coeff_map]
      simp only [a₀, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hk : k ≤ a.natDegree
      · rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hi; simp [hi]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
      · rw [Finset.sum_eq_zero]
        · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < k)]
        · intro i hi
          have hi_lt : i < a.natDegree + 1 := Finset.mem_range.mp hi
          simp [show i ≠ k by omega]
    let G₁₀ : Polynomial (Polynomial v.integer) := G₀.comp (Polynomial.X + Polynomial.C a₀)
    have hmap : G₁₀.map (Polynomial.mapRingHom v.integer.subtype) = G₁ := by
      dsimp only [G₁₀, G₁]
      rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
      have hG₀ : G₀.map (Polynomial.mapRingHom v.integer.subtype) = G := map_liftBivToValInt v G hG
      have ha_map : (Polynomial.mapRingHom v.integer.subtype) a₀ = a := ha₀_map
      rw [hG₀, ha_map]
    intro j k
    rw [← hmap, Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    exact ((G₁₀.coeff j).coeff k).2
  have hres_eq : G₁.resultant G₁.derivative d (d - 1) = G.resultant G.derivative d (d - 1) := by
    have hD_deg : G.derivative.natDegree ≤ d - 1 := by
      rw [← hdeg]; exact Polynomial.natDegree_derivative_le G
    have ht := Polynomial.resultant_taylor G G.derivative a
    rw [← hG₁_taylor, ← hG₁_deriv_taylor] at ht
    have hD_eq : G₁.derivative.natDegree = G.derivative.natDegree := by
      rw [hG₁_deriv_taylor, Polynomial.taylor_apply, Polynomial.natDegree_comp, hlin_deg, mul_one]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hD_deg
    have hk1 : d - 1 = G₁.derivative.natDegree + k := by omega
    have hL : G₁.resultant G₁.derivative d (d - 1) =
        G₁.leadingCoeff ^ k * G₁.resultant G₁.derivative := by
      rw [hk1, ← hG₁_deg, Polynomial.leadingCoeff]
      exact Polynomial.resultant_add_right_deg G₁ G₁.derivative G₁.natDegree G₁.derivative.natDegree k le_rfl
    have hR : G.resultant G.derivative d (d - 1) =
        G.leadingCoeff ^ k * G.resultant G.derivative := by
      rw [hk, ← hdeg, Polynomial.leadingCoeff]
      exact Polynomial.resultant_add_right_deg G G.derivative G.natDegree G.derivative.natDegree k le_rfl
    rw [hL, hR, hG₁_mon.leadingCoeff, hmon.leadingCoeff, ht]
  have hroot₁ : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G₁.eval (seqTrunc y₁ M) := by
    intro M
    have hdiff_a : (Polynomial.X : Polynomial K) ^ M ∣ (seqTrunc y₁ M + a) - seqTrunc y M := by
      rw [Polynomial.X_pow_dvd_iff]
      intro k hk
      rw [Polynomial.coeff_sub, Polynomial.coeff_add, seqTrunc_coeff, seqTrunc_coeff,
        ite_eq_left hk, ite_eq_left hk]
      simp [y₁]
    have hev_diff : (Polynomial.X : Polynomial K) ^ M ∣
        G.eval (seqTrunc y₁ M + a) - G.eval (seqTrunc y M) :=
      X_pow_dvd_eval_sub_of_dvd_sub G hdiff_a
    change (Polynomial.X : Polynomial K) ^ M ∣
      (G.comp (Polynomial.X + Polynomial.C a)).eval (seqTrunc y₁ M)
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have hsplit : G.eval (seqTrunc y₁ M + a) =
        G.eval (seqTrunc y M) + (G.eval (seqTrunc y₁ M + a) - G.eval (seqTrunc y M)) := by ring
    rw [hsplit]
    exact dvd_add (hroot M) hev_diff
  refine ⟨hG₁_mon, hG₁_deg, hG₁_val, hres_eq, ?_, ?_, ?_, hroot₁⟩
  · rw [hres_eq]; exact hδ_ne
  · intro k hk; rw [hres_eq]; exact hδ_lt k hk
  · intro k; rw [hres_eq]; exact hunit k

/-- **Tschirnhaus Depression (`v (d : K) = 1`)**:
When `v (d : K) = 1`, shifting `Y ↦ Y - (d : K)⁻¹ * G.coeff (d - 1)` depresses `G`
(`G₁.coeff (d - 1) = 0`) while preserving monicity, degree `d`, `v`-integrality, exact
discriminant `Δ_G`, unit-discriminant condition, and formal-root valuations (`v(y n) ≤ max (v(y₁ n)) 1`). -/
theorem tschirnhaus_shift_unitDisc (v : Valuation K Γ₀)
    {d ν : ℕ} {G : Polynomial (Polynomial K)} {y : ℕ → K}
    (hd : 1 ≤ d) (hvd : v (d : K) = 1)
    (hmon : G.Monic) (hdeg : G.natDegree = d)
    (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1)
    (hδ_ne : (G.resultant G.derivative d (d - 1)).coeff ν ≠ 0)
    (hδ_lt : ∀ k < ν, (G.resultant G.derivative d (d - 1)).coeff k = 0)
    (hunit : ∀ k, v ((G.resultant G.derivative d (d - 1)).coeff k) ≤
                  v ((G.resultant G.derivative d (d - 1)).coeff ν))
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M)) :
    let a : Polynomial K := Polynomial.C (-(d : K)⁻¹) * G.coeff (d - 1)
    let G₁ := G.comp (Polynomial.X + Polynomial.C a)
    let y₁ : ℕ → K := fun n => y n - a.coeff n
    G₁.Monic ∧ G₁.natDegree = d ∧ G₁.coeff (d - 1) = 0 ∧
    (∀ j k, v ((G₁.coeff j).coeff k) ≤ 1) ∧
    G₁.resultant G₁.derivative d (d - 1) = G.resultant G.derivative d (d - 1) ∧
    (G₁.resultant G₁.derivative d (d - 1)).coeff ν ≠ 0 ∧
    (∀ k < ν, (G₁.resultant G₁.derivative d (d - 1)).coeff k = 0) ∧
    (∀ k, v ((G₁.resultant G₁.derivative d (d - 1)).coeff k) ≤
          v ((G₁.resultant G₁.derivative d (d - 1)).coeff ν)) ∧
    (∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G₁.eval (seqTrunc y₁ M)) ∧
    (∀ n, v (y n) ≤ max (v (y₁ n)) 1) := by
  intro a G₁ y₁
  have hd_ne : (d : K) ≠ 0 := (v.ne_zero_iff).mp (by rw [hvd]; exact one_ne_zero)
  have ha_val : ∀ k, v (a.coeff k) ≤ 1 := by
    intro k
    simp only [a, Polynomial.coeff_C_mul, map_mul, Valuation.map_neg, map_inv₀, hvd, inv_one, one_mul]
    exact hG (d - 1) k
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    biv_poly_y_shift_unitDisc v hmon hdeg hG ha_val hδ_ne hδ_lt hunit hroot
  have hdep : G₁.coeff (d - 1) = 0 := by
    rw [coeff_comp_X_add_C_pred hd hmon hdeg a]
    have hmul : (d : Polynomial K) * a = -G.coeff (d - 1) := by
      simp only [a]
      rw [← Polynomial.C_eq_natCast, ← mul_assoc, ← map_mul, mul_neg, mul_inv_cancel₀ hd_ne,
        map_neg, map_one, neg_one_mul]
    rw [hmul, add_neg_cancel]
  have hy_le : ∀ n, v (y n) ≤ max (v (y₁ n)) 1 := by
    intro n
    have hsplit : y n = y₁ n + a.coeff n := by simp [y₁]
    rw [hsplit]
    exact le_trans (v.map_add _ _) (max_le (le_max_left _ _) (le_trans (ha_val n) (le_max_right _ _)))
  exact ⟨h1, h2, hdep, h3, h4, h5, h6, h7, h8, hy_le⟩

end TschirnhausShift

/-! ### 2. `π`-Blowup (`Y = π Z`) Preserving Unit Discriminant and Dropping `ord_v(δ_ν)` -/

section PiBlowup

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- Scaled monic polynomial `G₁(T, Z) = π^(-d) G(T, π Z)`. -/
noncomputable def scaleY (π : K) (d : ℕ) (G : Polynomial (Polynomial K)) :
    Polynomial (Polynomial K) :=
  Polynomial.X ^ d + ∑ j ∈ Finset.range d,
    Polynomial.monomial j (Polynomial.C (π⁻¹ ^ (d - j)) * G.coeff j)

/-- **`π`-Blowup Descent (`Y = π Z`)**:
If `π ≠ 0`, `v π ≤ 1`, and `∀ j < d, ∀ k, v ((G.coeff j).coeff k) ≤ (v π) ^ (d - j)`,
then `G₁ = scaleY π d G` is monic of degree `d`, `v`-integral, satisfies
`Δ_G = π^(d * (d - 1)) * Δ_{G₁}` (preserving `ν` and the unit-discriminant condition, while
multiplying `v(δ_ν)` by `(v π)^(-d*(d-1))`), and has formal root `y₁ n = π⁻¹ * y n`. -/
theorem val_y_scale_unitDisc (v : Valuation K Γ₀)
    {d ν : ℕ} {G : Polynomial (Polynomial K)} {y : ℕ → K} {π : K}
    (hπ_ne : π ≠ 0) (hπ_le : v π ≤ 1)
    (hmon : G.Monic) (hdeg : G.natDegree = d)
    (hdiv : ∀ j < d, ∀ k, v ((G.coeff j).coeff k) ≤ (v π) ^ (d - j))
    (hδ_ne : (G.resultant G.derivative d (d - 1)).coeff ν ≠ 0)
    (hδ_lt : ∀ k < ν, (G.resultant G.derivative d (d - 1)).coeff k = 0)
    (hunit : ∀ k, v ((G.resultant G.derivative d (d - 1)).coeff k) ≤
                  v ((G.resultant G.derivative d (d - 1)).coeff ν))
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M)) :
    let G₁ := scaleY π d G
    let y₁ : ℕ → K := fun n => π⁻¹ * y n
    G₁.Monic ∧ G₁.natDegree = d ∧
    (∀ j k, v ((G₁.coeff j).coeff k) ≤ 1) ∧
    G.resultant G.derivative d (d - 1) =
      Polynomial.C (π ^ (d * (d - 1))) * G₁.resultant G₁.derivative d (d - 1) ∧
    (G₁.resultant G₁.derivative d (d - 1)).coeff ν ≠ 0 ∧
    (∀ k < ν, (G₁.resultant G₁.derivative d (d - 1)).coeff k = 0) ∧
    (∀ k, v ((G₁.resultant G₁.derivative d (d - 1)).coeff k) ≤
          v ((G₁.resultant G₁.derivative d (d - 1)).coeff ν)) ∧
    v ((G₁.resultant G₁.derivative d (d - 1)).coeff ν) * (v π) ^ (d * (d - 1)) =
      v ((G.resultant G.derivative d (d - 1)).coeff ν) ∧
    (∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G₁.eval (seqTrunc y₁ M)) ∧
    (∀ n, v (y n) ≤ v (y₁ n)) := by
  intro G₁ y₁
  have hG₁_coeff : ∀ j, G₁.coeff j =
      if j < d then Polynomial.C (π⁻¹ ^ (d - j)) * G.coeff j
      else if j = d then 1 else 0 := by
    intro j
    simp only [G₁, scaleY, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hj : j < d
    · rw [Finset.sum_eq_single j]
      · simp [hj, show j ≠ d by omega]
      · intro i _ hi; simp [hi]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hj))
    · rw [Finset.sum_eq_zero]
      · by_cases hjeq : j = d
        · simp [hjeq]
        · simp [hj, hjeq]
      · intro i hi
        have hi_lt : i < d := Finset.mem_range.mp hi
        simp [show i ≠ j by omega]
  have hG₁_deg_le : G₁.natDegree ≤ d := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [hG₁_coeff]
    simp [show ¬ j < d by omega, show j ≠ d by omega]
  have hG₁_coeff_d : G₁.coeff d = 1 := by
    rw [hG₁_coeff]; simp
  have hG₁_deg : G₁.natDegree = d :=
    le_antisymm hG₁_deg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hG₁_coeff_d]; exact one_ne_zero))
  have hG₁_mon : G₁.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hG₁_deg, hG₁_coeff_d]
  have hvπ_ne : v π ≠ 0 := (v.ne_zero_iff).mpr hπ_ne
  have hG₁_val : ∀ j k, v ((G₁.coeff j).coeff k) ≤ 1 := by
    intro j k
    rw [hG₁_coeff]
    split_ifs with hj hjeq
    · rw [Polynomial.coeff_C_mul, map_mul, map_pow, map_inv₀]
      have h1 := mul_le_mul_of_nonneg_left (hdiv j hj k) (zero_le : (0 : Γ₀) ≤ (v π)⁻¹ ^ (d - j))
      rwa [← mul_pow, inv_mul_cancel₀ hvπ_ne, one_pow] at h1
    · rw [Polynomial.coeff_one]; split_ifs <;> simp
    · simp
  have hmul_coeff : ∀ j ≤ d, Polynomial.C π ^ (d - j) * G₁.coeff j = G.coeff j := by
    intro j hj
    rw [hG₁_coeff]
    by_cases hlt : j < d
    · rw [ite_eq_left hlt, ← mul_assoc, ← map_pow, ← map_mul, ← mul_pow,
        mul_inv_cancel₀ hπ_ne, one_pow, map_one, one_mul]
    · have hjeq : j = d := by omega
      rw [hjeq]
      have hcd : G.coeff d = 1 := by rw [← hdeg, ← Polynomial.leadingCoeff, hmon.leadingCoeff]
      simp [hcd]
  have hres_eq : G.resultant G.derivative d (d - 1) =
      Polynomial.C (π ^ (d * (d - 1))) * G₁.resultant G₁.derivative d (d - 1) := by
    have hG_sp : G = scalePoly d (Polynomial.C π) G₁ := by
      ext j
      rw [scalePoly_coeff]
      by_cases hj : j ≤ d
      · rw [ite_eq_left hj, hmul_coeff j hj]
      · rw [ite_eq_right hj, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < j)]
    have hD_sp : G.derivative = scalePoly (d - 1) (Polynomial.C π) G₁.derivative := by
      ext j
      rw [scalePoly_coeff]
      by_cases hj : j + 1 ≤ d
      · have hj' : j ≤ d - 1 := by omega
        rw [ite_eq_left hj', Polynomial.coeff_derivative, Polynomial.coeff_derivative,
          ← hmul_coeff (j + 1) hj, show d - (j + 1) = d - 1 - j by omega, mul_assoc]
      · rw [Polynomial.coeff_derivative,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < j + 1), zero_mul]
        split_ifs
        · rw [Polynomial.coeff_derivative,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G₁.natDegree < j + 1), zero_mul, mul_zero]
        · rfl
    have hstep : G.resultant G.derivative d (d - 1) =
        (scalePoly d (Polynomial.C π) G₁).resultant
          (scalePoly (d - 1) (Polynomial.C π) G₁.derivative) d (d - 1) := by
      congr 1
    rw [hstep, map_pow]
    exact sylvester_scalePoly_resultant (Polynomial.C_ne_zero.mpr hπ_ne)
  have hcoeff_rel : ∀ k, (G.resultant G.derivative d (d - 1)).coeff k =
      π ^ (d * (d - 1)) * (G₁.resultant G₁.derivative d (d - 1)).coeff k := by
    intro k
    rw [hres_eq, Polynomial.coeff_C_mul]
  have hπpow_ne : π ^ (d * (d - 1)) ≠ 0 := pow_ne_zero _ hπ_ne
  have hG₁_ne : (G₁.resultant G₁.derivative d (d - 1)).coeff ν ≠ 0 := by
    intro h0
    apply hδ_ne
    rw [hcoeff_rel ν, h0, mul_zero]
  have hG₁_lt : ∀ k < ν, (G₁.resultant G₁.derivative d (d - 1)).coeff k = 0 := by
    intro k hk
    have h0 := hδ_lt k hk
    rw [hcoeff_rel k] at h0
    exact (mul_eq_zero.mp h0).resolve_left hπpow_ne
  have hval_rel : ∀ k, v ((G₁.resultant G₁.derivative d (d - 1)).coeff k) * (v π) ^ (d * (d - 1)) =
      v ((G.resultant G.derivative d (d - 1)).coeff k) := by
    intro k
    rw [hcoeff_rel k, map_mul, map_pow, mul_comm]
  have hG₁_unit : ∀ k, v ((G₁.resultant G₁.derivative d (d - 1)).coeff k) ≤
      v ((G₁.resultant G₁.derivative d (d - 1)).coeff ν) := by
    intro k
    have hvpow_ne : (v π) ^ (d * (d - 1)) ≠ 0 := pow_ne_zero _ hvπ_ne
    have h1 := hunit k
    rw [← hval_rel k, ← hval_rel ν] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (zero_le : (0 : Γ₀) ≤ ((v π) ^ (d * (d - 1)))⁻¹)
    rwa [mul_assoc, mul_inv_cancel₀ hvpow_ne, mul_one, mul_assoc, mul_inv_cancel₀ hvpow_ne, mul_one] at h2
  have hroot₁ : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G₁.eval (seqTrunc y₁ M) := by
    intro M
    have hseq : Polynomial.C π * seqTrunc y₁ M = seqTrunc y M := by
      ext k
      rw [Polynomial.coeff_C_mul, seqTrunc_coeff, seqTrunc_coeff]
      split_ifs with hk
      · simp [y₁, mul_inv_cancel_left₀ hπ_ne]
      · simp
    have hev : G.eval (Polynomial.C π * seqTrunc y₁ M) =
        Polynomial.C (π ^ d) * G₁.eval (seqTrunc y₁ M) := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, hdeg, hG₁_deg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← hmul_coeff j hj_le, mul_pow, map_pow]
      have hpow : (Polynomial.C π : Polynomial K) ^ (d - j) * (Polynomial.C π) ^ j =
          (Polynomial.C π) ^ d := by
        rw [← pow_add, Nat.sub_add_cancel hj_le]
      calc (Polynomial.C π) ^ (d - j) * G₁.coeff j * ((Polynomial.C π) ^ j * (seqTrunc y₁ M) ^ j)
          = ((Polynomial.C π) ^ (d - j) * (Polynomial.C π) ^ j) * (G₁.coeff j * (seqTrunc y₁ M) ^ j) := by ring
        _ = (Polynomial.C π) ^ d * (G₁.coeff j * (seqTrunc y₁ M) ^ j) := by rw [hpow]
    have hdiv_M := hroot M
    rw [← hseq, hev] at hdiv_M
    have hinv : G₁.eval (seqTrunc y₁ M) =
        Polynomial.C (π⁻¹ ^ d) * (Polynomial.C (π ^ d) * G₁.eval (seqTrunc y₁ M)) := by
      rw [← mul_assoc, ← map_mul, ← mul_pow, inv_mul_cancel₀ hπ_ne, one_pow, map_one, one_mul]
    rw [hinv]
    exact dvd_mul_of_dvd_right hdiv_M _
  have hy_le : ∀ n, v (y n) ≤ v (y₁ n) := by
    intro n
    have hy_eq : y n = π * y₁ n := by simp [y₁, mul_inv_cancel_left₀ hπ_ne]
    rw [hy_eq, map_mul]
    calc v π * v (y₁ n) ≤ 1 * v (y₁ n) := mul_le_mul_of_nonneg_right hπ_le zero_le
      _ = v (y₁ n) := one_mul _
  exact ⟨hG₁_mon, hG₁_deg, hG₁_val, hres_eq, hG₁_ne, hG₁_lt, hG₁_unit, hval_rel ν, hroot₁, hy_le⟩

end PiBlowup

/-! ### 3. `T`-Ramification (`T ↦ U^e`) Preserving Unit Discriminant -/

section RamifyT

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- `T`-ramification `G(U^e, Y)` obtained by mapping coefficients via `Polynomial.expand K e`. -/
noncomputable def ramifyT (e : ℕ) (G : Polynomial (Polynomial K)) : Polynomial (Polynomial K) :=
  G.map (Polynomial.expand K e).toRingHom

private lemma expand_injective {R : Type*} [CommRing R] {e : ℕ} (he : 1 ≤ e) :
    Function.Injective (Polynomial.expand R e).toRingHom := by
  intro p q hpq
  ext k
  have h1 := congrArg (fun f : Polynomial R => f.coeff (k * e)) hpq
  change (Polynomial.expand R e p).coeff (k * e) = (Polynomial.expand R e q).coeff (k * e) at h1
  rw [Polynomial.coeff_expand_mul (by omega : 0 < e),
    Polynomial.coeff_expand_mul (by omega : 0 < e)] at h1
  exact h1

private lemma expand_X_pow_dvd {R : Type*} [CommRing R] {e M : ℕ} {p : Polynomial R}
    (h : (Polynomial.X : Polynomial R) ^ M ∣ p) :
    (Polynomial.X : Polynomial R) ^ (e * M) ∣ Polynomial.expand R e p := by
  obtain ⟨q, rfl⟩ := h
  rw [map_mul, map_pow, Polynomial.expand_X, ← pow_mul]
  exact dvd_mul_right _ _

/-- **`T`-Ramification (`T ↦ U^e`)**:
For any `e ≥ 1`, `G₁(U, Y) = G(U^e, Y)` preserves monicity, degree `d`, `v`-integrality,
leading discriminant coefficient `δ_ν`, and the unit-discriminant condition (with `ν₁ = e * ν`),
and maps formal roots `y` to `y₁ m = if e ∣ m then y (m / e) else 0`. -/
theorem ramifyT_unitDisc (v : Valuation K Γ₀)
    {d ν e : ℕ} {G : Polynomial (Polynomial K)} {y : ℕ → K}
    (he : 1 ≤ e)
    (hmon : G.Monic) (hdeg : G.natDegree = d)
    (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1)
    (hδ_ne : (G.resultant G.derivative d (d - 1)).coeff ν ≠ 0)
    (hδ_lt : ∀ k < ν, (G.resultant G.derivative d (d - 1)).coeff k = 0)
    (hunit : ∀ k, v ((G.resultant G.derivative d (d - 1)).coeff k) ≤
                  v ((G.resultant G.derivative d (d - 1)).coeff ν))
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M)) :
    let G₁ := ramifyT e G
    let y₁ : ℕ → K := fun m => if e ∣ m then y (m / e) else 0
    G₁.Monic ∧ G₁.natDegree = d ∧
    (∀ j k, v ((G₁.coeff j).coeff k) ≤ 1) ∧
    G₁.resultant G₁.derivative d (d - 1) =
      Polynomial.expand K e (G.resultant G.derivative d (d - 1)) ∧
    (G₁.resultant G₁.derivative d (d - 1)).coeff (e * ν) =
      (G.resultant G.derivative d (d - 1)).coeff ν ∧
    (G₁.resultant G₁.derivative d (d - 1)).coeff (e * ν) ≠ 0 ∧
    (∀ k < e * ν, (G₁.resultant G₁.derivative d (d - 1)).coeff k = 0) ∧
    (∀ k, v ((G₁.resultant G₁.derivative d (d - 1)).coeff k) ≤
          v ((G₁.resultant G₁.derivative d (d - 1)).coeff (e * ν))) ∧
    (∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G₁.eval (seqTrunc y₁ M)) ∧
    (∀ (ρ B : Γ₀), (∀ m, v (y₁ m) * ρ ^ m ≤ B) → ∀ n, v (y n) * (ρ ^ e) ^ n ≤ B) := by
  intro G₁ y₁
  have he_pos : 0 < e := by omega
  have hG₁_eq : G₁ = G.map (Polynomial.expand K e).toRingHom := rfl
  have hG₁_mon : G₁.Monic := hmon.map (Polynomial.expand K e).toRingHom
  have hG₁_deg : G₁.natDegree = d := by
    rw [hG₁_eq, Polynomial.natDegree_map_eq_of_injective (expand_injective he), hdeg]
  have hG₁_val : ∀ j k, v ((G₁.coeff j).coeff k) ≤ 1 := by
    intro j k
    rw [hG₁_eq, Polynomial.coeff_map]
    change v ((Polynomial.expand K e (G.coeff j)).coeff k) ≤ 1
    rw [Polynomial.coeff_expand he_pos]
    split_ifs with h
    · exact hG j (k / e)
    · simp
  have hG₁_deriv : G₁.derivative = G.derivative.map (Polynomial.expand K e).toRingHom := by
    rw [hG₁_eq, Polynomial.derivative_map]
  have hres_eq : G₁.resultant G₁.derivative d (d - 1) =
      Polynomial.expand K e (G.resultant G.derivative d (d - 1)) := by
    rw [hG₁_deriv, hG₁_eq, Polynomial.resultant_map_map]
    rfl
  have hlead : (G₁.resultant G₁.derivative d (d - 1)).coeff (e * ν) =
      (G.resultant G.derivative d (d - 1)).coeff ν := by
    rw [hres_eq, mul_comm e ν, Polynomial.coeff_expand_mul he_pos]
  have hG₁_ne : (G₁.resultant G₁.derivative d (d - 1)).coeff (e * ν) ≠ 0 := by
    rw [hlead]; exact hδ_ne
  have hG₁_lt : ∀ k < e * ν, (G₁.resultant G₁.derivative d (d - 1)).coeff k = 0 := by
    intro k hk
    rw [hres_eq, Polynomial.coeff_expand he_pos]
    split_ifs with hdvd
    · obtain ⟨q, rfl⟩ := hdvd
      have hq : q < ν := by
        by_contra hge
        push Not at hge
        have : e * ν ≤ e * q := Nat.mul_le_mul_left e hge
        omega
      rw [Nat.mul_div_cancel_left q he_pos]
      exact hδ_lt q hq
    · rfl
  have hG₁_unit : ∀ k, v ((G₁.resultant G₁.derivative d (d - 1)).coeff k) ≤
      v ((G₁.resultant G₁.derivative d (d - 1)).coeff (e * ν)) := by
    intro k
    rw [hlead, hres_eq, Polynomial.coeff_expand he_pos]
    split_ifs with hdvd
    · exact hunit (k / e)
    · simp
  have hroot₁ : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G₁.eval (seqTrunc y₁ M) := by
    intro M
    have hseq : Polynomial.expand K e (seqTrunc y M) = seqTrunc y₁ (e * M) := by
      ext k
      rw [Polynomial.coeff_expand he_pos, seqTrunc_coeff]
      by_cases hdvd : e ∣ k
      · rw [ite_eq_left hdvd, seqTrunc_coeff]
        obtain ⟨q, rfl⟩ := hdvd
        rw [Nat.mul_div_cancel_left q he_pos]
        by_cases hq : q < M
        · rw [ite_eq_left hq, ite_eq_left (Nat.mul_lt_mul_of_pos_left hq he_pos)]
          simp [y₁, Nat.mul_div_cancel_left q he_pos]
        · rw [ite_eq_right hq, ite_eq_right (fun hlt => hq (lt_of_mul_lt_mul_left hlt (Nat.zero_le e)))]
      · rw [ite_eq_right hdvd, seqTrunc_coeff]
        split_ifs <;> simp [y₁, hdvd]
    have hbig : (Polynomial.X : Polynomial K) ^ (e * M) ∣ G₁.eval (seqTrunc y₁ (e * M)) := by
      rw [← hseq, hG₁_eq, ← Polynomial.eval₂_eq_eval_map]
      have hev : G.eval₂ (Polynomial.expand K e).toRingHom
            ((Polynomial.expand K e).toRingHom (seqTrunc y M)) =
          Polynomial.expand K e (G.eval (seqTrunc y M)) := by
        change _ = (Polynomial.expand K e).toRingHom (G.eval (seqTrunc y M))
        rw [Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id]
      change (Polynomial.X : Polynomial K) ^ (e * M) ∣
        G.eval₂ (Polynomial.expand K e).toRingHom ((Polynomial.expand K e).toRingHom (seqTrunc y M))
      rw [hev]
      exact expand_X_pow_dvd (hroot M)
    have hM_le : M ≤ e * M := Nat.le_mul_of_pos_left M he_pos
    have hdiff_trunc : (Polynomial.X : Polynomial K) ^ M ∣ seqTrunc y₁ (e * M) - seqTrunc y₁ M := by
      rw [Polynomial.X_pow_dvd_iff]
      intro k hk
      rw [Polynomial.coeff_sub, seqTrunc_coeff, seqTrunc_coeff,
        ite_eq_left (lt_of_lt_of_le hk hM_le), ite_eq_left hk, sub_self]
    have hev_diff : (Polynomial.X : Polynomial K) ^ M ∣
        G₁.eval (seqTrunc y₁ (e * M)) - G₁.eval (seqTrunc y₁ M) :=
      X_pow_dvd_eval_sub_of_dvd_sub G₁ hdiff_trunc
    have hbig' : (Polynomial.X : Polynomial K) ^ M ∣ G₁.eval (seqTrunc y₁ (e * M)) :=
      dvd_trans (pow_dvd_pow Polynomial.X hM_le) hbig
    have hsplit : G₁.eval (seqTrunc y₁ M) =
        G₁.eval (seqTrunc y₁ (e * M)) -
          (G₁.eval (seqTrunc y₁ (e * M)) - G₁.eval (seqTrunc y₁ M)) := by ring
    rw [hsplit]
    exact dvd_sub hbig' hev_diff
  have hrad : ∀ (ρ B : Γ₀), (∀ m, v (y₁ m) * ρ ^ m ≤ B) → ∀ n, v (y n) * (ρ ^ e) ^ n ≤ B := by
    intro ρ B hB n
    have h := hB (e * n)
    simp only [y₁, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left n he_pos] at h
    rwa [← pow_mul]
  exact ⟨hG₁_mon, hG₁_deg, hG₁_val, hres_eq, hlead, hG₁_ne, hG₁_lt, hG₁_unit, hroot₁, hrad⟩

end RamifyT

/-! ### 4. Exact Sylvester Discriminant for Depressed Monic Cubics -/

section DepressedCubic

private lemma det_depressed_cubic_sylvester {R : Type*} [CommRing R] (p q : R) :
    (!![p, 0, 0, q, 0;
        0, p, 0, p, q;
        3, 0, p, 0, p;
        0, 3, 0, 1, 0;
        0, 0, 3, 0, 1] : Matrix (Fin 5) (Fin 5) R).det = 4 * p ^ 3 + 27 * q ^ 2 := by
  let M : Matrix (Fin 5) (Fin 5) R :=
    !![p, 0, 0, q, 0;
       0, p, 0, p, q;
       3, 0, p, 0, p;
       0, 3, 0, 1, 0;
       0, 0, 3, 0, 1]
  change M.det = 4 * p ^ 3 + 27 * q ^ 2
  have hM00 : M 0 0 = p := rfl
  have hM01 : M 0 1 = 0 := rfl
  have hM02 : M 0 2 = 0 := rfl
  have hM03 : M 0 3 = q := rfl
  have hM04 : M 0 4 = 0 := rfl
  have hsub0 : M.submatrix Fin.succ (Fin.succAbove 0) =
      !![p, 0, p, q;
         0, p, 0, p;
         3, 0, 1, 0;
         0, 3, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hsub3 : M.submatrix Fin.succ (Fin.succAbove 3) =
      !![0, p, 0, q;
         3, 0, p, p;
         0, 3, 0, 0;
         0, 0, 3, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hd0 : (!![p, 0, p, q;
                 0, p, 0, p;
                 3, 0, 1, 0;
                 0, 3, 0, 1] : Matrix (Fin 4) (Fin 4) R).det = 4 * p ^ 2 := by
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
    ring
  have hd3 : (!![0, p, 0, q;
                 3, 0, p, p;
                 0, 3, 0, 0;
                 0, 0, 3, 1] : Matrix (Fin 4) (Fin 4) R).det = -27 * q := by
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
    ring
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl,
    hM00, hM01, hM02, hM03, hM04, hsub0, hsub3, hd0, hd3]
  ring

/-- Exact Sylvester discriminant formula for a depressed monic cubic `G = Y^3 + p Y + q`
over any commutative ring `R`:
`Res_Y(G, G', 3, 2) = 4 * (G.coeff 1) ^ 3 + 27 * (G.coeff 0) ^ 2`. -/
theorem resultant_deg_three_depressed {R : Type*} [CommRing R] {G : Polynomial R}
    (hmon : G.Monic) (hdeg : G.natDegree = 3) (hdep : G.coeff 2 = 0) :
    G.resultant G.derivative 3 2 = 4 * (G.coeff 1) ^ 3 + 27 * (G.coeff 0) ^ 2 := by
  have h3 : G.coeff 3 = 1 := by
    rw [← hdeg, ← Polynomial.leadingCoeff, hmon.leadingCoeff]
  have hD0 : G.derivative.coeff 0 = G.coeff 1 := by
    rw [Polynomial.coeff_derivative]; simp
  have hD1 : G.derivative.coeff 1 = 0 := by
    rw [Polynomial.coeff_derivative, hdep]; simp
  have hD2 : G.derivative.coeff 2 = 3 := by
    rw [Polynomial.coeff_derivative, h3]; norm_num
  have hsylv : G.sylvester G.derivative 3 2 =
      (!![G.coeff 1, 0, 0, G.coeff 0, 0;
          0, G.coeff 1, 0, G.coeff 1, G.coeff 0;
          3, 0, G.coeff 1, 0, G.coeff 1;
          0, 3, 0, 1, 0;
          0, 0, 3, 0, 1] : Matrix (Fin (2 + 3)) (Fin (2 + 3)) R) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Polynomial.sylvester, Fin.addCases, h3, hdep, hD0, hD1, hD2]
  unfold Polynomial.resultant
  rw [hsylv]
  exact det_depressed_cubic_sylvester (G.coeff 1) (G.coeff 0)

end DepressedCubic

end Smale5
