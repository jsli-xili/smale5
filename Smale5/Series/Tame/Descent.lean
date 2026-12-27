/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.ValuationLifting
import Smale5.Series.HenselAndIntegrality

/-! # Reduction to a normalized cluster

Splitting and rescaling reduce the radius problem to a single cluster. A Tschirnhaus
transformation removes the next-to-leading coefficient when the degree is a unit.
-/

open scoped BigOperators
open NumberField IsDedekindDomain

namespace Smale5

section LinProdHelpers

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- If every root in `S` has valuation strictly less than `1`, then every non-leading coefficient
of `linProd S` has valuation strictly less than `1`. -/
lemma linProd_coeff_lt_one_of_lt (v : Valuation K Γ₀) (S : Multiset K)
    (hS : ∀ a ∈ S, v a < 1) :
    ∀ j < S.card, v ((linProd S).coeff j) < 1 := by
  induction S using Multiset.induction_on with
  | empty =>
    intro j hj
    simp at hj
  | cons a T ih =>
    have ha : v a < 1 := hS a (Multiset.mem_cons_self a T)
    have hT : ∀ b ∈ T, v b < 1 := fun b hb => hS b (Multiset.mem_cons_of_mem hb)
    have hT_le : ∀ j, v ((linProd T).coeff j) ≤ 1 :=
      linProd_val_le_one v (fun b hb => le_of_lt (hT b hb))
    intro j hj
    rw [Multiset.card_cons] at hj
    rw [linProd_cons, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have h2 : v (a * (linProd T).coeff j) < 1 := by
      rw [map_mul]
      calc v a * v ((linProd T).coeff j)
          ≤ v a * 1 := mul_le_mul_of_nonneg_left (hT_le j) zero_le
        _ = v a := mul_one _
        _ < 1 := ha
    cases j with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero, zero_sub, Valuation.map_neg]
      exact h2
    | succ m =>
      rw [Polynomial.coeff_X_mul]
      have h1 : v ((linProd T).coeff m) < 1 := ih hT m (by omega)
      exact lt_of_le_of_lt (Valuation.map_sub v _ _) (max_lt h1 h2)

/-- The sub-leading (`card - 1`) coefficient of `linProd S` equals `-S.sum` whenever `1 ≤ S.card`. -/
lemma linProd_coeff_pred_eq_neg_sum (S : Multiset K) (hS : 1 ≤ S.card) :
    (linProd S).coeff (S.card - 1) = -S.sum := by
  induction S using Multiset.induction_on with
  | empty =>
    simp at hS
  | cons a T ih =>
    rw [Multiset.card_cons, Nat.add_sub_cancel, linProd_cons, sub_mul,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul, Multiset.sum_cons]
    by_cases hT0 : T = 0
    · subst hT0
      simp [linProd_zero]
    · have hT_pos : 1 ≤ T.card := by
        have : 0 < T.card := Multiset.card_pos.mpr hT0
        omega
      have hcard_eq : T.card = (T.card - 1) + 1 := by omega
      have hxmul : (Polynomial.X * linProd T).coeff T.card = (linProd T).coeff (T.card - 1) := by
        conv_lhs => rw [hcard_eq]
        exact Polynomial.coeff_X_mul (linProd T) (T.card - 1)
      rw [hxmul, ih hT_pos]
      have htop : (linProd T).coeff T.card = 1 := by
        rw [← linProd_natDegree T]
        exact (linProd_monic T).leadingCoeff
      rw [htop, mul_one]
      ring

end LinProdHelpers

section SplittingLemmas

/-- **Splitting Under Zero Root and Unit Constant Coefficient** (all places, tame or wild):
If `d ≥ 2`, `y 0 = 0`, and `∃ j < d, v (c j 0) = 1`, then `G(0, Y)` cannot have a single residue
cluster, so Hensel lifting over `L = G₀.SplittingField` with `w ∣ v` splits `c` into a monic
`w`-integral unit-discriminant factor `c₁` of degree `1 ≤ d₁ < d` and order `ν₁ ≤ ν`. -/
theorem split_of_zero_root_and_unit_const_coeff
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {d ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (_hd : 2 ≤ d)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v.valuation K (c j k) ≤ 1)
    (hy0 : y 0 = 0)
    (hc_unit : ∃ j < d, v.valuation K (c j 0) = 1)
    (hΔ_ne : seriesDiscCoeff c d ν ≠ 0)
    (hΔ_lt : ∀ k < ν, seriesDiscCoeff c d k = 0)
    (hΔ_unit : ∀ k, v.valuation K (seriesDiscCoeff c d k) ≤
          v.valuation K (seriesDiscCoeff c d ν))
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
      (w : HeightOneSpectrum (𝓞 L)) (d₁ ν₁ : ℕ) (c₁ : ℕ → ℕ → L),
      (∀ x : K, w.valuation L (algebraMap K L x) ≤ 1 ↔ v.valuation K x ≤ 1) ∧
      1 ≤ d₁ ∧ d₁ < d ∧ ν₁ ≤ ν ∧
      IsMonicSeries c₁ d₁ ∧
      (∀ j k, w.valuation L (c₁ j k) ≤ 1) ∧
      seriesDiscCoeff c₁ d₁ ν₁ ≠ 0 ∧
      (∀ k < ν₁, seriesDiscCoeff c₁ d₁ k = 0) ∧
      (∀ k, w.valuation L (seriesDiscCoeff c₁ d₁ k) ≤
            w.valuation L (seriesDiscCoeff c₁ d₁ ν₁)) ∧
      (∀ M, (Polynomial.X : Polynomial L) ^ M ∣
            (bivTrunc c₁ M d₁).eval (seqTrunc (fun n => algebraMap K L (y n)) M)) := by
  classical
  let G₀ : Polynomial K := (bivTrunc c 1 d).map (Polynomial.evalRingHom 0)
  let L := G₀.SplittingField
  have : FiniteDimensional K L := inferInstance
  have : FiniteDimensional ℚ L := Module.Finite.trans K L
  have hNFL : NumberField L := { to_finiteDimensional := inferInstance }
  obtain ⟨w, hwv, _, _⟩ := exists_prime_over_numberField (K := K) (L := L) v
  let cL : ℕ → ℕ → L := seriesMap (algebraMap K L) c
  let yL : ℕ → L := fun n => algebraMap K L (y n)
  obtain ⟨hcL_mon, hcL_val, hΔL_ne, hΔL_lt, hΔL_unit, hrootL⟩ :=
    seriesMap_unitDisc_of_prime_over v w hwv hc_mon hc_val hΔ_ne hΔ_lt hΔ_unit hroot
  let G₀L : Polynomial L := (bivTrunc cL 1 d).map (Polynomial.evalRingHom 0)
  have hG₀L_eq : G₀L = G₀.map (algebraMap K L) := by
    ext j
    simp only [G₀L, G₀, bivTrunc_eval_zero _ (le_refl 1), Polynomial.coeff_map,
      Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [cL, seriesMap]
  have hG₀L_coeff : ∀ j ≤ d, G₀L.coeff j = cL j 0 := by
    intro j hj
    simp only [G₀L, bivTrunc_eval_zero _ (le_refl 1), Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  have hG₀L_mon : G₀L.Monic := by
    rw [hG₀L_eq]
    exact ((bivTrunc_monic hc_mon (le_refl 1)).map (Polynomial.evalRingHom 0)).map (algebraMap K L)
  have hG₀L_deg : G₀L.natDegree = d := by
    have h1 : G₀L.natDegree ≤ d := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      simp only [G₀L, bivTrunc_eval_zero _ (le_refl 1), Polynomial.finsetSum_coeff,
        Polynomial.coeff_monomial]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi_lt : i < d + 1 := Finset.mem_range.mp hi
      simp [show i ≠ j by omega]
    refine le_antisymm h1 (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [hG₀L_coeff d (le_refl d)]; dsimp only [cL]; rw [hcL_mon.1 0]
    simp
  have hG₀L_v : ∀ j, w.valuation L (G₀L.coeff j) ≤ 1 := by
    intro j
    by_cases hj : j ≤ d
    · rw [hG₀L_coeff j hj]; exact hcL_val j 0
    · simp only [G₀L, bivTrunc_eval_zero _ (le_refl 1), Polynomial.finsetSum_coeff,
        Polynomial.coeff_monomial]
      rw [Finset.sum_eq_zero]
      · simp
      · intro i hi
        have hi_lt : i < d + 1 := Finset.mem_range.mp hi
        simp [show i ≠ j by omega]
  have hsplits : G₀L.Splits := by
    rw [hG₀L_eq]
    exact Polynomial.SplittingField.splits G₀
  let R : Multiset L := G₀L.roots
  have hR_card : R.card = d := by
    rw [← hG₀L_deg]
    exact hsplits.natDegree_eq_card_roots.symm
  have hG₀L_prod : G₀L = linProd R := by
    have h := hsplits.eq_prod_roots
    rw [hG₀L_mon.leadingCoeff, map_one, one_mul] at h
    exact h
  have hR_int : ∀ a ∈ R, w.valuation L a ≤ 1 := fun a ha =>
    val_root_le_one_of_monic (w.valuation L) hG₀L_mon hG₀L_v
      ((Polynomial.mem_roots hG₀L_mon.ne_zero).mp ha)
  have hy0_mem : yL 0 ∈ R := by
    rw [Polynomial.mem_roots hG₀L_mon.ne_zero]
    have h1 := (Polynomial.X_pow_dvd_iff.mp (hrootL 1)) 0 (by omega)
    rw [Polynomial.coeff_zero_eq_eval_zero] at h1
    change (Polynomial.evalRingHom 0) ((bivTrunc cL 1 d).eval (seqTrunc yL 1)) = 0 at h1
    rw [← Polynomial.eval_map_apply] at h1
    have hs1 : (Polynomial.evalRingHom 0) (seqTrunc yL 1) = yL 0 := by
      change (seqTrunc yL 1).eval 0 = yL 0
      rw [← Polynomial.coeff_zero_eq_eval_zero, seqTrunc_coeff, ite_eq_left (by omega)]
    rwa [hs1] at h1
  let I : Multiset L := R.filter (fun a => w.valuation L (a - yL 0) < 1)
  let J : Multiset L := R.filter (fun a => ¬ w.valuation L (a - yL 0) < 1)
  have hR_add : R = I + J := (Multiset.filter_add_not _ R).symm
  have hy0_I : yL 0 ∈ I := by
    rw [Multiset.mem_filter]
    exact ⟨hy0_mem, by rw [sub_self, map_zero]; exact zero_lt_one⟩
  have hI_pos : 1 ≤ I.card := by
    have : 0 < I.card := Multiset.card_pos_iff_exists_mem.mpr ⟨yL 0, hy0_I⟩
    omega
  have hI_lt : ∀ a ∈ I, w.valuation L (a - yL 0) < 1 :=
    fun a ha => (Multiset.mem_filter.mp ha).2
  have hJ_eq1 : ∀ b ∈ J, w.valuation L (b - yL 0) = 1 := by
    intro b hb
    obtain ⟨hbR, hb_nlt⟩ := Multiset.mem_filter.mp hb
    have hb_le : w.valuation L (b - yL 0) ≤ 1 :=
      le_trans (Valuation.map_sub _ _ _) (max_le (hR_int b hbR) (hR_int (yL 0) hy0_mem))
    exact le_antisymm hb_le (not_lt.mp hb_nlt)
  -- `J ≠ 0`: otherwise every root in `R` has `w a < 1` (since `yL 0 = 0`), contradicting `hc_unit`.
  have hJ_ne : J ≠ 0 := by
    intro hJ0
    have hRI : R = I := by rw [hR_add, hJ0, add_zero]
    have hR_lt : ∀ a ∈ R, w.valuation L a < 1 := by
      intro a ha
      rw [hRI] at ha
      have h := hI_lt a ha
      have hyL0 : yL 0 = 0 := by simp [yL, hy0]
      rwa [hyL0, sub_zero] at h
    obtain ⟨j₀, hj₀, hj₀_unit⟩ := hc_unit
    have hlt := linProd_coeff_lt_one_of_lt (w.valuation L) R hR_lt j₀ (by omega)
    rw [← hG₀L_prod, hG₀L_coeff j₀ (by omega)] at hlt
    have heq1 : w.valuation L (cL j₀ 0) = 1 :=
      (val_eq_one_iff_of_prime_over v w hwv (c j₀ 0)).mpr hj₀_unit
    rw [heq1] at hlt
    exact lt_irrefl _ hlt
  have hJ_pos : 1 ≤ J.card := by
    have : 0 < J.card := Multiset.card_pos.mpr hJ_ne
    omega
  have hcard_sum : I.card + J.card = d := by
    rw [← Multiset.card_add, ← hR_add, hR_card]
  let F₀ : Polynomial L := linProd I
  let H₀ : Polynomial L := linProd J
  have hsplit : (bivTrunc cL 1 (I.card + J.card)).map (Polynomial.evalRingHom 0) = F₀ * H₀ := by
    rw [hcard_sum]
    change G₀L = F₀ * H₀
    rw [hG₀L_prod, hR_add, linProd_add]
  have hF₀v : ∀ j, w.valuation L (F₀.coeff j) ≤ 1 :=
    linProd_val_le_one (w.valuation L) fun a ha => hR_int a (Multiset.mem_filter.mp ha).1
  have hH₀v : ∀ j, w.valuation L (H₀.coeff j) ≤ 1 :=
    linProd_val_le_one (w.valuation L) fun b hb => hR_int b (Multiset.mem_filter.mp hb).1
  have hres : w.valuation L (F₀.resultant H₀ I.card J.card) = 1 :=
    val_resultant_prod_linear_eq_one (w.valuation L) hI_lt hJ_eq1
  have hF₀_y0 : F₀.eval (yL 0) = 0 := by
    rw [linProd_eval]
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨yL 0, hy0_I, sub_self _⟩)
  have hcL_mon' : IsMonicSeries cL (I.card + J.card) := by rwa [hcard_sum]
  have hrootL' : ∀ M, (Polynomial.X : Polynomial L) ^ M ∣
      (bivTrunc cL M (I.card + J.card)).eval (seqTrunc yL M) := by rwa [hcard_sum]
  have hΔL_ne' : seriesDiscCoeff cL (I.card + J.card) ν ≠ 0 := by rwa [hcard_sum]
  have hΔL_lt' : ∀ k < ν, seriesDiscCoeff cL (I.card + J.card) k = 0 := by rwa [hcard_sum]
  have hΔL_unit' : ∀ k, w.valuation L (seriesDiscCoeff cL (I.card + J.card) k) ≤
      w.valuation L (seriesDiscCoeff cL (I.card + J.card) ν) := by rwa [hcard_sum]
  obtain ⟨cF, _, ν_F, hνF_le, hcF_mon, hcF_val, _, hcF_root, hF_ne, hF_lt, hF_unit⟩ :=
    hensel_lift_series (w.valuation L) hI_pos hJ_pos hcL_mon' hcL_val
      (linProd_monic I) (linProd_monic J) (linProd_natDegree I) (linProd_natDegree J)
      hF₀v hH₀v hsplit hres hrootL' hF₀_y0 hΔL_ne' hΔL_lt' hΔL_unit'
  exact ⟨L, inferInstance, hNFL, inferInstance, w, I.card, ν_F, cF,
    hwv, hI_pos, by omega, hνF_le, hcF_mon, hcF_val, hF_ne, hF_lt, hF_unit, hcF_root⟩

/-- **Tame Splitting Under Small Trace and Unit Constant Coefficient**:
At any tame place `v (d : K) = 1` with `d ≥ 2`, if `v (c (d - 1) 0) < 1` and
`∃ j < d, v (c j 0) = 1` (without requiring `y 0 = 0`), then `G(0, Y)` cannot have a single
residue cluster (by the trace relation `-c (d - 1) 0 = ∑ α_i`), so Hensel lifting over
`L = G₀.SplittingField` with `w ∣ v` splits `c` into a monic `w`-integral unit-discriminant
factor `c₁` of strictly smaller degree `1 ≤ d₁ < d` and order `ν₁ ≤ ν`. -/
theorem tame_split_of_unit_const_coeff
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {d ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hd : 2 ≤ d)
    (hvd : v.valuation K (d : K) = 1)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v.valuation K (c j k) ≤ 1)
    (hc_trace : v.valuation K (c (d - 1) 0) < 1)
    (hc_unit : ∃ j < d, v.valuation K (c j 0) = 1)
    (hΔ_ne : seriesDiscCoeff c d ν ≠ 0)
    (hΔ_lt : ∀ k < ν, seriesDiscCoeff c d k = 0)
    (hΔ_unit : ∀ k, v.valuation K (seriesDiscCoeff c d k) ≤
          v.valuation K (seriesDiscCoeff c d ν))
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
      (w : HeightOneSpectrum (𝓞 L)) (d₁ ν₁ : ℕ) (c₁ : ℕ → ℕ → L),
      (∀ x : K, w.valuation L (algebraMap K L x) ≤ 1 ↔ v.valuation K x ≤ 1) ∧
      1 ≤ d₁ ∧ d₁ < d ∧ ν₁ ≤ ν ∧
      IsMonicSeries c₁ d₁ ∧
      (∀ j k, w.valuation L (c₁ j k) ≤ 1) ∧
      seriesDiscCoeff c₁ d₁ ν₁ ≠ 0 ∧
      (∀ k < ν₁, seriesDiscCoeff c₁ d₁ k = 0) ∧
      (∀ k, w.valuation L (seriesDiscCoeff c₁ d₁ k) ≤
            w.valuation L (seriesDiscCoeff c₁ d₁ ν₁)) ∧
      (∀ M, (Polynomial.X : Polynomial L) ^ M ∣
            (bivTrunc c₁ M d₁).eval (seqTrunc (fun n => algebraMap K L (y n)) M)) := by
  classical
  let G₀ : Polynomial K := (bivTrunc c 1 d).map (Polynomial.evalRingHom 0)
  let L := G₀.SplittingField
  have : FiniteDimensional K L := inferInstance
  have : FiniteDimensional ℚ L := Module.Finite.trans K L
  have hNFL : NumberField L := { to_finiteDimensional := inferInstance }
  obtain ⟨w, hwv, _, _⟩ := exists_prime_over_numberField (K := K) (L := L) v
  let cL : ℕ → ℕ → L := seriesMap (algebraMap K L) c
  let yL : ℕ → L := fun n => algebraMap K L (y n)
  obtain ⟨hcL_mon, hcL_val, hΔL_ne, hΔL_lt, hΔL_unit, hrootL⟩ :=
    seriesMap_unitDisc_of_prime_over v w hwv hc_mon hc_val hΔ_ne hΔ_lt hΔ_unit hroot
  let G₀L : Polynomial L := (bivTrunc cL 1 d).map (Polynomial.evalRingHom 0)
  have hG₀L_eq : G₀L = G₀.map (algebraMap K L) := by
    ext j
    simp only [G₀L, G₀, bivTrunc_eval_zero _ (le_refl 1), Polynomial.coeff_map,
      Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [cL, seriesMap]
  have hG₀L_coeff : ∀ j ≤ d, G₀L.coeff j = cL j 0 := by
    intro j hj
    simp only [G₀L, bivTrunc_eval_zero _ (le_refl 1), Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  have hG₀L_mon : G₀L.Monic := by
    rw [hG₀L_eq]
    exact ((bivTrunc_monic hc_mon (le_refl 1)).map (Polynomial.evalRingHom 0)).map (algebraMap K L)
  have hG₀L_deg : G₀L.natDegree = d := by
    have h1 : G₀L.natDegree ≤ d := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      simp only [G₀L, bivTrunc_eval_zero _ (le_refl 1), Polynomial.finsetSum_coeff,
        Polynomial.coeff_monomial]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi_lt : i < d + 1 := Finset.mem_range.mp hi
      simp [show i ≠ j by omega]
    refine le_antisymm h1 (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [hG₀L_coeff d (le_refl d)]; dsimp only [cL]; rw [hcL_mon.1 0]
    simp
  have hG₀L_v : ∀ j, w.valuation L (G₀L.coeff j) ≤ 1 := by
    intro j
    by_cases hj : j ≤ d
    · rw [hG₀L_coeff j hj]; exact hcL_val j 0
    · simp only [G₀L, bivTrunc_eval_zero _ (le_refl 1), Polynomial.finsetSum_coeff,
        Polynomial.coeff_monomial]
      rw [Finset.sum_eq_zero]
      · simp
      · intro i hi
        have hi_lt : i < d + 1 := Finset.mem_range.mp hi
        simp [show i ≠ j by omega]
  have hsplits : G₀L.Splits := by
    rw [hG₀L_eq]
    exact Polynomial.SplittingField.splits G₀
  let R : Multiset L := G₀L.roots
  have hR_card : R.card = d := by
    rw [← hG₀L_deg]
    exact hsplits.natDegree_eq_card_roots.symm
  have hG₀L_prod : G₀L = linProd R := by
    have h := hsplits.eq_prod_roots
    rw [hG₀L_mon.leadingCoeff, map_one, one_mul] at h
    exact h
  have hR_int : ∀ a ∈ R, w.valuation L a ≤ 1 := fun a ha =>
    val_root_le_one_of_monic (w.valuation L) hG₀L_mon hG₀L_v
      ((Polynomial.mem_roots hG₀L_mon.ne_zero).mp ha)
  have hy0_mem : yL 0 ∈ R := by
    rw [Polynomial.mem_roots hG₀L_mon.ne_zero]
    have h1 := (Polynomial.X_pow_dvd_iff.mp (hrootL 1)) 0 (by omega)
    rw [Polynomial.coeff_zero_eq_eval_zero] at h1
    change (Polynomial.evalRingHom 0) ((bivTrunc cL 1 d).eval (seqTrunc yL 1)) = 0 at h1
    rw [← Polynomial.eval_map_apply] at h1
    have hs1 : (Polynomial.evalRingHom 0) (seqTrunc yL 1) = yL 0 := by
      change (seqTrunc yL 1).eval 0 = yL 0
      rw [← Polynomial.coeff_zero_eq_eval_zero, seqTrunc_coeff, ite_eq_left (by omega)]
    rwa [hs1] at h1
  let I : Multiset L := R.filter (fun a => w.valuation L (a - yL 0) < 1)
  let J : Multiset L := R.filter (fun a => ¬ w.valuation L (a - yL 0) < 1)
  have hR_add : R = I + J := (Multiset.filter_add_not _ R).symm
  have hy0_I : yL 0 ∈ I := by
    rw [Multiset.mem_filter]
    exact ⟨hy0_mem, by rw [sub_self, map_zero]; exact zero_lt_one⟩
  have hI_pos : 1 ≤ I.card := by
    have : 0 < I.card := Multiset.card_pos_iff_exists_mem.mpr ⟨yL 0, hy0_I⟩
    omega
  have hI_lt : ∀ a ∈ I, w.valuation L (a - yL 0) < 1 :=
    fun a ha => (Multiset.mem_filter.mp ha).2
  have hJ_eq1 : ∀ b ∈ J, w.valuation L (b - yL 0) = 1 := by
    intro b hb
    obtain ⟨hbR, hb_nlt⟩ := Multiset.mem_filter.mp hb
    have hb_le : w.valuation L (b - yL 0) ≤ 1 :=
      le_trans (Valuation.map_sub _ _ _) (max_le (hR_int b hbR) (hR_int (yL 0) hy0_mem))
    exact le_antisymm hb_le (not_lt.mp hb_nlt)
  -- Key tame trace argument: if `J = 0`, then `w (d * yL 0) < 1`, so `w (yL 0) < 1`,
  -- hence every root `a ∈ R` has `w a < 1`, contradicting `hc_unit`.
  have hJ_ne : J ≠ 0 := by
    intro hJ0
    have hRI : R = I := by rw [hR_add, hJ0, add_zero]
    have hdiff_lt : ∀ a ∈ R, w.valuation L (a - yL 0) < 1 := by
      intro a ha; rw [hRI] at ha; exact hI_lt a ha
    have hsum_diff_lt : w.valuation L (R.sum - (d : L) * yL 0) < 1 := by
      have hrew : R.sum - (d : L) * yL 0 = (R.map (fun a => a - yL 0)).sum := by
        have h : ∀ T : Multiset L, (T.map (fun a => a - yL 0)).sum = T.sum - (T.card : L) * yL 0 := by
          intro T
          induction T using Multiset.induction_on with
          | empty => simp
          | cons a T ihT =>
            simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
              Nat.cast_one, ihT]
            ring
        rw [h R, hR_card]
      rw [hrew]
      have hgen : ∀ T : Multiset L, (∀ x ∈ T, w.valuation L x < 1) → w.valuation L T.sum < 1 := by
        intro T
        induction T using Multiset.induction_on with
        | empty => intro _; simp
        | cons x T ihT =>
          intro hT
          rw [Multiset.sum_cons]
          exact lt_of_le_of_lt (Valuation.map_add _ _ _)
            (max_lt (hT x (Multiset.mem_cons_self x T))
              (ihT fun b hb => hT b (Multiset.mem_cons_of_mem hb)))
      refine hgen _ fun x hx => ?_
      obtain ⟨a, haR, rfl⟩ := Multiset.mem_map.mp hx
      exact hdiff_lt a haR
    have hR_sum_lt : w.valuation L R.sum < 1 := by
      have hpred := linProd_coeff_pred_eq_neg_sum R (by omega)
      rw [hR_card, ← hG₀L_prod, hG₀L_coeff (d - 1) (by omega)] at hpred
      have hneg : R.sum = -cL (d - 1) 0 := by rw [hpred, neg_neg]
      rw [hneg, Valuation.map_neg]
      exact (val_lt_one_iff_of_prime_over v w hwv (c (d - 1) 0)).mpr hc_trace
    have hdy0_lt : w.valuation L ((d : L) * yL 0) < 1 := by
      have hrew : (d : L) * yL 0 = R.sum - (R.sum - (d : L) * yL 0) := by ring
      rw [hrew]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hR_sum_lt hsum_diff_lt)
    have hwd : w.valuation L (d : L) = 1 := by
      have hcast : (d : L) = algebraMap K L (d : K) := by simp
      rw [hcast]
      exact (val_eq_one_iff_of_prime_over v w hwv (d : K)).mpr hvd
    have hyL0_lt : w.valuation L (yL 0) < 1 := by
      rw [map_mul, hwd, one_mul] at hdy0_lt
      exact hdy0_lt
    have hR_lt : ∀ a ∈ R, w.valuation L a < 1 := by
      intro a ha
      have hrew : a = (a - yL 0) + yL 0 := by ring
      rw [hrew]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (hdiff_lt a ha) hyL0_lt)
    obtain ⟨j₀, hj₀, hj₀_unit⟩ := hc_unit
    have hlt := linProd_coeff_lt_one_of_lt (w.valuation L) R hR_lt j₀ (by omega)
    rw [← hG₀L_prod, hG₀L_coeff j₀ (by omega)] at hlt
    have heq1 : w.valuation L (cL j₀ 0) = 1 :=
      (val_eq_one_iff_of_prime_over v w hwv (c j₀ 0)).mpr hj₀_unit
    rw [heq1] at hlt
    exact lt_irrefl _ hlt
  have hJ_pos : 1 ≤ J.card := by
    have : 0 < J.card := Multiset.card_pos.mpr hJ_ne
    omega
  have hcard_sum : I.card + J.card = d := by
    rw [← Multiset.card_add, ← hR_add, hR_card]
  let F₀ : Polynomial L := linProd I
  let H₀ : Polynomial L := linProd J
  have hsplit : (bivTrunc cL 1 (I.card + J.card)).map (Polynomial.evalRingHom 0) = F₀ * H₀ := by
    rw [hcard_sum]
    change G₀L = F₀ * H₀
    rw [hG₀L_prod, hR_add, linProd_add]
  have hF₀v : ∀ j, w.valuation L (F₀.coeff j) ≤ 1 :=
    linProd_val_le_one (w.valuation L) fun a ha => hR_int a (Multiset.mem_filter.mp ha).1
  have hH₀v : ∀ j, w.valuation L (H₀.coeff j) ≤ 1 :=
    linProd_val_le_one (w.valuation L) fun b hb => hR_int b (Multiset.mem_filter.mp hb).1
  have hres : w.valuation L (F₀.resultant H₀ I.card J.card) = 1 :=
    val_resultant_prod_linear_eq_one (w.valuation L) hI_lt hJ_eq1
  have hF₀_y0 : F₀.eval (yL 0) = 0 := by
    rw [linProd_eval]
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨yL 0, hy0_I, sub_self _⟩)
  have hcL_mon' : IsMonicSeries cL (I.card + J.card) := by rwa [hcard_sum]
  have hrootL' : ∀ M, (Polynomial.X : Polynomial L) ^ M ∣
      (bivTrunc cL M (I.card + J.card)).eval (seqTrunc yL M) := by rwa [hcard_sum]
  have hΔL_ne' : seriesDiscCoeff cL (I.card + J.card) ν ≠ 0 := by rwa [hcard_sum]
  have hΔL_lt' : ∀ k < ν, seriesDiscCoeff cL (I.card + J.card) k = 0 := by rwa [hcard_sum]
  have hΔL_unit' : ∀ k, w.valuation L (seriesDiscCoeff cL (I.card + J.card) k) ≤
      w.valuation L (seriesDiscCoeff cL (I.card + J.card) ν) := by rwa [hcard_sum]
  obtain ⟨cF, _, ν_F, hνF_le, hcF_mon, hcF_val, _, hcF_root, hF_ne, hF_lt, hF_unit⟩ :=
    hensel_lift_series (w.valuation L) hI_pos hJ_pos hcL_mon' hcL_val
      (linProd_monic I) (linProd_monic J) (linProd_natDegree I) (linProd_natDegree J)
      hF₀v hH₀v hsplit hres hrootL' hF₀_y0 hΔL_ne' hΔL_lt' hΔL_unit'
  exact ⟨L, inferInstance, hNFL, inferInstance, w, I.card, ν_F, cF,
    hwv, hI_pos, by omega, hνF_le, hcF_mon, hcF_val, hF_ne, hF_lt, hF_unit, hcF_root⟩

/-- **Tame Newton-Blowup + Unit-Face Splitting**:
Given `d ≥ 2`, a tame place `v (d : K) = 1`, and `∀ j < d, c j 0 = 0`, Tschirnhaus-normalizes `c`
to `c_t = seriesTschirnhaus d c` (preserving `∀ j < d, c_t j 0 = 0` and killing `c_t (d - 1) k = 0`),
extracts the minimal Newton-polygon blowup `(a, b)` of `c_t`, and shows that whenever the blowup
has a `v`-unit constant coefficient (`∃ j < d, v (c_blow j 0) = 1`), it splits over a finite
extension `(L, w)` into a monic `w`-integral unit-discriminant factor of strictly smaller degree
`1 ≤ d₁ < d`. -/
theorem tame_newton_blowup_split
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {d ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hd : 2 ≤ d)
    (hvd : v.valuation K (d : K) = 1)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v.valuation K (c j k) ≤ 1)
    (hconst0 : ∀ j < d, c j 0 = 0)
    (hΔ_ne : seriesDiscCoeff c d ν ≠ 0)
    (hΔ_lt : ∀ k < ν, seriesDiscCoeff c d k = 0)
    (hΔ_unit : ∀ k, v.valuation K (seriesDiscCoeff c d k) ≤
          v.valuation K (seriesDiscCoeff c d ν))
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    let c_t := seriesTschirnhaus d c
    let y_t := fun n => y n + (d : K)⁻¹ * c (d - 1) n
    ∃ (a b : ℕ), 1 ≤ a ∧ 1 ≤ b ∧ b ≤ d ∧ Nat.Coprime a b ∧
      d * (d - 1) * a ≤ b * ν ∧
      let c_blow := seriesBlowupY a d (seriesRamifyT b c_t)
      let y_blow : ℕ → K := fun n => if b ∣ (n + a) then y_t ((n + a) / b) else 0
      IsMonicSeries c_blow d ∧
      (∀ j k, v.valuation K (c_blow j k) ≤ 1) ∧
      (∀ k, c_blow (d - 1) k = 0) ∧
      (∃ j < d, c_blow j 0 ≠ 0) ∧
      (∀ n < a, (if b ∣ n then y_t (n / b) else 0) = 0) ∧
      ((∃ j < d, v.valuation K (c_blow j 0) = 1) →
        ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
          (w : HeightOneSpectrum (𝓞 L)) (d₁ ν₁ : ℕ) (c₁ : ℕ → ℕ → L),
          (∀ x : K, w.valuation L (algebraMap K L x) ≤ 1 ↔ v.valuation K x ≤ 1) ∧
          1 ≤ d₁ ∧ d₁ < d ∧ ν₁ ≤ b * ν - d * (d - 1) * a ∧
          IsMonicSeries c₁ d₁ ∧
          (∀ j k, w.valuation L (c₁ j k) ≤ 1) ∧
          seriesDiscCoeff c₁ d₁ ν₁ ≠ 0 ∧
          (∀ k < ν₁, seriesDiscCoeff c₁ d₁ k = 0) ∧
          (∀ k, w.valuation L (seriesDiscCoeff c₁ d₁ k) ≤
                w.valuation L (seriesDiscCoeff c₁ d₁ ν₁)) ∧
          (∀ M, (Polynomial.X : Polynomial L) ^ M ∣
                (bivTrunc c₁ M d₁).eval (seqTrunc (fun n => algebraMap K L (y_blow n)) M))) := by
  intro c_t y_t
  obtain ⟨hct_mon, hct_tr, hct_val, _, hct_Δne, hct_Δlt, hct_Δunit, hct_root⟩ :=
    seriesTschirnhaus_unitDisc (v.valuation K) (by omega) hvd hc_mon hc_val
      hΔ_ne hΔ_lt hΔ_unit hroot
  have hct_const0 : ∀ j < d, c_t j 0 = 0 := by
    intro j hj
    have hshift0 : Polynomial.C (-(d : K)⁻¹) * seqTrunc (c (d - 1)) 1 = 0 := by
      have hseq : seqTrunc (c (d - 1)) 1 = 0 := by
        ext k
        rw [seqTrunc_coeff, Polynomial.coeff_zero]
        split_ifs with hk
        · have hk0 : k = 0 := by omega
          subst hk0
          exact hconst0 (d - 1) (by omega)
        · rfl
      rw [hseq, mul_zero]
    change (((bivTrunc c 1 d).comp (Polynomial.X +
      Polynomial.C (Polynomial.C (-(d : K)⁻¹) * seqTrunc (c (d - 1)) 1))).coeff j).coeff 0 = 0
    rw [hshift0, Polynomial.C_0, add_zero, Polynomial.comp_X, bivTrunc_coeff_coeff,
      ite_eq_left ⟨by omega, by omega⟩]
    exact hconst0 j hj
  obtain ⟨a, b, ha, hb, hbd, hcop, hord, hcb_mon, hcb_val, hcb_nz, _,
      hcb_Δne, hcb_Δlt, hcb_Δunit, hyb_zero, hcb_root⟩ :=
    series_newton_blowup_exists (v.valuation K) hd hct_mon hct_val hct_const0
      hct_Δne hct_Δlt hct_Δunit hct_root
  have hcb_tr : ∀ k, seriesBlowupY a d (seriesRamifyT b c_t) (d - 1) k = 0 := by
    intro k
    simp only [seriesBlowupY, seriesRamifyT]
    split_ifs
    · exact hct_tr _
    · rfl
    · rfl
  refine ⟨a, b, ha, hb, hbd, hcop, hord, hcb_mon, hcb_val, hcb_tr, hcb_nz, hyb_zero, ?_⟩
  intro hunit
  have hcb_tr0 : v.valuation K (seriesBlowupY a d (seriesRamifyT b c_t) (d - 1) 0) < 1 := by
    rw [hcb_tr 0, map_zero]
    exact zero_lt_one
  exact tame_split_of_unit_const_coeff v hd hvd hcb_mon hcb_val hcb_tr0 hunit
    hcb_Δne hcb_Δlt hcb_Δunit hcb_root

end SplittingLemmas

section DegreeThreeUnitFace

/-- **Degree-3 Exact Radius-1 Theorem (Unit Constant Coefficient, Tame `p ≥ 5`)**:
For `d = 3`, all `ν : ℕ`, and any place `v` with `v (6 : K) = 1` (i.e. `p ≥ 5`), if `c` is monic
`v`-integral unit-discriminant with `v (c 2 0) < 1` and `∃ j < 3, v (c j 0) = 1`, then every
formal root `y` is globally `v`-integral: `∀ n : ℕ, v.valuation K (y n) ≤ 1`. -/
theorem tame_deg_three_unit_const_radius_one
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hv6 : v.valuation K (6 : K) = 1)
    (hc_mon : IsMonicSeries c 3)
    (hc_val : ∀ j k, v.valuation K (c j k) ≤ 1)
    (hc_trace : v.valuation K (c 2 0) < 1)
    (hc_unit : ∃ j < 3, v.valuation K (c j 0) = 1)
    (hΔ_ne : seriesDiscCoeff c 3 ν ≠ 0)
    (hΔ_lt : ∀ k < ν, seriesDiscCoeff c 3 k = 0)
    (hΔ_unit : ∀ k, v.valuation K (seriesDiscCoeff c 3 k) ≤
          v.valuation K (seriesDiscCoeff c 3 ν))
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M 3).eval (seqTrunc y M)) :
    ∀ n : ℕ, v.valuation K (y n) ≤ 1 := by
  have hv2 : v.valuation K (2 : K) = 1 := by
    have hle2 : v.valuation K (2 : K) ≤ 1 := val_natCast_le_one (v.valuation K) 2
    have hle3 : v.valuation K (3 : K) ≤ 1 := val_natCast_le_one (v.valuation K) 3
    have hprod : v.valuation K (2 : K) * v.valuation K (3 : K) = 1 := by
      rw [← map_mul]; norm_num; exact hv6
    refine le_antisymm hle2 ?_
    calc (1 : WithZero (Multiplicative ℤ))
        = v.valuation K (2 : K) * v.valuation K (3 : K) := hprod.symm
      _ ≤ v.valuation K (2 : K) * 1 := mul_le_mul_of_nonneg_left hle3 zero_le
      _ = v.valuation K (2 : K) := mul_one _
  have hv3 : v.valuation K (3 : K) = 1 := by
    have hle2 : v.valuation K (2 : K) ≤ 1 := val_natCast_le_one (v.valuation K) 2
    have hle3 : v.valuation K (3 : K) ≤ 1 := val_natCast_le_one (v.valuation K) 3
    have hprod : v.valuation K (2 : K) * v.valuation K (3 : K) = 1 := by
      rw [← map_mul]; norm_num; exact hv6
    refine le_antisymm hle3 ?_
    calc (1 : WithZero (Multiplicative ℤ))
        = v.valuation K (2 : K) * v.valuation K (3 : K) := hprod.symm
      _ ≤ 1 * v.valuation K (3 : K) := mul_le_mul_of_nonneg_right hle2 zero_le
      _ = v.valuation K (3 : K) := one_mul _
  obtain ⟨L, _, _, _, w, d₁, ν₁, c₁, hwv, hd₁_pos, hd₁_lt, _, hc₁_mon, hc₁_val,
      hΔ₁_ne, hΔ₁_lt, hΔ₁_unit, hroot₁⟩ :=
    tame_split_of_unit_const_coeff v (d := 3) (by omega) hv3 hc_mon hc_val hc_trace hc_unit
      hΔ_ne hΔ_lt hΔ_unit hroot
  have hyL_le : ∀ n : ℕ, w.valuation L (algebraMap K L (y n)) ≤ 1 := by
    have hd12 : d₁ = 1 ∨ d₁ = 2 := by omega
    rcases hd12 with rfl | rfl
    · exact series_unitDisc_radius_bound_deg_one (w.valuation L) hc₁_mon hc₁_val hroot₁
    · have hw2 : w.valuation L (2 : L) = 1 := by
        have hcast : (2 : L) = algebraMap K L (2 : K) := (map_ofNat (algebraMap K L) 2).symm
        rw [hcast]
        exact (val_eq_one_iff_of_prime_over v w hwv (2 : K)).mpr hv2
      have hdeg2 := series_unitDisc_radius_bound_deg_two (w.valuation L)
        hc₁_mon hc₁_val hΔ₁_ne hΔ₁_lt hΔ₁_unit hroot₁
      intro n
      have hn := hdeg2 n
      rw [hw2, one_pow, one_pow, mul_one, map_inv₀, hw2, inv_one] at hn
      exact hn
  exact pullback_series_le_one v w hwv hyL_le

/-- **Degree-3 Exact Radius-1 Theorem (Unit Newton Face, Tame `p ≥ 5`)**:
For `d = 3`, all `ν : ℕ`, and any tame place `v (6 : K) = 1` (`p ≥ 5`), if `∀ j < 3, c j 0 = 0`
and the minimal Newton blowup `(a, b)` of `c_t = seriesTschirnhaus 3 c` has a `v`-unit constant
coefficient `∃ j < 3, v (seriesBlowupY a 3 (seriesRamifyT b c_t) j 0) = 1`, then every formal
root `y` is globally `v`-integral: `∀ n : ℕ, v.valuation K (y n) ≤ 1`. -/
theorem tame_deg_three_blowup_unit_face_radius_one
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hv6 : v.valuation K (6 : K) = 1)
    (hc_mon : IsMonicSeries c 3)
    (hc_val : ∀ j k, v.valuation K (c j k) ≤ 1)
    (hconst0 : ∀ j < 3, c j 0 = 0)
    (hΔ_ne : seriesDiscCoeff c 3 ν ≠ 0)
    (hΔ_lt : ∀ k < ν, seriesDiscCoeff c 3 k = 0)
    (hΔ_unit : ∀ k, v.valuation K (seriesDiscCoeff c 3 k) ≤
          v.valuation K (seriesDiscCoeff c 3 ν))
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M 3).eval (seqTrunc y M))
    (hunit_face : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → b ≤ 3 → Nat.Coprime a b →
      (∃ j < 3, seriesBlowupY a 3 (seriesRamifyT b (seriesTschirnhaus 3 c)) j 0 ≠ 0) →
      (∀ j k, v.valuation K (seriesBlowupY a 3 (seriesRamifyT b (seriesTschirnhaus 3 c)) j k) ≤ 1) →
      ∃ j < 3, v.valuation K (seriesBlowupY a 3 (seriesRamifyT b (seriesTschirnhaus 3 c)) j 0) = 1) :
    ∀ n : ℕ, v.valuation K (y n) ≤ 1 := by
  have hv3 : v.valuation K (3 : K) = 1 := by
    have hle2 : v.valuation K (2 : K) ≤ 1 := val_natCast_le_one (v.valuation K) 2
    have hle3 : v.valuation K (3 : K) ≤ 1 := val_natCast_le_one (v.valuation K) 3
    have hprod : v.valuation K (2 : K) * v.valuation K (3 : K) = 1 := by
      rw [← map_mul]; norm_num; exact hv6
    refine le_antisymm hle3 ?_
    calc (1 : WithZero (Multiplicative ℤ))
        = v.valuation K (2 : K) * v.valuation K (3 : K) := hprod.symm
      _ ≤ 1 * v.valuation K (3 : K) := mul_le_mul_of_nonneg_right hle2 zero_le
      _ = v.valuation K (3 : K) := one_mul _
  obtain ⟨a, b, ha, hb, hbd, hcop, _, hcb_mon, hcb_val, hcb_tr, hcb_nz, hyb_zero, hsplit⟩ :=
    tame_newton_blowup_split v (d := 3) (by omega) hv3 hc_mon hc_val hconst0
      hΔ_ne hΔ_lt hΔ_unit hroot
  have hunit := hunit_face a b ha hb hbd hcop hcb_nz hcb_val
  obtain ⟨L, _, _, _, w, d₁, ν₁, c₁, hwv, hd₁_pos, hd₁_lt, _, hc₁_mon, hc₁_val,
      hΔ₁_ne, hΔ₁_lt, hΔ₁_unit, hroot₁⟩ := hsplit hunit
  have hv2 : v.valuation K (2 : K) = 1 := by
    have hle2 : v.valuation K (2 : K) ≤ 1 := val_natCast_le_one (v.valuation K) 2
    have hle3 : v.valuation K (3 : K) ≤ 1 := val_natCast_le_one (v.valuation K) 3
    have hprod : v.valuation K (2 : K) * v.valuation K (3 : K) = 1 := by
      rw [← map_mul]; norm_num; exact hv6
    refine le_antisymm hle2 ?_
    calc (1 : WithZero (Multiplicative ℤ))
        = v.valuation K (2 : K) * v.valuation K (3 : K) := hprod.symm
      _ ≤ v.valuation K (2 : K) * 1 := mul_le_mul_of_nonneg_left hle3 zero_le
      _ = v.valuation K (2 : K) := mul_one _
  let y_t : ℕ → K := fun n => y n + (3 : K)⁻¹ * c 2 n
  let y_blow : ℕ → K := fun n => if b ∣ (n + a) then y_t ((n + a) / b) else 0
  have hybL_le : ∀ n : ℕ, w.valuation L (algebraMap K L (y_blow n)) ≤ 1 := by
    have hd12 : d₁ = 1 ∨ d₁ = 2 := by omega
    rcases hd12 with rfl | rfl
    · exact series_unitDisc_radius_bound_deg_one (w.valuation L) hc₁_mon hc₁_val hroot₁
    · have hw2 : w.valuation L (2 : L) = 1 := by
        have hcast : (2 : L) = algebraMap K L (2 : K) := (map_ofNat (algebraMap K L) 2).symm
        rw [hcast]
        exact (val_eq_one_iff_of_prime_over v w hwv (2 : K)).mpr hv2
      have hdeg2 := series_unitDisc_radius_bound_deg_two (w.valuation L)
        hc₁_mon hc₁_val hΔ₁_ne hΔ₁_lt hΔ₁_unit hroot₁
      intro n
      have hn := hdeg2 n
      rw [hw2, one_pow, one_pow, mul_one, map_inv₀, hw2, inv_one] at hn
      exact hn
  have hyb_le : ∀ n : ℕ, v.valuation K (y_blow n) ≤ 1 :=
    pullback_series_le_one v w hwv hybL_le
  have hyt_le : ∀ m : ℕ, v.valuation K (y_t m) ≤ 1 := by
    intro m
    by_cases hbm : b * m < a
    · have hz := hyb_zero (b * m) hbm
      rw [ite_eq_left (dvd_mul_right b m), Nat.mul_div_cancel_left m (by omega)] at hz
      have hyt0 : y_t m = 0 := hz
      rw [hyt0, map_zero]
      exact zero_le
    · have hle : a ≤ b * m := by omega
      have hspec := hyb_le (b * m - a)
      have hadd : (b * m - a) + a = b * m := Nat.sub_add_cancel hle
      have heq : y_blow (b * m - a) = y_t m := by
        dsimp only [y_blow]
        rw [hadd, ite_eq_left (dvd_mul_right b m), Nat.mul_div_cancel_left m (by omega)]
      rwa [heq] at hspec
  intro m
  have hrew : y m = y_t m - (3 : K)⁻¹ * c 2 m := by simp [y_t]
  rw [hrew]
  refine le_trans (Valuation.map_sub _ _ _) (max_le (hyt_le m) ?_)
  rw [map_mul, map_inv₀, hv3, inv_one, one_mul]
  exact hc_val 2 m

end DegreeThreeUnitFace

section NormalizedSingleClusterReduction

/-- **Fully Normalized Single-Cluster Power-Series Radius Hypothesis**:
Restricts `SeriesUnitDiscRadiusHyp` to the sharp irreducible core:
- degree `3 ≤ d` (`d = 1, 2` are proved unconditionally for all `ν` and all places),
- single residue cluster at `0`: `∀ j < d, v (c j 0) < 1`,
- non-triviality mod `𝔪_v`: `∃ j < d, ∃ k, v (c j k) = 1` (discharged in one shot by
  `series_maximal_ideal_scale_descent` whenever all non-leading coefficients lie in `𝔪_v`),
- Tschirnhaus trace normalization at tame places: `v (d : K) = 1 → ∀ k, c (d - 1) k = 0`. -/
def NormalizedSingleClusterHyp : Prop :=
  ∃ C e : ℕ,
    ∀ (K : Type) [Field K] [NumberField K]
      (v : HeightOneSpectrum (𝓞 K))
      (d ν : ℕ) (c : ℕ → ℕ → K) (y : ℕ → K),
      3 ≤ d →
      IsMonicSeries c d →
      (∀ j k, v.valuation K (c j k) ≤ 1) →
      (∀ j < d, v.valuation K (c j 0) < 1) →
      (∃ j < d, ∃ k, v.valuation K (c j k) = 1) →
      (v.valuation K (d : K) = 1 → ∀ k, c (d - 1) k = 0) →
      seriesDiscCoeff c d ν ≠ 0 →
      (∀ k < ν, seriesDiscCoeff c d k = 0) →
      (∀ k, v.valuation K (seriesDiscCoeff c d k) ≤
            v.valuation K (seriesDiscCoeff c d ν)) →
      (∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) →
      ∃ B : WithZero (Multiplicative ℤ),
        ∀ n : ℕ,
          v.valuation K (y n) *
            (v.valuation K ((d.factorial : K) ^ (C * (d + ν + 1) ^ e))) ^ n ≤ B

private lemma pow_le_pow_of_le_one_tame {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {a : Γ₀} (ha : a ≤ 1) {m n : ℕ} (hmn : m ≤ n) : a ^ n ≤ a ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add]
  calc a ^ m * a ^ k ≤ a ^ m * 1 := mul_le_mul_of_nonneg_left (pow_le_one' ha k) zero_le
    _ = a ^ m := mul_one _

/-- **Reduction of `SeriesUnitDiscRadiusHyp` to `NormalizedSingleClusterHyp`**:
Discharges `d = 1`, `d = 2` (all `ν`, all places), multi-cluster cases (via Hensel splitting),
all-maximal-ideal cases (via `series_maximal_ideal_scale_descent` + unit-constant splitting), and
tame non-zero-trace cases (via `seriesTschirnhaus_unitDisc`). -/
theorem seriesUnitDiscRadiusHyp_of_normalized (hnorm : NormalizedSingleClusterHyp) :
    SeriesUnitDiscRadiusHyp := by
  obtain ⟨C₀, e, hN⟩ := hnorm
  let C : ℕ := max C₀ 2
  have hC₀ : C₀ ≤ C := le_max_left _ _
  have hC2 : 2 ≤ C := le_max_right _ _
  refine ⟨C, e, ?_⟩
  -- Helper: upgrade a `(C₀, e)` bound to a `(C, e)` bound.
  have hupgrade : ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
      (d ν : ℕ) (y : ℕ → K) (B : WithZero (Multiplicative ℤ)),
      (∀ n, v.valuation K (y n) * (v.valuation K ((d.factorial : K) ^ (C₀ * (d + ν + 1) ^ e))) ^ n ≤ B) →
      ∃ B', ∀ n, v.valuation K (y n) * (v.valuation K ((d.factorial : K) ^ (C * (d + ν + 1) ^ e))) ^ n ≤ B' := by
    intro K _ _ v d ν y B hB
    refine ⟨B, fun n => ?_⟩
    have hrad : v.valuation K ((d.factorial : K) ^ (C * (d + ν + 1) ^ e)) ≤
        v.valuation K ((d.factorial : K) ^ (C₀ * (d + ν + 1) ^ e)) := by
      rw [map_pow, map_pow]
      exact pow_le_pow_of_le_one_tame (val_natCast_le_one (v.valuation K) d.factorial)
        (Nat.mul_le_mul_right _ hC₀)
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left' hrad n) zero_le) (hB n)
  -- Helper: monotonicity of `(d!, d + ν + 1)` radius from `(d₁, ν₁)` to `(d, ν)`.
  have hmono : ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
      (d₁ d ν₁ ν : ℕ) (y : ℕ → K) (B : WithZero (Multiplicative ℤ)),
      d₁ ≤ d → ν₁ ≤ ν →
      (∀ n, v.valuation K (y n) * (v.valuation K ((d₁.factorial : K) ^ (C * (d₁ + ν₁ + 1) ^ e))) ^ n ≤ B) →
      ∀ n, v.valuation K (y n) * (v.valuation K ((d.factorial : K) ^ (C * (d + ν + 1) ^ e))) ^ n ≤ B := by
    intro K _ _ v d₁ d ν₁ ν y B hd_le hν_le hB n
    obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hd_le
    have hfac_le : v.valuation K (d.factorial : K) ≤ v.valuation K (d₁.factorial : K) := by
      rw [hq, Nat.cast_mul, map_mul]
      calc v.valuation K (d₁.factorial : K) * v.valuation K (q : K)
          ≤ v.valuation K (d₁.factorial : K) * 1 :=
            mul_le_mul_of_nonneg_left (val_natCast_le_one (v.valuation K) q) zero_le
        _ = v.valuation K (d₁.factorial : K) := mul_one _
    have hexp_le : C * (d₁ + ν₁ + 1) ^ e ≤ C * (d + ν + 1) ^ e :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) e)
    have hrad : v.valuation K ((d.factorial : K) ^ (C * (d + ν + 1) ^ e)) ≤
        v.valuation K ((d₁.factorial : K) ^ (C * (d₁ + ν₁ + 1) ^ e)) := by
      rw [map_pow, map_pow]
      calc v.valuation K (d.factorial : K) ^ (C * (d + ν + 1) ^ e)
          ≤ v.valuation K (d₁.factorial : K) ^ (C * (d + ν + 1) ^ e) :=
            pow_le_pow_left' hfac_le _
        _ ≤ v.valuation K (d₁.factorial : K) ^ (C * (d₁ + ν₁ + 1) ^ e) :=
            pow_le_pow_of_le_one_tame (val_natCast_le_one (v.valuation K) d₁.factorial) hexp_le
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left' hrad n) zero_le) (hB n)
  -- Strong induction on `d`.
  intro K _ _ v d
  revert K v
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro K _ _ v ν c y hd hc_mon hc_val hΔ_ne hΔ_lt hΔ_unit hroot
    -- Base cases `d = 1` and `d = 2` are proved unconditionally.
    by_cases hd1 : d = 1
    · subst hd1
      have h1 := series_unitDisc_radius_bound_deg_one (v.valuation K) hc_mon hc_val hroot
      refine ⟨1, fun n => ?_⟩
      have hfac : v.valuation K (((1 : ℕ).factorial : K) ^ (C * (1 + ν + 1) ^ e)) = 1 := by
        simp
      rw [hfac, one_pow, mul_one]
      exact h1 n
    by_cases hd2 : d = 2
    · subst hd2
      have h2 := series_unitDisc_radius_bound_deg_two (v.valuation K)
        hc_mon hc_val hΔ_ne hΔ_lt hΔ_unit hroot
      refine ⟨v.valuation K (2 : K)⁻¹, fun n => ?_⟩
      have hpow_ge : 2 ≤ C * (2 + ν + 1) ^ e := by
        have hpos : 1 ≤ (2 + ν + 1) ^ e := Nat.one_le_pow e (2 + ν + 1) (by omega)
        nlinarith
      have hrad : v.valuation K (((2 : ℕ).factorial : K) ^ (C * (2 + ν + 1) ^ e)) ≤
          v.valuation K (2 : K) ^ 2 := by
        have hfac2 : ((2 : ℕ).factorial : K) = (2 : K) := by norm_num
        rw [hfac2, map_pow]
        exact pow_le_pow_of_le_one_tame (val_natCast_le_one (v.valuation K) 2) hpow_ge
      exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left' hrad n) zero_le) (h2 n)
    -- Now `3 ≤ d`.
    have hd3 : 3 ≤ d := by omega
    classical
    -- Step 1: Pass to the splitting field `L` of `G₀` and extend `v` to `w ∣ v`.
    let G₀ : Polynomial K := (bivTrunc c 1 d).map (Polynomial.evalRingHom 0)
    let L := G₀.SplittingField
    have : FiniteDimensional K L := inferInstance
    have : FiniteDimensional ℚ L := Module.Finite.trans K L
    have : NumberField L := { to_finiteDimensional := inferInstance }
    obtain ⟨w, hwv, _, _⟩ := exists_prime_over_numberField (K := K) (L := L) v
    let cL : ℕ → ℕ → L := seriesMap (algebraMap K L) c
    let yL : ℕ → L := fun n => algebraMap K L (y n)
    obtain ⟨hcL_mon, hcL_val, hΔL_ne, hΔL_lt, hΔL_unit, hrootL⟩ :=
      seriesMap_unitDisc_of_prime_over v w hwv hc_mon hc_val hΔ_ne hΔ_lt hΔ_unit hroot
    let G₀L : Polynomial L := (bivTrunc cL 1 d).map (Polynomial.evalRingHom 0)
    have hG₀L_eq : G₀L = G₀.map (algebraMap K L) := by
      ext j
      simp only [G₀L, G₀, bivTrunc_eval_zero _ (le_refl 1), Polynomial.coeff_map,
        Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp [cL, seriesMap]
    have hG₀L_coeff : ∀ j ≤ d, G₀L.coeff j = cL j 0 := by
      intro j hj
      simp only [G₀L, bivTrunc_eval_zero _ (le_refl 1), Polynomial.finsetSum_coeff,
        Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [hi]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    have hG₀L_mon : G₀L.Monic := by
      rw [hG₀L_eq]
      exact ((bivTrunc_monic hc_mon (le_refl 1)).map (Polynomial.evalRingHom 0)).map (algebraMap K L)
    have hG₀L_deg : G₀L.natDegree = d := by
      have h1 : G₀L.natDegree ≤ d := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro j hj
        simp only [G₀L, bivTrunc_eval_zero _ (le_refl 1), Polynomial.finsetSum_coeff,
          Polynomial.coeff_monomial]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi_lt : i < d + 1 := Finset.mem_range.mp hi
        simp [show i ≠ j by omega]
      refine le_antisymm h1 (Polynomial.le_natDegree_of_ne_zero ?_)
      rw [hG₀L_coeff d (le_refl d)]; dsimp only [cL]; rw [hcL_mon.1 0]
      simp
    have hG₀L_v : ∀ j, w.valuation L (G₀L.coeff j) ≤ 1 := by
      intro j
      by_cases hj : j ≤ d
      · rw [hG₀L_coeff j hj]; exact hcL_val j 0
      · simp only [G₀L, bivTrunc_eval_zero _ (le_refl 1), Polynomial.finsetSum_coeff,
          Polynomial.coeff_monomial]
        rw [Finset.sum_eq_zero]
        · simp
        · intro i hi
          have hi_lt : i < d + 1 := Finset.mem_range.mp hi
          simp [show i ≠ j by omega]
    have hsplits : G₀L.Splits := by
      rw [hG₀L_eq]
      exact Polynomial.SplittingField.splits G₀
    let R : Multiset L := G₀L.roots
    have hR_card : R.card = d := by
      rw [← hG₀L_deg]
      exact hsplits.natDegree_eq_card_roots.symm
    have hG₀L_prod : G₀L = linProd R := by
      have h := hsplits.eq_prod_roots
      rw [hG₀L_mon.leadingCoeff, map_one, one_mul] at h
      exact h
    have hR_int : ∀ a ∈ R, w.valuation L a ≤ 1 := fun a ha =>
      val_root_le_one_of_monic (w.valuation L) hG₀L_mon hG₀L_v
        ((Polynomial.mem_roots hG₀L_mon.ne_zero).mp ha)
    have hy0_mem : yL 0 ∈ R := by
      rw [Polynomial.mem_roots hG₀L_mon.ne_zero]
      have h1 := (Polynomial.X_pow_dvd_iff.mp (hrootL 1)) 0 (by omega)
      rw [Polynomial.coeff_zero_eq_eval_zero] at h1
      change (Polynomial.evalRingHom 0) ((bivTrunc cL 1 d).eval (seqTrunc yL 1)) = 0 at h1
      rw [← Polynomial.eval_map_apply] at h1
      have hs1 : (Polynomial.evalRingHom 0) (seqTrunc yL 1) = yL 0 := by
        change (seqTrunc yL 1).eval 0 = yL 0
        rw [← Polynomial.coeff_zero_eq_eval_zero, seqTrunc_coeff, ite_eq_left (by omega)]
      rwa [hs1] at h1
    let I : Multiset L := R.filter (fun a => w.valuation L (a - yL 0) < 1)
    let J : Multiset L := R.filter (fun a => ¬ w.valuation L (a - yL 0) < 1)
    have hR_add : R = I + J := (Multiset.filter_add_not _ R).symm
    have hy0_I : yL 0 ∈ I := by
      rw [Multiset.mem_filter]
      exact ⟨hy0_mem, by rw [sub_self, map_zero]; exact zero_lt_one⟩
    have hI_pos : 1 ≤ I.card := by
      have : 0 < I.card := Multiset.card_pos_iff_exists_mem.mpr ⟨yL 0, hy0_I⟩
      omega
    have hI_lt : ∀ a ∈ I, w.valuation L (a - yL 0) < 1 :=
      fun a ha => (Multiset.mem_filter.mp ha).2
    have hJ_eq1 : ∀ b ∈ J, w.valuation L (b - yL 0) = 1 := by
      intro b hb
      obtain ⟨hbR, hb_nlt⟩ := Multiset.mem_filter.mp hb
      have hb_le : w.valuation L (b - yL 0) ≤ 1 :=
        le_trans (Valuation.map_sub _ _ _) (max_le (hR_int b hbR) (hR_int (yL 0) hy0_mem))
      exact le_antisymm hb_le (not_lt.mp hb_nlt)
    -- Step 2: Obtain the uniform radius bound over `L`, then pull back to `K`.
    have hbound_L : ∃ B_L : WithZero (Multiplicative ℤ),
        ∀ n : ℕ, w.valuation L (yL n) *
          (w.valuation L ((d.factorial : L) ^ (C * (d + ν + 1) ^ e))) ^ n ≤ B_L := by
      by_cases hJ0 : J = 0
      · -- Single cluster: shift `Y ↦ Y + yL 0` to obtain `c₁`, `y₁`.
        have hRI : R = I := by rw [hR_add, hJ0, add_zero]
        obtain ⟨c₁, hc₁_mon, hc₁_val, hc₁_map0, _, hc₁_ne, hc₁_lt, hc₁_unit, hc₁_root⟩ :=
          series_y_shift_unitDisc (w.valuation L) hcL_mon hcL_val (hR_int (yL 0) hy0_mem)
            hΔL_ne hΔL_lt hΔL_unit hrootL
        let y₁ : ℕ → L := fun n => if n = 0 then 0 else yL n
        have hcomp_linProd : ∀ (T : Multiset L) (α : L),
            (linProd T).comp (Polynomial.X + Polynomial.C α) =
              linProd (T.map (fun a => a - α)) := by
          intro T α
          induction T using Multiset.induction_on with
          | empty => simp [linProd_zero]
          | cons a T ihT =>
            rw [linProd_cons, Multiset.map_cons, linProd_cons, Polynomial.mul_comp, ihT,
              Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
            congr 1; rw [Polynomial.C_sub]; ring
        let S : Multiset L := I.map (fun a => a - yL 0)
        have hS_lt : ∀ a ∈ S, w.valuation L a < 1 := by
          intro a ha
          obtain ⟨b, hbI, rfl⟩ := Multiset.mem_map.mp ha
          exact hI_lt b hbI
        have hS_card : S.card = d := by rw [Multiset.card_map, ← hRI, hR_card]
        have hc₁_G0 : (bivTrunc c₁ 1 d).map (Polynomial.evalRingHom 0) = linProd S := by
          rw [hc₁_map0]
          change G₀L.comp (Polynomial.X + Polynomial.C (yL 0)) = linProd S
          rw [hG₀L_prod, hRI, hcomp_linProd]
        have hc₁_lt_one : ∀ j < d, w.valuation L (c₁ j 0) < 1 := by
          intro j hj
          have hcoeff : ((bivTrunc c₁ 1 d).map (Polynomial.evalRingHom 0)).coeff j = c₁ j 0 := by
            rw [bivTrunc_eval_zero c₁ (le_refl 1), Polynomial.finsetSum_coeff]
            rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hi; rw [Polynomial.coeff_monomial, ite_eq_right hi]
            · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
          rw [← hcoeff, hc₁_G0]
          exact linProd_coeff_lt_one_of_lt (w.valuation L) S hS_lt j (by omega)
        -- Obtain the bound for `y₁` (then transfer to `yL`).
        have hbound_y1 : ∃ B₁ : WithZero (Multiplicative ℤ),
            ∀ n : ℕ, w.valuation L (y₁ n) *
              (w.valuation L ((d.factorial : L) ^ (C * (d + ν + 1) ^ e))) ^ n ≤ B₁ := by
          by_cases hwd : w.valuation L (d : L) = 1
          · -- Tame subcase: Tschirnhaus-normalize `c₁` to kill `c_t (d - 1) k = 0`.
            obtain ⟨hct_mon, hct_tr, hct_val, _, hct_ne, hct_lt, hct_unit, hct_root⟩ :=
              seriesTschirnhaus_unitDisc (w.valuation L) (by omega) hwd hc₁_mon hc₁_val
                hc₁_ne hc₁_lt hc₁_unit hc₁_root
            let c_t := seriesTschirnhaus d c₁
            let y_t : ℕ → L := fun n => y₁ n + (d : L)⁻¹ * c₁ (d - 1) n
            have hct_lt_one : ∀ j < d, w.valuation L (c_t j 0) < 1 := by
              let α : L := -(d : L)⁻¹ * c₁ (d - 1) 0
              have hα_lt : w.valuation L α < 1 := by
                simp only [α, map_mul, Valuation.map_neg, map_inv₀, hwd, inv_one, one_mul]
                exact hc₁_lt_one (d - 1) (by omega)
              have hshift0 : Polynomial.C (-(d : L)⁻¹) * seqTrunc (c₁ (d - 1)) 1 = Polynomial.C α := by
                ext k
                rw [Polynomial.coeff_C_mul, seqTrunc_coeff, Polynomial.coeff_C]
                split_ifs with hk1 hk2
                · subst hk2; rfl
                · omega
                · omega
                · simp
              have hct_coeff : ∀ j < d, c_t j 0 = (linProd (S.map (fun a => a - α))).coeff j := by
                intro j hj
                rw [← hcomp_linProd S α, ← hc₁_G0]
                change (((bivTrunc c₁ 1 d).comp (Polynomial.X +
                  Polynomial.C (Polynomial.C (-(d : L)⁻¹) * seqTrunc (c₁ (d - 1)) 1))).coeff j).coeff 0 = _
                rw [hshift0]
                have hmap : ((bivTrunc c₁ 1 d).comp (Polynomial.X + Polynomial.C (Polynomial.C α))).map
                    (Polynomial.evalRingHom 0) =
                    ((bivTrunc c₁ 1 d).map (Polynomial.evalRingHom 0)).comp (Polynomial.X + Polynomial.C α) := by
                  rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
                  congr 3
                  exact Polynomial.eval_C
                have h0 := congrArg (fun p : Polynomial L => p.coeff j) hmap
                rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero] at h0
                exact h0
              intro j hj
              rw [hct_coeff j hj]
              refine linProd_coeff_lt_one_of_lt (w.valuation L) _ (fun a ha => ?_) j ?_
              · obtain ⟨b, hbS, rfl⟩ := Multiset.mem_map.mp ha
                exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hS_lt b hbS) hα_lt)
              · rw [Multiset.card_map, hS_card]; exact hj
            -- Bound `y_t` (using either `hN` directly or `series_maximal_ideal_scale_descent`).
            have hbound_yt : ∃ B_t : WithZero (Multiplicative ℤ),
                ∀ n : ℕ, w.valuation L (y_t n) *
                  (w.valuation L ((d.factorial : L) ^ (C * (d + ν + 1) ^ e))) ^ n ≤ B_t := by
              by_cases hall_lt : ∀ j < d, ∀ k, w.valuation L (c_t j k) < 1
              · -- One-shot maximal-ideal scaling descent.
                obtain ⟨L', _, _, _, w', ϖ, hw'w, hϖ_ne, hw'ϖ_lt, hcsc_mon, hcsc_val,
                    hunit_ex, hΔsc_ne, hΔsc_lt, hΔsc_unit, hroot_sc⟩ :=
                  series_maximal_ideal_scale_descent w (by omega) hct_mon
                    hall_lt hct_ne hct_lt hct_unit hct_root
                let c_sc := seriesScaleY ϖ d (seriesMap (algebraMap L L') c_t)
                let y_sc : ℕ → L' := fun n => ϖ⁻¹ * algebraMap L L' (y_t n)
                have hcsc_tr : ∀ k, c_sc (d - 1) k = 0 := by
                  intro k
                  simp only [c_sc, c_t, seriesScaleY, seriesMap, hct_tr k, map_zero, mul_zero, ite_self]
                have hbound_ysc : ∃ B_sc : WithZero (Multiplicative ℤ),
                    ∀ n : ℕ, w'.valuation L' (y_sc n) *
                      (w'.valuation L' ((d.factorial : L') ^ (C * (d + ν + 1) ^ e))) ^ n ≤ B_sc := by
                  by_cases hconst_lt : ∀ j < d, w'.valuation L' (c_sc j 0) < 1
                  · obtain ⟨B₀, hB₀⟩ := hN L' w' d ν c_sc y_sc hd3 hcsc_mon hcsc_val
                      hconst_lt hunit_ex (fun _ => hcsc_tr) hΔsc_ne hΔsc_lt hΔsc_unit hroot_sc
                    exact hupgrade L' w' d ν y_sc B₀ hB₀
                  · push Not at hconst_lt
                    obtain ⟨j₀, hj₀, hj₀_ge⟩ := hconst_lt
                    have hunit0 : ∃ j < d, w'.valuation L' (c_sc j 0) = 1 :=
                      ⟨j₀, hj₀, le_antisymm (hcsc_val j₀ 0) hj₀_ge⟩
                    have hw'd : w'.valuation L' (d : L') = 1 := by
                      have hcast : (d : L') = algebraMap L L' (d : L) := (map_natCast (algebraMap L L') d).symm
                      rw [hcast]
                      exact (val_eq_one_iff_of_prime_over w w' hw'w (d : L)).mpr hwd
                    have htr0 : w'.valuation L' (c_sc (d - 1) 0) < 1 := by
                      rw [hcsc_tr 0, map_zero]; exact zero_lt_one
                    obtain ⟨L'', _, _, _, w'', d₁, ν₁, c₁', hw''w', hd₁_pos, hd₁_lt, hν₁_le,
                        hc₁'_mon, hc₁'_val, hΔ₁'_ne, hΔ₁'_lt, hΔ₁'_unit, hroot₁'⟩ :=
                      tame_split_of_unit_const_coeff w' (by omega) hw'd hcsc_mon hcsc_val
                        htr0 hunit0 hΔsc_ne hΔsc_lt hΔsc_unit hroot_sc
                    obtain ⟨B'', hB''⟩ := ih d₁ hd₁_lt L'' w'' ν₁ c₁'
                      (fun n => algebraMap L' L'' (y_sc n)) hd₁_pos hc₁'_mon hc₁'_val
                      hΔ₁'_ne hΔ₁'_lt hΔ₁'_unit hroot₁'
                    have hB''_mono := hmono L'' w'' d₁ d ν₁ ν
                      (fun n => algebraMap L' L'' (y_sc n)) B'' (by omega) hν₁_le hB''
                    refine pullback_series_radius_bound w' w'' hw''w' (B_L := B'') ?_
                    intro n
                    have hcast : algebraMap L' L'' ((d.factorial : L') ^ (C * (d + ν + 1) ^ e)) =
                        (d.factorial : L'') ^ (C * (d + ν + 1) ^ e) := by simp
                    rw [hcast]
                    exact hB''_mono n
                obtain ⟨B_sc, hB_sc⟩ := hbound_ysc
                refine pullback_series_radius_bound w w' hw'w (B_L := B_sc) ?_
                intro n
                have hcast : algebraMap L L' ((d.factorial : L) ^ (C * (d + ν + 1) ^ e)) =
                    (d.factorial : L') ^ (C * (d + ν + 1) ^ e) := by rw [map_pow, map_natCast]
                rw [hcast]
                have hle_sc : w'.valuation L' (algebraMap L L' (y_t n)) ≤ w'.valuation L' (y_sc n) := by
                  have hrew : algebraMap L L' (y_t n) = ϖ * y_sc n := by
                    simp only [y_sc]
                    rw [← mul_assoc, mul_inv_cancel₀ hϖ_ne, one_mul]
                  rw [hrew, map_mul]
                  calc w'.valuation L' ϖ * w'.valuation L' (y_sc n)
                      ≤ 1 * w'.valuation L' (y_sc n) :=
                        mul_le_mul_of_nonneg_right (le_of_lt hw'ϖ_lt) zero_le
                    _ = w'.valuation L' (y_sc n) := one_mul _
                exact le_trans (mul_le_mul_of_nonneg_right hle_sc zero_le) (hB_sc n)
              · push Not at hall_lt
                obtain ⟨j₀, hj₀, k₀, hge⟩ := hall_lt
                have hunit_ex : ∃ j < d, ∃ k, w.valuation L (c_t j k) = 1 :=
                  ⟨j₀, hj₀, k₀, le_antisymm (hct_val j₀ k₀) hge⟩
                obtain ⟨B₀, hB₀⟩ := hN L w d ν c_t y_t hd3 hct_mon hct_val
                  hct_lt_one hunit_ex (fun _ => hct_tr) hct_ne hct_lt hct_unit hct_root
                exact hupgrade L w d ν y_t B₀ hB₀
            obtain ⟨B_t, hB_t⟩ := hbound_yt
            refine ⟨max B_t 1, fun n => ?_⟩
            have hrew : y₁ n = y_t n - (d : L)⁻¹ * c₁ (d - 1) n := by simp [y_t]
            rw [hrew]
            have hsub := Valuation.map_sub (w.valuation L) (y_t n) ((d : L)⁻¹ * c₁ (d - 1) n)
            have hrad_le1 : (w.valuation L ((d.factorial : L) ^ (C * (d + ν + 1) ^ e))) ^ n ≤ 1 := by
              rw [map_pow]
              exact pow_le_one' (pow_le_one' (val_natCast_le_one (w.valuation L) d.factorial) _) n
            have hterm2 : w.valuation L ((d : L)⁻¹ * c₁ (d - 1) n) ≤ 1 := by
              rw [map_mul, map_inv₀, hwd, inv_one, one_mul]
              exact hc₁_val (d - 1) n
            refine le_trans (mul_le_mul_of_nonneg_right hsub zero_le) ?_
            rcases max_cases (w.valuation L (y_t n)) (w.valuation L ((d : L)⁻¹ * c₁ (d - 1) n)) with ⟨hmax, _⟩ | ⟨hmax, _⟩
            · rw [hmax]
              exact le_trans (hB_t n) (le_max_left B_t 1)
            · rw [hmax]
              refine le_trans ?_ (le_max_right B_t 1)
              calc w.valuation L ((d : L)⁻¹ * c₁ (d - 1) n) *
                    (w.valuation L ((d.factorial : L) ^ (C * (d + ν + 1) ^ e))) ^ n
                  ≤ 1 * 1 := mul_le_mul' hterm2 hrad_le1
                _ = 1 := mul_one 1
          · -- Wild subcase (`w (d : L) ≠ 1`): no Tschirnhaus needed.
            by_cases hall_lt : ∀ j < d, ∀ k, w.valuation L (c₁ j k) < 1
            · obtain ⟨L', _, _, _, w', ϖ, hw'w, hϖ_ne, hw'ϖ_lt, hcsc_mon, hcsc_val,
                  hunit_ex, hΔsc_ne, hΔsc_lt, hΔsc_unit, hroot_sc⟩ :=
                series_maximal_ideal_scale_descent w (by omega) hc₁_mon hall_lt
                  hc₁_ne hc₁_lt hc₁_unit hc₁_root
              let c_sc := seriesScaleY ϖ d (seriesMap (algebraMap L L') c₁)
              let y_sc : ℕ → L' := fun n => ϖ⁻¹ * algebraMap L L' (y₁ n)
              have hysc0 : y_sc 0 = 0 := by simp [y_sc, y₁]
              have hbound_ysc : ∃ B_sc : WithZero (Multiplicative ℤ),
                  ∀ n : ℕ, w'.valuation L' (y_sc n) *
                    (w'.valuation L' ((d.factorial : L') ^ (C * (d + ν + 1) ^ e))) ^ n ≤ B_sc := by
                by_cases hconst_lt : ∀ j < d, w'.valuation L' (c_sc j 0) < 1
                · have hw'd_ne : w'.valuation L' (d : L') ≠ 1 := by
                    intro h1
                    have hcast : (d : L') = algebraMap L L' (d : L) := (map_natCast (algebraMap L L') d).symm
                    rw [hcast] at h1
                    exact hwd ((val_eq_one_iff_of_prime_over w w' hw'w (d : L)).mp h1)
                  obtain ⟨B₀, hB₀⟩ := hN L' w' d ν c_sc y_sc hd3 hcsc_mon hcsc_val
                    hconst_lt hunit_ex (fun h => False.elim (hw'd_ne h))
                    hΔsc_ne hΔsc_lt hΔsc_unit hroot_sc
                  exact hupgrade L' w' d ν y_sc B₀ hB₀
                · push Not at hconst_lt
                  obtain ⟨j₀, hj₀, hj₀_ge⟩ := hconst_lt
                  have hunit0 : ∃ j < d, w'.valuation L' (c_sc j 0) = 1 :=
                    ⟨j₀, hj₀, le_antisymm (hcsc_val j₀ 0) hj₀_ge⟩
                  obtain ⟨L'', _, _, _, w'', d₁, ν₁, c₁', hw''w', hd₁_pos, hd₁_lt, hν₁_le,
                      hc₁'_mon, hc₁'_val, hΔ₁'_ne, hΔ₁'_lt, hΔ₁'_unit, hroot₁'⟩ :=
                    split_of_zero_root_and_unit_const_coeff w' (by omega) hcsc_mon hcsc_val
                      hysc0 hunit0 hΔsc_ne hΔsc_lt hΔsc_unit hroot_sc
                  obtain ⟨B'', hB''⟩ := ih d₁ hd₁_lt L'' w'' ν₁ c₁'
                    (fun n => algebraMap L' L'' (y_sc n)) hd₁_pos hc₁'_mon hc₁'_val
                    hΔ₁'_ne hΔ₁'_lt hΔ₁'_unit hroot₁'
                  have hB''_mono := hmono L'' w'' d₁ d ν₁ ν
                    (fun n => algebraMap L' L'' (y_sc n)) B'' (by omega) hν₁_le hB''
                  refine pullback_series_radius_bound w' w'' hw''w' (B_L := B'') ?_
                  intro n
                  have hcast : algebraMap L' L'' ((d.factorial : L') ^ (C * (d + ν + 1) ^ e)) =
                      (d.factorial : L'') ^ (C * (d + ν + 1) ^ e) := by simp
                  rw [hcast]
                  exact hB''_mono n
              obtain ⟨B_sc, hB_sc⟩ := hbound_ysc
              refine pullback_series_radius_bound w w' hw'w (B_L := B_sc) ?_
              intro n
              have hcast : algebraMap L L' ((d.factorial : L) ^ (C * (d + ν + 1) ^ e)) =
                  (d.factorial : L') ^ (C * (d + ν + 1) ^ e) := by rw [map_pow, map_natCast]
              rw [hcast]
              have hle_sc : w'.valuation L' (algebraMap L L' (y₁ n)) ≤ w'.valuation L' (y_sc n) := by
                have hrew : algebraMap L L' (y₁ n) = ϖ * y_sc n := by
                  simp only [y_sc]
                  rw [← mul_assoc, mul_inv_cancel₀ hϖ_ne, one_mul]
                rw [hrew, map_mul]
                calc w'.valuation L' ϖ * w'.valuation L' (y_sc n)
                    ≤ 1 * w'.valuation L' (y_sc n) :=
                      mul_le_mul_of_nonneg_right (le_of_lt hw'ϖ_lt) zero_le
                  _ = w'.valuation L' (y_sc n) := one_mul _
              exact le_trans (mul_le_mul_of_nonneg_right hle_sc zero_le) (hB_sc n)
            · push Not at hall_lt
              obtain ⟨j₀, hj₀, k₀, hge⟩ := hall_lt
              have hunit_ex : ∃ j < d, ∃ k, w.valuation L (c₁ j k) = 1 :=
                ⟨j₀, hj₀, k₀, le_antisymm (hc₁_val j₀ k₀) hge⟩
              obtain ⟨B₀, hB₀⟩ := hN L w d ν c₁ y₁ hd3 hc₁_mon hc₁_val
                hc₁_lt_one hunit_ex (fun h => False.elim (hwd h))
                hc₁_ne hc₁_lt hc₁_unit hc₁_root
              exact hupgrade L w d ν y₁ B₀ hB₀
        obtain ⟨B₁, hB₁⟩ := hbound_y1
        refine ⟨max B₁ 1, fun n => ?_⟩
        cases n with
        | zero =>
          rw [pow_zero, mul_one]
          exact le_trans (hR_int (yL 0) hy0_mem) (le_max_right B₁ 1)
        | succ n =>
          have hy_eq : yL (n + 1) = y₁ (n + 1) := by simp [y₁]
          rw [hy_eq]
          exact le_trans (hB₁ (n + 1)) (le_max_left B₁ 1)
      · -- Multiple clusters (`J ≠ 0`): Hensel split to degree `I.card < d` and apply IH.
        have hJ_pos : 1 ≤ J.card := by
          have : 0 < J.card := Multiset.card_pos.mpr hJ0
          omega
        have hcard_sum : I.card + J.card = d := by
          rw [← Multiset.card_add, ← hR_add, hR_card]
        let F₀ : Polynomial L := linProd I
        let H₀ : Polynomial L := linProd J
        have hsplit : (bivTrunc cL 1 (I.card + J.card)).map (Polynomial.evalRingHom 0) = F₀ * H₀ := by
          rw [hcard_sum]
          change G₀L = F₀ * H₀
          rw [hG₀L_prod, hR_add, linProd_add]
        have hF₀v : ∀ j, w.valuation L (F₀.coeff j) ≤ 1 :=
          linProd_val_le_one (w.valuation L) fun a ha => hR_int a (Multiset.mem_filter.mp ha).1
        have hH₀v : ∀ j, w.valuation L (H₀.coeff j) ≤ 1 :=
          linProd_val_le_one (w.valuation L) fun b hb => hR_int b (Multiset.mem_filter.mp hb).1
        have hres : w.valuation L (F₀.resultant H₀ I.card J.card) = 1 :=
          val_resultant_prod_linear_eq_one (w.valuation L) hI_lt hJ_eq1
        have hF₀_y0 : F₀.eval (yL 0) = 0 := by
          rw [linProd_eval]
          exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨yL 0, hy0_I, sub_self _⟩)
        have hcL_mon' : IsMonicSeries cL (I.card + J.card) := by rwa [hcard_sum]
        have hrootL' : ∀ M, (Polynomial.X : Polynomial L) ^ M ∣
            (bivTrunc cL M (I.card + J.card)).eval (seqTrunc yL M) := by rwa [hcard_sum]
        have hΔL_ne' : seriesDiscCoeff cL (I.card + J.card) ν ≠ 0 := by rwa [hcard_sum]
        have hΔL_lt' : ∀ k < ν, seriesDiscCoeff cL (I.card + J.card) k = 0 := by rwa [hcard_sum]
        have hΔL_unit' : ∀ k, w.valuation L (seriesDiscCoeff cL (I.card + J.card) k) ≤
            w.valuation L (seriesDiscCoeff cL (I.card + J.card) ν) := by rwa [hcard_sum]
        obtain ⟨cF, _, ν_F, hνF_le, hcF_mon, hcF_val, _, hcF_root, hF_ne, hF_lt, hF_unit⟩ :=
          hensel_lift_series (w.valuation L) hI_pos hJ_pos hcL_mon' hcL_val
            (linProd_monic I) (linProd_monic J) (linProd_natDegree I) (linProd_natDegree J)
            hF₀v hH₀v hsplit hres hrootL' hF₀_y0 hΔL_ne' hΔL_lt' hΔL_unit'
        obtain ⟨B_F, hB_F⟩ := ih I.card (by omega) L w ν_F cF yL hI_pos hcF_mon hcF_val
          hF_ne hF_lt hF_unit hcF_root
        exact ⟨B_F, hmono L w I.card d ν_F ν yL B_F (by omega) hνF_le hB_F⟩
    obtain ⟨B_L, hB_L⟩ := hbound_L
    refine pullback_series_radius_bound v w hwv (B_L := B_L) ?_
    intro n
    have hcast : algebraMap K L ((d.factorial : K) ^ (C * (d + ν + 1) ^ e)) =
        (d.factorial : L) ^ (C * (d + ν + 1) ^ e) := by simp
    rw [hcast]
    exact hB_L n

end NormalizedSingleClusterReduction

end Smale5
