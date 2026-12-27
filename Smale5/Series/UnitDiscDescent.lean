import Smale5.Local.PowerSeriesGaussLemma
import Smale5.Local.LocalValuationExtension
import Smale5.Local.TschirnhausBlowupDescent

/-! # Hensel descent for a unit discriminant

Factorization over the power series ring and translation of the root reduce the
unit-discriminant estimate to a single residue cluster.
-/

namespace Smale5

open Polynomial IsDedekindDomain NumberField

/-! ### 1. Bivariate Formal Power Series Truncation and Discriminant Sequence -/

section SeriesBasics

variable {R : Type*} [CommRing R]

/-- Truncate a formal power series polynomial `c : ℕ → ℕ → R` (where `c j k` is the
coefficient of `T^k Y^j`) to a polynomial in `R[T][Y]` of `Y`-degree `≤ d` and `T`-degree `< M`. -/
noncomputable def bivTrunc (c : ℕ → ℕ → R) (M d : ℕ) : Polynomial (Polynomial R) :=
  ∑ j ∈ Finset.range (d + 1), Polynomial.monomial j (seqTrunc (c j) M)

/-- A coefficient family `c : ℕ → ℕ → R` is monic of `Y`-degree `d` if `c d 0 = 1`,
`c d k = 0` for `k ≥ 1`, and `c j k = 0` for `j > d`. -/
def IsMonicSeries (c : ℕ → ℕ → R) (d : ℕ) : Prop :=
  (∀ k, c d k = if k = 0 then 1 else 0) ∧ (∀ j > d, ∀ k, c j k = 0)

/-- Coefficientwise conversion of a polynomial `G ∈ R[T][Y]` into a series `ℕ → ℕ → R`. -/
noncomputable def polyToSeries (G : Polynomial (Polynomial R)) : ℕ → ℕ → R :=
  fun j k => (G.coeff j).coeff k

lemma bivTrunc_coeff (c : ℕ → ℕ → R) (M d j : ℕ) :
    (bivTrunc c M d).coeff j = if j ≤ d then seqTrunc (c j) M else 0 := by
  simp only [bivTrunc, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hj : j ≤ d
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  · rw [ite_eq_right hj, Finset.sum_eq_zero]
    intro i hi
    have hi_lt : i < d + 1 := Finset.mem_range.mp hi
    simp [show i ≠ j by omega]

lemma bivTrunc_coeff_coeff (c : ℕ → ℕ → R) (M d j k : ℕ) :
    ((bivTrunc c M d).coeff j).coeff k = if j ≤ d ∧ k < M then c j k else 0 := by
  rw [bivTrunc_coeff]
  by_cases hj : j ≤ d
  · rw [ite_eq_left hj, seqTrunc_coeff]
    by_cases hk : k < M
    · rw [ite_eq_left hk, ite_eq_left ⟨hj, hk⟩]
    · rw [ite_eq_right hk, ite_eq_right (fun h => hk h.2)]
  · rw [ite_eq_right hj, Polynomial.coeff_zero, ite_eq_right (fun h => hj h.1)]

lemma bivTrunc_natDegree_le (c : ℕ → ℕ → R) (M d : ℕ) :
    (bivTrunc c M d).natDegree ≤ d := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
  rw [bivTrunc_coeff, ite_eq_right (by omega)]

lemma bivTrunc_coeff_top {c : ℕ → ℕ → R} {d M : ℕ} (hmon : IsMonicSeries c d) (hM : 1 ≤ M) :
    (bivTrunc c M d).coeff d = 1 := by
  rw [bivTrunc_coeff, ite_eq_left (le_refl d)]
  ext k
  rw [seqTrunc_coeff, Polynomial.coeff_one]
  by_cases hk : k < M
  · rw [ite_eq_left hk, hmon.1 k]
  · rw [ite_eq_right hk, ite_eq_right (by omega : k ≠ 0)]

lemma bivTrunc_natDegree [Nontrivial R] {c : ℕ → ℕ → R} {d M : ℕ}
    (hmon : IsMonicSeries c d) (hM : 1 ≤ M) :
    (bivTrunc c M d).natDegree = d := by
  refine le_antisymm (bivTrunc_natDegree_le c M d) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [bivTrunc_coeff_top hmon hM]
  exact one_ne_zero

lemma bivTrunc_monic [Nontrivial R] {c : ℕ → ℕ → R} {d M : ℕ}
    (hmon : IsMonicSeries c d) (hM : 1 ≤ M) :
    (bivTrunc c M d).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, bivTrunc_natDegree hmon hM,
    bivTrunc_coeff_top hmon hM]

lemma bivTrunc_sub_dvd_of_le (c : ℕ → ℕ → R) {d M₁ M₂ : ℕ} (h : M₁ ≤ M₂) (j : ℕ) :
    (Polynomial.X : Polynomial R) ^ M₁ ∣ (bivTrunc c M₂ d).coeff j - (bivTrunc c M₁ d).coeff j := by
  rw [Polynomial.X_pow_dvd_iff]
  intro k hk
  rw [Polynomial.coeff_sub, bivTrunc_coeff_coeff, bivTrunc_coeff_coeff]
  by_cases hj : j ≤ d
  · rw [ite_eq_left ⟨hj, by omega⟩, ite_eq_left ⟨hj, hk⟩, sub_self]
  · rw [ite_eq_right (fun h' => hj h'.1), ite_eq_right (fun h' => hj h'.1), sub_self]

lemma bivTrunc_eval_zero (c : ℕ → ℕ → R) {d M : ℕ} (hM : 1 ≤ M) :
    (bivTrunc c M d).map (Polynomial.evalRingHom 0) =
      ∑ j ∈ Finset.range (d + 1), Polynomial.monomial j (c j 0) := by
  ext j
  rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
  change ((bivTrunc c M d).coeff j).eval 0 = _
  rw [← Polynomial.coeff_zero_eq_eval_zero, bivTrunc_coeff_coeff]
  by_cases hj : j ≤ d
  · rw [ite_eq_left ⟨hj, by omega⟩, Finset.sum_eq_single j]
    · simp
    · intro i _ hi; rw [Polynomial.coeff_monomial, ite_eq_right hi]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  · rw [ite_eq_right (fun h' => hj h'.1), Finset.sum_eq_zero]
    intro i hi
    have hi_lt : i < d + 1 := Finset.mem_range.mp hi
    rw [Polynomial.coeff_monomial, ite_eq_right (by omega : i ≠ j)]

lemma bivTrunc_val_le_one {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {c : ℕ → ℕ → K} (hc : ∀ j k, v (c j k) ≤ 1) (M d : ℕ) :
    ∀ j k, v (((bivTrunc c M d).coeff j).coeff k) ≤ 1 := by
  intro j k
  rw [bivTrunc_coeff_coeff]
  split_ifs
  · exact hc j k
  · simp

/-- Stable `T^k`-coefficient of the `Y`-discriminant of a monic formal power series `c` of degree `d`. -/
noncomputable def seriesDiscCoeff (c : ℕ → ℕ → R) (d k : ℕ) : R :=
  let G := bivTrunc c (k + 1) d
  (G.resultant G.derivative d (d - 1)).coeff k

lemma seriesDiscCoeff_eq_trunc {K : Type*} [Field K] (c : ℕ → ℕ → K) {d M k : ℕ} (hM : k < M) :
    ((bivTrunc c M d).resultant (bivTrunc c M d).derivative d (d - 1)).coeff k =
      seriesDiscCoeff c d k := by
  unfold seriesDiscCoeff
  dsimp only
  have hdvd := resultant_congr_mod_X_pow (m := d) (n := d - 1) (M := k + 1)
    (fun j => bivTrunc_sub_dvd_of_le c (d := d) (by omega : k + 1 ≤ M) j)
  have h0 := (Polynomial.X_pow_dvd_iff.mp hdvd) k (Nat.lt_succ_self k)
  rw [Polynomial.coeff_sub] at h0
  exact sub_eq_zero.mp h0

lemma val_seriesDiscCoeff_le_one {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) {c : ℕ → ℕ → K}
    (hc : ∀ j k, v (c j k) ≤ 1) (d k : ℕ) :
    v (seriesDiscCoeff c d k) ≤ 1 := by
  unfold seriesDiscCoeff
  have hG := bivTrunc_val_le_one v hc (k + 1) d
  exact val_resultant_le_one v hG (val_deriv_biv_le_one v hG) k

lemma isMonicSeries_polyToSeries {G : Polynomial (Polynomial R)} {d : ℕ}
    (hmon : G.Monic) (hdeg : G.natDegree = d) :
    IsMonicSeries (polyToSeries G) d := by
  refine ⟨fun k => ?_, fun j hj k => ?_⟩
  · unfold polyToSeries
    have htop : G.coeff d = 1 := by rw [← hdeg, ← Polynomial.leadingCoeff, hmon.leadingCoeff]
    rw [htop, Polynomial.coeff_one]
  · unfold polyToSeries
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < j), Polynomial.coeff_zero]

lemma polyToSeries_trunc_sub_dvd (G : Polynomial (Polynomial R)) {d : ℕ}
    (hdeg : G.natDegree = d) (M j : ℕ) :
    (Polynomial.X : Polynomial R) ^ M ∣ G.coeff j - (bivTrunc (polyToSeries G) M d).coeff j := by
  rw [Polynomial.X_pow_dvd_iff]
  intro k hk
  rw [Polynomial.coeff_sub, bivTrunc_coeff_coeff]
  by_cases hj : j ≤ d
  · rw [ite_eq_left ⟨hj, hk⟩, polyToSeries, sub_self]
  · rw [ite_eq_right (fun h' => hj h'.1),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < j),
      Polynomial.coeff_zero, sub_self]

lemma seriesDiscCoeff_polyToSeries {K : Type*} [Field K] {G : Polynomial (Polynomial K)} {d : ℕ}
    (hdeg : G.natDegree = d) (k : ℕ) :
    seriesDiscCoeff (polyToSeries G) d k = (G.resultant G.derivative d (d - 1)).coeff k := by
  unfold seriesDiscCoeff
  have hdvd := resultant_congr_mod_X_pow (m := d) (n := d - 1) (M := k + 1)
    (fun j => polyToSeries_trunc_sub_dvd G hdeg (k + 1) j)
  have h0 := (Polynomial.X_pow_dvd_iff.mp hdvd) k (Nat.lt_succ_self k)
  rw [Polynomial.coeff_sub] at h0
  exact (sub_eq_zero.mp h0).symm

lemma polyToSeries_root_iff {G : Polynomial (Polynomial R)} {d : ℕ}
    (hdeg : G.natDegree = d) {y : ℕ → R} (M : ℕ) :
    ((Polynomial.X : Polynomial R) ^ M ∣ G.eval (seqTrunc y M)) ↔
      ((Polynomial.X : Polynomial R) ^ M ∣ (bivTrunc (polyToSeries G) M d).eval (seqTrunc y M)) := by
  have hdiff : (Polynomial.X : Polynomial R) ^ M ∣
      G.eval (seqTrunc y M) - (bivTrunc (polyToSeries G) M d).eval (seqTrunc y M) := by
    rw [← Polynomial.eval_sub, Polynomial.eval_eq_sum_range]
    refine Finset.dvd_sum fun j _ => ?_
    rw [Polynomial.coeff_sub]
    exact dvd_mul_of_dvd_left (polyToSeries_trunc_sub_dvd G hdeg M j) _
  constructor
  · intro h
    have hid : (bivTrunc (polyToSeries G) M d).eval (seqTrunc y M) =
        G.eval (seqTrunc y M) - (G.eval (seqTrunc y M) - (bivTrunc (polyToSeries G) M d).eval (seqTrunc y M)) := by ring
    rw [hid]
    exact dvd_sub h hdiff
  · intro h
    have hid : G.eval (seqTrunc y M) =
        (bivTrunc (polyToSeries G) M d).eval (seqTrunc y M) +
          (G.eval (seqTrunc y M) - (bivTrunc (polyToSeries G) M d).eval (seqTrunc y M)) := by ring
    rw [hid]
    exact dvd_add h hdiff

end SeriesBasics

/-! ### 2. Infinite Hensel Lift of Monic Power Series and Unit-Discriminant Preservation -/

section SeriesHenselLift

variable {K : Type*} [Field K]

private lemma map_resultant_hom' {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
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

/-- **Infinite `O_v`-Integral Hensel Factorization of Power Series**:
Given a monic `v`-integral series `c` of degree `m + n` (`1 ≤ m`, `1 ≤ n`) whose `T = 0`
specialization factors as `F₀ * H₀` with `v (F₀.resultant H₀ m n) = 1`, there exist monic
`v`-integral series `cF, cH` of degrees `m, n` lifting `F₀, H₀` such that:
1. For every `M`, `bivTrunc c M (m + n) ≡ bivTrunc cF M m * bivTrunc cH M n (mod X^M)`,
2. Any formal root `y` of `c` with `F₀.eval (y 0) = 0` is a formal root of `cF`,
3. If `seriesDiscCoeff c (m + n)` satisfies the unit-discriminant condition at `ν`, then
   `seriesDiscCoeff cF m` satisfies the unit-discriminant condition at some `ν_F ≤ ν`. -/
theorem hensel_lift_series
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {c : ℕ → ℕ → K} {F₀ H₀ : Polynomial K} {y : ℕ → K} {m n ν : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hc_mon : IsMonicSeries c (m + n))
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hF₀m : F₀.Monic) (hH₀m : H₀.Monic)
    (hF₀d : F₀.natDegree = m) (hH₀d : H₀.natDegree = n)
    (hF₀v : ∀ j, v (F₀.coeff j) ≤ 1) (hH₀v : ∀ j, v (H₀.coeff j) ≤ 1)
    (hsplit : (bivTrunc c 1 (m + n)).map (Polynomial.evalRingHom 0) = F₀ * H₀)
    (hres : v (F₀.resultant H₀ m n) = 1)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M (m + n)).eval (seqTrunc y M))
    (hF₀_y0 : F₀.eval (y 0) = 0)
    (hΔ_ne : seriesDiscCoeff c (m + n) ν ≠ 0)
    (hΔ_lt : ∀ k < ν, seriesDiscCoeff c (m + n) k = 0)
    (hΔ_unit : ∀ k, v (seriesDiscCoeff c (m + n) k) ≤ v (seriesDiscCoeff c (m + n) ν)) :
    ∃ (cF _cH : ℕ → ℕ → K) (ν_F : ℕ),
      ν_F ≤ ν ∧
      IsMonicSeries cF m ∧
      (∀ j k, v (cF j k) ≤ 1) ∧
      (∀ j, cF j 0 = F₀.coeff j) ∧
      (∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc cF M m).eval (seqTrunc y M)) ∧
      seriesDiscCoeff cF m ν_F ≠ 0 ∧
      (∀ k < ν_F, seriesDiscCoeff cF m k = 0) ∧
      (∀ k, v (seriesDiscCoeff cF m k) ≤ v (seriesDiscCoeff cF m ν_F)) := by
  classical
  -- Step 1: For each `M ≥ 1`, choose a mod-`X^M` Hensel lift `(F_M, H_M)` of `bivTrunc c M (m + n)`.
  have hex : ∀ M : ℕ, 1 ≤ M →
      ∃ F H : Polynomial (Polynomial K),
        F.Monic ∧ F.natDegree = m ∧ H.Monic ∧ H.natDegree = n ∧
        (∀ j k, v ((F.coeff j).coeff k) ≤ 1) ∧
        (∀ j k, v ((H.coeff j).coeff k) ≤ 1) ∧
        F.map (Polynomial.evalRingHom 0) = F₀ ∧
        H.map (Polynomial.evalRingHom 0) = H₀ ∧
        (∀ j, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M (m + n)).coeff j - (F * H).coeff j) := by
    intro M hM
    have hsplitM : (bivTrunc c M (m + n)).map (Polynomial.evalRingHom 0) = F₀ * H₀ := by
      rw [bivTrunc_eval_zero c hM, ← bivTrunc_eval_zero c (le_refl 1), hsplit]
    exact hensel_lift_mod_X_pow v hm hn
      (bivTrunc_monic hc_mon hM) (bivTrunc_natDegree hc_mon hM)
      (bivTrunc_val_le_one v hc_val M (m + n))
      hF₀m hH₀m hF₀d hH₀d hF₀v hH₀v hsplitM hres M hM
  let Fseq : ℕ → Polynomial (Polynomial K) := fun M => (hex (M + 1) (by omega)).choose
  let Hseq : ℕ → Polynomial (Polynomial K) := fun M => (hex (M + 1) (by omega)).choose_spec.choose
  have hspec : ∀ M : ℕ,
      (Fseq M).Monic ∧ (Fseq M).natDegree = m ∧
      (Hseq M).Monic ∧ (Hseq M).natDegree = n ∧
      (∀ j k, v (((Fseq M).coeff j).coeff k) ≤ 1) ∧
      (∀ j k, v (((Hseq M).coeff j).coeff k) ≤ 1) ∧
      (Fseq M).map (Polynomial.evalRingHom 0) = F₀ ∧
      (Hseq M).map (Polynomial.evalRingHom 0) = H₀ ∧
      (∀ j, (Polynomial.X : Polynomial K) ^ (M + 1) ∣
        (bivTrunc c (M + 1) (m + n)).coeff j - (Fseq M * Hseq M).coeff j) :=
    fun M => (hex (M + 1) (by omega)).choose_spec.choose_spec
  -- Step 2: By `hensel_lift_unique_mod_X_pow`, `(Fseq M, Hseq M)` stabilizes mod `X^(M₁ + 1)` for `M₁ ≤ M₂`.
  have hstab : ∀ M₁ M₂ : ℕ, M₁ ≤ M₂ →
      (∀ j, (Polynomial.X : Polynomial K) ^ (M₁ + 1) ∣ (Fseq M₂).coeff j - (Fseq M₁).coeff j) ∧
      (∀ j, (Polynomial.X : Polynomial K) ^ (M₁ + 1) ∣ (Hseq M₂).coeff j - (Hseq M₁).coeff j) := by
    intro M₁ M₂ hle
    have hs1 := hspec M₁
    have hs2 := hspec M₂
    have hprod_congr : ∀ j, (Polynomial.X : Polynomial K) ^ (M₁ + 1) ∣
        (Fseq M₂ * Hseq M₂).coeff j - (Fseq M₁ * Hseq M₁).coeff j := by
      intro j
      have h1 := hs1.2.2.2.2.2.2.2.2 j
      have h2 := dvd_trans (pow_dvd_pow Polynomial.X (by omega : M₁ + 1 ≤ M₂ + 1))
        (hs2.2.2.2.2.2.2.2.2 j)
      have h3 := bivTrunc_sub_dvd_of_le c (d := m + n) (by omega : M₁ + 1 ≤ M₂ + 1) j
      have hid : (Fseq M₂ * Hseq M₂).coeff j - (Fseq M₁ * Hseq M₁).coeff j =
          ((bivTrunc c (M₁ + 1) (m + n)).coeff j - (Fseq M₁ * Hseq M₁).coeff j) +
            ((bivTrunc c (M₂ + 1) (m + n)).coeff j - (bivTrunc c (M₁ + 1) (m + n)).coeff j) -
            ((bivTrunc c (M₂ + 1) (m + n)).coeff j - (Fseq M₂ * Hseq M₂).coeff j) := by ring
      rw [hid]
      exact dvd_sub (dvd_add h1 h3) h2
    exact hensel_lift_unique_mod_X_pow v hm hn hF₀d hH₀d hF₀v hH₀v hres
      hs2.1 hs2.2.1 hs2.2.2.2.2.2.2.1 hs2.2.2.1 hs2.2.2.2.1
      hs1.1 hs1.2.1 hs1.2.2.1 hs1.2.2.2.1 hs1.2.2.2.2.2.2.2.1 hprod_congr
  -- Step 3: Define the limit power series `cF, cH`.
  let cF : ℕ → ℕ → K := fun j k => ((Fseq k).coeff j).coeff k
  let cH : ℕ → ℕ → K := fun j k => ((Hseq k).coeff j).coeff k
  have hcF_eq : ∀ M j k, k ≤ M → ((Fseq M).coeff j).coeff k = cF j k := by
    intro M j k hk
    have h0 := (Polynomial.X_pow_dvd_iff.mp ((hstab k M hk).1 j)) k (Nat.lt_succ_self k)
    rw [Polynomial.coeff_sub] at h0
    exact sub_eq_zero.mp h0
  have hcH_eq : ∀ M j k, k ≤ M → ((Hseq M).coeff j).coeff k = cH j k := by
    intro M j k hk
    have h0 := (Polynomial.X_pow_dvd_iff.mp ((hstab k M hk).2 j)) k (Nat.lt_succ_self k)
    rw [Polynomial.coeff_sub] at h0
    exact sub_eq_zero.mp h0
  have hcF_mon : IsMonicSeries cF m := by
    refine ⟨fun k => ?_, fun j hj k => ?_⟩
    · simp only [cF]
      have htop : (Fseq k).coeff m = 1 := by
        rw [← (hspec k).2.1, ← Polynomial.leadingCoeff, (hspec k).1.leadingCoeff]
      rw [htop, Polynomial.coeff_one]
    · simp only [cF]
      have h0 : (Fseq k).coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(hspec k).2.1]; omega)
      rw [h0, Polynomial.coeff_zero]
  have hcH_mon : IsMonicSeries cH n := by
    refine ⟨fun k => ?_, fun j hj k => ?_⟩
    · simp only [cH]
      have htop : (Hseq k).coeff n = 1 := by
        rw [← (hspec k).2.2.2.1, ← Polynomial.leadingCoeff, (hspec k).2.2.1.leadingCoeff]
      rw [htop, Polynomial.coeff_one]
    · simp only [cH]
      have h0 : (Hseq k).coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(hspec k).2.2.2.1]; omega)
      rw [h0, Polynomial.coeff_zero]
  have hcF_val : ∀ j k, v (cF j k) ≤ 1 := fun j k => (hspec k).2.2.2.2.1 j k
  have hcH_val : ∀ j k, v (cH j k) ≤ 1 := fun j k => (hspec k).2.2.2.2.2.1 j k
  have hcF_zero : ∀ j, cF j 0 = F₀.coeff j := by
    intro j
    simp only [cF]
    rw [← (hspec 0).2.2.2.2.2.2.1, Polynomial.coeff_map]
    exact Polynomial.coeff_zero_eq_eval_zero _
  have hcH_zero : ∀ j, cH j 0 = H₀.coeff j := by
    intro j
    simp only [cH]
    rw [← (hspec 0).2.2.2.2.2.2.2.1, Polynomial.coeff_map]
    exact Polynomial.coeff_zero_eq_eval_zero _
  -- Step 4: `bivTrunc cF (M + 1) m ≡ Fseq M` and `bivTrunc cH (M + 1) n ≡ Hseq M (mod X^(M + 1))`.
  have hF_trunc_congr : ∀ M j, (Polynomial.X : Polynomial K) ^ (M + 1) ∣
      (bivTrunc cF (M + 1) m).coeff j - (Fseq M).coeff j := by
    intro M j
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    rw [Polynomial.coeff_sub, bivTrunc_coeff_coeff]
    by_cases hj : j ≤ m
    · rw [ite_eq_left ⟨hj, hk⟩, hcF_eq M j k (by omega), sub_self]
    · have h0 : (Fseq M).coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(hspec M).2.1]; omega)
      rw [ite_eq_right (fun h' => hj h'.1), h0, Polynomial.coeff_zero, sub_self]
  have hH_trunc_congr : ∀ M j, (Polynomial.X : Polynomial K) ^ (M + 1) ∣
      (bivTrunc cH (M + 1) n).coeff j - (Hseq M).coeff j := by
    intro M j
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    rw [Polynomial.coeff_sub, bivTrunc_coeff_coeff]
    by_cases hj : j ≤ n
    · rw [ite_eq_left ⟨hj, hk⟩, hcH_eq M j k (by omega), sub_self]
    · have h0 : (Hseq M).coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(hspec M).2.2.2.1]; omega)
      rw [ite_eq_right (fun h' => hj h'.1), h0, Polynomial.coeff_zero, sub_self]
  have hprod_trunc_congr : ∀ M j, (Polynomial.X : Polynomial K) ^ (M + 1) ∣
      (bivTrunc c (M + 1) (m + n)).coeff j -
        (bivTrunc cF (M + 1) m * bivTrunc cH (M + 1) n).coeff j := by
    intro M j
    have h1 := (hspec M).2.2.2.2.2.2.2.2 j
    have h2 : (Polynomial.X : Polynomial K) ^ (M + 1) ∣
        (bivTrunc cF (M + 1) m * bivTrunc cH (M + 1) n).coeff j - (Fseq M * Hseq M).coeff j := by
      have hid : bivTrunc cF (M + 1) m * bivTrunc cH (M + 1) n - Fseq M * Hseq M =
          (bivTrunc cF (M + 1) m - Fseq M) * bivTrunc cH (M + 1) n +
            Fseq M * (bivTrunc cH (M + 1) n - Hseq M) := by ring
      rw [← Polynomial.coeff_sub, hid, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul]
      refine dvd_add (Finset.dvd_sum fun x _ => ?_) (Finset.dvd_sum fun x _ => ?_)
      · rw [Polynomial.coeff_sub]
        exact dvd_mul_of_dvd_left (hF_trunc_congr M x.1) _
      · rw [Polynomial.coeff_sub]
        exact dvd_mul_of_dvd_right (hH_trunc_congr M x.2) _
    have hid : (bivTrunc c (M + 1) (m + n)).coeff j -
          (bivTrunc cF (M + 1) m * bivTrunc cH (M + 1) n).coeff j =
        ((bivTrunc c (M + 1) (m + n)).coeff j - (Fseq M * Hseq M).coeff j) -
          ((bivTrunc cF (M + 1) m * bivTrunc cH (M + 1) n).coeff j - (Fseq M * Hseq M).coeff j) := by ring
    rw [hid]
    exact dvd_sub h1 h2
  -- Step 5: Formal root descent: `∀ M, X^M ∣ (bivTrunc cF M m).eval (seqTrunc y M)`.
  have hH₀_y0_ne : H₀.eval (y 0) ≠ 0 := by
    obtain ⟨A, B, _, _, _, _, hbez⟩ :=
      univariate_bezout_of_val_resultant_eq_one v hm hn (le_of_eq hF₀d) (le_of_eq hH₀d) hF₀v hH₀v hres
    intro h0
    have hev := congrArg (Polynomial.eval (y 0)) hbez
    simp [hF₀_y0, h0] at hev
  have hcF_root : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc cF M m).eval (seqTrunc y M) := by
    intro M
    rcases M with _ | M
    · simp
    · have hdiff : (Polynomial.X : Polynomial K) ^ (M + 1) ∣
          (bivTrunc c (M + 1) (m + n)).eval (seqTrunc y (M + 1)) -
            (bivTrunc cF (M + 1) m * bivTrunc cH (M + 1) n).eval (seqTrunc y (M + 1)) := by
        rw [← Polynomial.eval_sub, Polynomial.eval_eq_sum_range]
        refine Finset.dvd_sum fun j _ => ?_
        rw [Polynomial.coeff_sub]
        exact dvd_mul_of_dvd_left (hprod_trunc_congr M j) _
      have hFH_dvd : (Polynomial.X : Polynomial K) ^ (M + 1) ∣
          (bivTrunc cF (M + 1) m).eval (seqTrunc y (M + 1)) *
            (bivTrunc cH (M + 1) n).eval (seqTrunc y (M + 1)) := by
        rw [← Polynomial.eval_mul]
        have hid : (bivTrunc cF (M + 1) m * bivTrunc cH (M + 1) n).eval (seqTrunc y (M + 1)) =
            (bivTrunc c (M + 1) (m + n)).eval (seqTrunc y (M + 1)) -
              ((bivTrunc c (M + 1) (m + n)).eval (seqTrunc y (M + 1)) -
                (bivTrunc cF (M + 1) m * bivTrunc cH (M + 1) n).eval (seqTrunc y (M + 1))) := by ring
        rw [hid]
        exact dvd_sub (hroot (M + 1)) hdiff
      have hH_c0 : ((bivTrunc cH (M + 1) n).eval (seqTrunc y (M + 1))).coeff 0 = H₀.eval (y 0) := by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        change (Polynomial.evalRingHom 0) ((bivTrunc cH (M + 1) n).eval (seqTrunc y (M + 1))) = H₀.eval (y 0)
        rw [← Polynomial.eval_map_apply,
          show (Polynomial.evalRingHom 0) (seqTrunc y (M + 1)) = y 0 by
            change (seqTrunc y (M + 1)).eval 0 = y 0
            rw [← Polynomial.coeff_zero_eq_eval_zero, seqTrunc_coeff, ite_eq_left (by omega)]]
        have hmapH : (bivTrunc cH (M + 1) n).map (Polynomial.evalRingHom 0) = H₀ := by
          ext j
          rw [bivTrunc_eval_zero cH (by omega : 1 ≤ M + 1), Polynomial.finsetSum_coeff]
          by_cases hj : j ≤ n
          · rw [Finset.sum_eq_single j]
            · simp [hcH_zero j]
            · intro i _ hi; rw [Polynomial.coeff_monomial, ite_eq_right hi]
            · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
          · rw [Finset.sum_eq_zero]
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : H₀.natDegree < j)]
            · intro i hi
              have hi_lt : i < n + 1 := Finset.mem_range.mp hi
              rw [Polynomial.coeff_monomial, ite_eq_right (by omega : i ≠ j)]
        rw [hmapH]
      exact X_pow_dvd_left_of_mul_of_coeff_zero_ne hFH_dvd (by rw [hH_c0]; exact hH₀_y0_ne)
  -- Step 6: Series discriminant factorization `cauchyMul (cauchyMul Δ_F Δ_H) (cauchyMul S S) = Δ_G`.
  let Δ_F : ℕ → K := fun k => ((-1 : K) ^ (m * n)) * seriesDiscCoeff cF m k
  let Δ_H : ℕ → K := seriesDiscCoeff cH n
  let S : ℕ → K := fun k => ((bivTrunc cF (k + 1) m).resultant (bivTrunc cH (k + 1) n) m n).coeff k
  have hS_eq : ∀ M k, k < M →
      ((bivTrunc cF M m).resultant (bivTrunc cH M n) m n).coeff k = S k := by
    intro M k hM
    unfold S
    let I : Ideal (Polynomial K) := Ideal.span {(Polynomial.X : Polynomial K) ^ (k + 1)}
    let q := Ideal.Quotient.mk I
    have hF_q : (bivTrunc cF M m).map q = (bivTrunc cF (k + 1) m).map q := by
      ext j
      rw [Polynomial.coeff_map, Polynomial.coeff_map, ← sub_eq_zero, ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.mpr (bivTrunc_sub_dvd_of_le cF (d := m) (by omega : k + 1 ≤ M) j)
    have hH_q : (bivTrunc cH M n).map q = (bivTrunc cH (k + 1) n).map q := by
      ext j
      rw [Polynomial.coeff_map, Polynomial.coeff_map, ← sub_eq_zero, ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.mpr (bivTrunc_sub_dvd_of_le cH (d := n) (by omega : k + 1 ≤ M) j)
    have hres_q : q ((bivTrunc cF M m).resultant (bivTrunc cH M n) m n -
        (bivTrunc cF (k + 1) m).resultant (bivTrunc cH (k + 1) n) m n) = 0 := by
      rw [map_sub, map_resultant_hom' q, map_resultant_hom' q, hF_q, hH_q, sub_self]
    have hdvd : (Polynomial.X : Polynomial K) ^ (k + 1) ∣
        (bivTrunc cF M m).resultant (bivTrunc cH M n) m n -
          (bivTrunc cF (k + 1) m).resultant (bivTrunc cH (k + 1) n) m n :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hres_q)
    have h0 := (Polynomial.X_pow_dvd_iff.mp hdvd) k (Nat.lt_succ_self k)
    rw [Polynomial.coeff_sub] at h0
    exact sub_eq_zero.mp h0
  have hS_int : ∀ k, v (S k) ≤ 1 := by
    intro k
    exact val_resultant_le_one v (bivTrunc_val_le_one v hcF_val (k + 1) m)
      (bivTrunc_val_le_one v hcH_val (k + 1) n) k
  have hS0 : v (S 0) = 1 := by
    have h0 : S 0 = F₀.resultant H₀ m n := by
      unfold S
      rw [Polynomial.coeff_zero_eq_eval_zero]
      change (Polynomial.evalRingHom (0 : K)) ((bivTrunc cF 1 m).resultant (bivTrunc cH 1 n) m n) = _
      rw [map_resultant_hom' (Polynomial.evalRingHom (0 : K))]
      have hFmap : (bivTrunc cF 1 m).map (Polynomial.evalRingHom 0) = F₀ := by
        ext j
        rw [bivTrunc_eval_zero cF (le_refl 1), Polynomial.finsetSum_coeff]
        by_cases hj : j ≤ m
        · rw [Finset.sum_eq_single j]
          · simp [hcF_zero j]
          · intro i _ hi; rw [Polynomial.coeff_monomial, ite_eq_right hi]
          · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
        · rw [Finset.sum_eq_zero]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : F₀.natDegree < j)]
          · intro i hi
            have hi_lt : i < m + 1 := Finset.mem_range.mp hi
            rw [Polynomial.coeff_monomial, ite_eq_right (by omega : i ≠ j)]
      have hHmap : (bivTrunc cH 1 n).map (Polynomial.evalRingHom 0) = H₀ := by
        ext j
        rw [bivTrunc_eval_zero cH (le_refl 1), Polynomial.finsetSum_coeff]
        by_cases hj : j ≤ n
        · rw [Finset.sum_eq_single j]
          · simp [hcH_zero j]
          · intro i _ hi; rw [Polynomial.coeff_monomial, ite_eq_right hi]
          · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
        · rw [Finset.sum_eq_zero]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : H₀.natDegree < j)]
          · intro i hi
            have hi_lt : i < n + 1 := Finset.mem_range.mp hi
            rw [Polynomial.coeff_monomial, ite_eq_right (by omega : i ≠ j)]
      rw [hFmap, hHmap]
    rw [h0, hres]
  have hΔF_int : ∀ k, v (Δ_F k) ≤ 1 := by
    intro k
    simp only [Δ_F, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul]
    exact val_seriesDiscCoeff_le_one v hcF_val m k
  have hΔH_int : ∀ k, v (Δ_H k) ≤ 1 := fun k => val_seriesDiscCoeff_le_one v hcH_val n k
  have hdisc_mul : cauchyMul (cauchyMul Δ_F Δ_H) (cauchyMul S S) = seriesDiscCoeff c (m + n) := by
    funext k
    set M := k + 1
    set Fm := bivTrunc cF M m
    set Hm := bivTrunc cH M n
    set Gm := bivTrunc c M (m + n)
    have hFm_m : Fm.Monic := bivTrunc_monic hcF_mon (by omega)
    have hFm_d : Fm.natDegree = m := bivTrunc_natDegree hcF_mon (by omega)
    have hHm_m : Hm.Monic := bivTrunc_monic hcH_mon (by omega)
    have hHm_d : Hm.natDegree = n := bivTrunc_natDegree hcH_mon (by omega)
    have hprod := resultant_mul_deriv hm hFm_m hHm_m hFm_d hHm_d
    have hcongr_res := resultant_congr_mod_X_pow (m := m + n) (n := m + n - 1) (M := M)
      (fun j => hprod_trunc_congr k j)
    have hk_eq : (Gm.resultant Gm.derivative (m + n) (m + n - 1)).coeff k =
        ((Fm * Hm).resultant (Fm * Hm).derivative (m + n) (m + n - 1)).coeff k := by
      have h0 := (Polynomial.X_pow_dvd_iff.mp hcongr_res) k (Nat.lt_succ_self k)
      rw [Polynomial.coeff_sub] at h0
      exact sub_eq_zero.mp h0
    have hLHS_eq : ((Fm * Hm).resultant (Fm * Hm).derivative (m + n) (m + n - 1)).coeff k =
        cauchyMul (cauchyMul Δ_F Δ_H) (cauchyMul S S) k := by
      rw [hprod]
      set pF := Polynomial.C ((-1 : K) ^ (m * n)) * Fm.resultant Fm.derivative m (m - 1)
      set pH := Hm.resultant Hm.derivative n (n - 1)
      set pS := Fm.resultant Hm m n
      have hpF_eq : ∀ i ≤ k, pF.coeff i = Δ_F i := by
        intro i hi
        simp only [pF, Δ_F, Polynomial.coeff_C_mul]
        rw [seriesDiscCoeff_eq_trunc cF (by omega : i < M)]
      have hpH_eq : ∀ i ≤ k, pH.coeff i = Δ_H i := by
        intro i hi
        exact seriesDiscCoeff_eq_trunc cH (by omega : i < M)
      have hpS_eq : ∀ i ≤ k, pS.coeff i = S i := by
        intro i hi
        exact hS_eq M i (by omega : i < M)
      have hrearr : (-1 : Polynomial K) ^ (m * n) * Fm.resultant Fm.derivative m (m - 1) *
          pH * pS ^ 2 = (pF * pH) * (pS * pS) := by
        simp only [pF, pH, pS, map_pow, map_neg, map_one]; ring
      rw [hrearr, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (pF * pH).coeff i * (pS * pS).coeff j) k]
      unfold cauchyMul
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      congr 1
      · rw [Polynomial.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => pF.coeff a * pH.coeff b) i]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha_le : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        rw [hpF_eq a (by omega), hpH_eq (i - a) (by omega)]
      · rw [Polynomial.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => pS.coeff a * pS.coeff b) (k - i)]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha_le : a ≤ k - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        rw [hpS_eq a (by omega), hpS_eq (k - i - a) (by omega)]
    change cauchyMul (cauchyMul Δ_F Δ_H) (cauchyMul S S) k =
      (Gm.resultant Gm.derivative (m + n) (m + n - 1)).coeff k
    rw [hk_eq, hLHS_eq]
  obtain ⟨ν_F, ν_H, hsum_ν, hF_ne, hF_lt, _, _, hF_unit, _⟩ :=
    unitDisc_preserved_by_series_product v hΔF_int hΔH_int hS_int hS0 hdisc_mul hΔ_ne hΔ_lt hΔ_unit
  have hsign_ne : (-1 : K) ^ (m * n) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hF_ne' : seriesDiscCoeff cF m ν_F ≠ 0 := fun h0 => hF_ne (by simp [Δ_F, h0])
  have hF_lt' : ∀ k < ν_F, seriesDiscCoeff cF m k = 0 := by
    intro k hk
    have h0 := hF_lt k hk
    simp only [Δ_F, mul_eq_zero] at h0
    exact h0.resolve_left hsign_ne
  have hF_unit' : ∀ k, v (seriesDiscCoeff cF m k) ≤ v (seriesDiscCoeff cF m ν_F) := by
    intro k
    have h0 := hF_unit k
    simp only [Δ_F, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul] at h0
    exact h0
  exact ⟨cF, cH, ν_F, by omega, hcF_mon, hcF_val, hcF_zero, hcF_root, hF_ne', hF_lt', hF_unit'⟩

end SeriesHenselLift

/-! ### 3. Constant `Y`-Shift on Monic Formal Power Series -/

section SeriesYShift

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- Constant `Y`-shift `Y ↦ Y + y₀` on a monic `v`-integral formal power series `c` of degree `d`.
Preserves monicity, `v`-integrality, exact `seriesDiscCoeff`, and the unit-discriminant condition,
while shifting the formal root `y` to `y₁` with `y₁ 0 = 0` and `∀ n ≥ 1, y₁ n = y n`. -/
theorem series_y_shift_unitDisc (v : Valuation K Γ₀)
    {d ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hy0_val : v (y 0) ≤ 1)
    (hΔ_ne : seriesDiscCoeff c d ν ≠ 0)
    (hΔ_lt : ∀ k < ν, seriesDiscCoeff c d k = 0)
    (hΔ_unit : ∀ k, v (seriesDiscCoeff c d k) ≤ v (seriesDiscCoeff c d ν))
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    let y₁ : ℕ → K := fun n => if n = 0 then 0 else y n
    ∃ c₁ : ℕ → ℕ → K,
      IsMonicSeries c₁ d ∧
      (∀ j k, v (c₁ j k) ≤ 1) ∧
      (bivTrunc c₁ 1 d).map (Polynomial.evalRingHom 0) =
        ((bivTrunc c 1 d).map (Polynomial.evalRingHom 0)).comp (Polynomial.X + Polynomial.C (y 0)) ∧
      (∀ k, seriesDiscCoeff c₁ d k = seriesDiscCoeff c d k) ∧
      seriesDiscCoeff c₁ d ν ≠ 0 ∧
      (∀ k < ν, seriesDiscCoeff c₁ d k = 0) ∧
      (∀ k, v (seriesDiscCoeff c₁ d k) ≤ v (seriesDiscCoeff c₁ d ν)) ∧
      (∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c₁ M d).eval (seqTrunc y₁ M)) := by
  intro y₁
  let a : Polynomial K := Polynomial.C (y 0)
  let c₁ : ℕ → ℕ → K := fun j k =>
    (((bivTrunc c (k + 1) d).comp (Polynomial.X + Polynomial.C a)).coeff j).coeff k
  have ha_val : ∀ k, v (a.coeff k) ≤ 1 := by
    intro k
    rw [Polynomial.coeff_C]
    split_ifs
    · exact hy0_val
    · simp
  have hcomp_stab : ∀ M₁ M₂ : ℕ, M₁ ≤ M₂ → ∀ j,
      (Polynomial.X : Polynomial K) ^ M₁ ∣
        ((bivTrunc c M₂ d).comp (Polynomial.X + Polynomial.C a)).coeff j -
          ((bivTrunc c M₁ d).comp (Polynomial.X + Polynomial.C a)).coeff j := by
    intro M₁ M₂ hle j
    have hsub : (bivTrunc c M₂ d).comp (Polynomial.X + Polynomial.C a) -
        (bivTrunc c M₁ d).comp (Polynomial.X + Polynomial.C a) =
        (bivTrunc c M₂ d - bivTrunc c M₁ d).comp (Polynomial.X + Polynomial.C a) := by
      rw [Polynomial.sub_comp]
    rw [← Polynomial.coeff_sub, hsub, Polynomial.comp, Polynomial.eval₂_eq_sum_range,
      Polynomial.finsetSum_coeff]
    refine Finset.dvd_sum fun i _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub]
    exact dvd_mul_of_dvd_left (bivTrunc_sub_dvd_of_le c hle i) _
  have hc₁_eq : ∀ M j k, k < M →
      (((bivTrunc c M d).comp (Polynomial.X + Polynomial.C a)).coeff j).coeff k = c₁ j k := by
    intro M j k hk
    have h0 := (Polynomial.X_pow_dvd_iff.mp (hcomp_stab (k + 1) M (by omega) j)) k (Nat.lt_succ_self k)
    rw [Polynomial.coeff_sub] at h0
    exact sub_eq_zero.mp h0
  have htrunc_congr : ∀ M j, (Polynomial.X : Polynomial K) ^ M ∣
      (bivTrunc c₁ M d).coeff j - ((bivTrunc c M d).comp (Polynomial.X + Polynomial.C a)).coeff j := by
    intro M j
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    rw [Polynomial.coeff_sub, bivTrunc_coeff_coeff]
    by_cases hj : j ≤ d
    · rw [ite_eq_left ⟨hj, hk⟩, hc₁_eq M j k hk, sub_self]
    · have hdeg_le : ((bivTrunc c M d).comp (Polynomial.X + Polynomial.C a)).natDegree ≤ d := by
        calc ((bivTrunc c M d).comp (Polynomial.X + Polynomial.C a)).natDegree
            ≤ (bivTrunc c M d).natDegree * (Polynomial.X + Polynomial.C a).natDegree :=
              Polynomial.natDegree_comp_le
          _ ≤ d * 1 := Nat.mul_le_mul (bivTrunc_natDegree_le c M d)
              (by rw [Polynomial.natDegree_X_add_C])
          _ = d := mul_one d
      rw [ite_eq_right (fun h' => hj h'.1),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : ((bivTrunc c M d).comp (Polynomial.X + Polynomial.C a)).natDegree < j),
        Polynomial.coeff_zero, sub_self]
  have hc₁_mon : IsMonicSeries c₁ d := by
    refine ⟨fun k => ?_, fun j hj k => ?_⟩
    · simp only [c₁]
      set Q := (bivTrunc c (k + 1) d).comp (Polynomial.X + Polynomial.C a)
      have hG_m := bivTrunc_monic hc_mon (by omega : 1 ≤ k + 1)
      have hG_d := bivTrunc_natDegree hc_mon (by omega : 1 ≤ k + 1)
      have hcomp_m : Q.Monic :=
        hG_m.comp (Polynomial.monic_X_add_C a) (by rw [Polynomial.natDegree_X_add_C]; omega)
      have hcomp_d : Q.natDegree = d := by
        rw [Polynomial.natDegree_comp, hG_d, Polynomial.natDegree_X_add_C, mul_one]
      have htop : Q.coeff d = 1 := by
        rw [← hcomp_d]
        exact hcomp_m.leadingCoeff
      rw [htop, Polynomial.coeff_one]
    · simp only [c₁]
      have hG_d := bivTrunc_natDegree hc_mon (by omega : 1 ≤ k + 1)
      have hcomp_d : ((bivTrunc c (k + 1) d).comp (Polynomial.X + Polynomial.C a)).natDegree = d := by
        rw [Polynomial.natDegree_comp, hG_d, Polynomial.natDegree_X_add_C, mul_one]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : ((bivTrunc c (k + 1) d).comp (Polynomial.X + Polynomial.C a)).natDegree < j),
        Polynomial.coeff_zero]
  have hc₁_val : ∀ j k, v (c₁ j k) ≤ 1 := by
    intro j k
    simp only [c₁]
    set G := bivTrunc c (k + 1) d
    have hG_int := bivTrunc_val_le_one v hc_val (k + 1) d
    -- Use `biv_poly_y_shift_unitDisc`-style direct integrality via `comp` expansion.
    have hcomp_int : ∀ r s, v (((G.comp (Polynomial.X + Polynomial.C a)).coeff r).coeff s) ≤ 1 := by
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
      intro r s
      rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range, Polynomial.finsetSum_coeff,
        Polynomial.finsetSum_coeff]
      refine val_finset_sum_le v _ _ fun i _ => ?_
      rw [Polynomial.coeff_C_mul]
      exact val_poly_mul_le_one v (hG_int i) (hX_add_pow i r) s
    exact hcomp_int j k
  have hmap0 : (bivTrunc c₁ 1 d).map (Polynomial.evalRingHom 0) =
      ((bivTrunc c 1 d).map (Polynomial.evalRingHom 0)).comp (Polynomial.X + Polynomial.C (y 0)) := by
    have h1 : (bivTrunc c₁ 1 d).map (Polynomial.evalRingHom 0) =
        ((bivTrunc c 1 d).comp (Polynomial.X + Polynomial.C a)).map (Polynomial.evalRingHom 0) := by
      ext j
      rw [Polynomial.coeff_map, Polynomial.coeff_map]
      change ((bivTrunc c₁ 1 d).coeff j).eval 0 = (((bivTrunc c 1 d).comp (Polynomial.X + Polynomial.C a)).coeff j).eval 0
      rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero]
      have h0 := (Polynomial.X_pow_dvd_iff.mp (htrunc_congr 1 j)) 0 (by omega)
      rw [Polynomial.coeff_sub] at h0
      exact sub_eq_zero.mp h0
    rw [h1, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
    have ha0 : (Polynomial.evalRingHom 0) a = y 0 := by simp [a]
    rw [ha0]
  have hdisc_eq : ∀ k, seriesDiscCoeff c₁ d k = seriesDiscCoeff c d k := by
    intro k
    unfold seriesDiscCoeff
    dsimp only
    set G := bivTrunc c (k + 1) d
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
    have hdiff_y : (Polynomial.X : Polynomial K) ^ M ∣ (seqTrunc y₁ M + a) - seqTrunc y M := by
      rw [Polynomial.X_pow_dvd_iff]
      intro k hk
      rw [Polynomial.coeff_sub, Polynomial.coeff_add, seqTrunc_coeff, seqTrunc_coeff,
        ite_eq_left hk, ite_eq_left hk]
      cases k with
      | zero => simp [y₁, a]
      | succ k => simp [y₁, a]
    have hdiff_eval : (Polynomial.X : Polynomial K) ^ M ∣
        (bivTrunc c M d).eval (seqTrunc y₁ M + a) - (bivTrunc c M d).eval (seqTrunc y M) :=
      X_pow_dvd_eval_sub_of_dvd_sub (bivTrunc c M d) hdiff_y
    have hcomp_eval : (Polynomial.X : Polynomial K) ^ M ∣
        ((bivTrunc c M d).comp (Polynomial.X + Polynomial.C a)).eval (seqTrunc y₁ M) := by
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      have hid : (bivTrunc c M d).eval (seqTrunc y₁ M + a) =
          (bivTrunc c M d).eval (seqTrunc y M) +
            ((bivTrunc c M d).eval (seqTrunc y₁ M + a) - (bivTrunc c M d).eval (seqTrunc y M)) := by ring
      rw [hid]
      exact dvd_add (hroot M) hdiff_eval
    have htrunc_eval : (Polynomial.X : Polynomial K) ^ M ∣
        (bivTrunc c₁ M d).eval (seqTrunc y₁ M) -
          ((bivTrunc c M d).comp (Polynomial.X + Polynomial.C a)).eval (seqTrunc y₁ M) := by
      rw [← Polynomial.eval_sub, Polynomial.eval_eq_sum_range]
      refine Finset.dvd_sum fun j _ => ?_
      rw [Polynomial.coeff_sub]
      exact dvd_mul_of_dvd_left (htrunc_congr M j) _
    have hid : (bivTrunc c₁ M d).eval (seqTrunc y₁ M) =
        ((bivTrunc c M d).comp (Polynomial.X + Polynomial.C a)).eval (seqTrunc y₁ M) +
          ((bivTrunc c₁ M d).eval (seqTrunc y₁ M) -
            ((bivTrunc c M d).comp (Polynomial.X + Polynomial.C a)).eval (seqTrunc y₁ M)) := by ring
    rw [hid]
    exact dvd_add hcomp_eval htrunc_eval
  exact ⟨c₁, hc₁_mon, hc₁_val, hmap0, hdisc_eq,
    by rwa [hdisc_eq], fun k hk => by rw [hdisc_eq]; exact hΔ_lt k hk,
    fun k => by rw [hdisc_eq, hdisc_eq]; exact hΔ_unit k, hroot₁⟩

end SeriesYShift

/-! ### 4. Reduction to a single cluster -/

section SingleClusterReduction

/-- **Power-Series Unit-Discriminant Local Radius Hypothesis**:
Generalization of `UnitDiscriminantRadiusHyp` from polynomials `O_v[T][Y]` to monic
`v`-integral formal power series `O_v[[T]][Y]`. -/
def SeriesUnitDiscRadiusHyp : Prop :=
  ∃ C e : ℕ,
    ∀ (K : Type) [Field K] [NumberField K]
      (v : HeightOneSpectrum (𝓞 K))
      (d ν : ℕ) (c : ℕ → ℕ → K) (y : ℕ → K),
      1 ≤ d →
      IsMonicSeries c d →
      (∀ j k, v.valuation K (c j k) ≤ 1) →
      seriesDiscCoeff c d ν ≠ 0 →
      (∀ k < ν, seriesDiscCoeff c d k = 0) →
      (∀ k, v.valuation K (seriesDiscCoeff c d k) ≤
            v.valuation K (seriesDiscCoeff c d ν)) →
      (∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) →
      ∃ B : WithZero (Multiplicative ℤ),
        ∀ n : ℕ,
          v.valuation K (y n) *
            (v.valuation K ((d.factorial : K) ^ (C * (d + ν + 1) ^ e))) ^ n ≤ B

/-- **Single-Cluster Normalized Power-Series Unit-Discriminant Radius Hypothesis**:
Restricts `SeriesUnitDiscRadiusHyp` to the single-cluster normalized regime where
`y 0 = 0` and `∀ j < d, v.valuation K (c j 0) < 1` (equivalently `G(0, Y) ≡ Y^d (mod 𝔪_v)`). -/
def SingleClusterSeriesRadiusHyp : Prop :=
  ∃ C e : ℕ,
    ∀ (K : Type) [Field K] [NumberField K]
      (v : HeightOneSpectrum (𝓞 K))
      (d ν : ℕ) (c : ℕ → ℕ → K) (y : ℕ → K),
      1 ≤ d →
      IsMonicSeries c d →
      (∀ j k, v.valuation K (c j k) ≤ 1) →
      y 0 = 0 →
      (∀ j < d, v.valuation K (c j 0) < 1) →
      seriesDiscCoeff c d ν ≠ 0 →
      (∀ k < ν, seriesDiscCoeff c d k = 0) →
      (∀ k, v.valuation K (seriesDiscCoeff c d k) ≤
            v.valuation K (seriesDiscCoeff c d ν)) →
      (∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) →
      ∃ B : WithZero (Multiplicative ℤ),
        ∀ n : ℕ,
          v.valuation K (y n) *
            (v.valuation K ((d.factorial : K) ^ (C * (d + ν + 1) ^ e))) ^ n ≤ B

/-- Pull back a uniform radius bound from an extended place `w ∣ v` on a finite extension `L / K`
back to `v` on `K`. -/
private lemma pullback_radius_bound_of_prime_over
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (hwv : ∀ x : K, w.valuation L (algebraMap K L x) ≤ 1 ↔ v.valuation K x ≤ 1)
    {y : ℕ → K} {r : K} {B_L : WithZero (Multiplicative ℤ)}
    (_hr_ne : r ≠ 0)
    (hB_L : ∀ n : ℕ, w.valuation L (algebraMap K L (y n)) *
        (w.valuation L (algebraMap K L r)) ^ n ≤ B_L) :
    ∃ B : WithZero (Multiplicative ℤ),
      ∀ n : ℕ, v.valuation K (y n) * (v.valuation K r) ^ n ≤ B := by
  -- Step 1: Order reflection `w (algebraMap x) ≤ w (algebraMap z) ↔ v x ≤ v z`.
  have hle_iff : ∀ a b : K, b ≠ 0 →
      (w.valuation L (algebraMap K L a) ≤ w.valuation L (algebraMap K L b) ↔
        v.valuation K a ≤ v.valuation K b) := by
    intro a b hb
    have hwb_ne : w.valuation L (algebraMap K L b) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((map_ne_zero (algebraMap K L)).mpr hb)
    have hvb_ne : v.valuation K b ≠ 0 := (Valuation.ne_zero_iff _).mpr hb
    have h1 : w.valuation L (algebraMap K L (a / b)) ≤ 1 ↔ v.valuation K (a / b) ≤ 1 := hwv (a / b)
    rw [map_div₀, map_div₀, map_div₀] at h1
    constructor
    · intro h
      have hdiv : w.valuation L (algebraMap K L a) / w.valuation L (algebraMap K L b) ≤ 1 := by
        rw [div_eq_mul_inv]
        have h' := mul_le_mul_of_nonneg_right h (zero_le : 0 ≤ (w.valuation L (algebraMap K L b))⁻¹)
        rwa [mul_inv_cancel₀ hwb_ne] at h'
      have hvdiv := h1.mp hdiv
      rw [div_eq_mul_inv] at hvdiv
      have h' := mul_le_mul_of_nonneg_right hvdiv (zero_le : 0 ≤ v.valuation K b)
      rwa [mul_assoc, inv_mul_cancel₀ hvb_ne, mul_one, one_mul] at h'
    · intro h
      have hdiv : v.valuation K a / v.valuation K b ≤ 1 := by
        rw [div_eq_mul_inv]
        have h' := mul_le_mul_of_nonneg_right h (zero_le : 0 ≤ (v.valuation K b)⁻¹)
        rwa [mul_inv_cancel₀ hvb_ne] at h'
      have hwdiv := h1.mpr hdiv
      rw [div_eq_mul_inv] at hwdiv
      have h' := mul_le_mul_of_nonneg_right hwdiv (zero_le : 0 ≤ w.valuation L (algebraMap K L b))
      rwa [mul_assoc, inv_mul_cancel₀ hwb_ne, mul_one, one_mul] at h'
  -- Step 2: Pick a nonzero `π ∈ v.asIdeal`, so `0 < w (algebraMap π) < 1`, hence `w (π⁻¹ ^ k)` exceeds `B_L`.
  obtain ⟨π₀, hπ₀_mem, hπ₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  let π : K := algebraMap (𝓞 K) K π₀
  have hπ_ne : π ≠ 0 := fun h0 => hπ₀_ne (IsFractionRing.injective (𝓞 K) K (by simpa [π] using h0))
  have hvπ_lt : v.valuation K π < 1 :=
    (HeightOneSpectrum.valuation_lt_one_iff_mem v π₀).mpr hπ₀_mem
  have hwπ_lt : w.valuation L (algebraMap K L π) < 1 := by
    have hnot_le : ¬ v.valuation K π⁻¹ ≤ 1 := by
      rw [map_inv₀]
      intro hle
      have h1 := mul_le_mul_of_nonneg_left hle (zero_le : 0 ≤ v.valuation K π)
      rw [mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr hπ_ne), mul_one] at h1
      exact not_lt_of_ge h1 hvπ_lt
    have hnot_w : ¬ w.valuation L (algebraMap K L π⁻¹) ≤ 1 := fun h => hnot_le ((hwv π⁻¹).mp h)
    rw [map_inv₀, map_inv₀] at hnot_w
    have hgt := lt_of_not_ge hnot_w
    have hwb_ne : w.valuation L (algebraMap K L π) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((map_ne_zero (algebraMap K L)).mpr hπ_ne)
    have h1 := mul_lt_mul_of_pos_left hgt (lt_of_le_of_ne zero_le hwb_ne.symm)
    rwa [mul_inv_cancel₀ hwb_ne, mul_one] at h1
  have hwπ_ne : w.valuation L (algebraMap K L π) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((map_ne_zero (algebraMap K L)).mpr hπ_ne)
  -- Find `k : ℕ` with `B_L ≤ (w (algebraMap π))⁻¹ ^ k = w (algebraMap (π⁻¹ ^ k))`.
  have hex_k : ∃ k : ℕ, B_L ≤ w.valuation L (algebraMap K L (π⁻¹ ^ k)) := by
    cases hBL : B_L with
    | zero => exact ⟨0, zero_le⟩
    | coe bL =>
      cases hπw : w.valuation L (algebraMap K L π) with
      | zero => exact False.elim (hwπ_ne hπw)
      | coe aπ =>
        have ha_neg : Multiplicative.toAdd aπ < 0 := by
          rw [hπw] at hwπ_lt
          exact WithZero.coe_lt_coe.mp hwπ_lt
        let k : ℕ := (max (Multiplicative.toAdd bL) 0).toNat
        refine ⟨k, ?_⟩
        rw [map_pow, map_inv₀, map_pow, map_inv₀, hπw]
        change WithZero.coe bL ≤ WithZero.coe ((aπ⁻¹) ^ k)
        refine WithZero.coe_le_coe.mpr ?_
        show Multiplicative.toAdd bL ≤ Multiplicative.toAdd ((aπ⁻¹) ^ k)
        rw [toAdd_pow, toAdd_inv, nsmul_eq_mul]
        have : (k : ℤ) ≥ Multiplicative.toAdd bL := by omega
        nlinarith
  obtain ⟨k, hk⟩ := hex_k
  refine ⟨v.valuation K (π⁻¹ ^ k), fun n => ?_⟩
  have hwn : w.valuation L (algebraMap K L (y n * r ^ n)) ≤
      w.valuation L (algebraMap K L (π⁻¹ ^ k)) := by
    rw [map_mul, map_pow, map_mul, map_pow]
    exact le_trans (hB_L n) hk
  have hvn := (hle_iff (y n * r ^ n) (π⁻¹ ^ k) (pow_ne_zero k (inv_ne_zero hπ_ne))).mp hwn
  rwa [map_mul, map_pow] at hvn

private lemma pow_le_pow_of_le_one_series {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {a : Γ₀} (ha : a ≤ 1) {m n : ℕ} (hmn : m ≤ n) : a ^ n ≤ a ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add]
  calc a ^ m * a ^ k ≤ a ^ m * 1 := mul_le_mul_of_nonneg_left (pow_le_one' ha k) zero_le
    _ = a ^ m := mul_one _

private lemma linProd_coeff_lt_one {L : Type*} [Field L] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀) (S : Multiset L)
    (hS : ∀ a ∈ S, v a < 1) :
    ∀ j < S.card, v ((linProd S).coeff j) < 1 := by
  induction S using Multiset.induction_on with
  | empty => intro j hj; simp at hj
  | cons a S ih =>
    intro j hj
    rw [linProd_cons]
    have ha : v a < 1 := hS a (Multiset.mem_cons_self a S)
    have hS' : ∀ b ∈ S, v b < 1 := fun b hb => hS b (Multiset.mem_cons_of_mem hb)
    have hS_le : ∀ r, v ((linProd S).coeff r) ≤ 1 :=
      linProd_val_le_one v fun b hb => le_of_lt (hS' b hb)
    have hmul : (Polynomial.X - Polynomial.C a) * linProd S =
        Polynomial.X * linProd S - Polynomial.C a * linProd S := by ring
    rw [hmul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_)
    · cases j with
      | zero => simp
      | succ j =>
        rw [Polynomial.coeff_X_mul]
        rw [Multiset.card_cons] at hj
        exact ih hS' j (by omega)
    · rw [map_mul]
      calc v a * v ((linProd S).coeff j)
          ≤ v a * 1 := mul_le_mul_of_nonneg_left (hS_le j) zero_le
        _ = v a := mul_one _
        _ < 1 := ha

/-- **Single-Cluster Normalization Reduction**:
`SingleClusterSeriesRadiusHyp` implies `SeriesUnitDiscRadiusHyp` for **all** degrees `d ≥ 1`,
**all** discriminant orders `ν : ℕ`, and **all** finite places `v` (tame and wild). -/
theorem seriesUnitDiscRadiusHyp_of_single_cluster (h : SingleClusterSeriesRadiusHyp) :
    SeriesUnitDiscRadiusHyp := by
  obtain ⟨C, e, hsc⟩ := h
  refine ⟨C, e, ?_⟩
  -- Strong induction on the degree `d`.
  intro K _ _ v d
  induction d using Nat.strong_induction_on generalizing K with
  | h d ih =>
    intro ν c y hd hc_mon hc_val hΔ_ne hΔ_lt hΔ_unit hroot
    -- Step 1: Pass to the splitting field `L` of `G₀(Y) = G(0, Y)` and extend `v` to `w ∣ v`.
    let G₀ : Polynomial K := (bivTrunc c 1 d).map (Polynomial.evalRingHom 0)
    let L := G₀.SplittingField
    have : FiniteDimensional K L := inferInstance
    have : FiniteDimensional ℚ L := Module.Finite.trans K L
    have : NumberField L := { to_finiteDimensional := inferInstance }
    obtain ⟨w, hwv, _, _⟩ := exists_prime_over_numberField (K := K) (L := L) v
    let cL : ℕ → ℕ → L := fun j k => algebraMap K L (c j k)
    let yL : ℕ → L := fun n => algebraMap K L (y n)
    have hcL_mon : IsMonicSeries cL d := by
      refine ⟨fun k => ?_, fun j hj k => ?_⟩
      · simp only [cL, hc_mon.1 k]; split_ifs <;> simp
      · simp only [cL, hc_mon.2 j hj k, map_zero]
    have hcL_val : ∀ j k, w.valuation L (cL j k) ≤ 1 :=
      fun j k => (hwv (c j k)).mpr (hc_val j k)
    have hbiv_map : ∀ M, bivTrunc cL M d = mapBivPoly (algebraMap K L) (bivTrunc c M d) := by
      intro M
      ext j k
      rw [mapBivPoly_coeff, bivTrunc_coeff_coeff, bivTrunc_coeff_coeff]
      split_ifs <;> simp [cL]
    have hΔL_eq : ∀ k, seriesDiscCoeff cL d k = algebraMap K L (seriesDiscCoeff c d k) := by
      intro k
      unfold seriesDiscCoeff
      dsimp only
      rw [hbiv_map (k + 1)]
      rw [mapBivPoly_derivative, mapBivPoly_resultant, Polynomial.coeff_map]
    have hΔL_ne : seriesDiscCoeff cL d ν ≠ 0 := by
      rw [hΔL_eq ν]; exact (map_ne_zero (algebraMap K L)).mpr hΔ_ne
    have hΔL_lt : ∀ k < ν, seriesDiscCoeff cL d k = 0 := by
      intro k hk; rw [hΔL_eq k, hΔ_lt k hk, map_zero]
    have hΔL_unit : ∀ k, w.valuation L (seriesDiscCoeff cL d k) ≤
        w.valuation L (seriesDiscCoeff cL d ν) := by
      intro k
      rw [hΔL_eq k, hΔL_eq ν]
      have hdiv : v.valuation K (seriesDiscCoeff c d k / seriesDiscCoeff c d ν) ≤ 1 := by
        rw [map_div₀, div_eq_mul_inv]
        have h1 := mul_le_mul_of_nonneg_right (hΔ_unit k)
          (zero_le : 0 ≤ (v.valuation K (seriesDiscCoeff c d ν))⁻¹)
        rwa [mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr hΔ_ne)] at h1
      have hwdiv := (hwv _).mpr hdiv
      rw [map_div₀, map_div₀, div_eq_mul_inv] at hwdiv
      have hwb_ne : w.valuation L (algebraMap K L (seriesDiscCoeff c d ν)) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr ((map_ne_zero (algebraMap K L)).mpr hΔ_ne)
      have h2 := mul_le_mul_of_nonneg_right hwdiv
        (zero_le : 0 ≤ w.valuation L (algebraMap K L (seriesDiscCoeff c d ν)))
      rwa [mul_assoc, inv_mul_cancel₀ hwb_ne, mul_one, one_mul] at h2
    have hrootL : ∀ M, (Polynomial.X : Polynomial L) ^ M ∣ (bivTrunc cL M d).eval (seqTrunc yL M) := by
      intro M
      rw [hbiv_map M]
      have htruncL : seqTrunc yL M = (seqTrunc y M).map (algebraMap K L) := by
        ext k
        rw [Polynomial.coeff_map, seqTrunc_coeff, seqTrunc_coeff]
        split_ifs <;> simp [yL]
      rw [htruncL]
      change (Polynomial.X : Polynomial L) ^ M ∣
        ((bivTrunc c M d).map (Polynomial.mapRingHom (algebraMap K L))).eval
          ((Polynomial.mapRingHom (algebraMap K L)) (seqTrunc y M))
      rw [Polynomial.eval_map_apply]
      obtain ⟨q, hq⟩ := hroot M
      refine ⟨(Polynomial.mapRingHom (algebraMap K L)) q, ?_⟩
      rw [hq, map_mul, map_pow]
      simp [Polynomial.coe_mapRingHom]
    -- Step 2: Analyze the roots of `G₀_L = (bivTrunc cL 1 d).map (evalRingHom 0)` over `L`.
    let G₀L : Polynomial L := (bivTrunc cL 1 d).map (Polynomial.evalRingHom 0)
    have hG₀L_eq : G₀L = G₀.map (algebraMap K L) := by
      ext j
      simp only [G₀L, G₀, bivTrunc_eval_zero _ (le_refl 1), Polynomial.coeff_map,
        Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp [cL]
    have hG₀L_mon : G₀L.Monic := by
      rw [hG₀L_eq]
      have hG₀_m : G₀.Monic := (bivTrunc_monic hc_mon (le_refl 1)).map (Polynomial.evalRingHom 0)
      exact hG₀_m.map (algebraMap K L)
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
      simp only [G₀L, bivTrunc_eval_zero _ (le_refl 1), Polynomial.finsetSum_coeff,
        Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single d]
      · simp [hcL_mon.1 0]
      · intro i _ hi; simp [hi]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    have hG₀L_v : ∀ j, w.valuation L (G₀L.coeff j) ≤ 1 := by
      intro j
      simp only [G₀L, bivTrunc_eval_zero _ (le_refl 1), Polynomial.finsetSum_coeff,
        Polynomial.coeff_monomial]
      by_cases hj : j ≤ d
      · rw [Finset.sum_eq_single j]
        · simp [hcL_val j 0]
        · intro i _ hi; simp [hi]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
      · rw [Finset.sum_eq_zero]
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
    -- Step 3: Partition `R` into the residue cluster `I` of `yL 0` and complement `J`.
    classical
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
    -- Step 4: Obtain the uniform radius bound over `L`, then pull back to `K`.
    have hbound_L : ∃ B_L : WithZero (Multiplicative ℤ),
        ∀ n : ℕ, w.valuation L (yL n) *
          (w.valuation L (((d.factorial : K) ^ (C * (d + ν + 1) ^ e) |> algebraMap K L))) ^ n ≤ B_L := by
      by_cases hJ0 : J = 0
      · -- Case A: Single residue cluster. Shift `Y ↦ Y + yL 0` and apply `hsc`.
        have hRI : R = I := by rw [hR_add, hJ0, add_zero]
        obtain ⟨c₁, hc₁_mon, hc₁_val, hc₁_map0, _, hc₁_ne, hc₁_lt, hc₁_unit, hc₁_root⟩ :=
          series_y_shift_unitDisc (w.valuation L) hcL_mon hcL_val (hR_int (yL 0) hy0_mem)
            hΔL_ne hΔL_lt hΔL_unit hrootL
        let y₁ : ℕ → L := fun n => if n = 0 then 0 else yL n
        have hc₁_lt_one : ∀ j < d, w.valuation L (c₁ j 0) < 1 := by
          let S : Multiset L := I.map (fun a => a - yL 0)
          have hS_lt : ∀ a ∈ S, w.valuation L a < 1 := by
            intro a ha
            obtain ⟨b, hbI, rfl⟩ := Multiset.mem_map.mp ha
            exact hI_lt b hbI
          have hS_card : S.card = d := by rw [Multiset.card_map, ← hRI, hR_card]
          have hcomp_linProd : G₀L.comp (Polynomial.X + Polynomial.C (yL 0)) = linProd S := by
            rw [hG₀L_prod, hRI]
            have hlin : ∀ T : Multiset L,
                (linProd T).comp (Polynomial.X + Polynomial.C (yL 0)) =
                  linProd (T.map (fun a => a - yL 0)) := by
              intro T
              induction T using Multiset.induction_on with
              | empty => simp [linProd_zero]
              | cons a T ihT =>
                rw [linProd_cons, Multiset.map_cons, linProd_cons, Polynomial.mul_comp, ihT,
                  Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
                congr 1
                rw [Polynomial.C_sub]
                ring
            exact hlin I
          intro j hj
          have hcoeff : ((bivTrunc c₁ 1 d).map (Polynomial.evalRingHom 0)).coeff j = c₁ j 0 := by
            rw [bivTrunc_eval_zero c₁ (le_refl 1), Polynomial.finsetSum_coeff]
            rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hi; rw [Polynomial.coeff_monomial, ite_eq_right hi]
            · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
          rw [← hcoeff, hc₁_map0, hcomp_linProd]
          exact linProd_coeff_lt_one (w.valuation L) S hS_lt j (by omega)
        obtain ⟨B₁, hB₁⟩ := hsc L w d ν c₁ y₁ hd hc₁_mon hc₁_val rfl hc₁_lt_one
          hc₁_ne hc₁_lt hc₁_unit hc₁_root
        refine ⟨max B₁ 1, fun n => ?_⟩
        cases n with
        | zero =>
          rw [pow_zero, mul_one]
          exact le_trans (hR_int (yL 0) hy0_mem) (le_max_right B₁ 1)
        | succ n =>
          have hy_eq : yL (n + 1) = y₁ (n + 1) := by simp [y₁]
          have hcast : (algebraMap K L ((d.factorial : K) ^ (C * (d + ν + 1) ^ e))) =
              (d.factorial : L) ^ (C * (d + ν + 1) ^ e) := by simp
          rw [hy_eq, hcast]
          exact le_trans (hB₁ (n + 1)) (le_max_left B₁ 1)
      · -- Case B: Multiple clusters (`J ≠ 0`). Hensel split to degree `I.card < d` and apply IH.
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
        have hF₀m : F₀.Monic := linProd_monic I
        have hH₀m : H₀.Monic := linProd_monic J
        have hF₀d : F₀.natDegree = I.card := linProd_natDegree I
        have hH₀d : H₀.natDegree = J.card := linProd_natDegree J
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
            (bivTrunc cL M (I.card + J.card)).eval (seqTrunc yL M) := by
          rwa [hcard_sum]
        have hΔL_ne' : seriesDiscCoeff cL (I.card + J.card) ν ≠ 0 := by rwa [hcard_sum]
        have hΔL_lt' : ∀ k < ν, seriesDiscCoeff cL (I.card + J.card) k = 0 := by rwa [hcard_sum]
        have hΔL_unit' : ∀ k, w.valuation L (seriesDiscCoeff cL (I.card + J.card) k) ≤
            w.valuation L (seriesDiscCoeff cL (I.card + J.card) ν) := by rwa [hcard_sum]
        obtain ⟨cF, _, ν_F, hνF_le, hcF_mon, hcF_val, _, hcF_root, hF_ne, hF_lt, hF_unit⟩ :=
          hensel_lift_series (w.valuation L) hI_pos hJ_pos hcL_mon' hcL_val
            hF₀m hH₀m hF₀d hH₀d hF₀v hH₀v hsplit hres hrootL' hF₀_y0 hΔL_ne' hΔL_lt' hΔL_unit'
        obtain ⟨B_F, hB_F⟩ := ih I.card (by omega) L w ν_F cF yL hI_pos hcF_mon hcF_val
          hF_ne hF_lt hF_unit hcF_root
        refine ⟨B_F, fun n => ?_⟩
        -- Monotonicity of radius: `I.card! ∣ d!` and `I.card + ν_F + 1 ≤ d + ν + 1`.
        have hfac_dvd : I.card.factorial ∣ d.factorial := Nat.factorial_dvd_factorial (by omega)
        obtain ⟨q_fac, hq_fac⟩ := hfac_dvd
        have hfac_le : w.valuation L (d.factorial : L) ≤ w.valuation L (I.card.factorial : L) := by
          rw [hq_fac, Nat.cast_mul, map_mul]
          calc w.valuation L (I.card.factorial : L) * w.valuation L (q_fac : L)
              ≤ w.valuation L (I.card.factorial : L) * 1 :=
                mul_le_mul_of_nonneg_left (val_natCast_le_one (w.valuation L) q_fac) zero_le
            _ = w.valuation L (I.card.factorial : L) := mul_one _
        have hexp_le : C * (I.card + ν_F + 1) ^ e ≤ C * (d + ν + 1) ^ e :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) e)
        have hrad_le :
            w.valuation L (algebraMap K L ((d.factorial : K) ^ (C * (d + ν + 1) ^ e))) ≤
              w.valuation L ((I.card.factorial : L) ^ (C * (I.card + ν_F + 1) ^ e)) := by
          have hcast : algebraMap K L ((d.factorial : K) ^ (C * (d + ν + 1) ^ e)) =
              (d.factorial : L) ^ (C * (d + ν + 1) ^ e) := by simp
          rw [hcast, map_pow, map_pow]
          calc w.valuation L (d.factorial : L) ^ (C * (d + ν + 1) ^ e)
              ≤ w.valuation L (I.card.factorial : L) ^ (C * (d + ν + 1) ^ e) :=
                pow_le_pow_left' hfac_le _
            _ ≤ w.valuation L (I.card.factorial : L) ^ (C * (I.card + ν_F + 1) ^ e) :=
                pow_le_pow_of_le_one_series (val_natCast_le_one (w.valuation L) I.card.factorial) hexp_le
        calc w.valuation L (yL n) *
              (w.valuation L (algebraMap K L ((d.factorial : K) ^ (C * (d + ν + 1) ^ e)))) ^ n
            ≤ w.valuation L (yL n) *
              (w.valuation L ((I.card.factorial : L) ^ (C * (I.card + ν_F + 1) ^ e))) ^ n :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left' hrad_le n) zero_le
          _ ≤ B_F := hB_F n
    obtain ⟨B_L, hB_L⟩ := hbound_L
    have hr_ne : ((d.factorial : K) ^ (C * (d + ν + 1) ^ e)) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
    exact pullback_radius_bound_of_prime_over v w hwv hr_ne hB_L

/-- `SeriesUnitDiscRadiusHyp` implies `UnitDiscriminantRadiusHyp`. -/
theorem unitDiscriminantRadiusHyp_of_series (h : SeriesUnitDiscRadiusHyp) :
    UnitDiscriminantRadiusHyp := by
  obtain ⟨C, e, hser⟩ := h
  refine ⟨C, e, ?_⟩
  intro K _ _ v d ν G y hd hmon hdeg hG hδ_ne hδ_lt hunit hroot
  let c := polyToSeries G
  have hc_mon : IsMonicSeries c d := isMonicSeries_polyToSeries hmon hdeg
  have hc_val : ∀ j k, v.valuation K (c j k) ≤ 1 := hG
  have hΔ_ne : seriesDiscCoeff c d ν ≠ 0 := by
    rw [seriesDiscCoeff_polyToSeries hdeg]; exact hδ_ne
  have hΔ_lt : ∀ k < ν, seriesDiscCoeff c d k = 0 := fun k hk => by
    rw [seriesDiscCoeff_polyToSeries hdeg]; exact hδ_lt k hk
  have hΔ_unit : ∀ k, v.valuation K (seriesDiscCoeff c d k) ≤
      v.valuation K (seriesDiscCoeff c d ν) := fun k => by
    rw [seriesDiscCoeff_polyToSeries hdeg, seriesDiscCoeff_polyToSeries hdeg]; exact hunit k
  have hc_root : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M) :=
    fun M => (polyToSeries_root_iff hdeg M).mp (hroot M)
  exact hser K v d ν c y hd hc_mon hc_val hΔ_ne hΔ_lt hΔ_unit hc_root

end SingleClusterReduction

end Smale5
