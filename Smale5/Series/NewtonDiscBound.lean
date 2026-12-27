/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import Smale5.Series.GaussNormDisk

/-! # Newton slopes and the discriminant

Reduction modulo the maximal ideal bounds the slopes contributing to the discriminant.
The estimates also treat pure radicals and changes of disk.
-/

namespace Smale5

open Polynomial IsDedekindDomain NumberField

section ValMaxIdealAndDiscCongr

/-- Local helper: ring homomorphisms commute with the Sylvester resultant. -/
private lemma map_resultant_hom_ndb {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f g : Polynomial R) (m n : ℕ) :
    φ (f.resultant g m n) = (f.map φ).resultant (g.map φ) m n := by
  rw [Polynomial.resultant, Polynomial.resultant, RingHom.map_det]
  congr 1
  funext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.sylvester, Matrix.of_apply]
  refine Fin.addCases (fun c => ?_) (fun c => ?_) j <;>
    simp only [Fin.addCases_left, Fin.addCases_right] <;>
    split_ifs <;> simp [Polynomial.coeff_map]

/-- Local helper: mapping a bivariate truncation along a ring homomorphism `φ : R →+* S`. -/
private lemma bivTrunc_map_ndb {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (c : ℕ → ℕ → R) (M d : ℕ) :
    (bivTrunc c M d).map (Polynomial.mapRingHom φ) =
      bivTrunc (fun j k => φ (c j k)) M d := by
  ext j k
  rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
    bivTrunc_coeff_coeff, bivTrunc_coeff_coeff]
  split_ifs <;> simp

/-- Local helper: `seriesDiscCoeff` commutes with any ring homomorphism `φ : R →+* S`. -/
private lemma map_seriesDiscCoeff_ndb {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (c : ℕ → ℕ → R) (d k : ℕ) :
    φ (seriesDiscCoeff c d k) = seriesDiscCoeff (fun j l => φ (c j l)) d k := by
  unfold seriesDiscCoeff
  rw [← Polynomial.coeff_map, ← Polynomial.coe_mapRingHom,
    map_resultant_hom_ndb (Polynomial.mapRingHom φ),
    ← Polynomial.derivative_map, bivTrunc_map_ndb]

/-- The maximal ideal `𝔪_v = {x ∈ 𝒪_v | v(x) < 1}` of the valuation ring `v.integer`. -/
def valMaxIdeal {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) : Ideal v.integer where
  carrier := { x : v.integer | v (x : K) < 1 }
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    show v ((a : K) + (b : K)) < 1
    exact lt_of_le_of_lt (v.map_add (a : K) (b : K)) (max_lt ha hb)
  smul_mem' := by
    intro r x hx
    show v ((r : K) * (x : K)) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right r.2 zero_le) hx

lemma mem_valMaxIdeal_iff {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) (x : v.integer) :
    x ∈ valMaxIdeal v ↔ v (x : K) < 1 := Iff.rfl

/-- **Mod-`𝔪_v` Congruence Invariance of `seriesDiscCoeff`**: if two `v`-integral bivariate
series `c₁, c₂` agree modulo `𝔪_v` for all `j ≤ d` and `l ≤ k`, then their `k`-th
discriminant coefficients agree modulo `𝔪_v`. -/
theorem val_seriesDiscCoeff_sub_lt_one {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    {c₁ c₂ : ℕ → ℕ → K} {d k : ℕ}
    (hc₁ : ∀ j k, v (c₁ j k) ≤ 1)
    (hc₂ : ∀ j k, v (c₂ j k) ≤ 1)
    (hcongr : ∀ j ≤ d, ∀ l ≤ k, v (c₁ j l - c₂ j l) < 1) :
    v (seriesDiscCoeff c₁ d k - seriesDiscCoeff c₂ d k) < 1 := by
  let c₁' : ℕ → ℕ → v.integer := fun j l => ⟨c₁ j l, hc₁ j l⟩
  let c₂' : ℕ → ℕ → v.integer := fun j l => ⟨c₂ j l, hc₂ j l⟩
  let ι : v.integer →+* K := Subring.subtype v.integer
  let π : v.integer →+* v.integer ⧸ valMaxIdeal v := Ideal.Quotient.mk (valMaxIdeal v)
  have h1 : seriesDiscCoeff c₁ d k = ι (seriesDiscCoeff c₁' d k) := by
    rw [map_seriesDiscCoeff_ndb]; rfl
  have h2 : seriesDiscCoeff c₂ d k = ι (seriesDiscCoeff c₂' d k) := by
    rw [map_seriesDiscCoeff_ndb]; rfl
  have hbiv_eq : bivTrunc (fun j l => π (c₁' j l)) (k + 1) d =
      bivTrunc (fun j l => π (c₂' j l)) (k + 1) d := by
    ext j l
    rw [bivTrunc_coeff_coeff, bivTrunc_coeff_coeff]
    split_ifs with h
    · rw [Ideal.Quotient.eq]
      exact hcongr j h.1 l (Nat.lt_succ_iff.mp h.2)
    · rfl
  have hπ_eq : π (seriesDiscCoeff c₁' d k) = π (seriesDiscCoeff c₂' d k) := by
    rw [map_seriesDiscCoeff_ndb, map_seriesDiscCoeff_ndb]
    unfold seriesDiscCoeff
    rw [hbiv_eq]
  have hmem : seriesDiscCoeff c₁' d k - seriesDiscCoeff c₂' d k ∈ valMaxIdeal v :=
    Ideal.Quotient.eq.mp hπ_eq
  rw [h1, h2]
  exact hmem

/-- Corollary: if `c₁ ≡ c₂ (mod 𝔪_v)` up to `(d, k)` and `v (Δ_{c₂, k}) < 1`, then
`v (Δ_{c₁, k}) < 1`. -/
theorem val_seriesDiscCoeff_lt_one_of_congr {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    {c₁ c₂ : ℕ → ℕ → K} {d k : ℕ}
    (hc₁ : ∀ j k, v (c₁ j k) ≤ 1)
    (hc₂ : ∀ j k, v (c₂ j k) ≤ 1)
    (hcongr : ∀ j ≤ d, ∀ l ≤ k, v (c₁ j l - c₂ j l) < 1)
    (hlt₂ : v (seriesDiscCoeff c₂ d k) < 1) :
    v (seriesDiscCoeff c₁ d k) < 1 := by
  have hsub := val_seriesDiscCoeff_sub_lt_one v hc₁ hc₂ hcongr
  have heq : seriesDiscCoeff c₁ d k =
      (seriesDiscCoeff c₁ d k - seriesDiscCoeff c₂ d k) + seriesDiscCoeff c₂ d k := by ring
  rw [heq]
  exact lt_of_le_of_lt (v.map_add _ _) (max_lt hsub hlt₂)

end ValMaxIdealAndDiscCongr

section UnconditionalDiscTransformIdentities

/-- Unconditional discriminant identity for `T`-ramification `seriesRamifyT e c` (`e ≥ 1`),
requiring no formal root or non-vanishing hypothesis. -/
theorem seriesDiscCoeff_seriesRamifyT_eq {K : Type*} [Field K]
    {e d : ℕ} (he : 1 ≤ e) (c : ℕ → ℕ → K) (k : ℕ) :
    seriesDiscCoeff (seriesRamifyT e c) d k =
      if e ∣ k then seriesDiscCoeff c d (k / e) else 0 := by
  let c₁ := seriesRamifyT e c
  let φ : Polynomial K →+* Polynomial K := ((Polynomial.X : Polynomial K) ^ e).compRingHom
  have hk_lt : k < e * (k + 1) := by nlinarith
  rw [← seriesDiscCoeff_eq_trunc c₁ hk_lt, bivTrunc_seriesRamifyT he c (k + 1) d]
  have hmap_res :
      ((bivTrunc c (k + 1) d).map φ).resultant ((bivTrunc c (k + 1) d).map φ).derivative d (d - 1) =
        φ ((bivTrunc c (k + 1) d).resultant (bivTrunc c (k + 1) d).derivative d (d - 1)) := by
    rw [Polynomial.derivative_map, ← map_resultant_hom_ndb φ]
  rw [hmap_res]
  set P := (bivTrunc c (k + 1) d).resultant (bivTrunc c (k + 1) d).derivative d (d - 1)
  have hφ_coeff : ∀ m, (φ P).coeff m = if e ∣ m then P.coeff (m / e) else 0 := by
    intro m
    have hφ_eq : φ P = P.comp ((Polynomial.X : Polynomial K) ^ e) := rfl
    rw [hφ_eq, Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
    by_cases hdvd : e ∣ m
    · rcases hdvd with ⟨r, hr⟩
      rw [ite_eq_left (hr ▸ dvd_mul_right e r)]
      have hdiv : m / e = r := by rw [hr]; exact Nat.mul_div_right r (by omega)
      rw [hdiv]
      by_cases hrmem : r ∈ P.support
      · rw [Finset.sum_eq_single r]
        · rw [Polynomial.coeff_C_mul, ← pow_mul, hr, Polynomial.coeff_X_pow_self, mul_one]
        · intro b _ hbr
          rw [Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow]
          have hne : m ≠ e * b := by
            intro heq; apply hbr
            have : e * r = e * b := by omega
            exact (Nat.mul_right_inj (by omega : e ≠ 0)).mp this |>.symm
          rw [ite_eq_right hne, mul_zero]
        · intro hnot; exact False.elim (hnot hrmem)
      · rw [Polynomial.notMem_support_iff.mp hrmem, Finset.sum_eq_zero]
        intro b hb
        rw [Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow]
        have hne : m ≠ e * b := by
          intro heq
          have : r = b := (Nat.mul_right_inj (by omega : e ≠ 0)).mp (by omega)
          exact hrmem (this ▸ hb)
        rw [ite_eq_right hne, mul_zero]
    · rw [ite_eq_right hdvd, Finset.sum_eq_zero]
      intro b _
      rw [Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow]
      have hne : m ≠ e * b := by
        intro heq; exact hdvd ⟨b, heq⟩
      rw [ite_eq_right hne, mul_zero]
  rw [hφ_coeff k]
  by_cases hdvd : e ∣ k
  · rcases hdvd with ⟨r, rfl⟩
    have hr_div : e * r / e = r := Nat.mul_div_right r (by omega)
    have hr_lt : r < e * r + 1 := by nlinarith
    rw [ite_eq_left (dvd_mul_right e r), ite_eq_left (dvd_mul_right e r), hr_div,
      ← seriesDiscCoeff_eq_trunc c hr_lt]
  · rw [ite_eq_right hdvd, ite_eq_right hdvd]

/-- Local helper: Sylvester diagonal conjugation for `seriesBlowupY` without `hroot` or `hΔ_ne`. -/
private lemma blowup_disc_shift_dvd_ndb {K : Type*} [Field K]
    {a d : ℕ} {c : ℕ → ℕ → K}
    (hvan : ∀ j < d, ∀ k < (d - j) * a, c j k = 0) (N : ℕ) :
    let c₁ := seriesBlowupY a d c
    let M := N + d * (d - 1) * a + 1
    let G := bivTrunc c (M + d * a) d
    let G₁ := bivTrunc c₁ (M + d * a) d
    (Polynomial.X : Polynomial K) ^ (M + d * a) ∣
      G.resultant G.derivative d (d - 1) -
        (Polynomial.X : Polynomial K) ^ (d * (d - 1) * a) *
          G₁.resultant G₁.derivative d (d - 1) := by
  intro c₁ M G G₁
  have hpoly_exact : ∀ j, (Polynomial.X : Polynomial K) ^ (M + d * a) ∣
      G.coeff j - (Polynomial.X : Polynomial K) ^ ((d - j) * a) * G₁.coeff j := by
    intro j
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
    · rw [ite_eq_left hj]; exact hpoly_exact j
    · rw [ite_eq_right hj, sub_zero, bivTrunc_coeff, ite_eq_right hj]; exact dvd_zero _
  have hcongr := resultant_congr_mod_X_pow (m := d) (n := d - 1) (M := M + d * a) hGH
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

/-- Unconditional discriminant vanishing below `d * (d - 1) * a` whenever
`∀ j < d, ∀ k < (d - j) * a, c j k = 0`. -/
theorem seriesDiscCoeff_eq_zero_of_blowup_vanish {K : Type*} [Field K]
    {a d : ℕ} {c : ℕ → ℕ → K}
    (hvan : ∀ j < d, ∀ k < (d - j) * a, c j k = 0)
    {k : ℕ} (hk : k < d * (d - 1) * a) :
    seriesDiscCoeff c d k = 0 := by
  have hdvd := blowup_disc_shift_dvd_ndb hvan 0
  have hM_lt : k < 0 + d * (d - 1) * a + 1 + d * a := by omega
  have h0 := (Polynomial.X_pow_dvd_iff.mp hdvd) k hM_lt
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', ite_eq_right (by omega), sub_zero,
    seriesDiscCoeff_eq_trunc c hM_lt] at h0
  exact h0

/-- Unconditional discriminant shift identity for `seriesBlowupY a d c`. -/
theorem seriesDiscCoeff_seriesBlowupY_eq {K : Type*} [Field K]
    {a d : ℕ} {c : ℕ → ℕ → K}
    (hvan : ∀ j < d, ∀ k < (d - j) * a, c j k = 0) (k : ℕ) :
    seriesDiscCoeff (seriesBlowupY a d c) d k = seriesDiscCoeff c d (k + d * (d - 1) * a) := by
  have hdvd := blowup_disc_shift_dvd_ndb hvan k
  have hM_lt : k + d * (d - 1) * a < k + d * (d - 1) * a + 1 + d * a := by omega
  have h0 := (Polynomial.X_pow_dvd_iff.mp hdvd) (k + d * (d - 1) * a) hM_lt
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', ite_eq_left (by omega),
    Nat.add_sub_cancel, seriesDiscCoeff_eq_trunc c hM_lt,
    seriesDiscCoeff_eq_trunc (seriesBlowupY a d c) (by omega)] at h0
  exact (sub_eq_zero.mp h0).symm

end UnconditionalDiscTransformIdentities

section GeneralNewtonSlopeDiscBound

/-- **General-Degree Mod-`𝔪_v` Newton-Slope Discriminant Lower Bound**:
for any `v`-integral series `c` of degree `d` and positive integers `a, m ≥ 1`, if every
unit coefficient `c j k` (`j < d`, `v (c j k) = 1`) lies on or above the Newton line of
slope `a / m` (`a * (d - j) ≤ m * k`), then every discriminant coefficient `Δ_k` with
`m * k < d * (d - 1) * a` lies in `𝔪_v` (`v (Δ_k) < 1`).

The proof zeros out all coefficients strictly below the slope line (leaving `c` unchanged
modulo `𝔪_v`), ramifies `T = U^m` to turn the rational slope `a / m` into the integer
blowup parameter `a`, applies `seriesDiscCoeff_eq_zero_of_blowup_vanish`, and transfers
the vanishing back modulo `𝔪_v` via `val_seriesDiscCoeff_lt_one_of_congr`. -/
theorem series_mod_m_disc_lt_one_of_lt_newton_slope {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    {d a m : ℕ} {c : ℕ → ℕ → K}
    (hm : 1 ≤ m)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hslope : ∀ j < d, ∀ k, v (c j k) = 1 → a * (d - j) ≤ m * k)
    {k : ℕ} (hk : m * k < d * (d - 1) * a) :
    v (seriesDiscCoeff c d k) < 1 := by
  let c₂ : ℕ → ℕ → K := fun j l => if j < d ∧ m * l < a * (d - j) then 0 else c j l
  have hc₂_val : ∀ j l, v (c₂ j l) ≤ 1 := by
    intro j l; simp only [c₂]; split_ifs
    · simp
    · exact hc_val j l
  have hcongr : ∀ j ≤ d, ∀ l ≤ k, v (c j l - c₂ j l) < 1 := by
    intro j _ l _
    simp only [c₂]
    split_ifs with h
    · rw [sub_zero]
      exact lt_of_le_of_ne (hc_val j l) fun heq => by
        have := hslope j h.1 l heq; omega
    · rw [sub_self, map_zero]; exact zero_lt_one
  let c₃ := seriesRamifyT m c₂
  have hvan₃ : ∀ j < d, ∀ l < (d - j) * a, c₃ j l = 0 := by
    intro j hj l hl
    simp only [c₃, seriesRamifyT]
    split_ifs with hdvd
    · rcases hdvd with ⟨q, hq⟩
      have hdiv : m * q / m = q := Nat.mul_div_right q (by omega)
      rw [hq, hdiv]
      simp only [c₂]
      rw [ite_eq_left ⟨hj, by nlinarith⟩]
    · rfl
  have hΔ₃_zero : seriesDiscCoeff c₃ d (m * k) = 0 :=
    seriesDiscCoeff_eq_zero_of_blowup_vanish hvan₃ hk
  have hΔ₂_zero : seriesDiscCoeff c₂ d k = 0 := by
    have hram := seriesDiscCoeff_seriesRamifyT_eq (d := d) hm c₂ (m * k)
    rw [ite_eq_left (dvd_mul_right m k), Nat.mul_div_right k (by omega)] at hram
    rw [← hram, hΔ₃_zero]
  exact val_seriesDiscCoeff_lt_one_of_congr v hc_val hc₂_val hcongr
    (by rw [hΔ₂_zero, map_zero]; exact zero_lt_one)

/-- Corollary: if `v (Δ_ν) = 1` under the Newton-slope hypothesis, then
`d * (d - 1) * a ≤ m * ν`. -/
theorem series_unit_disc_nu_ge_newton_slope {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    {d a m ν : ℕ} {c : ℕ → ℕ → K}
    (hm : 1 ≤ m)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hslope : ∀ j < d, ∀ k, v (c j k) = 1 → a * (d - j) ≤ m * k)
    (hΔ_u : v (seriesDiscCoeff c d ν) = 1) :
    d * (d - 1) * a ≤ m * ν := by
  by_contra hlt
  push Not at hlt
  have h := series_mod_m_disc_lt_one_of_lt_newton_slope v hm hc_val hslope hlt
  exact ne_of_lt h hΔ_u

/-- **Single-Cluster Discriminant Lower Bound**: for any `v`-integral series of degree
`d ≥ 2` whose reduction modulo `𝔪_v` at `T = 0` has a single cluster at `0`
(`∀ j < d, v (c j 0) < 1`), every discriminant coefficient `Δ_k` with `k < d - 1`
satisfies `v (Δ_k) < 1`. -/
theorem series_mod_m_disc_lt_one_of_lt_deg_pred {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    {d : ℕ} {c : ℕ → ℕ → K}
    (hd : 1 ≤ d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hc0 : ∀ j < d, v (c j 0) < 1)
    {k : ℕ} (hk : k < d - 1) :
    v (seriesDiscCoeff c d k) < 1 := by
  refine series_mod_m_disc_lt_one_of_lt_newton_slope v (a := 1) (m := d) hd hc_val ?_ ?_
  · intro j hj l hl
    rcases Nat.eq_zero_or_pos l with rfl | hl_pos
    · exact absurd hl (ne_of_lt (hc0 j hj))
    · have : 1 * (d - j) ≤ d := by omega
      have : d ≤ d * l := Nat.le_mul_of_pos_right d hl_pos
      omega
  · nlinarith

/-- Corollary: for any single-cluster `v`-integral series of degree `d ≥ 1`, if
`v (Δ_ν) = 1`, then `d - 1 ≤ ν`. -/
theorem series_unit_disc_nu_ge_deg_pred {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    {d ν : ℕ} {c : ℕ → ℕ → K}
    (hd : 1 ≤ d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hc0 : ∀ j < d, v (c j 0) < 1)
    (hΔ_u : v (seriesDiscCoeff c d ν) = 1) :
    d - 1 ≤ ν := by
  by_contra hlt
  push Not at hlt
  exact ne_of_lt (series_mod_m_disc_lt_one_of_lt_deg_pred v hd hc_val hc0 hlt) hΔ_u

end GeneralNewtonSlopeDiscBound

section PureRadicalAndCubicIntegrality

/-- Local helper: `(seqTrunc y M) ^ m` has `k`-th coefficient `cauchyPow y m k` for `k < M`. -/
private lemma coeff_seqTrunc_pow_ndb {K : Type*} [Field K] (y : ℕ → K) (M m : ℕ) :
    ∀ k < M, ((seqTrunc y M) ^ m).coeff k = cauchyPow y m k := by
  induction m with
  | zero =>
    intro k _
    simp only [pow_zero, Polynomial.coeff_one, cauchyPow]
  | succ m ih =>
    intro k hk
    rw [pow_succ, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => ((seqTrunc y M) ^ m).coeff a * (seqTrunc y M).coeff b) k,
      cauchyPow, cauchyMul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [ih i (by omega), seqTrunc_coeff, ite_eq_left (by omega)]

/-- Local helper: `cauchyPow y m` vanishes below `m * r` if `y` vanishes below `r`. -/
private lemma cauchyPow_eq_zero_of_lt_ndb {K : Type*} [Field K] {y : ℕ → K} {r m k : ℕ}
    (hy : ∀ i < r, y i = 0) (hk : k < m * r) : cauchyPow y m k = 0 := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    rw [cauchyPow, cauchyMul]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases h2 : k - i < r
    · rw [hy (k - i) h2, mul_zero]
    · have hmul : (m + 1) * r = m * r + r := by ring
      rw [ih (by omega), zero_mul]

/-- Local helper: leading coefficient of `cauchyPow y m` at `m * r`. -/
private lemma cauchyPow_leading_ndb {K : Type*} [Field K] {y : ℕ → K} {r : ℕ}
    (hy : ∀ i < r, y i = 0) (m : ℕ) :
    cauchyPow y m (m * r) = y r ^ m := by
  induction m with
  | zero => simp [cauchyPow]
  | succ m ih =>
    have hmul : (m + 1) * r = m * r + r := by ring
    rw [hmul, cauchyPow, cauchyMul_leading (fun k hk => cauchyPow_eq_zero_of_lt_ndb hy hk) hy,
      ih, pow_succ]

/-- Local helper: `cauchyPow y m` is bounded by `B ^ m` up to index `n` when `v (y i) ≤ B` for
all `i ≤ n`. -/
private lemma val_cauchyPow_le_of_le_ndb {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    {y : ℕ → K} {n : ℕ} {B : Γ₀}
    (hy : ∀ i ≤ n, v (y i) ≤ B) (m : ℕ) :
    ∀ k ≤ n, v (cauchyPow y m k) ≤ B ^ m := by
  induction m with
  | zero =>
    intro k _
    simp only [cauchyPow, pow_zero]
    split_ifs <;> simp
  | succ m ih =>
    intro k hk
    rw [cauchyPow, cauchyMul, pow_succ]
    refine v.map_sum_le fun i hi => ?_
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [map_mul]
    exact mul_le_mul' (ih i (by omega)) (hy (k - i) (by omega))

/-- Local helper: linearization of `cauchyPow y m (n + 1)` around `m * y 0 ^ (m - 1) * y (n + 1)`.
If `v (y i) ≤ v (y 0)` for all `i ≤ n`, then the remainder has valuation `≤ v (y 0) ^ m`. -/
private lemma val_cauchyPow_linear_rem_le_ndb {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    {y : ℕ → K} {n : ℕ}
    (hy : ∀ i ≤ n, v (y i) ≤ v (y 0)) :
    ∀ m ≥ 1, v (cauchyPow y m (n + 1) - (m : K) * y 0 ^ (m - 1) * y (n + 1)) ≤ v (y 0) ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.reduceAdd, cauchyPow, cauchyMul, Nat.sub_self, pow_zero, Nat.cast_one,
        one_mul]
      have hsum : (∑ i ∈ Finset.range (n + 1 + 1), (if i = 0 then (1 : K) else 0) * y (n + 1 - i)) =
          y (n + 1) := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro i _ hi; simp [hi]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
      rw [hsum, sub_self, map_zero]
      exact zero_le
    | succ m' =>
      set m := m' + 1
      have hm_ge : 1 ≤ m := by omega
      have hih := ih hm_ge
      set R := cauchyPow y m (n + 1) - (m : K) * y 0 ^ (m - 1) * y (n + 1)
      have hcm : cauchyPow y m (n + 1) = (m : K) * y 0 ^ (m - 1) * y (n + 1) + R := by
        simp [R]
      have hsplit : cauchyPow y (m + 1) (n + 1) =
          cauchyPow y m (n + 1) * y 0 + cauchyPow y m 0 * y (n + 1) +
            ∑ i ∈ (Finset.range (n + 1 + 1)).filter (fun i => i ≠ 0 ∧ i ≠ n + 1),
              cauchyPow y m i * y (n + 1 - i) := by
        rw [cauchyPow, cauchyMul]
        have hmem1 : n + 1 ∈ Finset.range (n + 1 + 1) := Finset.mem_range.mpr (by omega)
        have hmem2 : 0 ∈ (Finset.range (n + 1 + 1)).erase (n + 1) :=
          Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
        rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2]
        have hfilt : ((Finset.range (n + 1 + 1)).erase (n + 1)).erase 0 =
            (Finset.range (n + 1 + 1)).filter (fun i => i ≠ 0 ∧ i ≠ n + 1) := by
          ext i; simp; tauto
        rw [hfilt, Nat.sub_self, Nat.sub_zero]; ring
      have hc0 : cauchyPow y m 0 = y 0 ^ m := by
        simpa using cauchyPow_leading_ndb (y := y) (r := 0) (fun i hi => by omega) m
      have hpow_m : y 0 ^ (m - 1) * y 0 = y 0 ^ m := by
        rw [← pow_succ, Nat.sub_add_cancel hm_ge]
      have hdiff : cauchyPow y (m + 1) (n + 1) - ((m + 1 : ℕ) : K) * y 0 ^ (m + 1 - 1) * y (n + 1) =
          R * y 0 +
            ∑ i ∈ (Finset.range (n + 1 + 1)).filter (fun i => i ≠ 0 ∧ i ≠ n + 1),
              cauchyPow y m i * y (n + 1 - i) := by
        rw [hsplit, hcm, hc0]
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        calc ((m : K) * y 0 ^ (m - 1) * y (n + 1) + R) * y 0 + y 0 ^ m * y (n + 1) +
              ∑ i ∈ (Finset.range (n + 1 + 1)).filter (fun i => i ≠ 0 ∧ i ≠ n + 1),
                cauchyPow y m i * y (n + 1 - i) - ((m : K) + 1) * y 0 ^ m * y (n + 1)
            = (m : K) * (y 0 ^ (m - 1) * y 0) * y (n + 1) + R * y 0 + y 0 ^ m * y (n + 1) +
              ∑ i ∈ (Finset.range (n + 1 + 1)).filter (fun i => i ≠ 0 ∧ i ≠ n + 1),
                cauchyPow y m i * y (n + 1 - i) - ((m : K) + 1) * y 0 ^ m * y (n + 1) := by ring
          _ = R * y 0 +
              ∑ i ∈ (Finset.range (n + 1 + 1)).filter (fun i => i ≠ 0 ∧ i ≠ n + 1),
                cauchyPow y m i * y (n + 1 - i) := by rw [hpow_m]; ring
      rw [hdiff, pow_succ]
      refine le_trans (v.map_add _ _) (max_le ?_ ?_)
      · rw [map_mul]; exact mul_le_mul_of_nonneg_right hih zero_le
      · refine v.map_sum_le fun i hi => ?_
        have hmem := Finset.mem_filter.mp hi
        have hi_lt : i < n + 1 + 1 := Finset.mem_range.mp hmem.1
        have hi_le : i ≤ n := by omega
        have hni_le : n + 1 - i ≤ n := by omega
        rw [map_mul]
        exact mul_le_mul' (val_cauchyPow_le_of_le_ndb v hy m i hi_le) (hy (n + 1 - i) hni_le)

/-- **General-Degree Tame Pure-Radical Integrality**: if `y` is a formal power-series root
of `Y^d + q(T) = 0` (`d ≥ 1`, `v(d) = 1`) where `q` is unit-leading at `s` with
`v (q s) ≤ 1`, then `d ∣ s`, `y` vanishes below `s / d`, and every coefficient of `y`
satisfies `v (y n) ≤ v (y (s / d)) ≤ 1`. -/
theorem tame_pure_radical_integrality {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    {d s : ℕ} {q y : ℕ → K}
    (hd : 1 ≤ d)
    (hvd : v (d : K) = 1)
    (hq_ul : IsUnitLeading v q s)
    (hq_le : v (q s) ≤ 1)
    (heq : ∀ k, cauchyPow y d k = -q k) :
    d ∣ s ∧ (∀ k < s / d, y k = 0) ∧ ∀ n : ℕ, v (y n) ≤ 1 := by
  have hy_exists_nz : ∃ m, y m ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : cauchyPow y d s = 0 := by
      have hlt : s < d * (s + 1) := by nlinarith
      exact cauchyPow_eq_zero_of_lt_ndb (fun i _ => hall i) hlt
    rw [heq s] at h0
    exact hq_ul.1 (neg_eq_zero.mp h0)
  classical
  let m := Nat.find hy_exists_nz
  have hm_ne : y m ≠ 0 := Nat.find_spec hy_exists_nz
  have hm_lt : ∀ i < m, y i = 0 := fun i hi => by
    by_contra hne; exact Nat.find_min hy_exists_nz hi hne
  have hlead : cauchyPow y d (d * m) = y m ^ d := cauchyPow_leading_ndb hm_lt d
  have hdm_ne : q (d * m) ≠ 0 := by
    intro h0
    have := heq (d * m)
    rw [hlead, h0, neg_zero] at this
    exact pow_ne_zero d hm_ne this
  have hdm_ge : s ≤ d * m := by
    by_contra hlt; push Not at hlt
    exact hdm_ne (hq_ul.2.1 (d * m) hlt)
  have hdm_le : d * m ≤ s := by
    by_contra hgt; push Not at hgt
    have h0 := cauchyPow_eq_zero_of_lt_ndb hm_lt hgt
    rw [heq s] at h0
    exact hq_ul.1 (neg_eq_zero.mp h0)
  have hs_eq : s = d * m := le_antisymm hdm_ge hdm_le
  have hdvd : d ∣ s := ⟨m, hs_eq⟩
  have hdiv : s / d = m := by rw [hs_eq, Nat.mul_div_right m (by omega)]
  have hym_val_pow : v (y m) ^ d = v (q s) := by
    rw [← map_pow, ← hlead, heq (d * m), ← hs_eq, Valuation.map_neg]
  have hym_le_one : v (y m) ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hpow_gt : ∀ k, 1 ≤ k → (1 : Γ₀) < v (y m) ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simpa using hgt
      | succ k _ ih =>
        rw [pow_succ]
        exact lt_of_lt_of_le hgt (by simpa using mul_le_mul_of_nonneg_right (le_of_lt ih) zero_le)
    exact not_lt_of_ge hq_le (hym_val_pow ▸ hpow_gt d hd)
  -- Shift `y₁ n = y (n + m)` and `q₁ k = q (k + d * m)` and prove `v (y₁ n) ≤ v (y₁ 0)`.
  let y₁ : ℕ → K := fun n => y (n + m)
  let q₁ : ℕ → K := fun k => q (k + d * m)
  have hc_shift : ∀ k, cauchyPow y₁ d k = -q₁ k := by
    intro k
    have hpow_shift : ∀ j l, cauchyPow y₁ j l = cauchyPow y j (l + j * m) := by
      intro j
      induction j with
      | zero => intro l; simp [cauchyPow]
      | succ j ih =>
        intro l
        rw [cauchyPow, cauchyPow, cauchyMul, cauchyMul]
        have hsum_eq : ∑ i ∈ Finset.range (l + (j + 1) * m + 1),
              cauchyPow y j i * y (l + (j + 1) * m - i) =
            ∑ i ∈ (Finset.range (l + (j + 1) * m + 1)).filter
              (fun i => j * m ≤ i ∧ i ≤ l + j * m),
              cauchyPow y j i * y (l + (j + 1) * m - i) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi_le : i ≤ l + (j + 1) * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          split_ifs with h
          · rfl
          · by_cases h1 : i < j * m
            · rw [cauchyPow_eq_zero_of_lt_ndb hm_lt h1, zero_mul]
            · have h2 : l + (j + 1) * m - i < m := by
                have : l + (j + 1) * m = l + j * m + m := by ring
                omega
              rw [hm_lt _ h2, mul_zero]
        rw [hsum_eq]
        refine Finset.sum_bij (fun i _ => i + j * m) ?_ ?_ ?_ ?_
        · intro i hi
          have hi_le : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ⟨Nat.le_add_left _ _, by omega⟩⟩
          have : (j + 1) * m = j * m + m := by ring
          omega
        · intro i₁ _ i₂ _ heq'; omega
        · intro z hz
          have hmem := Finset.mem_filter.mp hz
          refine ⟨z - j * m, Finset.mem_range.mpr (by omega), Nat.sub_add_cancel hmem.2.1⟩
        · intro i hi
          have hi_le : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [ih i]
          have hsub : l + (j + 1) * m - (i + j * m) = (l - i) + m := by
            have : (j + 1) * m = j * m + m := by ring
            omega
          rw [hsub]
    rw [hpow_shift d k, heq (k + d * m)]
  have hy₁_le : ∀ n, v (y₁ n) ≤ v (y₁ 0) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact le_refl _
      | succ n' =>
        have hle_prev : ∀ i ≤ n', v (y₁ i) ≤ v (y₁ 0) := fun i hi => ih i (by omega)
        have hrem := val_cauchyPow_linear_rem_le_ndb v hle_prev d hd
        have hq₁_le : v (q₁ (n' + 1)) ≤ v (y₁ 0) ^ d := by
          have h0 : v (y₁ 0) ^ d = v (q s) := by simpa [y₁] using hym_val_pow
          rw [h0]
          exact hq_ul.2.2 (n' + 1 + d * m)
        have hlin_le : v ((d : K) * y₁ 0 ^ (d - 1) * y₁ (n' + 1)) ≤ v (y₁ 0) ^ d := by
          have heq_lin : (d : K) * y₁ 0 ^ (d - 1) * y₁ (n' + 1) =
              cauchyPow y₁ d (n' + 1) -
                (cauchyPow y₁ d (n' + 1) - (d : K) * y₁ 0 ^ (d - 1) * y₁ (n' + 1)) := by ring
          rw [heq_lin]
          refine le_trans (v.map_sub _ _) (max_le ?_ hrem)
          rw [hc_shift (n' + 1), Valuation.map_neg]
          exact hq₁_le
        rw [map_mul, map_mul, hvd, one_mul, map_pow] at hlin_le
        have hpow_split : v (y₁ 0) ^ d = v (y₁ 0) ^ (d - 1) * v (y₁ 0) := by
          rw [← pow_succ, Nat.sub_add_cancel hd]
        rw [hpow_split] at hlin_le
        have hy₁0_ne : v (y₁ 0) ^ (d - 1) ≠ 0 := by
          rw [← map_pow, Valuation.ne_zero_iff]
          exact pow_ne_zero (d - 1) (by simpa [y₁] using hm_ne)
        have hmul := mul_le_mul_of_nonneg_left hlin_le
          (zero_le : (0 : Γ₀) ≤ (v (y₁ 0) ^ (d - 1))⁻¹)
        rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hy₁0_ne, one_mul, one_mul] at hmul
  refine ⟨hdvd, fun k hk => hm_lt k (hdiv ▸ hk), fun n => ?_⟩
  by_cases hn : n < m
  · rw [hm_lt n hn, map_zero]; exact zero_le
  · have heq_n : n = (n - m) + m := (Nat.sub_add_cancel (by omega)).symm
    rw [heq_n]
    exact le_trans (hy₁_le (n - m)) (by simpa [y₁] using hym_le_one)

/-- **Tame Depressed Cubic Integrality (`q = 0`)**:
for any monic `v`-integral unit-discriminant cubic with `v(2) = 1` and `∀ k, c 0 k = 0`,
every formal root `y` is unconditionally `v`-integral (`∀ n, v (y n) ≤ 1`), with no
assumption on `v (Δ_ν)`. -/
theorem tame_depressed_cubic_integrality_of_q_zero
    {K : Type*} [Field K] [CharZero K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hv2 : v (2 : K) = 1)
    (hc_mon : IsMonicSeries c 3)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hq_zero : ∀ k, c 0 k = 0)
    (hΔ_ul : IsUnitLeading v (seriesDiscCoeff c 3) ν)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M 3).eval (seqTrunc y M)) :
    ∀ n : ℕ, v (y n) ≤ 1 := by
  have hy0_root : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣
      (bivTrunc c M 3).eval (seqTrunc (fun _ => (0 : K)) M) := by
    intro M
    have hseq0 : seqTrunc (fun _ => (0 : K)) M = 0 := by
      ext k; simp [seqTrunc_coeff]
    rw [hseq0, ← Polynomial.coeff_zero_eq_eval_zero, bivTrunc_coeff, ite_eq_left (by omega)]
    have hc0_trunc : seqTrunc (c 0) M = 0 := by
      ext k; simp [seqTrunc_coeff, hq_zero]
    rw [hc0_trunc]; exact dvd_zero _
  have hbound := series_deg_three_radius_bound_of_integral_root v hc_mon hc_val
    (fun _ => by simp) hy0_root hΔ_ul.1 hΔ_ul.2.1 hΔ_ul.2.2 hroot
  intro n
  have hn := hbound n
  rw [hv2, one_pow, mul_one, inv_one] at hn
  exact hn

/-- **Tame Depressed Cubic Integrality (`p = 0`)**:
for any monic `v`-integral depressed unit-discriminant cubic with `v(3) = 1` and
`∀ k, c 1 k = 0`, every formal root `y` is unconditionally `v`-integral
(`∀ n, v (y n) ≤ 1`), with no assumption on `v (Δ_ν)`. -/
theorem tame_depressed_cubic_integrality_of_p_zero
    {K : Type*} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hv3 : v (3 : K) = 1)
    (hc_mon : IsMonicSeries c 3)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hc_dep : ∀ k, c 2 k = 0)
    (hp_zero : ∀ k, c 1 k = 0)
    (hΔ_ul : IsUnitLeading v (seriesDiscCoeff c 3) ν)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M 3).eval (seqTrunc y M)) :
    ∀ n : ℕ, v (y n) ≤ 1 := by
  have hv27 : v (27 : K) = 1 := by
    have h27 : (27 : K) = (3 : K) ^ 3 := by norm_num
    rw [h27, map_pow, hv3, one_pow]
  have h27_ne : (27 : K) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hv27; exact zero_ne_one hv27
  have hdisc_q2 : ∀ k, seriesDiscCoeff c 3 k = 27 * cauchyPow (c 0) 2 k := by
    intro k
    rw [seriesDiscCoeff_depressed_cubic hc_mon hc_dep k]
    have hp0 : cauchyPow (c 1) 3 k = 0 :=
      cauchyPow_eq_zero_of_lt_ndb (r := k + 1) (fun i _ => hp_zero i) (by omega)
    rw [hp0, mul_zero, zero_add]
  have hq2_ul : IsUnitLeading v (cauchyPow (c 0) 2) ν := by
    refine ⟨?_, ?_, ?_⟩
    · intro h0; apply hΔ_ul.1; rw [hdisc_q2 ν, h0, mul_zero]
    · intro k hk
      have h0 := hΔ_ul.2.1 k hk
      rw [hdisc_q2 k] at h0
      exact (mul_eq_zero.mp h0).resolve_left h27_ne
    · intro k
      have hle := hΔ_ul.2.2 k
      rw [hdisc_q2 k, hdisc_q2 ν, map_mul, map_mul, hv27, one_mul, one_mul] at hle
      exact hle
  obtain ⟨_, hq_ul⟩ := isUnitLeading_of_cauchyPow v (m := 2) (by omega) hq2_ul ⟨1, hc_val 0⟩
  have heq_y3 : ∀ k, cauchyPow y 3 k = -c 0 k := by
    intro k
    have hM := hroot (k + 1)
    have h0 := Polynomial.X_pow_dvd_iff.mp hM k (Nat.lt_succ_self k)
    have heval : (bivTrunc c (k + 1) 3).eval (seqTrunc y (k + 1)) =
        (seqTrunc y (k + 1)) ^ 3 + seqTrunc (c 0) (k + 1) := by
      unfold bivTrunc
      rw [Polynomial.eval_finsetSum]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Polynomial.eval_monomial]
      have h1 : seqTrunc (c 1) (k + 1) = 0 := by ext l; simp [seqTrunc_coeff, hp_zero]
      have h2 : seqTrunc (c 2) (k + 1) = 0 := by ext l; simp [seqTrunc_coeff, hc_dep]
      have h3 : seqTrunc (c 3) (k + 1) = 1 := by
        ext l
        rw [seqTrunc_coeff, Polynomial.coeff_one]
        by_cases hl : l = 0
        · subst hl; simp [hc_mon.1 0]
        · split_ifs <;> simp [hc_mon.1 l, hl]
      rw [h1, h2, h3]; ring
    rw [heval, Polynomial.coeff_add, coeff_seqTrunc_pow_ndb y (k + 1) 3 k (Nat.lt_succ_self k),
      seqTrunc_coeff, ite_eq_left (Nat.lt_succ_self k)] at h0
    exact eq_neg_of_add_eq_zero_left h0
  exact (tame_pure_radical_integrality v (d := 3) (by omega) hv3 hq_ul (hc_val 0 (ν / 2)) heq_y3).2.2

/-- **Tame Depressed Cubic Integrality (Clean-Leading Regimes)**:
for any tame (`v(6) = 1`) depressed monic `v`-integral unit-discriminant cubic over a
number field `K`, every formal root `y` is unconditionally `v`-integral whenever the
equation falls into any of the five clean regimes:
1. `p = 0` (`∀ k, c 1 k = 0`),
2. `q = 0` (`∀ k, c 0 k = 0`),
3. `p`-dominant (`c 1 r ≠ 0`, `∀ k < r, c 1 k = 0`, `∀ k, 2 * k ≤ 3 * r → c 0 k = 0`, `v(Δ_ν) = 1`),
4. `q`-dominant (`c 0 s ≠ 0`, `∀ k < s, c 0 k = 0`, `∀ k, 3 * k ≤ 2 * s → c 1 k = 0`, `v(Δ_ν) = 1`),
5. balanced with unit leading (`∀ k < 2 * m, c 1 k = 0`, `∀ k < 3 * m, c 0 k = 0`,
   `v (c 1 (2 * m)) = 1 ∨ v (c 0 (3 * m)) = 1`). -/
theorem tame_depressed_cubic_integrality_of_clean_leading
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hv6 : v.valuation K (6 : K) = 1)
    (hc_mon : IsMonicSeries c 3)
    (hc_val : ∀ j k, v.valuation K (c j k) ≤ 1)
    (hc_dep : ∀ k, c 2 k = 0)
    (hΔ_ul : IsUnitLeading (v.valuation K) (seriesDiscCoeff c 3) ν)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M 3).eval (seqTrunc y M))
    (hclean :
      (∀ k, c 1 k = 0) ∨
      (∀ k, c 0 k = 0) ∨
      (∃ r, c 1 r ≠ 0 ∧ (∀ k < r, c 1 k = 0) ∧ (∀ k, 2 * k ≤ 3 * r → c 0 k = 0) ∧
        v.valuation K (seriesDiscCoeff c 3 ν) = 1) ∨
      (∃ s, c 0 s ≠ 0 ∧ (∀ k < s, c 0 k = 0) ∧ (∀ k, 3 * k ≤ 2 * s → c 1 k = 0) ∧
        v.valuation K (seriesDiscCoeff c 3 ν) = 1) ∨
      (∃ m, (∀ k < 2 * m, c 1 k = 0) ∧ (∀ k < 3 * m, c 0 k = 0) ∧
        (v.valuation K (c 1 (2 * m)) = 1 ∨ v.valuation K (c 0 (3 * m)) = 1))) :
    ∀ n : ℕ, v.valuation K (y n) ≤ 1 := by
  have hv2 : v.valuation K (2 : K) = 1 := by
    have h6 : (6 : K) = 2 * 3 := by norm_num
    rw [h6, map_mul] at hv6
    apply le_antisymm (by simpa using val_natCast_le_one (v.valuation K) 2)
    by_contra hlt; push Not at hlt
    have h3 : v.valuation K (3 : K) ≤ 1 := by simpa using val_natCast_le_one (v.valuation K) 3
    have hm : v.valuation K (2 : K) * v.valuation K (3 : K) < 1 :=
      lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left h3 zero_le) hlt
    exact ne_of_lt hm hv6
  have hv3 : v.valuation K (3 : K) = 1 := by
    have h6 : (6 : K) = 2 * 3 := by norm_num
    rw [h6, map_mul] at hv6
    rw [hv2, one_mul] at hv6
    exact hv6
  rcases hclean with hp0 | hq0 | ⟨r, hr_ne, hr_lt, hq_dom, hΔ_u⟩ |
      ⟨s, hs_ne, hs_lt, hp_dom, hΔ_u⟩ | ⟨m, hp_lt, hq_lt, hunit⟩
  · exact tame_depressed_cubic_integrality_of_p_zero (v.valuation K) hv3 hc_mon hc_val hc_dep
      hp0 hΔ_ul hroot
  · exact tame_depressed_cubic_integrality_of_q_zero (v.valuation K) hv2 hc_mon hc_val
      hq0 hΔ_ul hroot
  · exact (tame_depressed_cubic_integrality_of_p_dom v hv6 hc_mon hc_val hc_dep
      hr_ne hr_lt hq_dom hΔ_ul hΔ_u hroot).2.2
  · exact (tame_depressed_cubic_integrality_of_q_dom v hv6 hc_mon hc_val hc_dep
      hs_ne hs_lt hp_dom hΔ_ul hΔ_u hroot).2.2
  · exact tame_depressed_cubic_integrality_of_balanced_unit v hv6 hc_mon hc_val hc_dep
      hp_lt hq_lt hunit hΔ_ul hroot

end PureRadicalAndCubicIntegrality

section DiskBoundedTransfer

/-- Open-disk boundedness transfers cleanly across `T = U^e` ramification:
`y(T)` is disk-bounded at radius `r ^ e` iff `y(U^e)` is disk-bounded at radius `r`
(for `e ≥ 1`). -/
theorem isDiskBounded_ramifyT_iff {K : Type*} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {e : ℕ} (he : 1 ≤ e) {y : ℕ → K} {r : WithZero (Multiplicative ℚ)} :
    IsDiskBounded v (r ^ e) y ↔
      IsDiskBounded v r (fun k => if e ∣ k then y (k / e) else 0) := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B, fun k => ?_⟩
    dsimp only
    split_ifs with hdvd
    · rcases hdvd with ⟨q, rfl⟩
      rw [Nat.mul_div_right q (by omega), pow_mul]
      exact hB q
    · simp only [map_zero, zero_mul]
      exact zero_le
  · rintro ⟨B, hB⟩
    refine ⟨B, fun q => ?_⟩
    have h := hB (e * q)
    dsimp only at h
    rw [ite_eq_left (dvd_mul_right e q), Nat.mul_div_right q (by omega),
      pow_mul] at h
    exact h

/-- Open-disk boundedness is invariant under `Y`-blowup index shifts `y (n + a)`
(for `0 < r`). -/
theorem isDiskBounded_blowupY_iff {K : Type*} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {a : ℕ} {y : ℕ → K} {r : WithZero (Multiplicative ℚ)} (hr : 0 < r) :
    IsDiskBounded v r y ↔ IsDiskBounded v r (fun n => y (n + a)) := by
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hra_ne : r ^ a ≠ 0 := pow_ne_zero a hr_ne
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B * (r ^ a)⁻¹, fun n => ?_⟩
    have h := hB (n + a)
    rw [pow_add] at h
    have hmul := mul_le_mul_of_nonneg_right h (zero_le : (0 : WithZero (Multiplicative ℚ)) ≤ (r ^ a)⁻¹)
    rwa [mul_assoc, mul_assoc, mul_inv_cancel₀ hra_ne, mul_one] at hmul
  · rintro ⟨B, hB⟩
    let M0 : WithZero (Multiplicative ℚ) :=
      (Finset.range a).sup (fun k => valToRat (v (y k)) * r ^ k)
    refine ⟨max M0 (B * r ^ a), fun k => ?_⟩
    by_cases hk : k < a
    · exact le_trans (Finset.le_sup (f := fun j => valToRat (v (y j)) * r ^ j)
        (Finset.mem_range.mpr hk)) (le_max_left _ _)
    · have heq : k = (k - a) + a := (Nat.sub_add_cancel (by omega)).symm
      rw [heq, pow_add, ← mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_right (hB (k - a)) zero_le) (le_max_right _ _)

/-- Open-disk boundedness is closed under pointwise addition (for `seriesShiftY` transfer). -/
theorem isDiskBounded_add {K : Type*} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {y a : ℕ → K} {r : WithZero (Multiplicative ℚ)}
    (hy : IsDiskBounded v r y) (ha : IsDiskBounded v r a) :
    IsDiskBounded v r (fun n => y n + a n) := by
  rcases hy with ⟨By, hBy⟩
  rcases ha with ⟨Ba, hBa⟩
  refine ⟨max By Ba, fun n => ?_⟩
  have hadd : valToRat (v (y n + a n)) ≤ max (valToRat (v (y n))) (valToRat (v (a n))) := by
    rw [← valRat_apply, ← valRat_apply, ← valRat_apply]
    exact (valRat v).map_add (y n) (a n)
  calc valToRat (v (y n + a n)) * r ^ n
      ≤ max (valToRat (v (y n))) (valToRat (v (a n))) * r ^ n :=
        mul_le_mul_of_nonneg_right hadd zero_le
    _ = max (valToRat (v (y n)) * r ^ n) (valToRat (v (a n)) * r ^ n) := by
        rcases le_total (valToRat (v (y n))) (valToRat (v (a n))) with h | h
        · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_right h zero_le)]
        · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_right h zero_le)]
    _ ≤ max By Ba := max_le_max (hBy n) (hBa n)

/-- Open-disk boundedness is closed under pointwise subtraction (for `seriesShiftY` transfer). -/
theorem isDiskBounded_sub {K : Type*} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {y a : ℕ → K} {r : WithZero (Multiplicative ℚ)}
    (hy : IsDiskBounded v r y) (ha : IsDiskBounded v r a) :
    IsDiskBounded v r (fun n => y n - a n) := by
  have hneg : IsDiskBounded v r (fun n => -a n) := by
    rcases ha with ⟨Ba, hBa⟩
    exact ⟨Ba, fun n => by rw [Valuation.map_neg]; exact hBa n⟩
  simpa [sub_eq_add_neg] using isDiskBounded_add v hy hneg

end DiskBoundedTransfer

end Smale5
