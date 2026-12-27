/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Local.LocalPrefixNuTwo
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.Ideal.GoingUp

/-! # Extending a valuation to a splitting field

Valuation extension permits the residue roots to be grouped into clusters. The bounds
obtained over the splitting field descend to the original field.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Polynomial
open IsDedekindDomain
open NumberField

namespace Smale5

/-! ### 1. Coprime-Denominator Representation and Prime Extension for Number Fields -/

/-- Over a number field `K`, every `x : K` with `v.valuation K x ≤ 1` can be written as
`x = (r : K) / (s : K)` with `r, s : 𝓞 K` and `s ∉ v.asIdeal`. -/
theorem exists_coprime_denom_of_valuation_le_one
    {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {x : K}
    (hx : v.valuation K x ≤ 1) :
    ∃ r s : 𝓞 K, s ∉ v.asIdeal ∧ x = (algebraMap (𝓞 K) K r) / (algebraMap (𝓞 K) K s) := by
  obtain ⟨a, b, hb_ne, hxb⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb_ne
  -- Define the colon ideal `C = { s : 𝓞 K | s * a ∈ Ideal.span {b} }`.
  let C : Ideal (𝓞 K) := (Ideal.span ({b} : Set (𝓞 K))).colon (Ideal.span ({a} : Set (𝓞 K)))
  have mem_C_iff : ∀ s : 𝓞 K, s ∈ C ↔ ∃ r : 𝓞 K, s * a = b * r := by
    intro s
    rw [Submodule.mem_colon]
    constructor
    · intro hs
      have h1 : s • a ∈ Ideal.span ({b} : Set (𝓞 K)) :=
        hs a (Ideal.subset_span (Set.mem_singleton a))
      rw [smul_eq_mul, Ideal.mem_span_singleton] at h1
      obtain ⟨r, hr⟩ := h1
      exact ⟨r, hr⟩
    · rintro ⟨r, hr⟩ p hp
      rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      rw [Ideal.mem_span_singleton]
      exact ⟨r * q, by change s * (a * q) = b * (r * q); rw [← mul_assoc, hr, mul_assoc]⟩
  have hb_mem : b ∈ C := (mem_C_iff b).mpr ⟨a, rfl⟩
  have hC_ne : C ≠ ⊥ := by
    intro hbot
    rw [hbot] at hb_mem
    exact hb0 (Ideal.mem_bot.mp hb_mem)
  -- Show `¬ (C ≤ v.asIdeal)` using `mem_integers_of_valuation_le_one`.
  have hnot_le : ¬ C ≤ v.asIdeal := by
    intro hle
    have hdvd : v.asIdeal ∣ C := Ideal.dvd_iff_le.mpr hle
    obtain ⟨D, hCD⟩ := hdvd
    have hD_ne : D ≠ ⊥ := by
      intro hbot; apply hC_ne; rw [hCD, hbot, Ideal.mul_bot]
    have hC_lt_D : C < D := by
      refine lt_of_le_of_ne (by rw [hCD]; exact Ideal.mul_le_right) ?_
      intro heq
      have hmul : v.asIdeal * D = ⊤ * D := by rw [← hCD, heq, Ideal.top_mul]
      have htop : v.asIdeal = ⊤ := mul_right_cancel₀ hD_ne hmul
      exact v.isPrime.ne_top htop
    obtain ⟨s, hsD, hs_not_C⟩ := SetLike.exists_of_lt hC_lt_D
    -- Check that `z = (s : K) * x` has valuation `≤ 1` at every finite place `q`.
    let z : K := algebraMap (𝓞 K) K s * x
    have hz_val : ∀ q : HeightOneSpectrum (𝓞 K), q.valuation K z ≤ 1 := by
      intro q
      by_cases hqv : q = v
      · subst hqv
        rw [map_mul]
        calc q.valuation K (algebraMap (𝓞 K) K s) * q.valuation K x
            ≤ 1 * 1 := mul_le_mul' (q.valuation_le_one s) hx
          _ = 1 := one_mul 1
      · -- Since `q ≠ v`, both are maximal ideals, so `∃ t ∈ v.asIdeal, t ∉ q.asIdeal`.
        have hv_not_le : ¬ v.asIdeal ≤ q.asIdeal := by
          intro hsub
          have hv_max : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
          have heq_id : v.asIdeal = q.asIdeal := hv_max.eq_of_le q.isPrime.ne_top hsub
          exact hqv (HeightOneSpectrum.ext heq_id.symm)
        obtain ⟨t, ht_v, ht_not_q⟩ := SetLike.not_le_iff_exists.mp hv_not_le
        have hts_mem : t * s ∈ C := by
          rw [hCD]; exact Ideal.mul_mem_mul ht_v hsD
        obtain ⟨r, hr⟩ := (mem_C_iff (t * s)).mp hts_mem
        have htz_eq : algebraMap (𝓞 K) K t * z = algebraMap (𝓞 K) K r := by
          have hb_K : algebraMap (𝓞 K) K b ≠ 0 := by
            intro h0; exact hb0 (IsFractionRing.injective (𝓞 K) K (by rw [h0, map_zero]))
          have h1 : algebraMap (𝓞 K) K t * z * algebraMap (𝓞 K) K b =
              algebraMap (𝓞 K) K r * algebraMap (𝓞 K) K b := by
            calc algebraMap (𝓞 K) K t * z * algebraMap (𝓞 K) K b
                = algebraMap (𝓞 K) K t * algebraMap (𝓞 K) K s *
                    (x * algebraMap (𝓞 K) K b) := by simp only [z]; ring
              _ = algebraMap (𝓞 K) K (t * s) * algebraMap (𝓞 K) K a := by
                    rw [← hxb, div_mul_cancel₀ _ hb_K, map_mul]
              _ = algebraMap (𝓞 K) K (t * s * a) := by rw [← map_mul]
              _ = algebraMap (𝓞 K) K (b * r) := by rw [hr]
              _ = algebraMap (𝓞 K) K r * algebraMap (𝓞 K) K b := by rw [map_mul, mul_comm]
          exact mul_right_cancel₀ hb_K h1
        have ht_val : q.valuation K (algebraMap (𝓞 K) K t) = 1 :=
          (HeightOneSpectrum.valuation_eq_one_iff_notMem (v := q)).mpr ht_not_q
        have htz_le : q.valuation K (algebraMap (𝓞 K) K t * z) ≤ 1 := by
          rw [htz_eq]; exact q.valuation_le_one r
        rwa [map_mul, ht_val, one_mul] at htz_le
    obtain ⟨r, hr_eq⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K z hz_val
    apply hs_not_C
    rw [mem_C_iff]
    refine ⟨r, ?_⟩
    apply IsFractionRing.injective (𝓞 K) K
    have hb_K : algebraMap (𝓞 K) K b ≠ 0 := by
      intro h0; exact hb0 (IsFractionRing.injective (𝓞 K) K (by rw [h0, map_zero]))
    calc algebraMap (𝓞 K) K (s * a)
        = algebraMap (𝓞 K) K s * (x * algebraMap (𝓞 K) K b) := by
            rw [← hxb, div_mul_cancel₀ _ hb_K, map_mul]
      _ = z * algebraMap (𝓞 K) K b := by simp only [z]; ring
      _ = algebraMap (𝓞 K) K r * algebraMap (𝓞 K) K b := by rw [hr_eq]
      _ = algebraMap (𝓞 K) K (b * r) := by rw [map_mul, mul_comm]
  obtain ⟨s, hsC, hs_not_v⟩ := SetLike.not_le_iff_exists.mp hnot_le
  obtain ⟨r, hr⟩ := (mem_C_iff s).mp hsC
  refine ⟨r, s, hs_not_v, ?_⟩
  have hs0 : s ≠ 0 := by
    intro h0; apply hs_not_v; rw [h0]; exact v.asIdeal.zero_mem
  have hs_K : algebraMap (𝓞 K) K s ≠ 0 := by
    intro h0; exact hs0 (IsFractionRing.injective (𝓞 K) K (by rw [h0, map_zero]))
  have hb_K : algebraMap (𝓞 K) K b ≠ 0 := by
    intro h0; exact hb0 (IsFractionRing.injective (𝓞 K) K (by rw [h0, map_zero]))
  rw [eq_div_iff hs_K]
  apply mul_right_cancel₀ hb_K
  calc x * algebraMap (𝓞 K) K s * algebraMap (𝓞 K) K b
      = algebraMap (𝓞 K) K s * (x * algebraMap (𝓞 K) K b) := by ring
    _ = algebraMap (𝓞 K) K (s * a) := by rw [← hxb, div_mul_cancel₀ _ hb_K, map_mul]
    _ = algebraMap (𝓞 K) K (b * r) := by rw [hr]
    _ = algebraMap (𝓞 K) K r * algebraMap (𝓞 K) K b := by rw [map_mul, mul_comm]

/-- Ring homomorphism `𝓞 K →+* 𝓞 L` induced by an algebra map `K → L` of number fields. -/
private def ringOfIntegersMap {K L : Type*} [Field K] [Field L] [Algebra K L] :
    𝓞 K →+* 𝓞 L where
  toFun r := ⟨algebraMap K L r.1, r.2.map (IsScalarTower.toAlgHom ℤ K L)⟩
  map_one' := Subtype.ext (map_one (algebraMap K L))
  map_mul' a b := Subtype.ext (map_mul (algebraMap K L) a.1 b.1)
  map_zero' := Subtype.ext (map_zero (algebraMap K L))
  map_add' a b := Subtype.ext (map_add (algebraMap K L) a.1 b.1)

private lemma ringOfIntegersMap_injective {K L : Type*} [Field K] [Field L] [Algebra K L] :
    Function.Injective (ringOfIntegersMap (K := K) (L := L)) := by
  intro a b hab
  apply Subtype.ext
  have h1 : algebraMap K L a.1 = algebraMap K L b.1 := congrArg Subtype.val hab
  exact (algebraMap K L).injective h1

private lemma algebraMap_ringOfIntegersMap {K L : Type*} [Field K] [Field L] [Algebra K L]
    (r : 𝓞 K) :
    algebraMap (𝓞 L) L (ringOfIntegersMap r) = algebraMap K L (algebraMap (𝓞 K) K r) := rfl

/-- **Prime Extension for Number Fields**:
For any finite extension `L / K` of number fields and any finite place
`v : HeightOneSpectrum (𝓞 K)`, there exists `w : HeightOneSpectrum (𝓞 L)` such that for all
`x : K`:
1. `w.valuation L (algebraMap K L x) ≤ 1 ↔ v.valuation K x ≤ 1`,
2. `w.valuation L (algebraMap K L x) < 1 ↔ v.valuation K x < 1`,
3. `w.valuation L (algebraMap K L x) = 1 ↔ v.valuation K x = 1`. -/
theorem exists_prime_over_numberField
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ w : HeightOneSpectrum (𝓞 L),
      (∀ x : K, w.valuation L (algebraMap K L x) ≤ 1 ↔ v.valuation K x ≤ 1) ∧
      (∀ x : K, w.valuation L (algebraMap K L x) < 1 ↔ v.valuation K x < 1) ∧
      (∀ x : K, w.valuation L (algebraMap K L x) = 1 ↔ v.valuation K x = 1) := by
  let _ : Algebra (𝓞 K) (𝓞 L) := RingHom.toAlgebra (ringOfIntegersMap (K := K) (L := L))
  have _ : Algebra.IsIntegral (𝓞 K) (𝓞 L) := by
    refine ⟨fun y => ?_⟩
    have hy : IsIntegral ℤ y := isIntegral_algebraMap_iff.mp (NumberField.RingOfIntegers.isIntegral_coe y)
    exact IsIntegral.tower_top (R := ℤ) hy
  have hunder_bot : Ideal.under (𝓞 K) (⊥ : Ideal (𝓞 L)) ≤ v.asIdeal := by
    intro a ha
    rw [Ideal.mem_under, Ideal.mem_bot] at ha
    have ha0 : a = 0 := ringOfIntegersMap_injective (by simpa [RingHom.algebraMap_toAlgebra] using ha)
    rw [ha0]
    exact v.asIdeal.zero_mem
  obtain ⟨Q, _, hQ_prime, hQ_under⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (R := 𝓞 K) (S := 𝓞 L) v.asIdeal ⊥ hunder_bot
  have hQ_ne_bot : Q ≠ ⊥ := by
    intro hbot
    apply v.ne_bot
    rw [← hQ_under, hbot]
    ext a
    simp only [Ideal.mem_under, Ideal.mem_bot]
    exact ⟨fun ha => ringOfIntegersMap_injective (by simpa [RingHom.algebraMap_toAlgebra] using ha),
      fun ha => by rw [ha, map_zero]⟩
  let w : HeightOneSpectrum (𝓞 L) := ⟨Q, hQ_prime, hQ_ne_bot⟩
  have hmem_iff : ∀ r : 𝓞 K, ringOfIntegersMap (L := L) r ∈ w.asIdeal ↔ r ∈ v.asIdeal := by
    intro r
    change algebraMap (𝓞 K) (𝓞 L) r ∈ Q ↔ r ∈ v.asIdeal
    rw [← hQ_under, Ideal.mem_under]
  -- Forward direction for `≤ 1` and `< 1`.
  have hle_fwd : ∀ x : K, v.valuation K x ≤ 1 → w.valuation L (algebraMap K L x) ≤ 1 := by
    intro x hx
    obtain ⟨r, s, hs_not_v, hxeq⟩ := exists_coprime_denom_of_valuation_le_one v hx
    have hs_not_w : ringOfIntegersMap (L := L) s ∉ w.asIdeal := by
      rwa [hmem_iff]
    rw [hxeq, map_div₀, ← algebraMap_ringOfIntegersMap r, ← algebraMap_ringOfIntegersMap s,
      map_div₀]
    have hs_val : w.valuation L (algebraMap (𝓞 L) L (ringOfIntegersMap s)) = 1 :=
      (HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w)).mpr hs_not_w
    rw [hs_val, div_one]
    exact w.valuation_le_one _
  have hlt_fwd : ∀ x : K, v.valuation K x < 1 → w.valuation L (algebraMap K L x) < 1 := by
    intro x hx
    obtain ⟨r, s, hs_not_v, hxeq⟩ := exists_coprime_denom_of_valuation_le_one v (le_of_lt hx)
    have hs_val_v : v.valuation K (algebraMap (𝓞 K) K s) = 1 :=
      (HeightOneSpectrum.valuation_eq_one_iff_notMem (v := v)).mpr hs_not_v
    have hr_lt : v.valuation K (algebraMap (𝓞 K) K r) < 1 := by
      rw [hxeq, map_div₀, hs_val_v, div_one] at hx
      exact hx
    have hr_v : r ∈ v.asIdeal := (HeightOneSpectrum.valuation_lt_one_iff_mem v r).mp hr_lt
    have hr_w : ringOfIntegersMap (L := L) r ∈ w.asIdeal := (hmem_iff r).mpr hr_v
    have hs_not_w : ringOfIntegersMap (L := L) s ∉ w.asIdeal := by rwa [hmem_iff]
    rw [hxeq, map_div₀, ← algebraMap_ringOfIntegersMap r, ← algebraMap_ringOfIntegersMap s,
      map_div₀]
    have hs_val_w : w.valuation L (algebraMap (𝓞 L) L (ringOfIntegersMap s)) = 1 :=
      (HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w)).mpr hs_not_w
    rw [hs_val_w, div_one]
    exact (HeightOneSpectrum.valuation_lt_one_iff_mem w _).mpr hr_w
  -- Converse directions via `x⁻¹`.
  have hle_iff : ∀ x : K, w.valuation L (algebraMap K L x) ≤ 1 ↔ v.valuation K x ≤ 1 := by
    intro x
    refine ⟨fun hw => ?_, hle_fwd x⟩
    by_contra hgt
    push Not at hgt
    have hx0 : x ≠ 0 := by
      intro h0; rw [h0, map_zero] at hgt; exact not_lt_of_ge zero_le hgt
    have hinv_lt : v.valuation K x⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hgt
    have hw_inv_lt : w.valuation L (algebraMap K L x⁻¹) < 1 := hlt_fwd x⁻¹ hinv_lt
    rw [map_inv₀, map_inv₀] at hw_inv_lt
    have hwx0 : w.valuation L (algebraMap K L x) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      intro h0; exact hx0 ((algebraMap K L).injective (by rw [h0, map_zero]))
    have h1 : (1 : WithZero (Multiplicative ℤ)) < w.valuation L (algebraMap K L x) := by
      have hmul := mul_lt_mul_of_pos_right hw_inv_lt (zero_lt_iff.mpr hwx0)
      rwa [inv_mul_cancel₀ hwx0, one_mul] at hmul
    exact not_lt_of_ge hw h1
  have hlt_iff : ∀ x : K, w.valuation L (algebraMap K L x) < 1 ↔ v.valuation K x < 1 := by
    intro x
    refine ⟨fun hw => ?_, hlt_fwd x⟩
    by_contra hge
    push Not at hge
    have hx0 : x ≠ 0 := by
      intro h0; rw [h0, map_zero] at hge; exact not_le_of_gt zero_lt_one hge
    have hinv_le : v.valuation K x⁻¹ ≤ 1 := by
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ hge
    have hw_inv_le : w.valuation L (algebraMap K L x⁻¹) ≤ 1 := hle_fwd x⁻¹ hinv_le
    rw [map_inv₀, map_inv₀] at hw_inv_le
    have hwx0 : w.valuation L (algebraMap K L x) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      intro h0; exact hx0 ((algebraMap K L).injective (by rw [h0, map_zero]))
    have h1 : (1 : WithZero (Multiplicative ℤ)) ≤ w.valuation L (algebraMap K L x) := by
      have hmul := mul_le_mul_of_nonneg_right hw_inv_le (zero_le (a := w.valuation L (algebraMap K L x)))
      rwa [inv_mul_cancel₀ hwx0, one_mul] at hmul
    exact not_lt_of_ge h1 hw
  have heq_iff : ∀ x : K, w.valuation L (algebraMap K L x) = 1 ↔ v.valuation K x = 1 := by
    intro x
    rw [le_antisymm_iff, le_antisymm_iff, hle_iff x]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge h2 ((hlt_iff x).mpr hlt)
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge h2 ((hlt_iff x).mp hlt)
  exact ⟨w, hle_iff, hlt_iff, heq_iff⟩

/-! ### 2. Linear-Factor Products and Resultant Valuation -/

section LinearFactorProducts

variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation L Γ₀)

/-- Monic product of linear factors `∏_{a ∈ s} (X - C a)`. -/
def linProd (s : Multiset L) : Polynomial L :=
  (s.map fun a => Polynomial.X - Polynomial.C a).prod

lemma linProd_zero : linProd (0 : Multiset L) = 1 := by simp [linProd]

lemma linProd_cons (a : L) (s : Multiset L) :
    linProd (a ::ₘ s) = (Polynomial.X - Polynomial.C a) * linProd s := by
  simp [linProd]

lemma linProd_add (s t : Multiset L) :
    linProd (s + t) = linProd s * linProd t := by
  simp [linProd]

lemma linProd_monic (s : Multiset L) : (linProd s).Monic := by
  induction s using Multiset.induction_on with
  | empty => simp [linProd]
  | cons a s ih =>
    rw [linProd_cons]
    exact (Polynomial.monic_X_sub_C a).mul ih

lemma linProd_natDegree (s : Multiset L) : (linProd s).natDegree = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [linProd]
  | cons a s ih =>
    rw [linProd_cons, (Polynomial.monic_X_sub_C a).natDegree_mul (linProd_monic s),
      Polynomial.natDegree_X_sub_C, ih, Multiset.card_cons]
    omega

lemma linProd_eval (s : Multiset L) (x : L) :
    (linProd s).eval x = (s.map fun a => x - a).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [linProd]
  | cons a s ih =>
    rw [linProd_cons, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, ih, Multiset.map_cons, Multiset.prod_cons]

lemma linProd_val_le_one {s : Multiset L} (hs : ∀ a ∈ s, w a ≤ 1) :
    ∀ j, w ((linProd s).coeff j) ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty =>
    intro j
    rw [linProd_zero, Polynomial.coeff_one]
    split_ifs
    · rw [map_one]
    · rw [map_zero]; exact zero_le
  | cons a s ih =>
    rw [linProd_cons]
    have ha : w a ≤ 1 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ b ∈ s, w b ≤ 1 := fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    have hlin : ∀ j, w ((Polynomial.X - Polynomial.C a).coeff j) ≤ 1 := by
      intro j
      rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
      refine le_trans (w.map_sub _ _) (max_le ?_ ?_)
      · split_ifs <;> simp [zero_le]
      · split_ifs
        · exact ha
        · rw [map_zero]; exact zero_le
    exact val_poly_mul_le_one w hlin (ih hs')

/-- Every root of a monic `w`-integral polynomial is `w`-integral. -/
lemma val_root_le_one_of_monic {p : Polynomial L} (hmon : p.Monic)
    (hp : ∀ j, w (p.coeff j) ≤ 1) {a : L} (ha : p.eval a = 0) : w a ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hdeg_pos : 1 ≤ p.natDegree := by
    by_contra h0
    have hd0 : p.natDegree = 0 := by omega
    have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hd0
    rw [hp1, Polynomial.eval_one] at ha
    exact one_ne_zero ha
  have hev : a ^ p.natDegree = -(∑ j ∈ Finset.range p.natDegree, p.coeff j * a ^ j) := by
    have hsum := Polynomial.eval_eq_sum_range (p := p) (x := a)
    rw [ha, Finset.sum_range_succ, show p.coeff p.natDegree = 1 from hmon.leadingCoeff, one_mul] at hsum
    exact eq_neg_of_add_eq_zero_right hsum.symm
  have hlt : w (a ^ p.natDegree) < w (a ^ p.natDegree) := by
    have hsum_lt : w (∑ j ∈ Finset.range p.natDegree, p.coeff j * a ^ j) < w a ^ p.natDegree := by
      have hterm : ∀ j ∈ Finset.range p.natDegree, w (p.coeff j * a ^ j) < w a ^ p.natDegree := by
        intro j hj
        have hjlt : j < p.natDegree := Finset.mem_range.mp hj
        rw [map_mul, map_pow]
        calc w (p.coeff j) * w a ^ j
            ≤ 1 * w a ^ j := mul_le_mul_of_nonneg_right (hp j) zero_le
          _ = w a ^ j := one_mul _
          _ < w a ^ p.natDegree := by
              obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hjlt
              rw [hk, pow_add, pow_add, pow_one]
              have hwa_pos : (0 : Γ₀) < w a := lt_of_le_of_lt zero_le hgt
              have hwj_pos : (0 : Γ₀) < w a ^ j := pow_pos hwa_pos j
              have hwk_ge : (1 : Γ₀) ≤ w a ^ k := one_le_pow₀ (le_of_lt hgt)
              have hprod : (1 : Γ₀) < w a ^ k * w a := by
                calc (1 : Γ₀) = 1 * 1 := (one_mul 1).symm
                  _ < 1 * w a := mul_lt_mul_of_pos_left hgt zero_lt_one
                  _ ≤ w a ^ k * w a := mul_le_mul_of_nonneg_right hwk_ge zero_le
              calc w a ^ j = w a ^ j * 1 := (mul_one _).symm
                _ < w a ^ j * (w a ^ k * w a) := mul_lt_mul_of_pos_left hprod hwj_pos
                _ = w a ^ j * w a ^ k * w a := (mul_assoc _ _ _).symm
      have hle_max : ∀ S : Finset ℕ, (∀ j ∈ S, w (p.coeff j * a ^ j) < w a ^ p.natDegree) →
          w (∑ j ∈ S, p.coeff j * a ^ j) < w a ^ p.natDegree := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          intro _
          rw [Finset.sum_empty, map_zero]
          exact pow_pos (lt_of_le_of_lt zero_le hgt) p.natDegree
        | insert x S hx ih =>
          intro hS
          rw [Finset.sum_insert hx]
          exact lt_of_le_of_lt (w.map_add _ _)
            (max_lt (hS x (Finset.mem_insert_self x S))
              (ih fun j hj => hS j (Finset.mem_insert_of_mem hj)))
      exact hle_max (Finset.range p.natDegree) hterm
    calc w (a ^ p.natDegree)
        = w (-(∑ j ∈ Finset.range p.natDegree, p.coeff j * a ^ j)) := by rw [hev]
      _ = w (∑ j ∈ Finset.range p.natDegree, p.coeff j * a ^ j) := Valuation.map_neg w _
      _ < w a ^ p.natDegree := hsum_lt
      _ = w (a ^ p.natDegree) := (map_pow w a p.natDegree).symm
  exact lt_irrefl _ hlt

/-- **Resultant of Coprime Residue-Cluster Linear Products**:
If `I, J : Multiset L` satisfy `∀ a ∈ I, w (a - y₀) < 1` and `∀ b ∈ J, w (b - y₀) = 1`, then
`w ((linProd I).resultant (linProd J) I.card J.card) = 1`. -/
theorem val_resultant_prod_linear_eq_one {I J : Multiset L} {y₀ : L}
    (hI : ∀ a ∈ I, w (a - y₀) < 1) (hJ : ∀ b ∈ J, w (b - y₀) = 1) :
    w ((linProd I).resultant (linProd J) I.card J.card) = 1 := by
  induction I using Multiset.induction_on with
  | empty =>
    rw [linProd_zero, Multiset.card_zero, Polynomial.resultant_one_left]
    simp
  | cons a I ih =>
    have ha : w (a - y₀) < 1 := hI a (Multiset.mem_cons_self a I)
    have hI' : ∀ x ∈ I, w (x - y₀) < 1 := fun x hx => hI x (Multiset.mem_cons_of_mem hx)
    rw [linProd_cons, Multiset.card_cons]
    have hdeg1 : (Polynomial.X - Polynomial.C a).natDegree = 1 := Polynomial.natDegree_X_sub_C a
    have hdegI : (linProd I).natDegree = I.card := linProd_natDegree I
    have hdegJ : (linProd J).natDegree = J.card := linProd_natDegree J
    have hmul := Polynomial.resultant_mul_left (Polynomial.X - Polynomial.C a) (linProd I)
      (linProd J) J.card (le_of_eq hdegJ)
    rw [hdeg1, hdegI, add_comm 1 I.card] at hmul
    rw [hmul, map_mul,
      Polynomial.resultant_X_sub_C_left (linProd J) J.card a (le_of_eq hdegJ),
      ih hI', mul_one, linProd_eval]
    have hprod : ∀ S : Multiset L, (∀ b ∈ S, w (b - y₀) = 1) →
        w ((S.map fun b => a - b).prod) = 1 := by
      intro S
      induction S using Multiset.induction_on with
      | empty => intro _; simp
      | cons b S ihS =>
        intro hS
        rw [Multiset.map_cons, Multiset.prod_cons, map_mul,
          ihS (fun x hx => hS x (Multiset.mem_cons_of_mem hx)), mul_one]
        have hb : w (b - y₀) = 1 := hS b (Multiset.mem_cons_self b S)
        have hle : w (a - b) ≤ 1 := by
          have hsub : a - b = (a - y₀) - (b - y₀) := by ring
          rw [hsub]
          exact le_trans (w.map_sub _ _) (max_le (le_of_lt ha) (le_of_eq hb))
        have hge : 1 ≤ w (a - b) := by
          by_contra hlt
          push Not at hlt
          have hsub2 : b - y₀ = (a - y₀) - (a - b) := by ring
          have h1 : w (b - y₀) < 1 := by
            rw [hsub2]
            exact lt_of_le_of_lt (w.map_sub _ _) (max_lt ha hlt)
          rw [hb] at h1
          exact lt_irrefl 1 h1
        exact le_antisymm hle hge
    exact hprod J hJ

end LinearFactorProducts

/-! ### 3. General Residue-Cluster Reduction (All `d ≥ 1`, All `ν : ℕ`) -/

/-- **General Residue-Cluster Reduction (All `d ≥ 1`, All `ν : ℕ`)**:
For any number field `K`, any finite place `v : HeightOneSpectrum (𝓞 K)`, any `d ≥ 1`, `ν : ℕ`,
monic `v`-integral `G ∈ O_v[T][Y]` of degree `d` with exact discriminant order `ν`, and formal
root `y : ℕ → K`, let `L := (G.map (Polynomial.evalRingHom 0)).SplittingField`.
Then `L` is a number field and there exist:
- a finite place `w : HeightOneSpectrum (𝓞 L)` extending `v` (`w(x) ≤ 1 ↔ v(x) ≤ 1` on `K`),
- a degree `1 ≤ m ≤ d`, a monic `w`-integral `F ∈ O_w[T][Y]` of degree `m`, and `ν_F ≤ ν`,
such that:
1. `F(0, Y)` splits completely over `L` into `m` roots all congruent to `y 0` modulo `𝔪_w`,
2. `∀ M ≤ ν + 1, X^M ∣ F.eval (seqTrunc (fun k => algebraMap K L (y k)) M)`,
3. `F` has exact discriminant order `ν_F ≤ ν` with `w (Δ(G).coeff ν) ≤ w (Δ(F).coeff ν_F)`. -/
theorem local_residue_cluster_reduction
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {d ν : ℕ} {G : Polynomial (Polynomial K)} {y : ℕ → K}
    (hd : 1 ≤ d) (hGmon : G.Monic) (hGdeg : G.natDegree = d)
    (hGv : ∀ j k, v.valuation K ((G.coeff j).coeff k) ≤ 1)
    (hΔ_ne : (G.resultant G.derivative d (d - 1)).coeff ν ≠ 0)
    (hΔ_lt : ∀ k < ν, (G.resultant G.derivative d (d - 1)).coeff k = 0)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M)) :
    let G0 : Polynomial K := G.map (Polynomial.evalRingHom 0)
    let L := G0.SplittingField
    ∃ (_ : NumberField L) (w : HeightOneSpectrum (𝓞 L)),
      (∀ x : K, w.valuation L (algebraMap K L x) ≤ 1 ↔ v.valuation K x ≤ 1) ∧
      ∃ (m : ℕ) (F : Polynomial (Polynomial L)) (ν_F : ℕ),
        1 ≤ m ∧ m ≤ d ∧ ν_F ≤ ν ∧
        F.Monic ∧ F.natDegree = m ∧
        (∀ j k, w.valuation L ((F.coeff j).coeff k) ≤ 1) ∧
        (F.map (Polynomial.evalRingHom 0)).Splits ∧
        (∀ α ∈ (F.map (Polynomial.evalRingHom 0)).roots,
          w.valuation L (α - algebraMap K L (y 0)) < 1) ∧
        (∀ M ≤ ν + 1,
          (Polynomial.X : Polynomial L) ^ M ∣
            F.eval (seqTrunc (fun k => algebraMap K L (y k)) M)) ∧
        (∀ k < ν_F, (F.resultant F.derivative m (m - 1)).coeff k = 0) ∧
        (F.resultant F.derivative m (m - 1)).coeff ν_F ≠ 0 ∧
        w.valuation L (algebraMap K L ((G.resultant G.derivative d (d - 1)).coeff ν)) ≤
          w.valuation L ((F.resultant F.derivative m (m - 1)).coeff ν_F) := by
  intro G0 L
  -- Step 1: `L` is a finite extension of `K`, hence a `NumberField`.
  have : FiniteDimensional K L := inferInstance
  have : FiniteDimensional ℚ L := Module.Finite.trans K L
  let hNF_L : NumberField L := { to_finiteDimensional := inferInstance }
  obtain ⟨w, hw_le, _, _⟩ := exists_prime_over_numberField (K := K) (L := L) v
  refine ⟨hNF_L, w, hw_le, ?_⟩
  -- Step 2: Base-change `G` and `y` to `L`.
  let φ : K →+* L := algebraMap K L
  let G_L : Polynomial (Polynomial L) := mapBivPoly φ G
  let yL : ℕ → L := fun k => φ (y k)
  have hφ_inj : Function.Injective φ := φ.injective
  have hmap_inj : Function.Injective (Polynomial.mapRingHom φ) :=
    fun p q hpq => Polynomial.map_injective φ hφ_inj hpq
  have hGL_deg : G_L.natDegree = d := by
    have h1 : G_L.natDegree = G.natDegree := Polynomial.natDegree_map_eq_of_injective hmap_inj G
    rw [h1, hGdeg]
  have hGL_mon : G_L.Monic := hGmon.map (Polynomial.mapRingHom φ)
  have hGL_v : ∀ j k, w.valuation L ((G_L.coeff j).coeff k) ≤ 1 := by
    intro j k
    rw [mapBivPoly_coeff]
    exact (hw_le _).mpr (hGv j k)
  have hGL_res : G_L.resultant G_L.derivative d (d - 1) =
      (G.resultant G.derivative d (d - 1)).map φ := by
    rw [mapBivPoly_derivative, mapBivPoly_resultant]
  have hGL_Δ_ne : (G_L.resultant G_L.derivative d (d - 1)).coeff ν ≠ 0 := by
    rw [hGL_res, Polynomial.coeff_map]
    intro h0; exact hΔ_ne (hφ_inj (by rw [h0, map_zero]))
  have hGL_Δ_lt : ∀ k < ν, (G_L.resultant G_L.derivative d (d - 1)).coeff k = 0 := by
    intro k hk
    rw [hGL_res, Polynomial.coeff_map, hΔ_lt k hk, map_zero]
  have hGL_root : ∀ M, (Polynomial.X : Polynomial L) ^ M ∣ G_L.eval (seqTrunc yL M) := by
    intro M
    rw [← seqTrunc_map φ y M, mapBivPoly_eval]
    obtain ⟨q, hq⟩ := hroot M
    refine ⟨q.map φ, ?_⟩
    rw [hq, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  -- Step 3: `G_L(0, Y) = G0.map φ` splits completely over `L`.
  have hGL0_eq : G_L.map (Polynomial.evalRingHom 0) = G0.map φ := by
    ext j
    rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_map]
    change (G_L.coeff j).eval 0 = φ ((G.coeff j).eval 0)
    rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero, mapBivPoly_coeff]
  have hGL0_mon : (G_L.map (Polynomial.evalRingHom 0)).Monic := by
    rw [hGL0_eq]
    have hG0_mon : G0.Monic := hGmon.map (Polynomial.evalRingHom 0)
    exact hG0_mon.map φ
  have hGL0_deg : (G_L.map (Polynomial.evalRingHom 0)).natDegree = d := by
    rw [hGL0_eq, Polynomial.natDegree_map_eq_of_injective hφ_inj]
    have hG0_deg : G0.natDegree = d := by
      have hlc : G.coeff d = 1 := by rw [← hGdeg]; exact hGmon.leadingCoeff
      have hle : G0.natDegree ≤ d := by
        rw [← hGdeg]; exact Polynomial.natDegree_map_le
      have hge : d ≤ G0.natDegree := by
        refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [Polynomial.coeff_map, hlc, map_one]
        exact one_ne_zero
      omega
    exact hG0_deg
  have hGL0_v : ∀ j, w.valuation L ((G_L.map (Polynomial.evalRingHom 0)).coeff j) ≤ 1 := by
    intro j
    rw [Polynomial.coeff_map]
    change w.valuation L ((G_L.coeff j).eval 0) ≤ 1
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    exact hGL_v j 0
  have hsplits : (G_L.map (Polynomial.evalRingHom 0)).Splits := by
    rw [hGL0_eq]
    exact Polynomial.SplittingField.splits G0
  let R : Multiset L := (G_L.map (Polynomial.evalRingHom 0)).roots
  have hR_card : R.card = d := by
    rw [← hGL0_deg]
    exact (hsplits.natDegree_eq_card_roots).symm
  have hGL0_prod : G_L.map (Polynomial.evalRingHom 0) = linProd R := by
    have h := hsplits.eq_prod_roots
    rw [hGL0_mon.leadingCoeff, map_one, one_mul] at h
    exact h
  have hR_int : ∀ a ∈ R, w.valuation L a ≤ 1 := by
    intro a ha
    have hroot_a : (G_L.map (Polynomial.evalRingHom 0)).eval a = 0 :=
      (Polynomial.mem_roots hGL0_mon.ne_zero).mp ha
    exact val_root_le_one_of_monic (w.valuation L) hGL0_mon hGL0_v hroot_a
  have hy0_mem : yL 0 ∈ R := by
    rw [Polynomial.mem_roots hGL0_mon.ne_zero]
    have h1 := (Polynomial.X_pow_dvd_iff.mp (hGL_root 1)) 0 (by omega)
    rw [Polynomial.coeff_zero_eq_eval_zero] at h1
    change (Polynomial.evalRingHom 0) (G_L.eval (seqTrunc yL 1)) = 0 at h1
    rw [← Polynomial.eval_map_apply] at h1
    have hs1 : (Polynomial.evalRingHom 0) (seqTrunc yL 1) = yL 0 := by
      change (seqTrunc yL 1).eval 0 = yL 0
      rw [← Polynomial.coeff_zero_eq_eval_zero, seqTrunc_coeff, ite_eq_left (by omega)]
    rwa [hs1] at h1
  -- Step 4: Partition `R` into the residue cluster `I` of `yL 0` and complement `J`.
  classical
  let I : Multiset L := R.filter (fun a => w.valuation L (a - yL 0) < 1)
  let J : Multiset L := R.filter (fun a => ¬ w.valuation L (a - yL 0) < 1)
  have hR_eq_add : R = I + J := (Multiset.filter_add_not _ R).symm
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
  -- Step 5: Either `J = 0` (already single-cluster) or `J ≠ 0` (apply `local_coprime_splitting_descent`).
  by_cases hJ0 : J = 0
  · -- All roots are already congruent to `yL 0` mod `𝔪_w`.
    have hRI : R = I := by rw [hR_eq_add, hJ0, add_zero]
    refine ⟨d, G_L, ν, hd, le_refl d, le_refl ν, hGL_mon, hGL_deg, hGL_v, hsplits, ?_,
      fun M _ => hGL_root M, hGL_Δ_lt, hGL_Δ_ne, ?_⟩
    · intro α hα
      have hαI : α ∈ I := by rwa [← hRI]
      exact hI_lt α hαI
    · rw [hGL_res, Polynomial.coeff_map]
  · -- `J ≠ 0`: split coprimely mod `𝔪_w` and descend via `local_coprime_splitting_descent`.
    have hJ_pos : 1 ≤ J.card := by
      have : 0 < J.card := Multiset.card_pos.mpr hJ0
      omega
    have hcard_sum : I.card + J.card = d := by
      rw [← Multiset.card_add, ← hR_eq_add, hR_card]
    let F₀ : Polynomial L := linProd I
    let H₀ : Polynomial L := linProd J
    have hsplit : G_L.map (Polynomial.evalRingHom 0) = F₀ * H₀ := by
      rw [hGL0_prod, hR_eq_add, linProd_add]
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
    have hGL_deg' : G_L.natDegree = I.card + J.card := by rw [hGL_deg, hcard_sum]
    have hGL_Δ_ne' : (G_L.resultant G_L.derivative (I.card + J.card) (I.card + J.card - 1)).coeff ν ≠ 0 := by
      rwa [hcard_sum]
    have hGL_Δ_lt' : ∀ k < ν, (G_L.resultant G_L.derivative (I.card + J.card) (I.card + J.card - 1)).coeff k = 0 := by
      rwa [hcard_sum]
    obtain ⟨F, ν_F, hνF_le, hFm, hFd, hFv, hF0, hFroot, hFΔ_lt, hFΔ_ne, hval_le⟩ :=
      local_coprime_splitting_descent (w.valuation L) hI_pos hJ_pos (le_refl (ν + 1))
        hGL_mon hGL_deg' hGL_v hGL_Δ_ne' hGL_Δ_lt' hGL_root
        hF₀m hH₀m hF₀d hH₀d hF₀v hH₀v hsplit hres hF₀_y0
    have hF0_splits : (F.map (Polynomial.evalRingHom 0)).Splits := by
      rw [hF0]
      change (linProd I).Splits
      have hprod_splits : ∀ S : Multiset L, (linProd S).Splits := by
        intro S
        induction S using Multiset.induction_on with
        | empty => rw [linProd_zero]; exact Polynomial.Splits.one
        | cons a S ihS =>
          rw [linProd_cons]
          exact (Polynomial.Splits.X_sub_C a).mul ihS
      exact hprod_splits I
    have hF0_roots : ∀ α ∈ (F.map (Polynomial.evalRingHom 0)).roots,
        w.valuation L (α - yL 0) < 1 := by
      intro α hα
      rw [hF0] at hα
      have hev0 : (linProd I).eval α = 0 := (Polynomial.mem_roots hF₀m.ne_zero).mp hα
      rw [linProd_eval] at hev0
      obtain ⟨a, haI, haeq⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hev0)
      have hαa : α = a := sub_eq_zero.mp haeq
      rw [hαa]
      exact hI_lt a haI
    rw [hcard_sum, hGL_res, Polynomial.coeff_map] at hval_le
    exact ⟨I.card, F, ν_F, hI_pos, by omega, hνF_le, hFm, hFd, hFv, hF0_splits, hF0_roots,
      hFroot, hFΔ_lt, hFΔ_ne, hval_le⟩

end Smale5
