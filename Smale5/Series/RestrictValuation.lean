/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.Valuation.LocalSubring

/-! # Restricting a nontrivial valuation to a number field -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open IsDedekindDomain NumberField
variable {K Γ : Type*} [Field K] [NumberField K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ)

omit [NumberField K] in
lemma integers_bounded (x : 𝓞 K) : v (algebraMap (𝓞 K) K x) ≤ 1 := by
  let A := v.valuationSubring
  have hi : IsIntegral ℤ (algebraMap (𝓞 K) K x) := RingOfIntegers.isIntegral_coe x
  have ha : IsIntegral A (algebraMap (𝓞 K) K x) := hi.tower_top
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp ha
  rw [← hz]
  exact (Valuation.mem_valuationSubring_iff v _).mp z.property

theorem finite_place (hn : v.IsNontrivial) :
    ∃ w : HeightOneSpectrum (𝓞 K), (w.valuation K).IsEquiv v := by
  let A := v.valuationSubring
  let f : 𝓞 K →+* A := (algebraMap (𝓞 K) K).codRestrict A.toSubring
    (fun x => (Valuation.mem_valuationSubring_iff v _).mpr (integers_bounded v x))
  let I := Ideal.comap f (IsLocalRing.maximalIdeal A)
  have he (x : 𝓞 K) : x ∈ I ↔ v (algebraMap (𝓞 K) K x) < 1 :=
    by
      change f x ∈ IsLocalRing.maximalIdeal A ↔ v ((f x : A) : K) < 1
      exact Valuation.mem_maximalIdeal_iff _ v
  have hunit (x : 𝓞 K) (h : x ∉ I) : v (algebraMap (𝓞 K) K x) = 1 :=
    (integers_bounded v x).antisymm (le_of_not_gt (fun hl => h ((he x).mpr hl)))
  have hbot : I ≠ ⊥ := by
    intro hb
    obtain ⟨y,hy⟩ := Valuation.IsNontrivial_iff_exists_one_lt.mp hn
    obtain ⟨a,b,hb',rfl⟩ := IsFractionRing.div_surjective (𝓞 K) y
    have hu := hunit b (by simpa [hb] using hb')
    rw [map_div₀,hu,div_one] at hy
    exact hy.not_ge (integers_bounded v a)
  let w : HeightOneSpectrum (𝓞 K) :=
    ⟨I,Ideal.comap_isPrime f (IsLocalRing.maximalIdeal A),hbot⟩
  have hle : (w.valuation K).valuationSubring ≤ v.valuationSubring := by
    intro y hy
    obtain ⟨a,b,h⟩ := w.exists_primeCompl_mul_eq_of_integer y
      ((Valuation.mem_valuationSubring_iff _ _).mp hy)
    have h' := congrArg v h
    rw [map_mul,hunit b b.property,mul_one] at h'
    exact (Valuation.mem_valuationSubring_iff _ _).mpr (h'.trans_le (integers_bounded v a))
  refine ⟨w,(Valuation.isEquiv_iff_valuationSubring _ _).mpr ?_⟩
  rw [← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring] at hle ⊢
  exact ValuationSubring.eq_of_le_of_ne_top _ hle
    (fun h => (v.valuationSubring_eq_top_iff.mp h) hn)

end Smale5.TameBranches
