/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Geometry.FunctionFieldPlaces
import Smale5.Geometry.GenusZeroRatFunc
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! # Genus and the hyperbolicity dichotomy

The Riemann–Roch description of genus gives the curve type used in the first clause of
NonhyperbolicParamHyp.
-/

namespace Smale5

open scoped Classical

abbrev QbarR := AlgebraicNumbers

/-! ## Section 1: Finite-Dimensionality of `rrSpace Ω D` and Monotonicity of Defect -/

section FiniteDimAndMonotonicity

variable {Ω : Type} [Field Ω] [Algebra QbarR Ω]

/-- If every transcendental `u ∈ Ω` has a pole at some `CurvePlace Ω`, then `L(0) = span ℚ̄ {1}`. -/
lemma rrSpace_zero_eq_span_one
    (hpole : ∀ u : Ω, Transcendental QbarR u → ∃ v : CurvePlace Ω, 1 < v.1 u) :
    rrSpace Ω 0 = Submodule.span QbarR ({(1 : Ω)} : Set Ω) := by
  apply le_antisymm
  · intro z hz
    have hnot_trans : ¬ Transcendental QbarR z := by
      intro ht
      obtain ⟨v, hv⟩ := hpole z ht
      have hle : v.1 z ≤ 1 := by simpa using hz v
      exact not_lt_of_ge hle hv
    have halg : IsAlgebraic QbarR z := by
      rwa [Transcendental, not_not] at hnot_trans
    have hsplit : (minpoly QbarR z).Splits := IsAlgClosed.splits _
    obtain ⟨c, hc⟩ : ∃ c : QbarR, algebraMap QbarR Ω c = z := by
      have hirr : Irreducible (minpoly QbarR z) := minpoly.irreducible halg.isIntegral
      have hdeg_eq : (minpoly QbarR z).degree = 1 :=
        IsAlgClosed.degree_eq_one_of_irreducible QbarR hirr
      have hdeg : (minpoly QbarR z).natDegree = 1 :=
        Polynomial.natDegree_eq_of_degree_eq_some hdeg_eq
      have hmon : (minpoly QbarR z).Monic := minpoly.monic halg.isIntegral
      have hlin : minpoly QbarR z = Polynomial.X + Polynomial.C ((minpoly QbarR z).coeff 0) := by
        conv_lhs => rw [Polynomial.eq_X_add_C_of_degree_le_one (le_of_eq hdeg_eq)]
        have h1 : (minpoly QbarR z).coeff 1 = 1 := by
          rw [← hdeg]; exact hmon.leadingCoeff
        rw [h1, Polynomial.C_1, one_mul]
      refine ⟨-((minpoly QbarR z).coeff 0), ?_⟩
      have h0 : Polynomial.aeval z (minpoly QbarR z) = 0 := minpoly.aeval QbarR z
      rw [hlin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at h0
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left h0 |>.symm
    rw [Submodule.mem_span_singleton]
    refine ⟨c, ?_⟩
    rw [Algebra.smul_def, mul_one, hc]
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    intro v
    simp

/-- `L(0)` is finite-dimensional over `ℚ̄` with `finrank ℚ̄ (rrSpace Ω 0) = 1`. -/
lemma rrSpace_zero_finite_and_finrank
    (hpole : ∀ u : Ω, Transcendental QbarR u → ∃ v : CurvePlace Ω, 1 < v.1 u) :
    Module.Finite QbarR (rrSpace Ω 0) ∧ Module.finrank QbarR (rrSpace Ω 0) = 1 := by
  rw [rrSpace_zero_eq_span_one hpole]
  refine ⟨Module.Finite.span_of_finite QbarR (Set.finite_singleton (1 : Ω)), ?_⟩
  exact finrank_span_singleton (one_ne_zero : (1 : Ω) ≠ 0)

/-- Adding a single place `w` preserves finite-dimensionality of `rrSpace Ω D`. -/
lemma rrSpace_add_single_finite
    (hres : ∀ (w : CurvePlace Ω) (u : Ω), w.1 u ≤ 1 → ∃ c : QbarR, w.1 (u - algebraMap QbarR Ω c) < 1)
    (D : CurvePlace Ω →₀ ℤ) (w : CurvePlace Ω)
    (hfin : Module.Finite QbarR (rrSpace Ω D)) :
    Module.Finite QbarR (rrSpace Ω (D + Finsupp.single w 1)) := by
  have hle : rrSpace Ω D ≤ rrSpace Ω (D + Finsupp.single w 1) := by
    intro z hz v
    refine le_trans (hz v) ?_
    rw [Finsupp.add_apply, WithZero.exp_le_exp]
    by_cases hvw : v = w
    · subst hvw; simp
    · rw [Finsupp.single_eq_of_ne hvw]; simp
  by_cases heq : rrSpace Ω D = rrSpace Ω (D + Finsupp.single w 1)
  · rwa [← heq]
  · have hex : ∃ z₀ ∈ rrSpace Ω (D + Finsupp.single w 1), z₀ ∉ rrSpace Ω D := by
      by_contra h
      push Not at h
      exact heq (le_antisymm hle h)
    rcases hex with ⟨z₀, hz₀_in, hz₀_not⟩
    have hz₀_val : w.1 z₀ = WithZero.exp (D w + 1) := by
      have hle_w : w.1 z₀ ≤ WithZero.exp (D w + 1) := by
        simpa [Finsupp.add_apply, Finsupp.single_eq_same] using hz₀_in w
      have hgt_w : WithZero.exp (D w) < w.1 z₀ := by
        by_contra hle'
        push Not at hle'
        apply hz₀_not
        intro v
        by_cases hvw : v = w
        · subst hvw; exact hle'
        · have hv := hz₀_in v
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hvw, add_zero] at hv
          exact hv
      have hz₀_ne : w.1 z₀ ≠ 0 := by
        intro h0; rw [h0] at hgt_w; exact not_lt_of_ge zero_le hgt_w
      obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hz₀_ne
      rw [← hk] at hle_w hgt_w ⊢
      have h1 : Multiplicative.toAdd k ≤ D w + 1 := WithZero.coe_le_coe.mp hle_w
      have h2 : D w < Multiplicative.toAdd k := WithZero.coe_lt_coe.mp hgt_w
      have hk_eq : Multiplicative.toAdd k = D w + 1 := by omega
      change (k : WithZero (Multiplicative ℤ)) = WithZero.exp (D w + 1)
      rw [← hk_eq]; rfl
    have hz₀_ne0 : z₀ ≠ 0 := by
      intro h0; rw [h0, map_zero] at hz₀_val
      exact WithZero.zero_ne_coe hz₀_val
    have hsup : rrSpace Ω (D + Finsupp.single w 1) ≤ rrSpace Ω D ⊔ Submodule.span QbarR {z₀} := by
      intro z hz
      have hdiv_le : w.1 (z / z₀) ≤ 1 := by
        rw [map_div₀, hz₀_val]
        have hzw : w.1 z ≤ WithZero.exp (D w + 1) := by
          simpa [Finsupp.add_apply, Finsupp.single_eq_same] using hz w
        exact div_le_one_of_le₀ hzw zero_le
      obtain ⟨c, hc⟩ := hres w (z / z₀) hdiv_le
      have hdiff_in : z - c • z₀ ∈ rrSpace Ω D := by
        intro v
        by_cases hvw : v = w
        · subst hvw
          have hmul : v.1 (z - c • z₀) = v.1 (z / z₀ - algebraMap QbarR Ω c) * v.1 z₀ := by
            rw [← map_mul, sub_mul, div_mul_cancel₀ _ hz₀_ne0, Algebra.smul_def]
          rw [hmul, hz₀_val]
          have hlt : v.1 (z / z₀ - algebraMap QbarR Ω c) * WithZero.exp (D v + 1) <
              WithZero.exp (D v + 1) := by
            calc v.1 (z / z₀ - algebraMap QbarR Ω c) * WithZero.exp (D v + 1)
                < 1 * WithZero.exp (D v + 1) :=
                  mul_lt_mul_of_pos_right hc (WithZero.zero_lt_coe _)
              _ = WithZero.exp (D v + 1) := one_mul _
          by_cases h0 : v.1 (z - c • z₀) = 0
          · rw [hmul, hz₀_val] at h0; rw [h0]; exact zero_le
          · rw [hmul, hz₀_val] at h0
            obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp h0
            rw [← hk] at hlt ⊢
            have hlt' : Multiplicative.toAdd k < D v + 1 := WithZero.coe_lt_coe.mp hlt
            exact WithZero.coe_le_coe.mpr (show Multiplicative.toAdd k ≤ D v by omega)
        · have hvz : v.1 z ≤ WithZero.exp (D v) := by
            simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne hvw] using hz v
          have hvz0 : v.1 z₀ ≤ WithZero.exp (D v) := by
            simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne hvw] using hz₀_in v
          have hvc : v.1 (c • z₀) ≤ WithZero.exp (D v) := by
            rw [Algebra.smul_def, map_mul]
            by_cases hc0 : c = 0
            · simp [hc0]
            · rw [v.2.2 c hc0, one_mul]; exact hvz0
          exact le_trans (v.1.map_sub z (c • z₀)) (max_le hvz hvc)
      have hdecomp : z = (z - c • z₀) + c • z₀ := by abel
      rw [hdecomp]
      exact Submodule.add_mem_sup hdiff_in (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton z₀)))
    have _ : Module.Finite QbarR (Submodule.span QbarR ({z₀} : Set Ω)) :=
      Module.Finite.span_of_finite QbarR (Set.finite_singleton z₀)
    have _ : Module.Finite QbarR (rrSpace Ω D ⊔ Submodule.span QbarR ({z₀} : Set Ω) : Submodule QbarR Ω) := by
      let f : (rrSpace Ω D × Submodule.span QbarR ({z₀} : Set Ω)) →ₗ[QbarR]
          (rrSpace Ω D ⊔ Submodule.span QbarR ({z₀} : Set Ω) : Submodule QbarR Ω) :=
        { toFun := fun p => ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
          map_add' := fun p q => by ext; dsimp; ring
          map_smul' := fun c p => by ext; dsimp; exact (smul_add c p.1.1 p.2.1).symm }
      exact Module.Finite.of_surjective f (fun ⟨u, hu⟩ => by
        rcases Submodule.mem_sup.mp hu with ⟨a, ha, b, hb, rfl⟩
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩)
    exact Module.Finite.of_injective (Submodule.inclusion hsup) (Submodule.inclusion_injective hsup)

/-- Every Riemann–Roch space `L(D)` is finite-dimensional over `ℚ̄`. -/
theorem rrSpace_finite
    (hpole : ∀ u : Ω, Transcendental QbarR u → ∃ v : CurvePlace Ω, 1 < v.1 u)
    (hres : ∀ (w : CurvePlace Ω) (u : Ω), w.1 u ≤ 1 → ∃ c : QbarR, w.1 (u - algebraMap QbarR Ω c) < 1)
    (D : CurvePlace Ω →₀ ℤ) :
    Module.Finite QbarR (rrSpace Ω D) := by
  have hnonneg : ∀ (n : ℕ) (E : CurvePlace Ω →₀ ℤ),
      (∀ v, 0 ≤ E v) → (∑ v ∈ E.support, (E v).toNat) = n → Module.Finite QbarR (rrSpace Ω E) := by
    intro n
    induction n with
    | zero =>
      intro E hE hsum
      have hE0 : E = 0 := by
        ext v
        by_cases hv : v ∈ E.support
        · have h0 := Finset.sum_eq_zero_iff.mp hsum v hv
          have hge := hE v
          have hne : E v ≠ 0 := Finsupp.mem_support_iff.mp hv
          omega
        · exact Finsupp.notMem_support_iff.mp hv
      rw [hE0]
      exact (rrSpace_zero_finite_and_finrank hpole).1
    | succ n ih =>
      intro E hE hsum
      have hne_supp : E.support.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, Finset.sum_empty] at hsum
        omega
      obtain ⟨w, hw⟩ := hne_supp
      have hw_pos : 0 < E w := lt_of_le_of_ne (hE w) (Ne.symm (Finsupp.mem_support_iff.mp hw))
      let E' : CurvePlace Ω →₀ ℤ := E - Finsupp.single w 1
      have hE_eq : E = E' + Finsupp.single w 1 := by
        ext v; simp [E']
      have hE'_nonneg : ∀ v, 0 ≤ E' v := by
        intro v
        simp only [E', Finsupp.sub_apply]
        by_cases hvw : v = w
        · subst hvw; simp; omega
        · rw [Finsupp.single_eq_of_ne hvw, sub_zero]; exact hE v
      have hE'_sum : (∑ v ∈ E'.support, (E' v).toNat) = n := by
        have hsub : E'.support ⊆ E.support := by
          intro v hv
          rw [Finsupp.mem_support_iff] at hv ⊢
          by_contra h0
          apply hv
          simp only [E', Finsupp.sub_apply, h0, zero_sub]
          by_cases hvw : v = w
          · subst hvw; exact absurd h0 (Finsupp.mem_support_iff.mp hw)
          · rw [Finsupp.single_eq_of_ne hvw, neg_zero]
        have hsum_eq : ∑ v ∈ E'.support, (E' v).toNat = ∑ v ∈ E.support, (E' v).toNat := by
          refine Finset.sum_subset hsub ?_
          intro v _ hv'
          rw [Finsupp.notMem_support_iff.mp hv']; rfl
        rw [hsum_eq]
        have hdiff : ∑ v ∈ E.support, (E' v).toNat + 1 = ∑ v ∈ E.support, (E v).toNat := by
          rw [← Finset.add_sum_erase _ _ hw, ← Finset.add_sum_erase _ (fun v => (E v).toNat) hw]
          have hrest : ∑ v ∈ E.support.erase w, (E' v).toNat =
              ∑ v ∈ E.support.erase w, (E v).toNat := by
            refine Finset.sum_congr rfl fun v hv => ?_
            have hne : v ≠ w := Finset.ne_of_mem_erase hv
            simp [E', Finsupp.single_eq_of_ne hne]
          rw [hrest]
          have hw_eq : (E' w).toNat + 1 = (E w).toNat := by
            simp only [E', Finsupp.sub_apply, Finsupp.single_eq_same]
            omega
          omega
        omega
      rw [hE_eq]
      exact rrSpace_add_single_finite hres E' w (ih E' hE'_nonneg hE'_sum)
  let Dpos : CurvePlace Ω →₀ ℤ := D.mapRange (fun k => max k 0) (by simp)
  have hDpos_nonneg : ∀ v, 0 ≤ Dpos v := fun v => by simp [Dpos]
  have hfin_pos : Module.Finite QbarR (rrSpace Ω Dpos) :=
    hnonneg _ Dpos hDpos_nonneg rfl
  have hle : rrSpace Ω D ≤ rrSpace Ω Dpos := by
    intro z hz v
    exact le_trans (hz v) (WithZero.exp_le_exp.mpr (by simp [Dpos]))
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- **Defect Monotonicity**: For `D₁ ≤ D₂`, `deg(D₁) + 1 - dim L(D₁) ≤ deg(D₂) + 1 - dim L(D₂)`. -/
theorem defect_mono
    (hpole : ∀ u : Ω, Transcendental QbarR u → ∃ v : CurvePlace Ω, 1 < v.1 u)
    (hres : ∀ (w : CurvePlace Ω) (u : Ω), w.1 u ≤ 1 → ∃ c : QbarR, w.1 (u - algebraMap QbarR Ω c) < 1)
    {D₁ D₂ : CurvePlace Ω →₀ ℤ} (hle : D₁ ≤ D₂) :
    D₁.degree + 1 - (Module.finrank QbarR (rrSpace Ω D₁) : ℤ) ≤
      D₂.degree + 1 - (Module.finrank QbarR (rrSpace Ω D₂) : ℤ) := by
  have hstep : ∀ (n : ℕ) (D₁ D₂ : CurvePlace Ω →₀ ℤ),
      D₁ ≤ D₂ → (∑ v ∈ (D₂ - D₁).support, (D₂ v - D₁ v).toNat) = n →
      (Module.finrank QbarR (rrSpace Ω D₂) : ℤ) - (Module.finrank QbarR (rrSpace Ω D₁) : ℤ) ≤
        D₂.degree - D₁.degree := by
    intro n
    induction n with
    | zero =>
      intro D₁ D₂ hle hsum
      have heq : D₁ = D₂ := by
        ext v
        by_cases hv : v ∈ (D₂ - D₁).support
        · have h0 := Finset.sum_eq_zero_iff.mp hsum v hv
          have hge : 0 ≤ D₂ v - D₁ v := sub_nonneg.mpr (hle v)
          have hne : D₂ v - D₁ v ≠ 0 := Finsupp.mem_support_iff.mp hv
          omega
        · have h0 : D₂ v - D₁ v = 0 := Finsupp.notMem_support_iff.mp hv
          omega
      subst heq; simp
    | succ n ih =>
      intro D₁ D₂ hle hsum
      have hne_supp : (D₂ - D₁).support.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, Finset.sum_empty] at hsum
        omega
      obtain ⟨w, hw⟩ := hne_supp
      have hw_pos : 0 < D₂ w - D₁ w :=
        lt_of_le_of_ne (sub_nonneg.mpr (hle w)) (Ne.symm (Finsupp.mem_support_iff.mp hw))
      let D₁' : CurvePlace Ω →₀ ℤ := D₁ + Finsupp.single w 1
      have hle' : D₁' ≤ D₂ := by
        intro v
        simp only [D₁', Finsupp.add_apply]
        by_cases hvw : v = w
        · subst hvw; simp; omega
        · rw [Finsupp.single_eq_of_ne hvw, add_zero]; exact hle v
      have hsum' : (∑ v ∈ (D₂ - D₁').support, (D₂ v - D₁' v).toNat) = n := by
        have hsub : (D₂ - D₁').support ⊆ (D₂ - D₁).support := by
          intro v hv
          rw [Finsupp.mem_support_iff] at hv ⊢
          by_contra h0
          apply hv
          simp only [Finsupp.sub_apply] at h0 ⊢
          by_cases hvw : v = w
          · subst hvw; exact absurd h0 (Finsupp.mem_support_iff.mp hw)
          · simp [D₁', Finsupp.single_eq_of_ne hvw, h0]
        have hsum_eq : ∑ v ∈ (D₂ - D₁').support, (D₂ v - D₁' v).toNat =
            ∑ v ∈ (D₂ - D₁).support, (D₂ v - D₁' v).toNat := by
          refine Finset.sum_subset hsub ?_
          intro v _ hv'
          have h0 : D₂ v - D₁' v = 0 := Finsupp.notMem_support_iff.mp hv'
          rw [h0]; rfl
        rw [hsum_eq]
        have hdiff : ∑ v ∈ (D₂ - D₁).support, (D₂ v - D₁' v).toNat + 1 =
            ∑ v ∈ (D₂ - D₁).support, (D₂ v - D₁ v).toNat := by
          rw [← Finset.add_sum_erase _ _ hw, ← Finset.add_sum_erase _ (fun v => (D₂ v - D₁ v).toNat) hw]
          have hrest : ∑ v ∈ (D₂ - D₁).support.erase w, (D₂ v - D₁' v).toNat =
              ∑ v ∈ (D₂ - D₁).support.erase w, (D₂ v - D₁ v).toNat := by
            refine Finset.sum_congr rfl fun v hv => ?_
            have hne : v ≠ w := Finset.ne_of_mem_erase hv
            simp [D₁', Finsupp.single_eq_of_ne hne]
          rw [hrest]
          have hw_eq : (D₂ w - D₁' w).toNat + 1 = (D₂ w - D₁ w).toNat := by
            simp only [D₁', Finsupp.add_apply, Finsupp.single_eq_same]
            omega
          omega
        omega
      have h1 : (Module.finrank QbarR (rrSpace Ω D₁') : ℤ) ≤
          (Module.finrank QbarR (rrSpace Ω D₁) : ℤ) + 1 := by
        exact_mod_cast finrank_rrSpace_add_single_le hres D₁ w (rrSpace_finite hpole hres D₁')
      have h2 := ih D₁' D₂ hle' hsum'
      have hdeg : D₁'.degree = D₁.degree + 1 := by
        simp only [D₁', map_add]
        congr 1
        change ∑ i ∈ (Finsupp.single w (1 : ℤ)).support, (Finsupp.single w (1 : ℤ)) i = 1
        simp
      linarith
  have := hstep _ D₁ D₂ hle rfl
  linarith

end FiniteDimAndMonotonicity

/-! ## Section 2: Principal Divisors and Linear Equivalence `L(D) ≃ₗ L(D + div(z))` -/

section PrincipalDivisors

variable {Ω : Type} [Field Ω] [Algebra QbarR Ω]

/-- Every nonzero `z ∈ Ω` has `v.1 z ≠ 1` at only finitely many places `v : CurvePlace Ω`. -/
theorem finite_curvePlace_ne_one
    {x y : Ω} (hx : Transcendental QbarR x)
    (hadj : IntermediateField.adjoin QbarR ({x, y} : Set Ω) = ⊤)
    (hy_alg : IsAlgebraic (IntermediateField.adjoin QbarR ({x} : Set Ω)) y)
    {z : Ω} (hz0 : z ≠ 0) :
    { v : CurvePlace Ω | v.1 z ≠ 1 }.Finite := by
  have hx0 : x ≠ 0 := by
    intro h0; subst h0; exact hx ⟨Polynomial.X, Polynomial.X_ne_zero, by simp⟩
  have hfin_inf : { v : CurvePlace Ω | 1 < v.1 x }.Finite := by
    have hx_inv : Transcendental QbarR x⁻¹ := transcendental_inv hx
    have hadj_inv : IntermediateField.adjoin QbarR ({x⁻¹, y} : Set Ω) = ⊤ := by
      rw [eq_top_iff]
      intro u _
      have hle : IntermediateField.adjoin QbarR ({x, y} : Set Ω) ≤
          IntermediateField.adjoin QbarR ({x⁻¹, y} : Set Ω) := by
        rw [IntermediateField.adjoin_le_iff]
        rintro w (hw | hw)
        · subst hw
          have hm : w⁻¹ ∈ IntermediateField.adjoin QbarR ({w⁻¹, y} : Set Ω) :=
            IntermediateField.subset_adjoin _ _ (by simp)
          simpa using inv_mem hm
        · rw [Set.mem_singleton_iff] at hw; subst hw
          exact IntermediateField.subset_adjoin _ _ (by simp)
      exact hle (by rw [hadj]; exact IntermediateField.mem_top)
    have hK_eq : IntermediateField.adjoin QbarR ({x⁻¹} : Set Ω) =
        IntermediateField.adjoin QbarR ({x} : Set Ω) := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]
        rintro w hw; rw [Set.mem_singleton_iff] at hw; subst hw
        exact inv_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton x))
      · rw [IntermediateField.adjoin_le_iff]
        rintro w hw; rw [Set.mem_singleton_iff] at hw; subst hw
        simpa using inv_mem (IntermediateField.subset_adjoin QbarR ({w⁻¹} : Set Ω) (Set.mem_singleton w⁻¹))
    have hy_alg_inv : IsAlgebraic (IntermediateField.adjoin QbarR ({x⁻¹} : Set Ω)) y := by
      rwa [hK_eq]
    have hxinv_int : @IsIntegral (Polynomial QbarR) Ω _ _
        (Polynomial.aeval (R := QbarR) x⁻¹).toAlgebra x⁻¹ := by
      refine ⟨Polynomial.X - Polynomial.C Polynomial.X, Polynomial.monic_X_sub_C _, ?_⟩
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
      change x⁻¹ - Polynomial.aeval (R := QbarR) x⁻¹ Polynomial.X = 0
      rw [Polynomial.aeval_X, sub_self]
    have hfin := finite_curvePlace_lt_one_of_transcendental hx_inv hadj_inv hy_alg_inv
      (inv_ne_zero hx0) hxinv_int
    refine hfin.subset fun v hv => ?_
    have hv_inv : v.1 x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hv
    exact ⟨le_of_lt hv_inv, hv_inv⟩
  -- Write `z = a / b` with `a, b` integral over `ℚ̄[x]` and nonzero.
  have hfrac : ∃ a b : Ω, a ≠ 0 ∧ b ≠ 0 ∧
      @IsIntegral (Polynomial QbarR) Ω _ _ (Polynomial.aeval (R := QbarR) x).toAlgebra a ∧
      @IsIntegral (Polynomial QbarR) Ω _ _ (Polynomial.aeval (R := QbarR) x).toAlgebra b ∧
      z * b = a := by
    -- `z` is algebraic over `ℚ̄(x)` by `isAlgebraic_of_transcendental`.
    have hz_alg : IsAlgebraic (IntermediateField.adjoin QbarR ({x} : Set Ω)) z :=
      (isAlgebraic_of_transcendental hx hadj hy_alg hx).isAlgebraic z
    rcases hz_alg with ⟨p, hp0, hp⟩
    -- Clear denominators of `p` over `ℚ̄[x]`.
    have hfrac_ex : ∀ i : Fin (p.natDegree + 1), ∃ num den : Polynomial QbarR, den ≠ 0 ∧
        (p.coeff i.1 : Ω) = Polynomial.aeval (R := QbarR) x num / Polynomial.aeval (R := QbarR) x den := by
      intro i
      let ratX : RatFunc QbarR := algebraMap (Polynomial QbarR) (RatFunc QbarR) Polynomial.X
      have hratX : ratFuncEmbed hx ratX = x := by rw [ratFuncEmbed_algebraMap, Polynomial.aeval_X]
      have hle : IntermediateField.adjoin QbarR ({x} : Set Ω) ≤ (ratFuncEmbed hx).fieldRange := by
        rw [IntermediateField.adjoin_le_iff]; rintro _ rfl; exact ⟨ratX, hratX⟩
      obtain ⟨r, hr⟩ := hle (p.coeff i.1).2
      obtain ⟨⟨num, den⟩, hsurj⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial QbarR)) r
      have h1 := congrArg (ratFuncEmbed hx) hsurj
      change ratFuncEmbed hx r = (p.coeff i.1 : Ω) at hr
      rw [map_mul, ratFuncEmbed_algebraMap, ratFuncEmbed_algebraMap, hr] at h1
      have hden0 : Polynomial.aeval (R := QbarR) x den ≠ 0 :=
        fun h0 => nonZeroDivisors.ne_zero den.2 (aeval_injective_of_transcendental hx (by simpa using h0))
      exact ⟨num, den, nonZeroDivisors.ne_zero den.2, eq_div_of_mul_eq hden0 h1⟩
    choose num den hden0 hfrac_p using hfrac_ex
    let D : Polynomial QbarR := ∏ i : Fin (p.natDegree + 1), den i
    have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hden0 i
    let q : Polynomial (Polynomial QbarR) :=
      ∑ i : Fin (p.natDegree + 1),
        Polynomial.monomial i.1 (num i * ∏ j ∈ Finset.univ.erase i, den j)
    have hq_coeff : ∀ i : Fin (p.natDegree + 1),
        Polynomial.aeval (R := QbarR) x (q.coeff i.1) =
          Polynomial.aeval (R := QbarR) x D * (p.coeff i.1 : Ω) := by
      intro i
      have hc : q.coeff i.1 = num i * ∏ j ∈ Finset.univ.erase i, den j := by
        simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; exact ite_eq_right (fun h => absurd (Fin.ext h) hji)
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hc]
      have hD_split : D = den i * ∏ j ∈ Finset.univ.erase i, den j :=
        (Finset.mul_prod_erase Finset.univ den (Finset.mem_univ i)).symm
      have hdeni0 : Polynomial.aeval (R := QbarR) x (den i) ≠ 0 :=
        fun h0 => hden0 i (aeval_injective_of_transcendental hx (by simpa using h0))
      rw [hfrac_p i, hD_split, map_mul, map_mul]
      field_simp [hdeni0]
    have hq0 : q ≠ 0 := by
      intro h0
      let i_top : Fin (p.natDegree + 1) := ⟨p.natDegree, Nat.lt_succ_self _⟩
      have h1 := hq_coeff i_top
      rw [h0, Polynomial.coeff_zero, map_zero] at h1
      have hDx0 : Polynomial.aeval (R := QbarR) x D ≠ 0 :=
        fun h => hD0 (aeval_injective_of_transcendental hx (by simpa using h))
      have hlc_val0 : ((p.coeff p.natDegree : IntermediateField.adjoin QbarR ({x} : Set Ω)) : Ω) = 0 :=
        (mul_eq_zero.mp h1.symm).resolve_left hDx0
      exact Polynomial.leadingCoeff_ne_zero.mpr hp0 (Subtype.ext hlc_val0)
    have hqdeg : q.natDegree ≤ p.natDegree := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      exact le_trans (Polynomial.natDegree_monomial_le _) (Nat.lt_succ_iff.mp i.2)
    have hq_eval : Polynomial.eval₂ (Polynomial.aeval (R := QbarR) x) z q = 0 := by
      rw [Polynomial.eval₂_eq_sum_range' (f := (Polynomial.aeval (R := QbarR) x : Polynomial QbarR →+* Ω))
        (x := z) (Nat.lt_succ_of_le hqdeg)]
      rw [← Fin.sum_univ_eq_sum_range]
      have hsum : ∑ i : Fin (p.natDegree + 1),
          (Polynomial.aeval (R := QbarR) x : Polynomial QbarR →+* Ω) (q.coeff i.1) * z ^ i.1 =
          Polynomial.aeval (R := QbarR) x D *
            ∑ i : Fin (p.natDegree + 1), (p.coeff i.1 : Ω) * z ^ i.1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change Polynomial.aeval (R := QbarR) x (q.coeff i.1) * z ^ i.1 = _
        rw [hq_coeff i, mul_assoc]
      rw [hsum]
      have hp_eval : ∑ i : Fin (p.natDegree + 1), (p.coeff i.1 : Ω) * z ^ i.1 = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun k => (p.coeff k : Ω) * z ^ k)]
        simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] using hp
      rw [hp_eval, mul_zero]
    let bPoly : Polynomial QbarR := q.leadingCoeff
    let b : Ω := Polynomial.aeval (R := QbarR) x bPoly
    have hb0 : b ≠ 0 := fun h =>
      Polynomial.leadingCoeff_ne_zero.mpr hq0
        (aeval_injective_of_transcendental hx (by simpa [b, bPoly] using h))
    let _ : Algebra (Polynomial QbarR) Ω := (Polynomial.aeval (R := QbarR) x).toAlgebra
    have hb_int : IsIntegral (Polynomial QbarR) b := by
      refine ⟨Polynomial.X - Polynomial.C bPoly, Polynomial.monic_X_sub_C _, ?_⟩
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
      exact sub_self b
    -- `a := z * b` is integral over `ℚ̄[x]`: multiply `q(z) = 0` by `bPoly^(deg q - 1)`.
    have hq_deg_pos : 1 ≤ q.natDegree := by
      by_contra h0
      have hd0 : q.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.eval₂_C] at hq_eval
      exact hb0 (by simpa [b, bPoly, Polynomial.leadingCoeff, hd0] using hq_eval)
    let a : Ω := z * b
    have ha0 : a ≠ 0 := mul_ne_zero hz0 hb0
    have ha_int : IsIntegral (Polynomial QbarR) a := by
      let r : Polynomial (Polynomial QbarR) :=
        Polynomial.X ^ q.natDegree +
          ∑ i ∈ Finset.range q.natDegree,
            Polynomial.monomial i (q.coeff i * bPoly ^ (q.natDegree - 1 - i))
      refine ⟨r, ?_, ?_⟩
      · have hdeg_sum : (∑ i ∈ Finset.range q.natDegree,
            Polynomial.monomial i (q.coeff i * bPoly ^ (q.natDegree - 1 - i))).degree <
            (Polynomial.X ^ q.natDegree : Polynomial (Polynomial QbarR)).degree := by
          rw [Polynomial.degree_X_pow]
          refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
          rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
          intro i hi
          exact lt_of_le_of_lt (Polynomial.degree_monomial_le _ _)
            (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
        exact (Polynomial.monic_X_pow q.natDegree).add_of_left hdeg_sum
      · rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
        have hmul_eq : a ^ q.natDegree +
            ∑ i ∈ Finset.range q.natDegree,
              Polynomial.eval₂ (algebraMap (Polynomial QbarR) Ω) a
                (Polynomial.monomial i (q.coeff i * bPoly ^ (q.natDegree - 1 - i))) =
            b ^ (q.natDegree - 1) * Polynomial.eval₂ (Polynomial.aeval (R := QbarR) x) z q := by
          rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, mul_add, Finset.mul_sum]
          have htop : a ^ q.natDegree =
              b ^ (q.natDegree - 1) * ((Polynomial.aeval (R := QbarR) x) (q.coeff q.natDegree) * z ^ q.natDegree) := by
            have hb_top : Polynomial.aeval (R := QbarR) x (q.coeff q.natDegree) = b := rfl
            rw [hb_top]
            have hpow : b ^ (q.natDegree - 1) * b = b ^ q.natDegree := by
              conv_rhs => rw [show q.natDegree = (q.natDegree - 1) + 1 by omega, pow_succ]
            calc a ^ q.natDegree = z ^ q.natDegree * b ^ q.natDegree := mul_pow z b q.natDegree
              _ = z ^ q.natDegree * (b ^ (q.natDegree - 1) * b) := by rw [hpow]
              _ = b ^ (q.natDegree - 1) * (b * z ^ q.natDegree) := by ring
          have hrest : ∑ i ∈ Finset.range q.natDegree,
              Polynomial.eval₂ (algebraMap (Polynomial QbarR) Ω) a
                (Polynomial.monomial i (q.coeff i * bPoly ^ (q.natDegree - 1 - i))) =
              ∑ i ∈ Finset.range q.natDegree,
                b ^ (q.natDegree - 1) *
                  ((Polynomial.aeval (R := QbarR) x) (q.coeff i) * z ^ i) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_range] at hi
            rw [Polynomial.eval₂_monomial]
            change Polynomial.aeval (R := QbarR) x (q.coeff i * bPoly ^ (q.natDegree - 1 - i)) *
              (z * b) ^ i = _
            rw [map_mul, map_pow, mul_pow]
            have hpow : b ^ (q.natDegree - 1 - i) * b ^ i = b ^ (q.natDegree - 1) := by
              rw [← pow_add, Nat.sub_add_cancel (by omega)]
            calc Polynomial.aeval (R := QbarR) x (q.coeff i) * b ^ (q.natDegree - 1 - i) *
                  (z ^ i * b ^ i)
                = Polynomial.aeval (R := QbarR) x (q.coeff i) * z ^ i *
                  (b ^ (q.natDegree - 1 - i) * b ^ i) := by ring
              _ = Polynomial.aeval (R := QbarR) x (q.coeff i) * z ^ i * b ^ (q.natDegree - 1) := by
                  rw [hpow]
              _ = b ^ (q.natDegree - 1) * (Polynomial.aeval (R := QbarR) x (q.coeff i) * z ^ i) := by
                  ring
          rw [htop, hrest, add_comm]; rfl
        rw [hmul_eq, hq_eval, mul_zero]
    exact ⟨a, b, ha0, hb0, ha_int, hb_int, rfl⟩
  rcases hfrac with ⟨a, b, ha0, hb0, ha_int, hb_int, hzb⟩
  have hfin_a := finite_curvePlace_lt_one_of_transcendental hx hadj hy_alg ha0 ha_int
  have hfin_b := finite_curvePlace_lt_one_of_transcendental hx hadj hy_alg hb0 hb_int
  refine (hfin_inf.union (hfin_a.union hfin_b)).subset ?_
  intro v hv
  rcases lt_or_ge 1 (v.1 x) with hvx | hvx
  · exact Or.inl hvx
  · right
    have hva_le : v.1 a ≤ 1 := by
      let _ : Algebra (Polynomial QbarR) Ω := (Polynomial.aeval (R := QbarR) x).toAlgebra
      rcases ha_int with ⟨P, hP_monic, hP_eval⟩
      by_contra hgt; push Not at hgt
      have hdeg_pos : 1 ≤ P.natDegree := by
        by_contra h0
        have hd0 : P.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.eval₂_C] at hP_eval
        have hlc1 : P.coeff 0 = 1 := by simpa [Polynomial.Monic, Polynomial.leadingCoeff, hd0] using hP_monic
        rw [hlc1, map_one] at hP_eval
        exact one_ne_zero hP_eval
      have hsum : a ^ P.natDegree = -(∑ i ∈ Finset.range P.natDegree,
          Polynomial.aeval (R := QbarR) x (P.coeff i) * a ^ i) := by
        rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP_monic.coeff_natDegree,
          map_one, one_mul] at hP_eval
        exact eq_neg_of_add_eq_zero_right hP_eval
      have hlt : v.1 (∑ i ∈ Finset.range P.natDegree,
          Polynomial.aeval (R := QbarR) x (P.coeff i) * a ^ i) < v.1 (a ^ P.natDegree) := by
        refine Valuation.map_sum_lt v.1 ?_ ?_
        · rw [map_pow]
          exact ne_of_gt (lt_of_lt_of_le (zero_lt_one' (WithZero (Multiplicative ℤ))) (le_of_lt (one_lt_pow₀ hgt (by omega))))
        · intro i hi
          rw [Finset.mem_range] at hi
          rw [map_mul, map_pow, map_pow]
          calc v.1 (Polynomial.aeval (R := QbarR) x (P.coeff i)) * v.1 a ^ i
              ≤ 1 * v.1 a ^ i := mul_le_mul_of_nonneg_right (curvePlace_aeval_le_one v hvx _) zero_le
            _ = v.1 a ^ i := one_mul _
            _ < v.1 a ^ P.natDegree := pow_lt_pow_right₀ hgt hi
      rw [hsum, Valuation.map_neg] at hlt
      exact lt_irrefl _ hlt
    have hvb_le : v.1 b ≤ 1 := by
      let _ : Algebra (Polynomial QbarR) Ω := (Polynomial.aeval (R := QbarR) x).toAlgebra
      rcases hb_int with ⟨P, hP_monic, hP_eval⟩
      by_contra hgt; push Not at hgt
      have hdeg_pos : 1 ≤ P.natDegree := by
        by_contra h0
        have hd0 : P.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.eval₂_C] at hP_eval
        have hlc1 : P.coeff 0 = 1 := by simpa [Polynomial.Monic, Polynomial.leadingCoeff, hd0] using hP_monic
        rw [hlc1, map_one] at hP_eval
        exact one_ne_zero hP_eval
      have hsum : b ^ P.natDegree = -(∑ i ∈ Finset.range P.natDegree,
          Polynomial.aeval (R := QbarR) x (P.coeff i) * b ^ i) := by
        rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP_monic.coeff_natDegree,
          map_one, one_mul] at hP_eval
        exact eq_neg_of_add_eq_zero_right hP_eval
      have hlt : v.1 (∑ i ∈ Finset.range P.natDegree,
          Polynomial.aeval (R := QbarR) x (P.coeff i) * b ^ i) < v.1 (b ^ P.natDegree) := by
        refine Valuation.map_sum_lt v.1 ?_ ?_
        · rw [map_pow]
          exact ne_of_gt (lt_of_lt_of_le (zero_lt_one' (WithZero (Multiplicative ℤ))) (le_of_lt (one_lt_pow₀ hgt (by omega))))
        · intro i hi
          rw [Finset.mem_range] at hi
          rw [map_mul, map_pow, map_pow]
          calc v.1 (Polynomial.aeval (R := QbarR) x (P.coeff i)) * v.1 b ^ i
              ≤ 1 * v.1 b ^ i := mul_le_mul_of_nonneg_right (curvePlace_aeval_le_one v hvx _) zero_le
            _ = v.1 b ^ i := one_mul _
            _ < v.1 b ^ P.natDegree := pow_lt_pow_right₀ hgt hi
      rw [hsum, Valuation.map_neg] at hlt
      exact lt_irrefl _ hlt
    have hv_eq : v.1 z * v.1 b = v.1 a := by rw [← map_mul, hzb]
    rcases lt_or_gt_of_ne hv with hvz_lt | hvz_gt
    · left
      refine ⟨hvx, ?_⟩
      rw [← hv_eq]
      calc v.1 z * v.1 b ≤ v.1 z * 1 := mul_le_mul_of_nonneg_left hvb_le zero_le
        _ = v.1 z := mul_one _
        _ < 1 := hvz_lt
    · right
      refine ⟨hvx, ?_⟩
      by_contra hnot
      have hvb_eq : v.1 b = 1 := le_antisymm hvb_le (le_of_not_gt hnot)
      rw [hvb_eq, mul_one] at hv_eq
      exact not_lt_of_ge hva_le (hv_eq ▸ hvz_gt)

/-- The principal divisor `div(z) : CurvePlace Ω →₀ ℤ` sending `v ↦ WithZero.log (v.1 z)`. -/
noncomputable def principalDiv
    (hfin : ∀ z : Ω, z ≠ 0 → { v : CurvePlace Ω | v.1 z ≠ 1 }.Finite) (z : Ω) :
    CurvePlace Ω →₀ ℤ :=
  Finsupp.ofSupportFinite
    (fun v => if z = 0 then 0 else WithZero.log (v.1 z))
    (by
      by_cases hz : z = 0
      · simp [hz]
      · refine (hfin z hz).subset ?_
        intro v hv
        simp only [Function.mem_support, hz, ↓reduceIte] at hv
        intro h1
        rw [h1] at hv
        simp at hv)

@[simp]
lemma principalDiv_apply
    (hfin : ∀ z : Ω, z ≠ 0 → { v : CurvePlace Ω | v.1 z ≠ 1 }.Finite)
    {z : Ω} (hz : z ≠ 0) (v : CurvePlace Ω) :
    principalDiv hfin z v = WithZero.log (v.1 z) := by
  simp [principalDiv, hz]

lemma principalDiv_mul
    (hfin : ∀ z : Ω, z ≠ 0 → { v : CurvePlace Ω | v.1 z ≠ 1 }.Finite)
    {z w : Ω} (hz : z ≠ 0) (hw : w ≠ 0) :
    principalDiv hfin (z * w) = principalDiv hfin z + principalDiv hfin w := by
  ext v
  simp only [principalDiv_apply hfin (mul_ne_zero hz hw), Finsupp.add_apply,
    principalDiv_apply hfin hz, principalDiv_apply hfin hw, map_mul]
  exact WithZero.log_mul ((Valuation.ne_zero_iff v.1).mpr hz) ((Valuation.ne_zero_iff v.1).mpr hw)

lemma principalDiv_inv
    (hfin : ∀ z : Ω, z ≠ 0 → { v : CurvePlace Ω | v.1 z ≠ 1 }.Finite)
    {z : Ω} (hz : z ≠ 0) :
    principalDiv hfin z⁻¹ = - principalDiv hfin z := by
  ext v
  simp only [principalDiv_apply hfin (inv_ne_zero hz), Finsupp.neg_apply,
    principalDiv_apply hfin hz, map_inv₀]
  exact WithZero.log_inv (v.1 z)

lemma principalDiv_zpow
    (hfin : ∀ z : Ω, z ≠ 0 → { v : CurvePlace Ω | v.1 z ≠ 1 }.Finite)
    {z : Ω} (hz : z ≠ 0) (m : ℤ) :
    principalDiv hfin (z ^ m) = m • principalDiv hfin z := by
  ext v
  simp only [principalDiv_apply hfin (zpow_ne_zero m hz), Finsupp.smul_apply,
    principalDiv_apply hfin hz, map_zpow₀, smul_eq_mul]
  have hvz0 : v.1 z ≠ 0 := (Valuation.ne_zero_iff v.1).mpr hz
  obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hvz0
  rw [← hk]
  have h1 : ((k : WithZero (Multiplicative ℤ)) ^ m) = WithZero.exp (m * Multiplicative.toAdd k) := by
    rw [← WithZero.coe_zpow]
    congr 1
  rw [h1, WithZero.log_exp]
  rfl

lemma principalDiv_algebraMap
    (hfin : ∀ z : Ω, z ≠ 0 → { v : CurvePlace Ω | v.1 z ≠ 1 }.Finite)
    {c : QbarR} (hc : c ≠ 0) :
    principalDiv hfin (algebraMap QbarR Ω c) = 0 := by
  ext v
  have hc0 : algebraMap QbarR Ω c ≠ 0 :=
    fun h => hc ((algebraMap QbarR Ω).injective (h.trans (map_zero _).symm))
  simp [principalDiv_apply hfin hc0, v.2.2 c hc]

/-- Multiplication by `z ≠ 0` gives a `ℚ̄`-linear equivalence `L(D) ≃ₗ[ℚ̄] L(D + principalDiv z)`. -/
noncomputable def rrSpace_add_principalDiv_equiv
    (hfin : ∀ z : Ω, z ≠ 0 → { v : CurvePlace Ω | v.1 z ≠ 1 }.Finite)
    {z : Ω} (hz : z ≠ 0) (D : CurvePlace Ω →₀ ℤ) :
    rrSpace Ω D ≃ₗ[QbarR] rrSpace Ω (D + principalDiv hfin z) where
  toFun u := ⟨u.1 * z, fun v => by
    rw [map_mul, Finsupp.add_apply, principalDiv_apply hfin hz, WithZero.exp_add]
    have hvz0 : v.1 z ≠ 0 := (Valuation.ne_zero_iff v.1).mpr hz
    rw [WithZero.exp_log hvz0]
    exact mul_le_mul_of_nonneg_right (u.2 v) zero_le⟩
  map_add' u₁ u₂ := by ext; exact add_mul u₁.1 u₂.1 z
  map_smul' c u := by ext; simp [Algebra.smul_def, mul_assoc]
  invFun w := ⟨w.1 * z⁻¹, fun v => by
    rw [map_mul, map_inv₀]
    have hvz0 : v.1 z ≠ 0 := (Valuation.ne_zero_iff v.1).mpr hz
    have hw := w.2 v
    rw [Finsupp.add_apply, principalDiv_apply hfin hz, WithZero.exp_add, WithZero.exp_log hvz0] at hw
    calc v.1 w.1 * (v.1 z)⁻¹ ≤ WithZero.exp (D v) * v.1 z * (v.1 z)⁻¹ :=
          mul_le_mul_of_nonneg_right hw zero_le
      _ = WithZero.exp (D v) := by rw [mul_assoc, mul_inv_cancel₀ hvz0, mul_one]⟩
  left_inv u := by ext; exact mul_inv_cancel_right₀ hz u.1
  right_inv w := by ext; exact inv_mul_cancel_right₀ hz w.1

lemma finrank_rrSpace_add_principalDiv
    (hfin : ∀ z : Ω, z ≠ 0 → { v : CurvePlace Ω | v.1 z ≠ 1 }.Finite)
    {z : Ω} (hz : z ≠ 0) (D : CurvePlace Ω →₀ ℤ) :
    Module.finrank QbarR (rrSpace Ω (D + principalDiv hfin z)) =
      Module.finrank QbarR (rrSpace Ω D) :=
  (rrSpace_add_principalDiv_equiv hfin hz D).finrank_eq.symm

end PrincipalDivisors

/-! ## Section 3: Ramification-Inertia Sum for `t - a` over `ℚ̄[t]` -/

section RamificationInertiaSum

variable {Ω : Type} [Field Ω] [Algebra QbarR Ω]

/-- Every `HeightOneSpectrum R` of `R = integralClosure ℚ̄[t] Ω` gives a `CurvePlace Ω`. -/
lemma heightOneSpectrum_isCurvePlace
    [Algebra (Polynomial QbarR) Ω]
    [IsScalarTower QbarR (Polynomial QbarR) Ω]
    {R : Type} [CommRing R] [IsDedekindDomain R]
    [Algebra (Polynomial QbarR) R] [Algebra QbarR R] [Algebra R Ω]
    [IsFractionRing R Ω]
    [IsScalarTower QbarR (Polynomial QbarR) R]
    [IsScalarTower QbarR R Ω]
    (P : IsDedekindDomain.HeightOneSpectrum R) :
    Function.Surjective (P.valuation Ω) ∧
      ∀ a : QbarR, a ≠ 0 → P.valuation Ω (algebraMap QbarR Ω a) = 1 := by
  refine ⟨P.valuation_surjective Ω, fun a ha => ?_⟩
  have hle1 : P.valuation Ω (algebraMap QbarR Ω a) ≤ 1 := by
    rw [IsScalarTower.algebraMap_apply QbarR R Ω]
    exact P.valuation_le_one (algebraMap QbarR R a)
  have hle2 : P.valuation Ω (algebraMap QbarR Ω a⁻¹) ≤ 1 := by
    rw [IsScalarTower.algebraMap_apply QbarR R Ω]
    exact P.valuation_le_one (algebraMap QbarR R a⁻¹)
  rw [map_inv₀, map_inv₀] at hle2
  have ha0 : algebraMap QbarR Ω a ≠ 0 :=
    fun h => ha ((algebraMap QbarR Ω).injective (h.trans (map_zero _).symm))
  have hva0 : P.valuation Ω (algebraMap QbarR Ω a) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ha0
  have hge1 : 1 ≤ P.valuation Ω (algebraMap QbarR Ω a) := by
    have hmul : P.valuation Ω (algebraMap QbarR Ω a) * (P.valuation Ω (algebraMap QbarR Ω a))⁻¹ ≤
        P.valuation Ω (algebraMap QbarR Ω a) * 1 :=
      mul_le_mul_of_nonneg_left hle2 zero_le
    rwa [mul_inv_cancel₀ hva0, mul_one] at hmul
  exact le_antisymm hle1 hge1

omit [Algebra QbarR Ω] in
/-- Transfer `FiniteDimensional` and `Module.finrank` along a ring isomorphism of base fields. -/
private lemma finiteDimensional_and_finrank_of_ringEquiv
    {K₁ K₂ : Type} [Field K₁] [Field K₂] [Algebra K₁ Ω] [Algebra K₂ Ω]
    (e : K₁ ≃+* K₂) (hsmul : ∀ (r : K₁) (u : Ω), r • u = (e r) • u)
    [FiniteDimensional K₂ Ω] :
    FiniteDimensional K₁ Ω ∧ Module.finrank K₁ Ω = Module.finrank K₂ Ω := by
  let b := Module.Free.chooseBasis K₂ Ω
  have hli : LinearIndependent K₁ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc2 : ∑ j, e (c j) • b j = 0 := by
      simpa only [← hsmul] using hc
    have he0 : e (c i) = 0 := (Fintype.linearIndependent_iff.mp b.linearIndependent (fun j => e (c j)) hc2) i
    exact e.injective (he0.trans (map_zero e).symm)
  have hsp : ⊤ ≤ Submodule.span K₁ (Set.range b) := by
    intro u _
    have hu := b.sum_repr u
    rw [← hu]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hsm : (e.symm (b.repr u i)) • b i = (b.repr u i) • b i := by
      rw [hsmul, e.apply_symm_apply]
    rw [← hsm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  let b₁ : Module.Basis (Module.Free.ChooseBasisIndex K₂ Ω) K₁ Ω := Module.Basis.mk hli hsp
  have _ : FiniteDimensional K₁ Ω := Module.Finite.of_basis b₁
  refine ⟨inferInstance, ?_⟩
  rw [Module.finrank_eq_card_basis b₁, Module.finrank_eq_card_basis b]

/-- Core ramification-inertia sum over an opaque fraction field `K` of `ℚ̄[t]`:
for any `a : ℚ̄`, the sum of `-WithZero.log (v.1 (t - algebraMap ℚ̄ Ω a))` over all places
`v : CurvePlace Ω` with `v.1 (t - a) < 1` equals `Module.finrank K Ω`. -/
private theorem sum_neg_log_sub_eq_finrank_aux
    {K : Type} [Field K]
    [Algebra (Polynomial QbarR) K] [IsFractionRing (Polynomial QbarR) K]
    [Algebra QbarR K] [Algebra K Ω] [FiniteDimensional K Ω]
    [Algebra (Polynomial QbarR) Ω]
    [IsScalarTower QbarR (Polynomial QbarR) K]
    [IsScalarTower QbarR (Polynomial QbarR) Ω]
    [IsScalarTower (Polynomial QbarR) K Ω]
    [IsScalarTower QbarR K Ω]
    {t : Ω}
    (hmap : ∀ p : Polynomial QbarR,
      algebraMap (Polynomial QbarR) Ω p = Polynomial.aeval (R := QbarR) t p)
    (hres : ∀ (w : CurvePlace Ω) (u : Ω), w.1 u ≤ 1 → ∃ c : QbarR, w.1 (u - algebraMap QbarR Ω c) < 1)
    (a : QbarR)
    (hfin_set : { v : CurvePlace Ω | v.1 (t - algebraMap QbarR Ω a) < 1 }.Finite)
    (hexists_P : ∀ v : CurvePlace Ω, v.1 t ≤ 1 →
      let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap QbarR K).injective
      let _ : PerfectField K := PerfectField.ofCharZero
      let _ : IsDedekindDomain (integralClosure (Polynomial QbarR) Ω) :=
        IsIntegralClosure.isDedekindDomain (Polynomial QbarR) K Ω (integralClosure (Polynomial QbarR) Ω)
      let _ : IsFractionRing (integralClosure (Polynomial QbarR) Ω) Ω :=
        IsIntegralClosure.isFractionRing_of_finite_extension (Polynomial QbarR) K Ω (integralClosure (Polynomial QbarR) Ω)
      ∃ P : IsDedekindDomain.HeightOneSpectrum (integralClosure (Polynomial QbarR) Ω),
        P.valuation Ω = v.1) :
    (∑ v ∈ hfin_set.toFinset, (-WithZero.log (v.1 (t - algebraMap QbarR Ω a)))) =
      (Module.finrank K Ω : ℤ) := by
  let A := Polynomial QbarR
  let R := integralClosure A Ω
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap QbarR K).injective
  have _ : PerfectField K := PerfectField.ofCharZero
  have hinj_AΩ : Function.Injective (algebraMap A Ω) := by
    rw [IsScalarTower.algebraMap_eq A K Ω]
    exact (algebraMap K Ω).injective.comp (IsFractionRing.injective A K)
  have _ : Module.IsTorsionFree A Ω :=
    Module.isTorsionFree_iff_smul_eq_zero.mpr fun {c u} h => by
      rw [Algebra.smul_def, mul_eq_zero] at h
      exact h.imp (fun hc => hinj_AΩ (hc.trans (map_zero _).symm)) id
  have _ : IsDedekindDomain R := IsIntegralClosure.isDedekindDomain A K Ω R
  have _ : IsFractionRing R Ω := IsIntegralClosure.isFractionRing_of_finite_extension A K Ω R
  have _ : Module.Finite A R := IsIntegralClosure.finite A K Ω R
  have _ : Module.Free A R := IsIntegralClosure.module_free A K Ω R
  have _ : Module.Flat A R := Module.Flat.of_free
  have hrank : Module.finrank A R = Module.finrank K Ω := IsIntegralClosure.rank A K Ω R
  let π : A := Polynomial.X - Polynomial.C a
  have hπ_irr : Irreducible π := Polynomial.irreducible_X_sub_C a
  have hπ0 : π ≠ 0 := hπ_irr.ne_zero
  let p : Ideal A := Ideal.span {π}
  have hp_max : p.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ_irr
  have hp_prime : p.IsPrime := hp_max.isPrime
  have hp_ne_bot : p ≠ ⊥ := by
    intro h0
    have : π ∈ (⊥ : Ideal A) := h0 ▸ Ideal.subset_span (Set.mem_singleton π)
    exact hπ0 (Ideal.mem_bot.mp this)
  let vp : IsDedekindDomain.HeightOneSpectrum A := ⟨p, hp_prime, hp_ne_bot⟩
  have _ : Algebra.IsIntegral A R := IsIntegralClosure.isIntegral_algebra A Ω
  have _ : Fintype (p.primesOver R) := Set.Finite.fintype (IsDedekindDomain.primesOver_finite p R)
  -- Ramification-inertia identity: `∑ q ∈ primesOver p R, e(q) * f(q) = finrank A R`.
  have hsum_ri : ∑ q : p.primesOver R, q.1.ramificationIdx A * q.1.inertiaDeg A =
      Module.finrank K Ω := by
    rw [← hrank]
    exact Ideal.sum_ramification_inertia_eq_finrank p R
  -- Every `q : p.primesOver R` is nonzero, maximal, has `inertiaDeg = 1`, and gives a `CurvePlace Ω`.
  have h_inj_AR : Function.Injective (algebraMap A R) := fun a₁ a₂ h =>
    hinj_AΩ (by simpa only [IsScalarTower.algebraMap_apply A R Ω] using congrArg (algebraMap R Ω) h)
  have hq_ne_bot : ∀ q : p.primesOver R, q.1 ≠ ⊥ := by
    intro q h0
    have hlo : q.1.LiesOver p := q.2.2
    have hπ_in : algebraMap A R π ∈ q.1 := by
      change π ∈ Ideal.under A q.1
      rw [← hlo.over]
      exact Ideal.subset_span (Set.mem_singleton π)
    rw [h0, Ideal.mem_bot] at hπ_in
    exact hπ0 (h_inj_AR (hπ_in.trans (map_zero _).symm))
  have hq_max : ∀ q : p.primesOver R, q.1.IsMaximal := fun q =>
    q.2.1.isMaximal (hq_ne_bot q)
  let toSpec : p.primesOver R → IsDedekindDomain.HeightOneSpectrum R :=
    fun q => ⟨q.1, q.2.1, hq_ne_bot q⟩
  let toPlace : p.primesOver R → CurvePlace Ω := fun q =>
    ⟨(toSpec q).valuation Ω, heightOneSpectrum_isCurvePlace (toSpec q)⟩
  -- Check `toPlace q` has `(toPlace q).1 (t - a) = exp (- e(q))`.
  have hval_π : ∀ q : p.primesOver R,
      (toPlace q).1 (t - algebraMap QbarR Ω a) = WithZero.exp (-(q.1.ramificationIdx A : ℤ)) := by
    intro q
    have _ : q.1.IsPrime := q.2.1
    have _ : q.1.LiesOver p := q.2.2
    have h_alg_π : ((algebraMap A R π : R) : Ω) = t - algebraMap QbarR Ω a := by
      change algebraMap A Ω π = _
      rw [hmap π]
      simp [π]
    have hv_lies : vp.intValuation π ^ (vp.asIdeal.ramificationIdx' (toSpec q).asIdeal) =
        (toSpec q).intValuation (algebraMap A R π) :=
      IsDedekindDomain.HeightOneSpectrum.intValuation_liesOver vp (toSpec q) π
    have hvp_π : vp.intValuation π = WithZero.exp (-1 : ℤ) := by
      rw [IsDedekindDomain.HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity vp hπ0]
      have hmult : multiplicity vp.asIdeal (Ideal.span {π}) = 1 := by
        change multiplicity vp.asIdeal vp.asIdeal = 1
        exact multiplicity_self (FiniteMultiplicity.of_prime_left vp.prime
          (by intro h; exact hp_ne_bot ((Ideal.zero_eq_bot (R := A)) ▸ h)))
      rw [hmult]
      simp
    have hram_eq : vp.asIdeal.ramificationIdx' (toSpec q).asIdeal = q.1.ramificationIdx A :=
      Ideal.ramificationIdx'_eq_ramificationIdx p q.1 hp_ne_bot
    have hw_eq : (toPlace q).1 (t - algebraMap QbarR Ω a) =
        (toSpec q).intValuation (algebraMap A R π) := by
      rw [← h_alg_π]
      exact (toSpec q).valuation_of_algebraMap (algebraMap A R π)
    rw [hw_eq, ← hv_lies, hvp_π, hram_eq, ← WithZero.exp_nsmul]
    simp
  -- Every `q : p.primesOver R` has `inertiaDeg A = 1`.
  have hinertia_one : ∀ q : p.primesOver R, q.1.inertiaDeg A = 1 := by
    intro q
    have _ : q.1.IsPrime := q.2.1
    have _ : q.1.IsMaximal := hq_max q
    have _ : q.1.LiesOver p := q.2.2
    rw [Ideal.inertiaDeg_eq_of_isMaximal p q.1]
    let _ : Field (A ⧸ p) := Ideal.Quotient.field p
    let _ : Field (R ⧸ q.1) := Ideal.Quotient.field q.1
    let _ : Algebra (A ⧸ p) (R ⧸ q.1) := Ideal.Quotient.algebraQuotientOfLEComap (le_of_eq (q.2.2.over))
    -- Show `algebraMap (A ⧸ p) (R ⧸ q.1)` is surjective using `hres` on `toPlace q`.
    have hsurj : Function.Surjective (algebraMap (A ⧸ p) (R ⧸ q.1)) := by
      intro y
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hr_le : (toPlace q).1 (r : Ω) ≤ 1 := (toSpec q).valuation_le_one r
      obtain ⟨c, hc⟩ := hres (toPlace q) (r : Ω) hr_le
      have hmem : r - algebraMap QbarR R c ∈ q.1 := by
        refine ((toSpec q).valuation_lt_one_iff_mem (K := Ω) (r - algebraMap QbarR R c)).mp ?_
        change (toPlace q).1 ((r : Ω) - algebraMap QbarR Ω c) < 1
        exact hc
      refine ⟨Ideal.Quotient.mk p (Polynomial.C c), ?_⟩
      change Ideal.Quotient.mk q.1 (algebraMap A R (Polynomial.C c)) = Ideal.Quotient.mk q.1 r
      rw [Ideal.Quotient.eq]
      have hneg : algebraMap A R (Polynomial.C c) - r = -(r - algebraMap QbarR R c) := by
        have : algebraMap A R (Polynomial.C c) = algebraMap QbarR R c := (IsScalarTower.algebraMap_apply QbarR A R c).symm
        rw [this]; ring
      rw [hneg]
      exact q.1.neg_mem hmem
    have hbij : Function.Bijective (algebraMap (A ⧸ p) (R ⧸ q.1)) :=
      ⟨RingHom.injective _, hsurj⟩
    let e : (A ⧸ p) ≃ₗ[A ⧸ p] (R ⧸ q.1) :=
      (AlgEquiv.ofBijective (Algebra.ofId (A ⧸ p) (R ⧸ q.1)) hbij).toLinearEquiv
    rw [← e.finrank_eq, Module.finrank_self]
  -- Simplify `hsum_ri` using `hinertia_one`.
  have hsum_e : (∑ q : p.primesOver R, (q.1.ramificationIdx A : ℤ)) = (Module.finrank K Ω : ℤ) := by
    have hnat : ∑ q : p.primesOver R, q.1.ramificationIdx A = Module.finrank K Ω := by
      simpa [hinertia_one] using hsum_ri
    exact_mod_cast hnat
  -- Establish bijection between `p.primesOver R` and `hfin_set.toFinset`.
  have htoPlace_mem : ∀ q : p.primesOver R, toPlace q ∈ hfin_set.toFinset := by
    intro q
    rw [Set.Finite.mem_toFinset]
    change (toPlace q).1 (t - algebraMap QbarR Ω a) < 1
    rw [hval_π q]
    have _ : q.1.IsPrime := q.2.1
    have _ : q.1.LiesOver p := q.2.2
    have he_pos : 0 < q.1.ramificationIdx A := by
      rw [← Ideal.ramificationIdx'_eq_ramificationIdx p q.1 hp_ne_bot]
      exact Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver q.1 hp_ne_bot)
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  have htoPlace_inj : Function.Injective toPlace := by
    intro q₁ q₂ h
    have hval_eq : (toSpec q₁).valuation Ω = (toSpec q₂).valuation Ω := congrArg Subtype.val h
    apply Subtype.ext
    ext r
    rw [← (toSpec q₁).valuation_lt_one_iff_mem (K := Ω) r,
      ← (toSpec q₂).valuation_lt_one_iff_mem (K := Ω) r, hval_eq]
  have htoPlace_surj : ∀ v ∈ hfin_set.toFinset, ∃ q : p.primesOver R, toPlace q = v := by
    intro v hv
    rw [Set.Finite.mem_toFinset] at hv
    change v.1 (t - algebraMap QbarR Ω a) < 1 at hv
    have hvt_le : v.1 t ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hva_le : v.1 (algebraMap QbarR Ω a) ≤ 1 := by
        by_cases ha0 : a = 0
        · simp [ha0]
        · rw [v.2.2 a ha0]
      have hsub_eq : v.1 (t - algebraMap QbarR Ω a) = v.1 t :=
        Valuation.map_sub_eq_of_lt_left v.1 (lt_of_le_of_lt hva_le hgt)
      rw [hsub_eq] at hv
      exact not_lt_of_gt hgt hv
    obtain ⟨P, hP⟩ := hexists_P v hvt_le
    have hπ_in_P : algebraMap A R π ∈ P.asIdeal := by
      refine (P.valuation_lt_one_iff_mem (K := Ω) (algebraMap A R π)).mp ?_
      have h_alg_π : ((algebraMap A R π : R) : Ω) = t - algebraMap QbarR Ω a := by
        change algebraMap A Ω π = _
        rw [hmap π]; simp [π]
      change P.valuation Ω ((algebraMap A R π : R) : Ω) < 1
      rw [h_alg_π, hP]
      exact hv
    have hlo : P.asIdeal.LiesOver p := by
      constructor
      have hle_comap : p ≤ Ideal.comap (algebraMap A R) P.asIdeal := by
        rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
        exact hπ_in_P
      have hne_top : Ideal.comap (algebraMap A R) P.asIdeal ≠ ⊤ := by
        intro htop
        have h1 : (1 : R) ∈ P.asIdeal := by
          have : (1 : A) ∈ Ideal.comap (algebraMap A R) P.asIdeal := htop.symm ▸ Submodule.mem_top
          simpa using this
        exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
      exact hp_max.eq_of_le hne_top hle_comap
    refine ⟨⟨P.asIdeal, P.isPrime, hlo⟩, ?_⟩
    apply Subtype.ext
    exact hP
  -- Rewrite the sum via the bijection `toPlace`.
  rw [← hsum_e]
  symm
  refine Finset.sum_nbij (fun q => toPlace q) (fun q _ => htoPlace_mem q)
    (fun q₁ _ q₂ _ h => htoPlace_inj h)
    (fun v hv => by obtain ⟨q, rfl⟩ := htoPlace_surj v hv; exact ⟨q, Finset.mem_univ q, rfl⟩)
    (fun q _ => ?_)
  rw [hval_π q, WithZero.log_exp, neg_neg]

/-- Wrapper instantiating `sum_neg_log_sub_eq_finrank_aux` with `K = RatFunc ℚ̄` embedded via `t`. -/
theorem sum_neg_log_sub_eq_finrank
    {t y : Ω} (ht : Transcendental QbarR t)
    (hadj : IntermediateField.adjoin QbarR ({t, y} : Set Ω) = ⊤)
    (hy_alg : IsAlgebraic (IntermediateField.adjoin QbarR ({t} : Set Ω)) y)
    (hres : ∀ (w : CurvePlace Ω) (u : Ω), w.1 u ≤ 1 → ∃ c : QbarR, w.1 (u - algebraMap QbarR Ω c) < 1)
    (a : QbarR)
    (hfin_set : { v : CurvePlace Ω | v.1 (t - algebraMap QbarR Ω a) < 1 }.Finite) :
    (∑ v ∈ hfin_set.toFinset, (-WithZero.log (v.1 (t - algebraMap QbarR Ω a)))) =
      (Module.finrank (IntermediateField.adjoin QbarR ({t} : Set Ω)) Ω : ℤ) := by
  let _ : Algebra (Polynomial QbarR) Ω := (Polynomial.aeval (R := QbarR) t).toAlgebra
  let _ : Algebra (RatFunc QbarR) Ω := (ratFuncEmbed ht).toAlgebra
  have _ : IsScalarTower QbarR (Polynomial QbarR) Ω :=
    IsScalarTower.of_algebraMap_eq (fun c => by
      change algebraMap QbarR Ω c = Polynomial.aeval (R := QbarR) t (Polynomial.C c); simp)
  have _ : IsScalarTower (Polynomial QbarR) (RatFunc QbarR) Ω :=
    IsScalarTower.of_algebraMap_eq (fun p => by
      change Polynomial.aeval (R := QbarR) t p =
        ratFuncEmbed ht (algebraMap (Polynomial QbarR) (RatFunc QbarR) p)
      exact (ratFuncEmbed_algebraMap ht p).symm)
  have _ : IsScalarTower QbarR (RatFunc QbarR) Ω :=
    IsScalarTower.of_algebraMap_eq (fun c => by
      change algebraMap QbarR Ω c = ratFuncEmbed ht (algebraMap QbarR (RatFunc QbarR) c)
      exact ((ratFuncEmbed ht).commutes c).symm)
  -- Establish `RatFunc ℚ̄ ≃ₐ[ℚ̄] ℚ̄(t)` and transfer `FiniteDimensional` & `finrank`.
  let ratX : RatFunc QbarR := algebraMap (Polynomial QbarR) (RatFunc QbarR) Polynomial.X
  have hratX : ratFuncEmbed ht ratX = t := by
    rw [ratFuncEmbed_algebraMap, Polynomial.aeval_X]
  let e : RatFunc QbarR ≃ₐ[QbarR] IntermediateField.adjoin QbarR ({t} : Set Ω) :=
    AlgEquiv.ofBijective
      ((ratFuncEmbed ht).codRestrict (IntermediateField.adjoin QbarR ({t} : Set Ω)).toSubalgebra
        (fun r => by
          change ratFuncEmbed ht r ∈ IntermediateField.adjoin QbarR ({t} : Set Ω)
          obtain ⟨⟨p, q⟩, hr⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial QbarR)) r
          have hpoly : ∀ u : Polynomial QbarR,
              Polynomial.aeval (R := QbarR) t u ∈ IntermediateField.adjoin QbarR ({t} : Set Ω) := by
            intro u
            induction u using Polynomial.induction_on' with
            | add u₁ u₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
            | monomial n c =>
              rw [Polynomial.aeval_monomial]
              exact mul_mem (IntermediateField.algebraMap_mem _ c)
                (pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton t)) n)
          have h1 := congrArg (ratFuncEmbed ht) hr
          rw [map_mul, ratFuncEmbed_algebraMap, ratFuncEmbed_algebraMap] at h1
          have hq0 : Polynomial.aeval (R := QbarR) t q ≠ 0 :=
            fun h0 => nonZeroDivisors.ne_zero q.2 (aeval_injective_of_transcendental ht (by simpa using h0))
          have hdiv : ratFuncEmbed ht r =
              Polynomial.aeval (R := QbarR) t p / Polynomial.aeval (R := QbarR) t q :=
            eq_div_of_mul_eq hq0 h1
          rw [hdiv]
          exact div_mem (hpoly p) (hpoly q)))
      ⟨fun r₁ r₂ h => (ratFuncEmbed ht).injective (congrArg Subtype.val h),
       fun ⟨u, hu⟩ => by
         have hle : IntermediateField.adjoin QbarR ({t} : Set Ω) ≤ (ratFuncEmbed ht).fieldRange := by
           rw [IntermediateField.adjoin_le_iff]
           rintro _ rfl
           exact ⟨ratX, hratX⟩
         obtain ⟨r, hr⟩ := hle hu
         exact ⟨r, Subtype.ext hr⟩⟩
  have hfin_Kt : FiniteDimensional (IntermediateField.adjoin QbarR ({t} : Set Ω)) Ω := by
    have htop : IntermediateField.adjoin (IntermediateField.adjoin QbarR ({t} : Set Ω)) ({y} : Set Ω) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hle : IntermediateField.adjoin QbarR ({t, y} : Set Ω) ≤
          (IntermediateField.adjoin (IntermediateField.adjoin QbarR ({t} : Set Ω)) ({y} : Set Ω)).restrictScalars QbarR := by
        rw [IntermediateField.adjoin_le_iff]
        rintro u (hu | hu)
        · subst hu
          exact IntermediateField.algebraMap_mem _
            (⟨u, IntermediateField.subset_adjoin QbarR _ (Set.mem_singleton u)⟩ :
              IntermediateField.adjoin QbarR ({u} : Set Ω))
        · rw [Set.mem_singleton_iff] at hu; subst hu
          change u ∈ IntermediateField.adjoin (IntermediateField.adjoin QbarR ({t} : Set Ω)) ({u} : Set Ω)
          exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton u)
      exact hle (by rw [hadj]; exact IntermediateField.mem_top)
    have _ : FiniteDimensional (IntermediateField.adjoin QbarR ({t} : Set Ω))
        (IntermediateField.adjoin (IntermediateField.adjoin QbarR ({t} : Set Ω)) ({y} : Set Ω)) :=
      IntermediateField.adjoin.finiteDimensional hy_alg.isIntegral
    exact Module.Finite.equiv
      (((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv)
  obtain ⟨hfin_RF, hfinrank_eq⟩ :=
    finiteDimensional_and_finrank_of_ringEquiv e.toRingEquiv (fun r u => by change _ * u = (e r : Ω) * u; rfl)
  rw [← hfinrank_eq]
  exact sum_neg_log_sub_eq_finrank_aux (K := RatFunc QbarR) (t := t) (fun _ => rfl) hres a hfin_set
    (fun v hvt => let ⟨P, hP⟩ := exists_heightOneSpectrum_eq_curvePlace (t := t) (fun _ => rfl) v hvt; ⟨P, hP.symm⟩)

/-- For every `a ∈ ℚ̄`, `(principalDiv hfin (x - algebraMap ℚ̄ Ω a)).degree = 0`. -/
theorem degree_principalDiv_sub_eq_zero
    {x y : Ω} (hx : Transcendental QbarR x)
    (hadj : IntermediateField.adjoin QbarR ({x, y} : Set Ω) = ⊤)
    (hy_alg : IsAlgebraic (IntermediateField.adjoin QbarR ({x} : Set Ω)) y)
    (hres : ∀ (w : CurvePlace Ω) (u : Ω), w.1 u ≤ 1 → ∃ c : QbarR, w.1 (u - algebraMap QbarR Ω c) < 1)
    (hfin : ∀ z : Ω, z ≠ 0 → { v : CurvePlace Ω | v.1 z ≠ 1 }.Finite)
    (a : QbarR) :
    (principalDiv hfin (x - algebraMap QbarR Ω a)).degree = 0 := by
  have hx0 : x ≠ 0 := fun h0 => hx ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [h0]⟩
  have hxa0 : x - algebraMap QbarR Ω a ≠ 0 := by
    intro h0
    have hx_eq : x = algebraMap QbarR Ω a := sub_eq_zero.mp h0
    exact hx ⟨Polynomial.X - Polynomial.C a, Polynomial.X_sub_C_ne_zero a, by simp [hx_eq]⟩
  have hfin_zeros : { v : CurvePlace Ω | v.1 (x - algebraMap QbarR Ω a) < 1 }.Finite :=
    (hfin _ hxa0).subset fun v hv => ne_of_lt hv
  have hfin_poles : { v : CurvePlace Ω | 1 < v.1 x }.Finite :=
    (hfin x hx0).subset fun v hv => ne_of_gt hv
  have hsum_zeros : (∑ v ∈ hfin_zeros.toFinset, (-WithZero.log (v.1 (x - algebraMap QbarR Ω a)))) =
      (Module.finrank (IntermediateField.adjoin QbarR ({x} : Set Ω)) Ω : ℤ) :=
    sum_neg_log_sub_eq_finrank hx hadj hy_alg hres a hfin_zeros
  -- Apply `sum_neg_log_sub_eq_finrank` to `x⁻¹` and `0`.
  have hx_inv : Transcendental QbarR x⁻¹ := transcendental_inv hx
  have hadj_inv : IntermediateField.adjoin QbarR ({x⁻¹, y} : Set Ω) = ⊤ := by
    rw [eq_top_iff]; intro u _
    have hle : IntermediateField.adjoin QbarR ({x, y} : Set Ω) ≤
        IntermediateField.adjoin QbarR ({x⁻¹, y} : Set Ω) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro w (hw | hw)
      · subst hw
        have hm : w⁻¹ ∈ IntermediateField.adjoin QbarR ({w⁻¹, y} : Set Ω) :=
          IntermediateField.subset_adjoin _ _ (by simp)
        simpa using inv_mem hm
      · rw [Set.mem_singleton_iff] at hw; subst hw
        exact IntermediateField.subset_adjoin _ _ (by simp)
    exact hle (by rw [hadj]; exact IntermediateField.mem_top)
  have hK_eq : IntermediateField.adjoin QbarR ({x⁻¹} : Set Ω) =
      IntermediateField.adjoin QbarR ({x} : Set Ω) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro w hw; rw [Set.mem_singleton_iff] at hw; subst hw
      exact inv_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton x))
    · rw [IntermediateField.adjoin_le_iff]
      rintro w hw; rw [Set.mem_singleton_iff] at hw; subst hw
      simpa using inv_mem (IntermediateField.subset_adjoin QbarR ({w⁻¹} : Set Ω) (Set.mem_singleton w⁻¹))
  have hy_alg_inv : IsAlgebraic (IntermediateField.adjoin QbarR ({x⁻¹} : Set Ω)) y := by
    rwa [hK_eq]
  have hfin_inv_zeros : { v : CurvePlace Ω | v.1 (x⁻¹ - algebraMap QbarR Ω 0) < 1 }.Finite := by
    refine hfin_poles.subset fun v hv => ?_
    simp only [map_zero, sub_zero, map_inv₀] at hv
    change 1 < v.1 x
    by_contra hle; rw [not_lt] at hle
    exact not_lt_of_ge ((one_le_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff v.1).mpr hx0))).mpr hle) hv
  have hsum_poles_aux := sum_neg_log_sub_eq_finrank hx_inv hadj_inv hy_alg_inv hres 0 hfin_inv_zeros
  have hfinrank_same : Module.finrank (IntermediateField.adjoin QbarR ({x⁻¹} : Set Ω)) Ω =
      Module.finrank (IntermediateField.adjoin QbarR ({x} : Set Ω)) Ω := by
    rw [hK_eq]
  rw [hfinrank_same] at hsum_poles_aux
  have hset_eq : hfin_inv_zeros.toFinset = hfin_poles.toFinset := by
    ext v
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, map_zero, sub_zero, map_inv₀]
    exact ⟨fun h => by
             by_contra hle; rw [not_lt] at hle
             exact not_lt_of_ge ((one_le_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff v.1).mpr hx0))).mpr hle) h,
           fun h => inv_lt_one_of_one_lt₀ h⟩
  have hsum_poles : (∑ v ∈ hfin_poles.toFinset, WithZero.log (v.1 x)) =
      (Module.finrank (IntermediateField.adjoin QbarR ({x} : Set Ω)) Ω : ℤ) := by
    rw [← hsum_poles_aux, hset_eq]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [map_zero, sub_zero, map_inv₀, WithZero.log_inv, neg_neg]
  -- Split `support (principalDiv (x - a))` into `hfin_poles.toFinset` and `hfin_zeros.toFinset`.
  have hdisj : Disjoint hfin_poles.toFinset hfin_zeros.toFinset := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [Set.Finite.mem_toFinset] at hv1 hv2
    have hva_le : v.1 (algebraMap QbarR Ω a) ≤ 1 := by
      by_cases ha0 : a = 0
      · simp [ha0]
      · rw [v.2.2 a ha0]
    change 1 < v.1 x at hv1
    change v.1 (x - algebraMap QbarR Ω a) < 1 at hv2
    have hsub_eq : v.1 (x - algebraMap QbarR Ω a) = v.1 x :=
      Valuation.map_sub_eq_of_lt_left v.1 (lt_of_le_of_lt hva_le hv1)
    rw [hsub_eq] at hv2
    exact not_lt_of_gt hv1 hv2
  have hsupp_sub : (principalDiv hfin (x - algebraMap QbarR Ω a)).support ⊆
      hfin_poles.toFinset ∪ hfin_zeros.toFinset := by
    intro v hv
    rw [Finsupp.mem_support_iff, principalDiv_apply hfin hxa0] at hv
    rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
    by_cases hvx : 1 < v.1 x
    · exact Or.inl hvx
    · right
      push Not at hvx
      have hva_le : v.1 (algebraMap QbarR Ω a) ≤ 1 := by
        by_cases ha0 : a = 0
        · simp [ha0]
        · rw [v.2.2 a ha0]
      have hle1 : v.1 (x - algebraMap QbarR Ω a) ≤ 1 :=
        le_trans (v.1.map_sub _ _) (max_le hvx hva_le)
      refine lt_of_le_of_ne hle1 fun h1 => hv (by rw [h1]; simp)
  change ∑ v ∈ (principalDiv hfin (x - algebraMap QbarR Ω a)).support,
    principalDiv hfin (x - algebraMap QbarR Ω a) v = 0
  rw [Finset.sum_subset hsupp_sub (fun v _ hv => by
    rw [Finsupp.notMem_support_iff.mp hv])]
  rw [Finset.sum_union hdisj]
  have hpart1 : ∑ v ∈ hfin_poles.toFinset, principalDiv hfin (x - algebraMap QbarR Ω a) v =
      ∑ v ∈ hfin_poles.toFinset, WithZero.log (v.1 x) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [principalDiv_apply hfin hxa0]
    rw [Set.Finite.mem_toFinset] at hv
    have hva_le : v.1 (algebraMap QbarR Ω a) ≤ 1 := by
      by_cases ha0 : a = 0
      · simp [ha0]
      · rw [v.2.2 a ha0]
    rw [Valuation.map_sub_eq_of_lt_left v.1 (lt_of_le_of_lt hva_le hv)]
  have hpart2 : ∑ v ∈ hfin_zeros.toFinset, principalDiv hfin (x - algebraMap QbarR Ω a) v =
      -(∑ v ∈ hfin_zeros.toFinset, (-WithZero.log (v.1 (x - algebraMap QbarR Ω a)))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [principalDiv_apply hfin hxa0, neg_neg]
  rw [hpart1, hpart2, hsum_poles, hsum_zeros, add_neg_cancel]

/-- For every nonzero polynomial `p ∈ ℚ̄[X]`, `(principalDiv hfin (Polynomial.aeval x p)).degree = 0`. -/
theorem degree_principalDiv_aeval_eq_zero
    {x y : Ω} (hx : Transcendental QbarR x)
    (hadj : IntermediateField.adjoin QbarR ({x, y} : Set Ω) = ⊤)
    (hy_alg : IsAlgebraic (IntermediateField.adjoin QbarR ({x} : Set Ω)) y)
    (hres : ∀ (w : CurvePlace Ω) (u : Ω), w.1 u ≤ 1 → ∃ c : QbarR, w.1 (u - algebraMap QbarR Ω c) < 1)
    (hfin : ∀ z : Ω, z ≠ 0 → { v : CurvePlace Ω | v.1 z ≠ 1 }.Finite)
    {p : Polynomial QbarR} (hp0 : p ≠ 0) :
    (principalDiv hfin (Polynomial.aeval (R := QbarR) x p)).degree = 0 := by
  have hsplit : p.Splits := IsAlgClosed.splits p
  rw [Polynomial.splits_iff_exists_multiset] at hsplit
  rcases hsplit with ⟨s, hs⟩
  have hlc0 : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
  have hlc_ne : algebraMap QbarR Ω p.leadingCoeff ≠ 0 :=
    fun h => hlc0 ((algebraMap QbarR Ω).injective (h.trans (map_zero _).symm))
  have hprod_ne : (s.map (fun a => x - algebraMap QbarR Ω a)).prod ≠ 0 := by
    apply Multiset.prod_ne_zero
    intro h0
    rcases Multiset.mem_map.mp h0 with ⟨a, _, ha⟩
    exact hx ⟨Polynomial.X - Polynomial.C a, Polynomial.X_sub_C_ne_zero a, by simp [sub_eq_zero.mp ha]⟩
  have haeval : Polynomial.aeval (R := QbarR) x p =
      algebraMap QbarR Ω p.leadingCoeff * (s.map (fun a => x - algebraMap QbarR Ω a)).prod := by
    have h1 := congrArg (Polynomial.aeval (R := QbarR) x) hs
    rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map] at h1
    simpa only [Function.comp_def, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] using h1
  rw [haeval, principalDiv_mul hfin hlc_ne hprod_ne, principalDiv_algebraMap hfin hlc0, zero_add]
  clear hs haeval hp0 hlc0 hlc_ne hprod_ne
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    have h1 : (1 : Ω) = algebraMap QbarR Ω 1 := (map_one _).symm
    rw [h1, principalDiv_algebraMap hfin one_ne_zero, map_zero]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have hxa0 : x - algebraMap QbarR Ω a ≠ 0 := fun h0 =>
      hx ⟨Polynomial.X - Polynomial.C a, Polynomial.X_sub_C_ne_zero a, by simp [sub_eq_zero.mp h0]⟩
    have hs0 : (s.map (fun b => x - algebraMap QbarR Ω b)).prod ≠ 0 := by
      apply Multiset.prod_ne_zero
      intro h0
      rcases Multiset.mem_map.mp h0 with ⟨b, _, hb⟩
      exact hx ⟨Polynomial.X - Polynomial.C b, Polynomial.X_sub_C_ne_zero b, by simp [sub_eq_zero.mp hb]⟩
    rw [principalDiv_mul hfin hxa0 hs0, map_add,
      degree_principalDiv_sub_eq_zero hx hadj hy_alg hres hfin a, ih, zero_add]

end RamificationInertiaSum

/-! ## Section 4: Riemann's Lower Bound and General Product Formula -/

section RiemannLowerBound

variable {Ω : Type} [Field Ω] [Algebra QbarR Ω]

/-- Helper constructing the uniform Riemann lower bound over an opaque fraction field `K` of `ℚ̄[x]`. -/
private theorem exists_defect_upper_bound_aux
    {K : Type} [Field K]
    [Algebra (Polynomial QbarR) K] [IsFractionRing (Polynomial QbarR) K]
    [Algebra QbarR K] [Algebra K Ω] [FiniteDimensional K Ω]
    [Algebra (Polynomial QbarR) Ω]
    [IsScalarTower QbarR (Polynomial QbarR) K]
    [IsScalarTower QbarR (Polynomial QbarR) Ω]
    [IsScalarTower (Polynomial QbarR) K Ω]
    [IsScalarTower QbarR K Ω]
    {x : Ω} (hx : Transcendental QbarR x)
    (hmap : ∀ p : Polynomial QbarR,
      algebraMap (Polynomial QbarR) Ω p = Polynomial.aeval (R := QbarR) x p)
    (hpole : ∀ u : Ω, Transcendental QbarR u → ∃ v : CurvePlace Ω, 1 < v.1 u)
    (hres : ∀ (w : CurvePlace Ω) (u : Ω), w.1 u ≤ 1 → ∃ c : QbarR, w.1 (u - algebraMap QbarR Ω c) < 1)
    (hfin : ∀ z : Ω, z ≠ 0 → { v : CurvePlace Ω | v.1 z ≠ 1 }.Finite)
    (hdeg_poly : ∀ p : Polynomial QbarR, p ≠ 0 →
      (principalDiv hfin (Polynomial.aeval (R := QbarR) x p)).degree = 0)
    (hpoles_deg : (∑ v ∈ ((hfin x (fun h0 => hx ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [h0]⟩)).subset
      (fun v hv => ne_of_gt hv) : { v : CurvePlace Ω | 1 < v.1 x }.Finite).toFinset,
      WithZero.log (v.1 x)) = (Module.finrank K Ω : ℤ)) :
    ∃ C : ℤ, ∀ D : CurvePlace Ω →₀ ℤ,
      D.degree + 1 - (Module.finrank QbarR (rrSpace Ω D) : ℤ) ≤ C := by
  let A := Polynomial QbarR
  let R := integralClosure A Ω
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap QbarR K).injective
  have _ : PerfectField K := PerfectField.ofCharZero
  have hinj_AΩ : Function.Injective (algebraMap A Ω) := by
    rw [IsScalarTower.algebraMap_eq A K Ω]
    exact (algebraMap K Ω).injective.comp (IsFractionRing.injective A K)
  have _ : Module.IsTorsionFree A Ω :=
    Module.isTorsionFree_iff_smul_eq_zero.mpr fun {c u} h => by
      rw [Algebra.smul_def, mul_eq_zero] at h
      exact h.imp (fun hc => hinj_AΩ (hc.trans (map_zero _).symm)) id
  have _ : Module.Finite A R := IsIntegralClosure.finite A K Ω R
  have _ : Module.Free A R := IsIntegralClosure.module_free A K Ω R
  have hrank : Module.finrank A R = Module.finrank K Ω := IsIntegralClosure.rank A K Ω R
  set n : ℕ := Module.finrank K Ω
  let b : Module.Basis (Fin n) A R :=
    (Module.Free.chooseBasis A R).reindex
      (Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_chooseBasisIndex, hrank]))
  have hx0 : x ≠ 0 := fun h0 => hx ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [h0]⟩
  have hfin_poles : { v : CurvePlace Ω | 1 < v.1 x }.Finite :=
    (hfin x hx0).subset fun v hv => ne_of_gt hv
  let S_inf : Finset (CurvePlace Ω) := hfin_poles.toFinset
  -- Pole divisor `D_inf` of `x`.
  let D_inf : CurvePlace Ω →₀ ℤ :=
    Finsupp.onFinset S_inf (fun v => if 1 < v.1 x then WithZero.log (v.1 x) else 0)
      (fun v hv => by
        by_cases h : 1 < v.1 x
        · exact hfin_poles.mem_toFinset.mpr h
        · simp [h] at hv)
  have hD_inf_deg : D_inf.degree = (n : ℤ) := by
    change ∑ v ∈ D_inf.support, D_inf v = (n : ℤ)
    have hsub : D_inf.support ⊆ S_inf := Finsupp.support_onFinset_subset
    rw [Finset.sum_subset hsub (fun v _ hv => Finsupp.notMem_support_iff.mp hv)]
    have hcongr : ∑ v ∈ S_inf, D_inf v = ∑ v ∈ S_inf, WithZero.log (v.1 x) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv1 : 1 < v.1 x := hfin_poles.mem_toFinset.mp hv
      simp [D_inf, hv1]
    rw [hcongr]
    exact hpoles_deg
  -- Fixed divisor `E₀` supported on `S_inf` bounding the poles of the basis elements `b i`.
  let bound_i : CurvePlace Ω → ℤ := fun v =>
    if 1 < v.1 x then
      Finset.univ.fold max (0 : ℤ) (fun i : Fin n => WithZero.log (v.1 (b i : Ω)))
    else 0
  let E₀ : CurvePlace Ω →₀ ℤ :=
    Finsupp.onFinset S_inf bound_i (fun v hv => by
      by_cases h : 1 < v.1 x
      · exact hfin_poles.mem_toFinset.mpr h
      · simp [bound_i, h] at hv)
  have hbi_le_E₀ : ∀ (i : Fin n) (v : CurvePlace Ω), v.1 (b i : Ω) ≤ WithZero.exp (E₀ v) := by
    intro i v
    by_cases hvx : 1 < v.1 x
    · have hbi_val : v.1 (b i : Ω) ≤ WithZero.exp (bound_i v) := by
        by_cases h0 : (b i : Ω) = 0
        · rw [h0, map_zero]; exact zero_le
        · have hv0 : v.1 (b i : Ω) ≠ 0 := (Valuation.ne_zero_iff v.1).mpr h0
          rw [← WithZero.exp_log hv0, WithZero.exp_le_exp]
          simp only [bound_i, hvx, ↓reduceIte]
          have hle_fold : ∀ (s : Finset (Fin n)), i ∈ s →
              WithZero.log (v.1 (b i : Ω)) ≤ s.fold max (0 : ℤ) (fun j => WithZero.log (v.1 (b j : Ω))) := by
            intro s hi
            induction s using Finset.induction_on with
            | empty => simp at hi
            | insert a s ha ih =>
              rw [Finset.fold_insert ha]
              rcases Finset.mem_insert.mp hi with rfl | his
              · exact le_max_left _ _
              · exact le_trans (ih his) (le_max_right _ _)
          exact hle_fold Finset.univ (Finset.mem_univ i)
      simpa [E₀] using hbi_val
    · push Not at hvx
      have hE0 : E₀ v = 0 := by simp [E₀, bound_i, hvx]
      rw [hE0, WithZero.exp_zero]
      -- `b i ∈ R = integralClosure A Ω`, so `v.1 (b i : Ω) ≤ 1` when `v.1 x ≤ 1`.
      rcases (b i).2 with ⟨P, hP_monic, hP_eval⟩
      by_contra hgt; push Not at hgt
      have hdeg_pos : 1 ≤ P.natDegree := by
        by_contra h0
        have hd0 : P.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.eval₂_C] at hP_eval
        have hlc1 : P.coeff 0 = 1 := by simpa [Polynomial.Monic, Polynomial.leadingCoeff, hd0] using hP_monic
        rw [hlc1, map_one] at hP_eval
        exact one_ne_zero hP_eval
      have hsum : (b i : Ω) ^ P.natDegree = -(∑ k ∈ Finset.range P.natDegree,
          algebraMap A Ω (P.coeff k) * (b i : Ω) ^ k) := by
        rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP_monic.coeff_natDegree,
          map_one, one_mul] at hP_eval
        exact eq_neg_of_add_eq_zero_right hP_eval
      have hlt : v.1 (∑ k ∈ Finset.range P.natDegree,
          algebraMap A Ω (P.coeff k) * (b i : Ω) ^ k) < v.1 ((b i : Ω) ^ P.natDegree) := by
        refine Valuation.map_sum_lt v.1 ?_ ?_
        · rw [map_pow]
          exact ne_of_gt (lt_of_lt_of_le (zero_lt_one' (WithZero (Multiplicative ℤ))) (le_of_lt (one_lt_pow₀ hgt (by omega))))
        · intro k hk
          rw [Finset.mem_range] at hk
          rw [map_mul, map_pow, map_pow, hmap]
          calc v.1 (Polynomial.aeval (R := QbarR) x (P.coeff k)) * v.1 (b i : Ω) ^ k
              ≤ 1 * v.1 (b i : Ω) ^ k := mul_le_mul_of_nonneg_right (curvePlace_aeval_le_one v hvx _) zero_le
            _ = v.1 (b i : Ω) ^ k := one_mul _
            _ < v.1 (b i : Ω) ^ P.natDegree := pow_lt_pow_right₀ hgt hk
      rw [hsum, Valuation.map_neg] at hlt
      exact lt_irrefl _ hlt
  -- Key lower bound: for every `m : ℕ`, `n * (m + 1) ≤ finrank ℚ̄ (rrSpace Ω (m • D_inf + E₀))`.
  have hlower : ∀ m : ℕ, n * (m + 1) ≤ Module.finrank QbarR (rrSpace Ω ((m : ℤ) • D_inf + E₀)) := by
    intro m
    let fam : Fin n × Fin (m + 1) → rrSpace Ω ((m : ℤ) • D_inf + E₀) := fun ⟨i, j⟩ =>
      ⟨x ^ j.1 * (b i : Ω), fun v => by
        rw [map_mul, map_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, WithZero.exp_add]
        have h1 : v.1 x ^ j.1 ≤ WithZero.exp ((m : ℤ) * D_inf v) := by
          by_cases hvx : 1 < v.1 x
          · have hD : D_inf v = WithZero.log (v.1 x) := by simp [D_inf, hvx]
            rw [hD]
            have hvx0 : v.1 x ≠ 0 := (Valuation.ne_zero_iff v.1).mpr hx0
            have hlog_pos : 0 ≤ WithZero.log (v.1 x) := by
              rw [← WithZero.exp_le_exp, WithZero.exp_zero, WithZero.exp_log hvx0]
              exact le_of_lt hvx
            have hpow_eq : v.1 x ^ j.1 = WithZero.exp ((j.1 : ℤ) * WithZero.log (v.1 x)) := by
              conv_lhs => rw [← WithZero.exp_log hvx0]
              rw [← WithZero.exp_nsmul]
              simp
            rw [hpow_eq, WithZero.exp_le_exp]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.mp j.2) hlog_pos
          · have hD : D_inf v = 0 := by simp [D_inf, hvx]
            rw [hD, mul_zero, WithZero.exp_zero]
            exact pow_le_one₀ zero_le (le_of_not_gt hvx)
        exact mul_le_mul' h1 (hbi_le_E₀ i v)⟩
    have hli : LinearIndependent QbarR fam := by
      rw [Fintype.linearIndependent_iff]
      intro c hc ⟨i, j⟩
      have hval : (∑ p : Fin n × Fin (m + 1), c p • (fam p : Ω)) = 0 := by
        have h1 := congrArg Subtype.val hc
        simpa [AddSubmonoidClass.coe_finsetSum] using h1
      -- Regroup as `∑ i, (aeval x (p_i)) * (b i : Ω) = 0`.
      let p_i : Fin n → A := fun i =>
        ∑ j : Fin (m + 1), Polynomial.monomial j.1 (c (i, j))
      have hsum_R : (∑ i : Fin n, p_i i • b i : R) = 0 := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum]
        simp only [Algebra.smul_def, ZeroMemClass.coe_zero]
        rw [← hval, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Subalgebra.coe_mul]
        change algebraMap A Ω (p_i i) * (b i : Ω) = _
        rw [hmap (p_i i), map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [fam, Polynomial.aeval_monomial, Algebra.smul_def, mul_assoc]
      have hpi0 : p_i i = 0 := (Fintype.linearIndependent_iff.mp b.linearIndependent p_i hsum_R) i
      have hcoeff := congrArg (fun q : A => q.coeff j.1) hpi0
      dsimp only [p_i] at hcoeff
      rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hcoeff
      simp_rw [Polynomial.coeff_monomial] at hcoeff
      rw [Finset.sum_eq_single j] at hcoeff
      · simpa using hcoeff
      · intro k _ hkj; exact ite_eq_right (fun h => absurd (Fin.ext h) hkj)
      · intro h; exact absurd (Finset.mem_univ j) h
    have _ : Module.Finite QbarR (rrSpace Ω ((m : ℤ) • D_inf + E₀)) :=
      rrSpace_finite hpole hres _
    have hcard := hli.fintype_card_le_finrank
    simpa [Fintype.card_prod] using hcard
  -- Prove the uniform bound `C := E₀.degree + 1 - (n : ℤ)`.
  refine ⟨E₀.degree + 1 - (n : ℤ), fun D => ?_⟩
  -- For each `v ∈ D.support` with `v.1 x ≤ 1` and `0 < D v`, pick `c_v : QbarR` with `v.1 (x - c_v) < 1`.
  let bad : Finset (CurvePlace Ω) := D.support.filter (fun v => ¬ (1 < v.1 x) ∧ 0 < D v)
  have hpick : ∀ v : CurvePlace Ω, v ∈ bad → ∃ c : QbarR, v.1 (x - algebraMap QbarR Ω c) < 1 := by
    intro v hv
    have hvx : v.1 x ≤ 1 := le_of_not_gt (Finset.mem_filter.mp hv).2.1
    exact hres v x hvx
  choose c_of hc_of using hpick
  let p : Polynomial QbarR :=
    ∏ v ∈ bad.attach, (Polynomial.X - Polynomial.C (c_of v.1 v.2)) ^ (D v.1).toNat
  have hp0 : p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hpx0 : Polynomial.aeval (R := QbarR) x p ≠ 0 :=
    fun h => hp0 (aeval_injective_of_transcendental hx (by simpa using h))
  let D' : CurvePlace Ω →₀ ℤ := D + principalDiv hfin (Polynomial.aeval (R := QbarR) x p)
  -- Check `D' v ≤ 0` for all `v` with `v.1 x ≤ 1`.
  have hD'_nonpos : ∀ v : CurvePlace Ω, ¬ (1 < v.1 x) → D' v ≤ 0 := by
    intro v hvx
    have hvx_le : v.1 x ≤ 1 := le_of_not_gt hvx
    have hvp_le : v.1 (Polynomial.aeval (R := QbarR) x p) ≤ 1 := curvePlace_aeval_le_one v hvx_le p
    have hlog_le : principalDiv hfin (Polynomial.aeval (R := QbarR) x p) v ≤ 0 := by
      rw [principalDiv_apply hfin hpx0, ← WithZero.exp_le_exp, WithZero.exp_zero,
        WithZero.exp_log ((Valuation.ne_zero_iff v.1).mpr hpx0)]
      exact hvp_le
    by_cases hDv : 0 < D v
    · have hv_bad : v ∈ bad :=
        Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by omega), hvx, hDv⟩
      -- Factor out `(X - C (c_of v))^(D v).toNat` from `p`.
      have hv_att : (⟨v, hv_bad⟩ : { u // u ∈ bad }) ∈ bad.attach := Finset.mem_attach _ _
      have hp_split : p = (Polynomial.X - Polynomial.C (c_of v hv_bad)) ^ (D v).toNat *
          ∏ u ∈ bad.attach.erase ⟨v, hv_bad⟩,
            (Polynomial.X - Polynomial.C (c_of u.1 u.2)) ^ (D u.1).toNat :=
        (Finset.mul_prod_erase _ _ hv_att).symm
      have hfactor_lt : v.1 (x - algebraMap QbarR Ω (c_of v hv_bad)) < 1 := hc_of v hv_bad
      have hxc0 : x - algebraMap QbarR Ω (c_of v hv_bad) ≠ 0 := fun h0 =>
        hx ⟨Polynomial.X - Polynomial.C (c_of v hv_bad), Polynomial.X_sub_C_ne_zero _,
          by simp [sub_eq_zero.mp h0]⟩
      have hlog_factor : WithZero.log (v.1 (x - algebraMap QbarR Ω (c_of v hv_bad))) ≤ -1 := by
        have hlt_exp : WithZero.exp (WithZero.log (v.1 (x - algebraMap QbarR Ω (c_of v hv_bad)))) <
            WithZero.exp (0 : ℤ) := by
          rw [WithZero.exp_log ((Valuation.ne_zero_iff v.1).mpr hxc0), WithZero.exp_zero]
          exact hfactor_lt
        have := WithZero.exp_lt_exp.mp hlt_exp
        omega
      have hrest_le : v.1 (Polynomial.aeval (R := QbarR) x
          (∏ u ∈ bad.attach.erase ⟨v, hv_bad⟩,
            (Polynomial.X - Polynomial.C (c_of u.1 u.2)) ^ (D u.1).toNat)) ≤ 1 :=
        curvePlace_aeval_le_one v hvx_le _
      have hvp_bound : v.1 (Polynomial.aeval (R := QbarR) x p) ≤
          WithZero.exp (-(D v)) := by
        rw [hp_split, map_mul, map_pow, map_mul, map_pow]
        have h1 : v.1 (Polynomial.aeval (R := QbarR) x (Polynomial.X - Polynomial.C (c_of v hv_bad))) ^
            (D v).toNat ≤ WithZero.exp (-(D v)) := by
          simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
          conv_lhs => rw [← WithZero.exp_log ((Valuation.ne_zero_iff v.1).mpr hxc0)]
          rw [← WithZero.exp_nsmul, WithZero.exp_le_exp]
          have : ((D v).toNat : ℤ) = D v := Int.toNat_of_nonneg (le_of_lt hDv)
          simp only [nsmul_eq_mul, this]
          nlinarith
        calc v.1 (Polynomial.aeval (R := QbarR) x (Polynomial.X - Polynomial.C (c_of v hv_bad))) ^
              (D v).toNat *
              v.1 (Polynomial.aeval (R := QbarR) x
                (∏ u ∈ bad.attach.erase ⟨v, hv_bad⟩,
                  (Polynomial.X - Polynomial.C (c_of u.1 u.2)) ^ (D u.1).toNat))
            ≤ WithZero.exp (-(D v)) * 1 := mul_le_mul' h1 hrest_le
          _ = WithZero.exp (-(D v)) := mul_one _
      have hlog_p : principalDiv hfin (Polynomial.aeval (R := QbarR) x p) v ≤ -(D v) := by
        rw [principalDiv_apply hfin hpx0, ← WithZero.exp_le_exp,
          WithZero.exp_log ((Valuation.ne_zero_iff v.1).mpr hpx0)]
        exact hvp_bound
      simp only [D', Finsupp.add_apply]
      omega
    · simp only [D', Finsupp.add_apply]
      omega
  -- Choose `m : ℕ` large enough that `D' ≤ (m : ℤ) • D_inf + E₀`.
  let m : ℕ := S_inf.fold max 0 (fun v => (D' v - E₀ v).toNat)
  have hD'_le : D' ≤ (m : ℤ) • D_inf + E₀ := by
    intro v
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases hvx : 1 < v.1 x
    · have hv_mem : v ∈ S_inf := hfin_poles.mem_toFinset.mpr hvx
      have hm_ge : (D' v - E₀ v).toNat ≤ m := by
        have hle_fold : ∀ (s : Finset (CurvePlace Ω)), v ∈ s →
            (D' v - E₀ v).toNat ≤ s.fold max 0 (fun u => (D' u - E₀ u).toNat) := by
          intro s hv
          induction s using Finset.induction_on with
          | empty => simp at hv
          | insert a s ha ih =>
            rw [Finset.fold_insert ha]
            rcases Finset.mem_insert.mp hv with rfl | hvs
            · exact le_max_left _ _
            · exact le_trans (ih hvs) (le_max_right _ _)
        exact hle_fold S_inf hv_mem
      have hDinf_ge : 1 ≤ D_inf v := by
        have hD : D_inf v = WithZero.log (v.1 x) := by simp [D_inf, hvx]
        rw [hD]
        have hlt : WithZero.exp (0 : ℤ) < WithZero.exp (WithZero.log (v.1 x)) := by
          rw [WithZero.exp_zero, WithZero.exp_log ((Valuation.ne_zero_iff v.1).mpr hx0)]
          exact hvx
        have := WithZero.exp_lt_exp.mp hlt
        omega
      have hm_ge_int : D' v - E₀ v ≤ (m : ℤ) := by omega
      have hmul : (m : ℤ) ≤ (m : ℤ) * D_inf v := by nlinarith
      linarith
    · have hD0 : D_inf v = 0 := by simp [D_inf, hvx]
      have hE0 : E₀ v = 0 := by simp [E₀, bound_i, hvx]
      rw [hD0, hE0, mul_zero, add_zero]
      exact hD'_nonpos v hvx
  -- Chain defect monotonicity, `finrank_rrSpace_add_principalDiv`, and `hlower m`.
  have hdeg_D' : D'.degree = D.degree := by
    simp only [D', map_add, hdeg_poly p hp0, add_zero]
  have hfin_D' : Module.finrank QbarR (rrSpace Ω D') = Module.finrank QbarR (rrSpace Ω D) :=
    finrank_rrSpace_add_principalDiv hfin hpx0 D
  have hmono := defect_mono hpole hres hD'_le
  have hdeg_rhs : ((m : ℤ) • D_inf + E₀).degree = (m : ℤ) * (n : ℤ) + E₀.degree := by
    simp [map_add, hD_inf_deg]
  have hlow_m : ((n * (m + 1) : ℕ) : ℤ) ≤
      (Module.finrank QbarR (rrSpace Ω ((m : ℤ) • D_inf + E₀)) : ℤ) := by
    exact_mod_cast hlower m
  rw [hdeg_D', hfin_D'] at hmono
  rw [hdeg_rhs] at hmono
  push_cast at hlow_m
  linarith

/-- **Uniform Riemann Lower Bound**: `∃ C : ℤ, ∀ D, deg(D) + 1 - dim L(D) ≤ C`. -/
theorem exists_defect_upper_bound
    {x y : Ω} (hx : Transcendental QbarR x)
    (hadj : IntermediateField.adjoin QbarR ({x, y} : Set Ω) = ⊤)
    (hy_alg : IsAlgebraic (IntermediateField.adjoin QbarR ({x} : Set Ω)) y)
    (hpole : ∀ u : Ω, Transcendental QbarR u → ∃ v : CurvePlace Ω, 1 < v.1 u)
    (hres : ∀ (w : CurvePlace Ω) (u : Ω), w.1 u ≤ 1 → ∃ c : QbarR, w.1 (u - algebraMap QbarR Ω c) < 1)
    (hfin : ∀ z : Ω, z ≠ 0 → { v : CurvePlace Ω | v.1 z ≠ 1 }.Finite) :
    ∃ C : ℤ, ∀ D : CurvePlace Ω →₀ ℤ,
      D.degree + 1 - (Module.finrank QbarR (rrSpace Ω D) : ℤ) ≤ C := by
  let _ : Algebra (Polynomial QbarR) Ω := (Polynomial.aeval (R := QbarR) x).toAlgebra
  let _ : Algebra (RatFunc QbarR) Ω := (ratFuncEmbed hx).toAlgebra
  have _ : IsScalarTower QbarR (Polynomial QbarR) Ω :=
    IsScalarTower.of_algebraMap_eq (fun c => by
      change algebraMap QbarR Ω c = Polynomial.aeval (R := QbarR) x (Polynomial.C c); simp)
  have _ : IsScalarTower (Polynomial QbarR) (RatFunc QbarR) Ω :=
    IsScalarTower.of_algebraMap_eq (fun p => by
      change Polynomial.aeval (R := QbarR) x p =
        ratFuncEmbed hx (algebraMap (Polynomial QbarR) (RatFunc QbarR) p)
      exact (ratFuncEmbed_algebraMap hx p).symm)
  have _ : IsScalarTower QbarR (RatFunc QbarR) Ω :=
    IsScalarTower.of_algebraMap_eq (fun c => by
      change algebraMap QbarR Ω c = ratFuncEmbed hx (algebraMap QbarR (RatFunc QbarR) c)
      exact ((ratFuncEmbed hx).commutes c).symm)
  -- `RatFunc ℚ̄ ≃ₐ[ℚ̄] ℚ̄(x)` gives `FiniteDimensional (RatFunc ℚ̄) Ω` and `finrank`.
  let ratX : RatFunc QbarR := algebraMap (Polynomial QbarR) (RatFunc QbarR) Polynomial.X
  have hratX : ratFuncEmbed hx ratX = x := by
    rw [ratFuncEmbed_algebraMap, Polynomial.aeval_X]
  let e : RatFunc QbarR ≃ₐ[QbarR] IntermediateField.adjoin QbarR ({x} : Set Ω) :=
    AlgEquiv.ofBijective
      ((ratFuncEmbed hx).codRestrict (IntermediateField.adjoin QbarR ({x} : Set Ω)).toSubalgebra
        (fun r => by
          change ratFuncEmbed hx r ∈ IntermediateField.adjoin QbarR ({x} : Set Ω)
          obtain ⟨⟨p, q⟩, hr⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial QbarR)) r
          have hpoly : ∀ u : Polynomial QbarR,
              Polynomial.aeval (R := QbarR) x u ∈ IntermediateField.adjoin QbarR ({x} : Set Ω) := by
            intro u
            induction u using Polynomial.induction_on' with
            | add u₁ u₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
            | monomial n c =>
              rw [Polynomial.aeval_monomial]
              exact mul_mem (IntermediateField.algebraMap_mem _ c)
                (pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton x)) n)
          have h1 := congrArg (ratFuncEmbed hx) hr
          rw [map_mul, ratFuncEmbed_algebraMap, ratFuncEmbed_algebraMap] at h1
          have hq0 : Polynomial.aeval (R := QbarR) x q ≠ 0 :=
            fun h0 => nonZeroDivisors.ne_zero q.2 (aeval_injective_of_transcendental hx (by simpa using h0))
          rw [eq_div_of_mul_eq hq0 h1]
          exact div_mem (hpoly p) (hpoly q)))
      ⟨fun r₁ r₂ h => (ratFuncEmbed hx).injective (congrArg Subtype.val h),
       fun ⟨u, hu⟩ => by
         have hle : IntermediateField.adjoin QbarR ({x} : Set Ω) ≤ (ratFuncEmbed hx).fieldRange := by
           rw [IntermediateField.adjoin_le_iff]
           rintro _ rfl
           exact ⟨ratX, hratX⟩
         obtain ⟨r, hr⟩ := hle hu
         exact ⟨r, Subtype.ext hr⟩⟩
  have hfin_Kx : FiniteDimensional (IntermediateField.adjoin QbarR ({x} : Set Ω)) Ω := by
    have htop : IntermediateField.adjoin (IntermediateField.adjoin QbarR ({x} : Set Ω)) ({y} : Set Ω) = ⊤ := by
      rw [eq_top_iff]; intro z _
      have hle : IntermediateField.adjoin QbarR ({x, y} : Set Ω) ≤
          (IntermediateField.adjoin (IntermediateField.adjoin QbarR ({x} : Set Ω)) ({y} : Set Ω)).restrictScalars QbarR := by
        rw [IntermediateField.adjoin_le_iff]
        rintro u (hu | hu)
        · subst hu
          exact IntermediateField.algebraMap_mem _
            (⟨u, IntermediateField.subset_adjoin QbarR _ (Set.mem_singleton u)⟩ :
              IntermediateField.adjoin QbarR ({u} : Set Ω))
        · rw [Set.mem_singleton_iff] at hu; subst hu
          change u ∈ IntermediateField.adjoin (IntermediateField.adjoin QbarR ({x} : Set Ω)) ({u} : Set Ω)
          exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton u)
      exact hle (by rw [hadj]; exact IntermediateField.mem_top)
    have _ : FiniteDimensional (IntermediateField.adjoin QbarR ({x} : Set Ω))
        (IntermediateField.adjoin (IntermediateField.adjoin QbarR ({x} : Set Ω)) ({y} : Set Ω)) :=
      IntermediateField.adjoin.finiteDimensional hy_alg.isIntegral
    exact Module.Finite.equiv
      (((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv)
  obtain ⟨hfin_RF, hfinrank_eq⟩ :=
    finiteDimensional_and_finrank_of_ringEquiv e.toRingEquiv (fun r u => by change _ * u = (e r : Ω) * u; rfl)
  -- Compute pole sum of `x`.
  have hx0 : x ≠ 0 := fun h0 => hx ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [h0]⟩
  have hx_inv : Transcendental QbarR x⁻¹ := transcendental_inv hx
  have hadj_inv : IntermediateField.adjoin QbarR ({x⁻¹, y} : Set Ω) = ⊤ := by
    rw [eq_top_iff]; intro u _
    have hle : IntermediateField.adjoin QbarR ({x, y} : Set Ω) ≤
        IntermediateField.adjoin QbarR ({x⁻¹, y} : Set Ω) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro w (hw | hw)
      · subst hw
        have hm : w⁻¹ ∈ IntermediateField.adjoin QbarR ({w⁻¹, y} : Set Ω) :=
          IntermediateField.subset_adjoin _ _ (by simp)
        simpa using inv_mem hm
      · rw [Set.mem_singleton_iff] at hw; subst hw
        exact IntermediateField.subset_adjoin _ _ (by simp)
    exact hle (by rw [hadj]; exact IntermediateField.mem_top)
  have hK_eq : IntermediateField.adjoin QbarR ({x⁻¹} : Set Ω) =
      IntermediateField.adjoin QbarR ({x} : Set Ω) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro w hw; rw [Set.mem_singleton_iff] at hw; subst hw
      exact inv_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton x))
    · rw [IntermediateField.adjoin_le_iff]
      rintro w hw; rw [Set.mem_singleton_iff] at hw; subst hw
      simpa using inv_mem (IntermediateField.subset_adjoin QbarR ({w⁻¹} : Set Ω) (Set.mem_singleton w⁻¹))
  have hy_alg_inv : IsAlgebraic (IntermediateField.adjoin QbarR ({x⁻¹} : Set Ω)) y := by
    rwa [hK_eq]
  have hfin_poles : { v : CurvePlace Ω | 1 < v.1 x }.Finite :=
    (hfin x hx0).subset fun v hv => ne_of_gt hv
  have hfin_inv_zeros : { v : CurvePlace Ω | v.1 (x⁻¹ - algebraMap QbarR Ω 0) < 1 }.Finite := by
    refine hfin_poles.subset fun v hv => ?_
    simp only [map_zero, sub_zero, map_inv₀] at hv
    change 1 < v.1 x
    by_contra hle; rw [not_lt] at hle
    exact not_lt_of_ge ((one_le_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff v.1).mpr hx0))).mpr hle) hv
  have hsum_poles_aux := sum_neg_log_sub_eq_finrank hx_inv hadj_inv hy_alg_inv hres 0 hfin_inv_zeros
  have hset_eq : hfin_inv_zeros.toFinset = hfin_poles.toFinset := by
    ext v
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, map_zero, sub_zero, map_inv₀]
    exact ⟨fun h => by
             by_contra hle; rw [not_lt] at hle
             exact not_lt_of_ge ((one_le_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff v.1).mpr hx0))).mpr hle) h,
           fun h => inv_lt_one_of_one_lt₀ h⟩
  have hpoles_deg : (∑ v ∈ hfin_poles.toFinset, WithZero.log (v.1 x)) =
      (Module.finrank (RatFunc QbarR) Ω : ℤ) := by
    rw [hfinrank_eq, ← hK_eq, ← hsum_poles_aux, hset_eq]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [map_zero, sub_zero, map_inv₀, WithZero.log_inv, neg_neg]
  exact exists_defect_upper_bound_aux (K := RatFunc QbarR) hx (fun _ => rfl) hpole hres hfin
    (fun p hp0 => degree_principalDiv_aeval_eq_zero hx hadj hy_alg hres hfin hp0) hpoles_deg

/-- **General Product Formula**: `(principalDiv hfin z).degree = 0` for every nonzero `z ∈ Ω`
(derived in 3 lines from the uniform defect bound `δ(m • div(z)) ≤ C`). -/
theorem degree_principalDiv_eq_zero
    (hpole : ∀ u : Ω, Transcendental QbarR u → ∃ v : CurvePlace Ω, 1 < v.1 u)
    (hfin : ∀ z : Ω, z ≠ 0 → { v : CurvePlace Ω | v.1 z ≠ 1 }.Finite)
    (hbound : ∃ C : ℤ, ∀ D : CurvePlace Ω →₀ ℤ,
      D.degree + 1 - (Module.finrank QbarR (rrSpace Ω D) : ℤ) ≤ C)
    {z : Ω} (hz0 : z ≠ 0) :
    (principalDiv hfin z).degree = 0 := by
  rcases hbound with ⟨C, hC⟩
  have hmul_le : ∀ m : ℤ, m * (principalDiv hfin z).degree ≤ C := by
    intro m
    have hD := hC (m • principalDiv hfin z)
    have hfin_m : Module.finrank QbarR (rrSpace Ω (m • principalDiv hfin z)) = 1 := by
      rw [← principalDiv_zpow hfin hz0 m]
      have h0 : principalDiv hfin (z ^ m) = 0 + principalDiv hfin (z ^ m) := (zero_add _).symm
      rw [h0, finrank_rrSpace_add_principalDiv hfin (zpow_ne_zero m hz0) 0]
      exact (rrSpace_zero_finite_and_finrank hpole).2
    simp only [hfin_m, map_zsmul, zsmul_eq_mul, Int.cast_id] at hD
    omega
  have h1 := hmul_le (max C 0 + 1)
  have h2 := hmul_le (-(max C 0 + 1))
  nlinarith [le_max_left C 0, le_max_right C 0]

end RiemannLowerBound

/-! ## Section 5: Stabilization — Existence of `FunctionFieldGenus Ω γ` -/

section GenusStabilization

variable {Ω : Type} [Field Ω] [Algebra QbarR Ω]

/-- If `Ω / ℚ̄` is generated by `x, y` with `x` transcendental over `ℚ̄` and `y` algebraic over
`ℚ̄(x)`, then `Ω` has a well-defined Riemann–Roch genus `γ : ℕ`. -/
theorem exists_functionFieldGenus_of_transcendental_left
    {x y : Ω} (hx : Transcendental QbarR x)
    (hadj : IntermediateField.adjoin QbarR ({x, y} : Set Ω) = ⊤)
    (hy_alg : IsAlgebraic (IntermediateField.adjoin QbarR ({x} : Set Ω)) y) :
    ∃ γ : ℕ, FunctionFieldGenus Ω γ := by
  have halg_all : ∀ u : Ω, Transcendental QbarR u →
      Algebra.IsAlgebraic (IntermediateField.adjoin QbarR ({u} : Set Ω)) Ω :=
    fun u hu => isAlgebraic_of_transcendental hx hadj hy_alg hu
  have hpole : ∀ u : Ω, Transcendental QbarR u → ∃ v : CurvePlace Ω, 1 < v.1 u := by
    intro u hu
    have hu_inv : Transcendental QbarR u⁻¹ := transcendental_inv hu
    have hu0 : u ≠ 0 := fun h0 => hu ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [h0]⟩
    have halg_uinv : Algebra.IsAlgebraic (IntermediateField.adjoin QbarR ({u⁻¹} : Set Ω)) Ω :=
      halg_all u⁻¹ hu_inv
    -- `Ω` is finite-dimensional over `ℚ̄(u⁻¹)` since `Ω = ℚ̄(x, y)` is finitely generated and algebraic over `ℚ̄(u⁻¹)`.
    have hfin_uinv : FiniteDimensional (IntermediateField.adjoin QbarR ({u⁻¹} : Set Ω)) Ω := by
      let Ku := IntermediateField.adjoin QbarR ({u⁻¹} : Set Ω)
      have htop : IntermediateField.adjoin Ku ({x, y} : Set Ω) = ⊤ := by
        rw [eq_top_iff]; intro z _
        have hle : IntermediateField.adjoin QbarR ({x, y} : Set Ω) ≤
            (IntermediateField.adjoin Ku ({x, y} : Set Ω)).restrictScalars QbarR := by
          rw [IntermediateField.adjoin_le_iff]
          rintro w (hw | hw)
          · subst hw
            change w ∈ IntermediateField.adjoin Ku ({w, y} : Set Ω)
            exact IntermediateField.subset_adjoin Ku _ (by simp)
          · rw [Set.mem_singleton_iff] at hw; subst hw
            change w ∈ IntermediateField.adjoin Ku ({x, w} : Set Ω)
            exact IntermediateField.subset_adjoin Ku _ (by simp)
        exact hle (by rw [hadj]; exact IntermediateField.mem_top)
      have hfin_adj : FiniteDimensional Ku (IntermediateField.adjoin Ku ({x, y} : Set Ω)) :=
        IntermediateField.finiteDimensional_adjoin (fun w _ => (halg_uinv.isAlgebraic w).isIntegral)
      exact Module.Finite.equiv
        (((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv)
    -- Apply Dedekind integral closure over `ℚ̄[u⁻¹]` and pick a maximal ideal lying over `(X)`.
    let _ : Algebra (Polynomial QbarR) Ω := (Polynomial.aeval (R := QbarR) u⁻¹).toAlgebra
    let _ : Algebra (RatFunc QbarR) Ω := (ratFuncEmbed hu_inv).toAlgebra
    have _ : IsScalarTower QbarR (Polynomial QbarR) Ω :=
      IsScalarTower.of_algebraMap_eq (fun c => by
        change algebraMap QbarR Ω c = Polynomial.aeval (R := QbarR) u⁻¹ (Polynomial.C c); simp)
    have _ : IsScalarTower (Polynomial QbarR) (RatFunc QbarR) Ω :=
      IsScalarTower.of_algebraMap_eq (fun p => by
        change Polynomial.aeval (R := QbarR) u⁻¹ p =
          ratFuncEmbed hu_inv (algebraMap (Polynomial QbarR) (RatFunc QbarR) p)
        exact (ratFuncEmbed_algebraMap hu_inv p).symm)
    have _ : IsScalarTower QbarR (RatFunc QbarR) Ω :=
      IsScalarTower.of_algebraMap_eq (fun c => by
        change algebraMap QbarR Ω c = ratFuncEmbed hu_inv (algebraMap QbarR (RatFunc QbarR) c)
        exact ((ratFuncEmbed hu_inv).commutes c).symm)
    let ratX : RatFunc QbarR := algebraMap (Polynomial QbarR) (RatFunc QbarR) Polynomial.X
    let e : RatFunc QbarR ≃ₐ[QbarR] IntermediateField.adjoin QbarR ({u⁻¹} : Set Ω) :=
      AlgEquiv.ofBijective
        ((ratFuncEmbed hu_inv).codRestrict (IntermediateField.adjoin QbarR ({u⁻¹} : Set Ω)).toSubalgebra
          (fun r => by
            change ratFuncEmbed hu_inv r ∈ IntermediateField.adjoin QbarR ({u⁻¹} : Set Ω)
            obtain ⟨⟨p, q⟩, hr⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial QbarR)) r
            have hpoly : ∀ f : Polynomial QbarR,
                Polynomial.aeval (R := QbarR) u⁻¹ f ∈ IntermediateField.adjoin QbarR ({u⁻¹} : Set Ω) := by
              intro f
              induction f using Polynomial.induction_on' with
              | add f₁ f₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
              | monomial n c =>
                rw [Polynomial.aeval_monomial]
                exact mul_mem (IntermediateField.algebraMap_mem _ c)
                  (pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton u⁻¹)) n)
            have h1 := congrArg (ratFuncEmbed hu_inv) hr
            rw [map_mul, ratFuncEmbed_algebraMap, ratFuncEmbed_algebraMap] at h1
            have hq0 : Polynomial.aeval (R := QbarR) u⁻¹ q ≠ 0 :=
              fun h0 => nonZeroDivisors.ne_zero q.2 (aeval_injective_of_transcendental hu_inv (by simpa using h0))
            rw [eq_div_of_mul_eq hq0 h1]
            exact div_mem (hpoly p) (hpoly q)))
        ⟨fun r₁ r₂ h => (ratFuncEmbed hu_inv).injective (congrArg Subtype.val h),
         fun ⟨w, hw⟩ => by
           have hle : IntermediateField.adjoin QbarR ({u⁻¹} : Set Ω) ≤ (ratFuncEmbed hu_inv).fieldRange := by
             rw [IntermediateField.adjoin_le_iff]; rintro _ rfl
             refine ⟨ratX, ?_⟩
             change ratFuncEmbed hu_inv ratX = u⁻¹
             rw [ratFuncEmbed_algebraMap, Polynomial.aeval_X]
           obtain ⟨r, hr⟩ := hle hw; exact ⟨r, Subtype.ext hr⟩⟩
    obtain ⟨hfin_RF, _⟩ :=
      finiteDimensional_and_finrank_of_ringEquiv e.toRingEquiv (fun r u => by change _ * u = (e r : Ω) * u; rfl)
    have _ : CharZero (RatFunc QbarR) :=
      charZero_of_injective_algebraMap (algebraMap QbarR (RatFunc QbarR)).injective
    have _ : PerfectField (RatFunc QbarR) := PerfectField.ofCharZero
    let R := integralClosure (Polynomial QbarR) Ω
    have _ : IsDedekindDomain R := IsIntegralClosure.isDedekindDomain (Polynomial QbarR) (RatFunc QbarR) Ω R
    have _ : IsFractionRing R Ω := IsIntegralClosure.isFractionRing_of_finite_extension (Polynomial QbarR) (RatFunc QbarR) Ω R
    let p : Ideal (Polynomial QbarR) := Ideal.span {Polynomial.X}
    have hp_max : p.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
    have hp_prime : p.IsPrime := hp_max.isPrime
    have _ : Algebra.IsIntegral (Polynomial QbarR) R := IsIntegralClosure.isIntegral_algebra _ Ω
    have hinj : Function.Injective (algebraMap (Polynomial QbarR) R) := fun a₁ a₂ h =>
      aeval_injective_of_transcendental hu_inv (by
        have h' := congrArg (algebraMap R Ω) h
        rw [← IsScalarTower.algebraMap_apply (Polynomial QbarR) R Ω,
          ← IsScalarTower.algebraMap_apply (Polynomial QbarR) R Ω] at h'
        exact h')
    obtain ⟨P, hP_max, hP_over⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := R) p
      (by
        rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
        exact bot_le)
    have hP_ne_bot : P ≠ ⊥ := by
      intro h0
      have hX_in : algebraMap (Polynomial QbarR) R Polynomial.X ∈ P := by
        change Polynomial.X ∈ Ideal.under (Polynomial QbarR) P
        rw [hP_over]
        exact Ideal.subset_span (Set.mem_singleton Polynomial.X)
      rw [h0, Ideal.mem_bot] at hX_in
      exact Polynomial.X_ne_zero (hinj (hX_in.trans (map_zero _).symm))
    let w : IsDedekindDomain.HeightOneSpectrum R := ⟨P, hP_max.isPrime, hP_ne_bot⟩
    let v : CurvePlace Ω := ⟨w.valuation Ω, heightOneSpectrum_isCurvePlace w⟩
    refine ⟨v, ?_⟩
    have huinv_lt : v.1 u⁻¹ < 1 := by
      have hX_in : algebraMap (Polynomial QbarR) R Polynomial.X ∈ w.asIdeal := by
        change Polynomial.X ∈ Ideal.under (Polynomial QbarR) P
        rw [hP_over]
        exact Ideal.subset_span (Set.mem_singleton Polynomial.X)
      have hlt := (w.valuation_lt_one_iff_mem (K := Ω) (algebraMap (Polynomial QbarR) R Polynomial.X)).mpr hX_in
      have hval_X : ((algebraMap (Polynomial QbarR) R Polynomial.X : R) : Ω) = u⁻¹ := by
        change Polynomial.aeval (R := QbarR) u⁻¹ Polynomial.X = u⁻¹
        exact Polynomial.aeval_X u⁻¹
      change w.valuation Ω u⁻¹ < 1
      rwa [← hval_X]
    rw [map_inv₀] at huinv_lt
    by_contra hle; rw [not_lt] at hle
    exact not_lt_of_ge ((one_le_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff v.1).mpr hu0))).mpr hle) huinv_lt
  have hres : ∀ (w : CurvePlace Ω) (u : Ω), w.1 u ≤ 1 →
      ∃ c : QbarR, w.1 (u - algebraMap QbarR Ω c) < 1 :=
    fun w _ hu => exists_sub_val_lt_one halg_all w hu
  have hfin : ∀ z : Ω, z ≠ 0 → { v : CurvePlace Ω | v.1 z ≠ 1 }.Finite :=
    fun _ hz0 => finite_curvePlace_ne_one hx hadj hy_alg hz0
  have hbound := exists_defect_upper_bound hx hadj hy_alg hpole hres hfin
  rcases hbound with ⟨C, hC⟩
  -- Let `S` be the set of non-negative defects achieved by divisors `D`.
  let defect : (CurvePlace Ω →₀ ℤ) → ℤ :=
    fun D => D.degree + 1 - (Module.finrank QbarR (rrSpace Ω D) : ℤ)
  have hdef0 : defect 0 = 0 := by
    simp [defect, (rrSpace_zero_finite_and_finrank hpole).2]
  -- Pick `γ : ℕ` maximizing `defect D` (exists since `0` is achieved and `C` is an upper bound).
  have hC_nonneg : 0 ≤ C := by
    have := hC 0; rw [show (0 : CurvePlace Ω →₀ ℤ).degree + 1 -
      (Module.finrank QbarR (rrSpace Ω 0) : ℤ) = 0 from hdef0] at this
    exact this
  let P : ℕ → Prop := fun k => ∃ D : CurvePlace Ω →₀ ℤ, defect D = (k : ℤ)
  have hP0 : P 0 := ⟨0, hdef0⟩
  have hP_bdd : ∀ k : ℕ, P k → k ≤ C.toNat := by
    rintro k ⟨D, hD⟩
    have := hC D
    dsimp only [defect] at hD
    omega
  have hmax : ∃ γ : ℕ, P γ ∧ ∀ k : ℕ, P k → k ≤ γ := by
    let S : Finset ℕ := (Finset.range (C.toNat + 1)).filter P
    have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP0⟩⟩
    refine ⟨S.max' hS_ne, (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2, fun k hk => ?_⟩
    exact Finset.le_max' S k (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hP_bdd k hk)), hk⟩)
  rcases hmax with ⟨γ, ⟨D₀, hD₀⟩, hγ_max⟩
  have hdefect_le_γ : ∀ D : CurvePlace Ω →₀ ℤ, defect D ≤ (γ : ℤ) := by
    intro D
    by_cases hneg : defect D < 0
    · omega
    · push Not at hneg
      have hPk : P (defect D).toNat := ⟨D, (Int.toNat_of_nonneg hneg).symm⟩
      have hle := hγ_max _ hPk
      omega
  -- Prove `FunctionFieldGenus Ω γ` with threshold `N := D₀.degree + γ`.
  refine ⟨γ, D₀.degree + (γ : ℤ), fun D hD_deg => ?_⟩
  rw [← rrSpace_eq_span Ω D]
  -- `dim L(D - D₀) ≥ 1`.
  have hdim_pos : 1 ≤ Module.finrank QbarR (rrSpace Ω (D - D₀)) := by
    have hle := hdefect_le_γ (D - D₀)
    have hdeg_sub : (D - D₀).degree = D.degree - D₀.degree := map_sub _ D D₀
    dsimp only [defect] at hle
    rw [hdeg_sub] at hle
    omega
  -- Pick nonzero `z ∈ L(D - D₀)`.
  have hex_z : ∃ z : Ω, z ≠ 0 ∧ z ∈ rrSpace Ω (D - D₀) := by
    by_contra hno
    push Not at hno
    have hbot : rrSpace Ω (D - D₀) = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      by_contra hz0
      exact hno z hz0 hz
    rw [hbot, finrank_bot] at hdim_pos
    omega
  rcases hex_z with ⟨z, hz0, hz_in⟩
  -- `D' := D + principalDiv z⁻¹` satisfies `D₀ ≤ D'`, `deg D' = deg D`, `dim L(D') = dim L(D)`.
  let D' : CurvePlace Ω →₀ ℤ := D + principalDiv hfin z⁻¹
  have hD₀_le_D' : D₀ ≤ D' := by
    intro v
    have hv := hz_in v
    rw [Finsupp.sub_apply] at hv
    have hvz0 : v.1 z ≠ 0 := (Valuation.ne_zero_iff v.1).mpr hz0
    have hlog_le : WithZero.log (v.1 z) ≤ D v - D₀ v := by
      rw [← WithZero.exp_le_exp, WithZero.exp_log hvz0]
      exact hv
    simp only [D', Finsupp.add_apply, principalDiv_inv hfin hz0, Finsupp.neg_apply,
      principalDiv_apply hfin hz0]
    omega
  have hdeg_D' : D'.degree = D.degree := by
    simp only [D', map_add,
      degree_principalDiv_eq_zero hpole hfin ⟨C, hC⟩ (inv_ne_zero hz0), add_zero]
  have hfin_D' : Module.finrank QbarR (rrSpace Ω D') = Module.finrank QbarR (rrSpace Ω D) :=
    finrank_rrSpace_add_principalDiv hfin (inv_ne_zero hz0) D
  have hmono := defect_mono hpole hres hD₀_le_D'
  have hupper := hdefect_le_γ D'
  dsimp only [defect] at hD₀ hupper
  rw [hdeg_D', hfin_D'] at hmono hupper
  linarith

/-- Symmetric version when `y` is transcendental over `ℚ̄`. -/
theorem exists_functionFieldGenus_of_transcendental_right
    {x y : Ω} (hy : Transcendental QbarR y)
    (hadj : IntermediateField.adjoin QbarR ({x, y} : Set Ω) = ⊤)
    (hx_alg : IsAlgebraic (IntermediateField.adjoin QbarR ({y} : Set Ω)) x) :
    ∃ γ : ℕ, FunctionFieldGenus Ω γ :=
  exists_functionFieldGenus_of_transcendental_left hy (by rwa [Set.pair_comm]) hx_alg

end GenusStabilization

/-! ## Section 6: Clause 1 (`HasCurveType` Existence and Dichotomy) -/

section UnconditionalClause1

/-- **Curve Type Existence (Clause 1a)**:
Every absolutely irreducible `g ∈ ℤ[X, Y]` has a smooth projective model with a well-defined
Riemann–Roch genus `γ : ℕ` and a finite number `r : ℕ` of places at infinity. -/
theorem clause1_curve_type_existence (g : IntBivPoly) (hirr : IsAbsIrreducible g) :
    ∃ γ r : ℕ, HasCurveType g γ r := by
  obtain ⟨Ω, hF, hA, x, y, htrans, hadj, hon⟩ := exists_functionField_of_isAbsIrreducible hirr
  let _ := hF
  let _ := hA
  have hg_ne : toAlgClosure g ≠ 0 := hirr.ne_zero
  -- Establish `∃ γ : ℕ, FunctionFieldGenus Ω γ`.
  have hgenus : ∃ γ : ℕ, FunctionFieldGenus Ω γ := by
    rcases htrans with hx | hy
    · have hy_alg : IsAlgebraic (IntermediateField.adjoin QbarR ({x} : Set Ω)) y :=
        isAlgebraic_right_of_mvPoly_zero hx hg_ne hon
      exact exists_functionFieldGenus_of_transcendental_left hx hadj hy_alg
    · let sw : Fin 2 ≃ Fin 2 := Equiv.swap (0 : Fin 2) 1
      let g' : MvPolynomial (Fin 2) QbarR := MvPolynomial.rename sw (toAlgClosure g)
      have hg'_ne : g' ≠ 0 := fun h0 =>
        hg_ne ((MvPolynomial.rename_injective sw sw.injective) (by simpa [g'] using h0))
      have hon' : MvPolynomial.aeval ![y, x] g' = 0 := by
        simp only [g', MvPolynomial.aeval_rename]
        have hcomp : (![y, x] ∘ ⇑sw : Fin 2 → Ω) = ![x, y] := by
          ext i; fin_cases i <;> simp [sw]
        rw [hcomp, hon]
      have hx_alg : IsAlgebraic (IntermediateField.adjoin QbarR ({y} : Set Ω)) x :=
        isAlgebraic_right_of_mvPoly_zero hy hg'_ne hon'
      exact exists_functionFieldGenus_of_transcendental_right hy hadj hx_alg
  -- Establish finiteness of places at infinity.
  have hfin_inf : { v : CurvePlace Ω | 1 < v.1 x ∨ 1 < v.1 y }.Finite :=
    finite_places_at_infinity hirr htrans hadj hon
  obtain ⟨γ, hγ⟩ := hgenus
  refine ⟨γ, hfin_inf.toFinset.card, hirr, Ω, hF, hA, x, y, htrans, hadj, hon, hγ, ?_⟩
  conv_lhs => rw [← hfin_inf.coe_toFinset]
  exact Set.encard_coe_eq_coe_finsetCard _

/-- **Clause 1 (Geometric Dichotomy)**:
Every absolutely irreducible `g ∈ ℤ[X, Y]` is either nonhyperbolic (`2γ + r ≤ 2`) or hyperbolic
(`2 < 2γ + r`). -/
theorem clause1_dichotomy (g : IntBivPoly) (hirr : IsAbsIrreducible g) :
    IsNonhyperbolic g ∨ IsHyperbolic g := by
  obtain ⟨γ, r, hct⟩ := clause1_curve_type_existence g hirr
  by_cases h : 2 * γ + r ≤ 2
  · exact Or.inl ⟨γ, r, hct, h⟩
  · exact Or.inr ⟨γ, r, hct, by omega⟩

end UnconditionalClause1

end Smale5
