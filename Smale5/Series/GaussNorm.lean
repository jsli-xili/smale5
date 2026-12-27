/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.HenselSplitting

/-! # Gauss norms of power series

The unit leading coefficient condition controls factorization and restricts the slopes
that can occur for split roots.
-/

open scoped BigOperators

namespace Smale5

/-! ### 1. Unit-Leading Formal Power Series and Discrete-Valuation Gauss Maximum -/

section UnitLeadingBasics

variable {K : Type*} [Field K]

/-- A formal power series `f : ℕ → K` is **unit-leading** at order `ν` with respect to `v` if
`f ν ≠ 0`, `f k = 0` for all `k < ν`, and `v (f k) ≤ v (f ν)` for all `k : ℕ`. -/
def IsUnitLeading {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (f : ℕ → K) (ν : ℕ) : Prop :=
  f ν ≠ 0 ∧ (∀ k < ν, f k = 0) ∧ (∀ k, v (f k) ≤ v (f ν))

/-- The order `ν` of a unit-leading formal power series is unique. -/
theorem isUnitLeading_unique {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation K Γ₀} {f : ℕ → K} {ν₁ ν₂ : ℕ}
    (h₁ : IsUnitLeading v f ν₁) (h₂ : IsUnitLeading v f ν₂) : ν₁ = ν₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact h₁.1 (h₂.2.1 ν₁ hlt)
  · exact h₂.1 (h₁.2.1 ν₂ hgt)

/-- Local helper: valuation of a `Finset.sum` is bounded by any uniform upper bound. -/
private lemma val_finset_sum_le_gn {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {ι : Type*} (s : Finset ι) (f : ι → K) (B : Γ₀)
    (hf : ∀ i ∈ s, v (f i) ≤ B) : v (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (v.map_add _ _) (max_le (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Local helper: strict upper bound on a `Finset.sum` when `0 < B`. -/
private lemma val_finset_sum_lt_gn {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {ι : Type*} (s : Finset ι) (f : ι → K) {B : Γ₀} (hB : 0 < B)
    (hf : ∀ i ∈ s, v (f i) < B) : v (∑ i ∈ s, f i) < B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (v.map_add _ _) (max_lt (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma mul_lt_mul_of_lt_of_le_gn {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {a b c d : Γ₀} (hab : a < b) (hcd : c ≤ d) (hd : 0 < d) : a * c < b * d := by
  have h1 : a * c ≤ a * d := mul_le_mul_of_nonneg_left hcd zero_le
  have h2 : a * d ≤ b * d := mul_le_mul_of_nonneg_right (le_of_lt hab) zero_le
  have hne : a * d ≠ b * d := fun h => ne_of_lt hab (mul_right_cancel₀ (ne_of_gt hd) h)
  exact lt_of_le_of_lt h1 (lt_of_le_of_ne h2 hne)

private lemma mul_lt_mul_of_le_of_lt_gn {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {a b c d : Γ₀} (hab : a ≤ b) (hcd : c < d) (hb : 0 < b) : a * c < b * d := by
  rw [mul_comm a c, mul_comm b d]
  exact mul_lt_mul_of_lt_of_le_gn hcd hab hb

/-- Vanishing of `cauchyMul f g k` for `k < ν₁ + ν₂`. -/
private lemma cauchyMul_eq_zero_of_lt_gn {f g : ℕ → K} {ν₁ ν₂ k : ℕ}
    (hf : ∀ i < ν₁, f i = 0) (hg : ∀ j < ν₂, g j = 0) (hk : k < ν₁ + ν₂) :
    cauchyMul f g k = 0 := by
  unfold cauchyMul
  apply Finset.sum_eq_zero
  intro i hi
  have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  by_cases h1 : i < ν₁
  · rw [hf i h1, zero_mul]
  · have h2 : k - i < ν₂ := by omega
    rw [hg (k - i) h2, mul_zero]

/-- Exact value of `cauchyMul f g (ν₁ + ν₂)` when `f` vanishes below `ν₁` and `g` vanishes below `ν₂`. -/
lemma cauchyMul_leading {f g : ℕ → K} {ν₁ ν₂ : ℕ}
    (hf : ∀ i < ν₁, f i = 0) (hg : ∀ j < ν₂, g j = 0) :
    cauchyMul f g (ν₁ + ν₂) = f ν₁ * g ν₂ := by
  unfold cauchyMul
  rw [Finset.sum_eq_single ν₁]
  · rw [Nat.add_sub_cancel_left]
  · intro i hi hne
    have hi_le : i ≤ ν₁ + ν₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases h1 : i < ν₁
    · rw [hf i h1, zero_mul]
    · have h2 : ν₁ + ν₂ - i < ν₂ := by omega
      rw [hg (ν₁ + ν₂ - i) h2, mul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (by omega)))

/-- Forward Gauss's Lemma: the Cauchy product of two unit-leading series is unit-leading
at the sum of their orders. -/
theorem isUnitLeading_cauchyMul {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation K Γ₀} {f g : ℕ → K} {ν₁ ν₂ : ℕ}
    (hf : IsUnitLeading v f ν₁) (hg : IsUnitLeading v g ν₂) :
    IsUnitLeading v (cauchyMul f g) (ν₁ + ν₂) := by
  have hlead : cauchyMul f g (ν₁ + ν₂) = f ν₁ * g ν₂ := cauchyMul_leading hf.2.1 hg.2.1
  refine ⟨?_, fun k hk => cauchyMul_eq_zero_of_lt_gn hf.2.1 hg.2.1 hk, fun k => ?_⟩
  · rw [hlead]; exact mul_ne_zero hf.1 hg.1
  · rw [hlead, map_mul]
    unfold cauchyMul
    refine val_finset_sum_le_gn v _ _ _ fun i _ => ?_
    rw [map_mul]
    exact mul_le_mul' (hf.2.2 i) (hg.2.2 (k - i))

/-- Forward Gauss's Lemma for Cauchy powers: `cauchyPow f m` is unit-leading at `m * ν`. -/
theorem isUnitLeading_cauchyPow {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation K Γ₀} {f : ℕ → K} {ν : ℕ}
    (hf : IsUnitLeading v f ν) (m : ℕ) :
    IsUnitLeading v (cauchyPow f m) (m * ν) := by
  induction m with
  | zero =>
    simp only [Nat.zero_mul, cauchyPow]
    refine ⟨one_ne_zero, fun k hk => (Nat.not_lt_zero k hk).elim, fun k => ?_⟩
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk]
  | succ m ih =>
    have hmul : (m + 1) * ν = m * ν + ν := by ring
    rw [hmul, cauchyPow]
    exact isUnitLeading_cauchyMul ih hf

/-- Any nonzero valuation-bounded formal series over a discrete valuation
`v : Valuation K (WithZero (Multiplicative ℤ))` attains its maximum valuation at a unique
minimal index `a`. -/
theorem exists_min_maxVal
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {f : ℕ → K} (hne : ∃ k, f k ≠ 0)
    (hbd : ∃ B : WithZero (Multiplicative ℤ), ∀ k, v (f k) ≤ B) :
    ∃ a : ℕ, f a ≠ 0 ∧ (∀ k, v (f k) ≤ v (f a)) ∧ (∀ k < a, v (f k) < v (f a)) := by
  classical
  obtain ⟨k₀, hk₀⟩ := hne
  obtain ⟨B, hB⟩ := hbd
  have hv0_pos : 0 < v (f k₀) := zero_lt_iff.mpr ((v.ne_zero_iff).mpr hk₀)
  have hB_pos : 0 < B := lt_of_lt_of_le hv0_pos (hB k₀)
  set eB : ℤ := Multiplicative.toAdd (WithZero.unzero (ne_of_gt hB_pos))
  -- Show there exists a maximal valuation attained by `f`.
  have hex_max : ∃ M : WithZero (Multiplicative ℤ),
      (∃ k, v (f k) = M) ∧ (∀ k, v (f k) ≤ M) := by
    have hP : ∃ d : ℕ, ∃ k, ∃ hk : f k ≠ 0,
        (eB - Multiplicative.toAdd (WithZero.unzero ((v.ne_zero_iff).mpr hk))).toNat = d :=
      ⟨_, k₀, hk₀, rfl⟩
    let d_min := Nat.find hP
    obtain ⟨k_max, hk_max, hd_eq⟩ := Nat.find_spec hP
    refine ⟨v (f k_max), ⟨k_max, rfl⟩, fun k => ?_⟩
    by_cases hk : f k = 0
    · rw [hk, map_zero]; exact zero_le
    · have hle_B : v (f k) ≤ B := hB k
      have hle_B_max : v (f k_max) ≤ B := hB k_max
      set ek := Multiplicative.toAdd (WithZero.unzero ((v.ne_zero_iff).mpr hk))
      set em := Multiplicative.toAdd (WithZero.unzero ((v.ne_zero_iff).mpr hk_max))
      have hek_le : ek ≤ eB := by
        have h1 : (WithZero.coe (Multiplicative.ofAdd ek) : WithZero (Multiplicative ℤ)) ≤
            WithZero.coe (Multiplicative.ofAdd eB) := by
          simpa [ek, eB] using hle_B
        exact WithZero.coe_le_coe.mp h1
      have hem_le : em ≤ eB := by
        have h1 : (WithZero.coe (Multiplicative.ofAdd em) : WithZero (Multiplicative ℤ)) ≤
            WithZero.coe (Multiplicative.ofAdd eB) := by
          simpa [em, eB] using hle_B_max
        exact WithZero.coe_le_coe.mp h1
      have hd_le : d_min ≤ (eB - ek).toNat :=
        Nat.find_min' hP ⟨k, hk, rfl⟩
      have he_le : ek ≤ em := by omega
      have hcoe : (WithZero.coe (Multiplicative.ofAdd ek) : WithZero (Multiplicative ℤ)) ≤
          WithZero.coe (Multiplicative.ofAdd em) := WithZero.coe_le_coe.mpr he_le
      simpa [ek, em] using hcoe
  obtain ⟨M, hM_att, hM_ge⟩ := hex_max
  let a := Nat.find hM_att
  have ha_eq : v (f a) = M := Nat.find_spec hM_att
  have ha_ne : f a ≠ 0 := by
    intro h0
    have hM0 : M = 0 := by rw [← ha_eq, h0, map_zero]
    have hle0 : v (f k₀) ≤ 0 := hM0 ▸ hM_ge k₀
    exact not_lt_of_ge hle0 hv0_pos
  refine ⟨a, ha_ne, fun k => ha_eq.symm ▸ hM_ge k, fun k hk => ?_⟩
  have hle : v (f k) ≤ M := hM_ge k
  have hne_M : v (f k) ≠ M := Nat.find_min hM_att hk
  rw [ha_eq]
  exact lt_of_le_of_ne hle hne_M

/-- **Converse of Gauss's Lemma for Unit-Leading Power Series** (all discrete valuations,
including wild primes): if `cauchyMul f g` is unit-leading at `ν` and both `f` and `g` have
bounded valuations, then there exist `ν_f, ν_g` with `ν_f + ν_g = ν` such that
`IsUnitLeading v f ν_f` and `IsUnitLeading v g ν_g`. -/
theorem isUnitLeading_of_cauchyMul
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {f g : ℕ → K} {ν : ℕ}
    (hprod : IsUnitLeading v (cauchyMul f g) ν)
    (hf_bd : ∃ Bf : WithZero (Multiplicative ℤ), ∀ k, v (f k) ≤ Bf)
    (hg_bd : ∃ Bg : WithZero (Multiplicative ℤ), ∀ k, v (g k) ≤ Bg) :
    ∃ ν_f ν_g : ℕ, ν_f + ν_g = ν ∧ IsUnitLeading v f ν_f ∧ IsUnitLeading v g ν_g := by
  classical
  -- Both `f` and `g` are nonzero because `cauchyMul f g ν ≠ 0`.
  have hf_ne : ∃ k, f k ≠ 0 := by
    by_contra hall; push Not at hall
    apply hprod.1
    unfold cauchyMul
    exact Finset.sum_eq_zero fun i _ => by rw [hall i, zero_mul]
  have hg_ne : ∃ k, g k ≠ 0 := by
    by_contra hall; push Not at hall
    apply hprod.1
    unfold cauchyMul
    exact Finset.sum_eq_zero fun i _ => by rw [hall (ν - i), mul_zero]
  let ν_f := Nat.find hf_ne
  let ν_g := Nat.find hg_ne
  have hf_min : f ν_f ≠ 0 := Nat.find_spec hf_ne
  have hf_lt : ∀ k < ν_f, f k = 0 := fun k hk => by
    have := Nat.find_min hf_ne hk; push Not at this; exact this
  have hg_min : g ν_g ≠ 0 := Nat.find_spec hg_ne
  have hg_lt : ∀ k < ν_g, g k = 0 := fun k hk => by
    have := Nat.find_min hg_ne hk; push Not at this; exact this
  -- Exact order of `cauchyMul f g` is `ν_f + ν_g`, hence `ν_f + ν_g = ν`.
  have hlead : cauchyMul f g (ν_f + ν_g) = f ν_f * g ν_g := cauchyMul_leading hf_lt hg_lt
  have hν_eq : ν_f + ν_g = ν := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h0 := hprod.2.1 (ν_f + ν_g) hlt
      rw [hlead] at h0
      exact mul_ne_zero hf_min hg_min h0
    · exact hprod.1 (cauchyMul_eq_zero_of_lt_gn hf_lt hg_lt hgt)
  -- Obtain the minimal indices `a_f, a_g` where `f` and `g` achieve their maximum valuations.
  obtain ⟨a_f, haf_ne, haf_max, haf_lt⟩ := exists_min_maxVal v hf_ne hf_bd
  obtain ⟨a_g, hag_ne, hag_max, hag_lt⟩ := exists_min_maxVal v hg_ne hg_bd
  -- Show `v (cauchyMul f g (a_f + a_g)) = v (f a_f) * v (g a_g)`.
  have haf_pos : (0 : WithZero (Multiplicative ℤ)) < v (f a_f) :=
    zero_lt_iff.mpr ((v.ne_zero_iff).mpr haf_ne)
  have hag_pos : (0 : WithZero (Multiplicative ℤ)) < v (g a_g) :=
    zero_lt_iff.mpr ((v.ne_zero_iff).mpr hag_ne)
  have hmax_pos : (0 : WithZero (Multiplicative ℤ)) < v (f a_f) * v (g a_g) :=
    mul_pos haf_pos hag_pos
  have hdiag : cauchyMul f g (a_f + a_g) =
      f a_f * g a_g +
        ∑ i ∈ (Finset.range (a_f + a_g + 1)).erase a_f, f i * g (a_f + a_g - i) := by
    unfold cauchyMul
    have hmem : a_f ∈ Finset.range (a_f + a_g + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hmem, Nat.add_sub_cancel_left]
  have hrest_lt : v (∑ i ∈ (Finset.range (a_f + a_g + 1)).erase a_f, f i * g (a_f + a_g - i)) <
      v (f a_f) * v (g a_g) := by
    refine val_finset_sum_lt_gn v _ _ hmax_pos fun i hi => ?_
    have hne : i ≠ a_f := (Finset.mem_erase.mp hi).1
    have hi_le : i ≤ a_f + a_g := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hi).2)
    rw [map_mul]
    by_cases h1 : i < a_f
    · exact mul_lt_mul_of_lt_of_le_gn (haf_lt i h1) (hag_max (a_f + a_g - i)) hag_pos
    · have h2 : a_f + a_g - i < a_g := by omega
      exact mul_lt_mul_of_le_of_lt_gn (haf_max i) (hag_lt (a_f + a_g - i) h2) haf_pos
  have hval_diag : v (cauchyMul f g (a_f + a_g)) = v (f a_f) * v (g a_g) := by
    rw [hdiag, Valuation.map_add_eq_of_lt_left v (by rwa [map_mul]), map_mul]
  -- Compare `v (f a_f) * v (g a_g)` with `v (f ν_f) * v (g ν_g)`.
  have hle_prod : v (f a_f) * v (g a_g) ≤ v (f ν_f) * v (g ν_g) := by
    calc v (f a_f) * v (g a_g)
        = v (cauchyMul f g (a_f + a_g)) := hval_diag.symm
      _ ≤ v (cauchyMul f g ν) := hprod.2.2 (a_f + a_g)
      _ = v (cauchyMul f g (ν_f + ν_g)) := by rw [hν_eq]
      _ = v (f ν_f) * v (g ν_g) := by rw [hlead, map_mul]
  have hf_eq : v (f ν_f) = v (f a_f) := by
    apply le_antisymm (haf_max ν_f)
    by_contra hlt
    push Not at hlt
    have hstrict : v (f ν_f) * v (g ν_g) < v (f a_f) * v (g a_g) :=
      mul_lt_mul_of_lt_of_le_gn hlt (hag_max ν_g) hag_pos
    exact not_lt_of_ge hle_prod hstrict
  have hg_eq : v (g ν_g) = v (g a_g) := by
    apply le_antisymm (hag_max ν_g)
    by_contra hlt
    push Not at hlt
    have hstrict : v (f ν_f) * v (g ν_g) < v (f a_f) * v (g a_g) :=
      mul_lt_mul_of_le_of_lt_gn (haf_max ν_f) hlt haf_pos
    exact not_lt_of_ge hle_prod hstrict
  refine ⟨ν_f, ν_g, hν_eq,
    ⟨hf_min, hf_lt, fun k => hf_eq.symm ▸ haf_max k⟩,
    ⟨hg_min, hg_lt, fun k => hg_eq.symm ▸ hag_max k⟩⟩

/-- Boundedness of `cauchyMul f g` when `f` and `g` are bounded. -/
lemma bounded_cauchyMul {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {f g : ℕ → K}
    (hf : ∃ Bf, ∀ k, v (f k) ≤ Bf) (hg : ∃ Bg, ∀ k, v (g k) ≤ Bg) :
    ∃ B, ∀ k, v (cauchyMul f g k) ≤ B := by
  obtain ⟨Bf, hBf⟩ := hf
  obtain ⟨Bg, hBg⟩ := hg
  refine ⟨Bf * Bg, fun k => ?_⟩
  unfold cauchyMul
  refine val_finset_sum_le_gn v _ _ _ fun i _ => ?_
  rw [map_mul]
  exact mul_le_mul' (hBf i) (hBg (k - i))

/-- Boundedness of `cauchyPow f m` when `f` is bounded. -/
lemma bounded_cauchyPow {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {f : ℕ → K} (hf : ∃ B, ∀ k, v (f k) ≤ B) (m : ℕ) :
    ∃ Bm, ∀ k, v (cauchyPow f m k) ≤ Bm := by
  induction m with
  | zero =>
    refine ⟨1, fun k => ?_⟩
    simp only [cauchyPow]
    split_ifs <;> simp
  | succ m ih =>
    rw [cauchyPow]
    exact bounded_cauchyMul v ih hf

/-- Converse of Gauss's Lemma for Cauchy powers: if `cauchyPow f m` (`m ≥ 1`) is unit-leading
at `ν'` and `f` has bounded valuations, then `m ∣ ν'` and `IsUnitLeading v f (ν' / m)`. -/
theorem isUnitLeading_of_cauchyPow
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {f : ℕ → K} {m ν' : ℕ} (hm : 1 ≤ m)
    (hpow : IsUnitLeading v (cauchyPow f m) ν')
    (hf_bd : ∃ B : WithZero (Multiplicative ℤ), ∀ k, v (f k) ≤ B) :
    m ∣ ν' ∧ IsUnitLeading v f (ν' / m) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [cauchyPow] at hpow
  obtain ⟨ν₁, ν_f, _, _, hf_ul⟩ :=
    isUnitLeading_of_cauchyMul v hpow (bounded_cauchyPow v hf_bd m') hf_bd
  have hpow' : IsUnitLeading v (cauchyPow f (m' + 1)) ((m' + 1) * ν_f) :=
    isUnitLeading_cauchyPow hf_ul (m' + 1)
  have hν_eq : ν' = (m' + 1) * ν_f := isUnitLeading_unique hpow hpow'
  refine ⟨⟨ν_f, hν_eq⟩, ?_⟩
  rwa [hν_eq, Nat.mul_div_cancel_left ν_f (Nat.succ_pos m')]

/-- Iterated Cauchy product of a finite list of formal power series. -/
def cauchyProdList : List (ℕ → K) → ℕ → K
  | [] => fun k => if k = 0 then 1 else 0
  | f :: fs => cauchyMul f (cauchyProdList fs)

/-- Boundedness of `cauchyProdList fs` when every member of `fs` is valuation-bounded. -/
lemma bounded_cauchyProdList {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (fs : List (ℕ → K))
    (hbd : ∀ f ∈ fs, ∃ B, ∀ k, v (f k) ≤ B) :
    ∃ B, ∀ k, v (cauchyProdList fs k) ≤ B := by
  induction fs with
  | nil =>
    refine ⟨1, fun k => ?_⟩
    simp only [cauchyProdList]
    split_ifs <;> simp
  | cons f fs ih =>
    rw [cauchyProdList]
    exact bounded_cauchyMul v (hbd f (by simp)) (ih fun g hg => hbd g (by simp [hg]))

/-- **List Gauss's Lemma**: if a finite Cauchy product of valuation-bounded formal power series
is unit-leading, then every factor in the list is unit-leading. -/
theorem isUnitLeading_of_cauchyProdList
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    (fs : List (ℕ → K)) {ν : ℕ}
    (hprod : IsUnitLeading v (cauchyProdList fs) ν)
    (hbd : ∀ f ∈ fs, ∃ B : WithZero (Multiplicative ℤ), ∀ k, v (f k) ≤ B) :
    ∀ f ∈ fs, ∃ ν_f, IsUnitLeading v f ν_f := by
  induction fs generalizing ν with
  | nil => intro f hf; simp at hf
  | cons g gs ih =>
    rw [cauchyProdList] at hprod
    have hgs_bd : ∀ f ∈ gs, ∃ B : WithZero (Multiplicative ℤ), ∀ k, v (f k) ≤ B :=
      fun f hf => hbd f (by simp [hf])
    obtain ⟨ν_g, ν_gs, _, hg_ul, hgs_ul⟩ :=
      isUnitLeading_of_cauchyMul v hprod (hbd g (by simp)) (bounded_cauchyProdList v gs hgs_bd)
    intro f hf
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hmem
    · exact ⟨ν_g, hg_ul⟩
    · exact ih hgs_ul hgs_bd f hmem

end UnitLeadingBasics

/-! ### 2. Split-Root Clean-Newton-Slope Obstruction for Tame Depressed Series -/

section SplitRootCleanSlope

variable {K : Type*} [Field K]

/-- **Tame Depressed Split-Root Clean Minimal-Order Theorem**:
suppose `y : Fin d → ℕ → K` (`1 ≤ d`) are `v`-integral formal power series with `v (d : K) = 1`,
depressed (`∀ k, ∑ i, y i k = 0`), non-trivial mod `𝔪_v` (`∃ i k, v (y i k) = 1`), and such that
every pairwise difference `y i - y j` (`i ≠ j`) is unit-leading.
If `α : ℕ` is the minimal `T`-order of `y` (`∀ i, ∀ k < α, y i k = 0` and `∃ i, y i α ≠ 0`),
then at least one `y i α` must be a `v`-unit (`∃ i, v (y i α) = 1`).

In particular, there can be no nonzero sub-face `𝔪_v`-coefficients strictly below the minimal
unit Newton slope. -/
theorem tame_depressed_split_roots_minOrder_unit
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {d α : ℕ} (y : Fin d → ℕ → K)
    (_hd : 1 ≤ d) (hvd : v (d : K) = 1)
    (hy_int : ∀ i k, v (y i k) ≤ 1)
    (hdep : ∀ k, ∑ i : Fin d, y i k = 0)
    (hnontriv : ∃ i k, v (y i k) = 1)
    (hdiff_ul : ∀ i j : Fin d, i ≠ j → ∃ ν, IsUnitLeading v (fun k => y i k - y j k) ν)
    (hvan : ∀ i : Fin d, ∀ k < α, y i k = 0)
    (hα_ne : ∃ i : Fin d, y i α ≠ 0) :
    ∃ i : Fin d, v (y i α) = 1 := by
  by_contra hall
  push Not at hall
  have hlt_all : ∀ i : Fin d, v (y i α) < 1 :=
    fun i => lt_of_le_of_ne (hy_int i α) (hall i)
  -- Step 1: Not all `y i α` can be equal (otherwise `d * y i₀ α = ∑ i, y i α = 0`,
  -- contradicting `y i₀ α ≠ 0` and `v d = 1`).
  obtain ⟨i₀, hi₀⟩ := hα_ne
  have hex_neq : ∃ j₀ : Fin d, y i₀ α ≠ y j₀ α := by
    by_contra heq
    push Not at heq
    have hsum : (d : K) * y i₀ α = 0 := by
      calc (d : K) * y i₀ α
          = ∑ _ : Fin d, y i₀ α := by simp
        _ = ∑ j : Fin d, y j α := Finset.sum_congr rfl fun j _ => heq j
        _ = 0 := hdep α
    have hd_ne : (d : K) ≠ 0 := by
      intro h0; rw [h0, map_zero] at hvd; exact zero_ne_one hvd
    exact (mul_ne_zero hd_ne hi₀) hsum
  obtain ⟨j₀, hij₀⟩ := hex_neq
  -- Step 2: Any pair `(i, j)` with `y i α ≠ y j α` has `v (y i k - y j k) < 1` for all `k`.
  have hpair_lt : ∀ i j : Fin d, y i α ≠ y j α → ∀ k, v (y i k - y j k) < 1 := by
    intro i j hne_α k
    have hne_idx : i ≠ j := fun h => hne_α (h ▸ rfl)
    obtain ⟨ν, hν⟩ := hdiff_ul i j hne_idx
    have hν_eq : ν = α := by
      by_contra hne_να
      rcases Nat.lt_or_gt_of_ne hne_να with hlt | hgt
      · have h0 : y i ν - y j ν = 0 := by rw [hvan i ν hlt, hvan j ν hlt, sub_self]
        exact hν.1 h0
      · exact (sub_ne_zero.mpr hne_α) (hν.2.1 α hgt)
    rw [hν_eq] at hν
    calc v (y i k - y j k)
        ≤ v (y i α - y j α) := hν.2.2 k
      _ ≤ max (v (y i α)) (v (y j α)) := v.map_sub _ _
      _ < 1 := max_lt (hlt_all i) (hlt_all j)
  -- Step 3: By the complete-multipartite triangle inequality (via `i₀` or `j₀`),
  -- every pair `(i, j)` satisfies `v (y i k - y j k) < 1` for all `k`.
  have hall_diff_lt : ∀ i j : Fin d, ∀ k, v (y i k - y j k) < 1 := by
    intro i j k
    by_cases hij : y i α ≠ y j α
    · exact hpair_lt i j hij k
    · push Not at hij
      by_cases hi : y i α ≠ y i₀ α
      · have hj : y j α ≠ y i₀ α := hij ▸ hi
        have hsplit : y i k - y j k = (y i k - y i₀ k) - (y j k - y i₀ k) := by ring
        rw [hsplit]
        exact lt_of_le_of_lt (v.map_sub _ _) (max_lt (hpair_lt i i₀ hi k) (hpair_lt j i₀ hj k))
      · push Not at hi
        have hi' : y i α ≠ y j₀ α := hi.symm ▸ hij₀
        have hj' : y j α ≠ y j₀ α := hij ▸ hi'
        have hsplit : y i k - y j k = (y i k - y j₀ k) - (y j k - y j₀ k) := by ring
        rw [hsplit]
        exact lt_of_le_of_lt (v.map_sub _ _) (max_lt (hpair_lt i j₀ hi' k) (hpair_lt j j₀ hj' k))
  -- Step 4: Since `d * y i k = ∑ j, (y i k - y j k)` and `v d = 1`, we get `v (y i k) < 1`
  -- for all `i, k`, contradicting `hnontriv`.
  obtain ⟨i_u, k_u, hunit⟩ := hnontriv
  have hid : (d : K) * y i_u k_u = ∑ j : Fin d, (y i_u k_u - y j k_u) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hdep k_u, sub_zero]
  have hlt1 : v ((d : K) * y i_u k_u) < 1 := by
    rw [hid]
    exact val_finset_sum_lt_gn v Finset.univ _ zero_lt_one fun j _ => hall_diff_lt i_u j k_u
  rw [map_mul, hvd, one_mul, hunit] at hlt1
  exact lt_irrefl 1 hlt1

/-- **Constant-Term Vanishing Corollary for Tame Depressed Split Roots**:
under the hypotheses of `tame_depressed_split_roots_minOrder_unit`, if every root lies in the
single residue cluster at `0` (`∀ i, v (y i 0) < 1`), then all constant terms vanish identically:
`∀ i, y i 0 = 0`. -/
theorem tame_depressed_split_roots_vanish_const
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {d : ℕ} (y : Fin d → ℕ → K)
    (_hd : 1 ≤ d) (hvd : v (d : K) = 1)
    (hy_int : ∀ i k, v (y i k) ≤ 1)
    (hdep : ∀ k, ∑ i : Fin d, y i k = 0)
    (hcluster : ∀ i : Fin d, v (y i 0) < 1)
    (hnontriv : ∃ i k, v (y i k) = 1)
    (hdiff_ul : ∀ i j : Fin d, i ≠ j → ∃ ν, IsUnitLeading v (fun k => y i k - y j k) ν) :
    ∀ i : Fin d, y i 0 = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨i, hi_u⟩ := tame_depressed_split_roots_minOrder_unit v y _hd hvd hy_int hdep hnontriv
    hdiff_ul (fun _ k hk => (Nat.not_lt_zero k hk).elim) hne
  exact ne_of_lt (hcluster i) hi_u

end SplitRootCleanSlope

end Smale5
