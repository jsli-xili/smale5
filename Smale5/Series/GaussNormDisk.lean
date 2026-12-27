/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.ShiftY

/-! # Weighted Gauss norms

The product formula for weighted norms gives Newton polygon additivity and the maximum
principle on an open disk.
-/

open scoped BigOperators

namespace Smale5

/-! ### 1. Embedding `WithZero (Multiplicative ℤ) →*₀ WithZero (Multiplicative ℚ)` -/

section ValToRat

/-- Strictly monotone `MonoidWithZeroHom` embedding `WithZero (Multiplicative ℤ)` into
`WithZero (Multiplicative ℚ)`. -/
def valToRat : WithZero (Multiplicative ℤ) →*₀ WithZero (Multiplicative ℚ) :=
  WithZero.map' (Int.castAddHom ℚ).toMultiplicative

@[simp]
lemma valToRat_coe (z : ℤ) :
    valToRat (WithZero.coe (Multiplicative.ofAdd z)) =
      WithZero.coe (Multiplicative.ofAdd (z : ℚ)) := rfl

lemma valToRat_le_iff (a b : WithZero (Multiplicative ℤ)) :
    valToRat a ≤ valToRat b ↔ a ≤ b := by
  cases a with
  | zero => simp
  | coe x =>
    cases b with
    | zero => simp
    | coe y =>
      simp only [valToRat, WithZero.map'_coe, WithZero.coe_le_coe]
      exact Int.cast_le (R := ℚ)

lemma valToRat_lt_iff (a b : WithZero (Multiplicative ℤ)) :
    valToRat a < valToRat b ↔ a < b := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, valToRat_le_iff, valToRat_le_iff]

lemma valToRat_le_one_iff (a : WithZero (Multiplicative ℤ)) :
    valToRat a ≤ 1 ↔ a ≤ 1 := by
  rw [← map_one valToRat, valToRat_le_iff]

lemma valToRat_lt_one_iff (a : WithZero (Multiplicative ℤ)) :
    valToRat a < 1 ↔ a < 1 := by
  rw [← map_one valToRat, valToRat_lt_iff]

lemma valToRat_pos_iff (a : WithZero (Multiplicative ℤ)) :
    0 < valToRat a ↔ 0 < a := by
  rw [← map_zero valToRat, valToRat_lt_iff]

lemma valToRat_max (a b : WithZero (Multiplicative ℤ)) :
    valToRat (max a b) = max (valToRat a) (valToRat b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right ((valToRat_le_iff a b).mpr h)]
  · rw [max_eq_left h, max_eq_left ((valToRat_le_iff b a).mpr h)]

/-- The `WithZero (Multiplicative ℚ)`-valued valuation induced from a discrete valuation `v`. -/
def valRat {K : Type*} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ))) :
    Valuation K (WithZero (Multiplicative ℚ)) where
  toFun x := valToRat (v x)
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by simp
  map_add_le_max' x y := by
    rw [← valToRat_max]
    exact (valToRat_le_iff _ _).mpr (v.map_add x y)

@[simp]
lemma valRat_apply {K : Type*} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ))) (x : K) :
    valRat v x = valToRat (v x) := rfl

end ValToRat

/-! ### 2. Weighted Disk Boundedness and Finite Attainment of Disk Gauss Norm -/

section DiskGaussNorm

variable {K : Type*} [Field K]

/-- A formal power series `f : ℕ → K` is bounded on the circle of radius `ρ` if
`valToRat (v (f k)) * ρ ^ k` has a uniform upper bound `B`. -/
def IsDiskBounded (v : Valuation K (WithZero (Multiplicative ℤ)))
    (ρ : WithZero (Multiplicative ℚ)) (f : ℕ → K) : Prop :=
  ∃ B : WithZero (Multiplicative ℚ), ∀ k : ℕ, valToRat (v (f k)) * ρ ^ k ≤ B

/-- Exact disk Gauss-norm attainment predicate: `M > 0` is the maximum of
`valToRat (v (f k)) * ρ ^ k`, attained at `k_min ≤ k_max` and strictly smaller for
`k < k_min` and `k > k_max`. -/
def IsDiskGaussMax (v : Valuation K (WithZero (Multiplicative ℤ)))
    (ρ : WithZero (Multiplicative ℚ)) (f : ℕ → K)
    (M : WithZero (Multiplicative ℚ)) (k_min k_max : ℕ) : Prop :=
  0 < M ∧ k_min ≤ k_max ∧
  (∀ k : ℕ, valToRat (v (f k)) * ρ ^ k ≤ M) ∧
  valToRat (v (f k_min)) * ρ ^ k_min = M ∧
  valToRat (v (f k_max)) * ρ ^ k_max = M ∧
  (∀ k < k_min, valToRat (v (f k)) * ρ ^ k < M) ∧
  (∀ k, k_max < k → valToRat (v (f k)) * ρ ^ k < M)

/-- Uniqueness of `(M, k_min, k_max)` in `IsDiskGaussMax`. -/
theorem isDiskGaussMax_unique
    {v : Valuation K (WithZero (Multiplicative ℤ))}
    {ρ : WithZero (Multiplicative ℚ)} {f : ℕ → K}
    {M₁ M₂ : WithZero (Multiplicative ℚ)} {a₁ b₁ a₂ b₂ : ℕ}
    (h₁ : IsDiskGaussMax v ρ f M₁ a₁ b₁)
    (h₂ : IsDiskGaussMax v ρ f M₂ a₂ b₂) :
    M₁ = M₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  have hM : M₁ = M₂ := le_antisymm
    (h₁.2.2.2.1 ▸ h₂.2.2.1 a₁) (h₂.2.2.2.1 ▸ h₁.2.2.1 a₂)
  subst hM
  have ha : a₁ = a₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (h₂.2.2.2.2.2.1 a₁ hlt) h₁.2.2.2.1
    · exact ne_of_lt (h₁.2.2.2.2.2.1 a₂ hgt) h₂.2.2.2.1
  have hb : b₁ = b₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (h₁.2.2.2.2.2.2 b₂ hlt) h₂.2.2.2.2.1
    · exact ne_of_lt (h₂.2.2.2.2.2.2 b₁ hgt) h₁.2.2.2.2.1
  exact ⟨rfl, ha, hb⟩

/-- Helper: in `WithZero (Multiplicative ℚ)`, if `0 < q < 1` and `0 < ε`, then `B * q ^ k < ε`
for all sufficiently large `k`. -/
private lemma exists_mul_pow_lt_of_lt_one {q B ε : WithZero (Multiplicative ℚ)}
    (hq_pos : 0 < q) (hq_lt : q < 1) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N, B * q ^ k < ε := by
  cases B with
  | zero =>
    exact ⟨0, fun k _ => by simpa using hε⟩
  | coe b =>
    cases q with
    | zero => exact False.elim (lt_irrefl 0 hq_pos)
    | coe qm =>
      cases ε with
      | zero => exact False.elim (lt_irrefl 0 hε)
      | coe em =>
        set bq : ℚ := Multiplicative.toAdd b
        set qq : ℚ := Multiplicative.toAdd qm
        set eq : ℚ := Multiplicative.toAdd em
        have hqq_neg : qq < 0 := by
          have : qm < 1 := WithZero.coe_lt_coe.mp hq_lt
          exact this
        have hr_pos : 0 < -qq := neg_pos.mpr hqq_neg
        obtain ⟨N, hN⟩ := exists_nat_gt ((bq - eq) / (-qq))
        refine ⟨N, fun k hk => ?_⟩
        have hk_gt : (bq - eq) / (-qq) < (k : ℚ) :=
          lt_of_lt_of_le hN (Nat.cast_le.mpr hk)
        have hmul : bq - eq < (k : ℚ) * (-qq) := (div_lt_iff₀ hr_pos).mp hk_gt
        have hineq : bq + (k : ℚ) * qq < eq := by linarith
        have hpow : (WithZero.coe qm : WithZero (Multiplicative ℚ)) ^ k =
            WithZero.coe (Multiplicative.ofAdd ((k : ℚ) * qq)) := by
          rw [← WithZero.coe_pow]
          congr 1
        rw [hpow, ← WithZero.coe_mul, WithZero.coe_lt_coe]
        exact hineq

/-- Local helper: strict product inequality `a * b < c * d` when `a < c`, `b ≤ d`, `0 < d`. -/
private lemma mul_lt_mul_of_lt_of_le_gd {a b c d : WithZero (Multiplicative ℚ)}
    (hac : a < c) (hbd : b ≤ d) (hd : 0 < d) : a * b < c * d := by
  calc a * b ≤ a * d := mul_le_mul_of_nonneg_left hbd zero_le
    _ < c * d := (mul_lt_mul_iff_left₀ hd).mpr hac

/-- Local helper: strict product inequality `a * b < c * d` when `a ≤ c`, `b < d`, `0 < c`. -/
private lemma mul_lt_mul_of_le_of_lt_gd {a b c d : WithZero (Multiplicative ℚ)}
    (hac : a ≤ c) (hbd : b < d) (hc : 0 < c) : a * b < c * d := by
  calc a * b ≤ c * b := mul_le_mul_of_nonneg_right hac zero_le
    _ < c * d := (mul_lt_mul_iff_right₀ hc).mpr hbd

/-- **Finite Attainment of Weighted Disk Gauss Norm**: for any nonzero formal power series `f`
that is bounded on a strictly larger disk `ρ' > ρ > 0`, `valToRat (v (f k)) * ρ ^ k` attains
its global maximum `M > 0` at a minimal index `k_min` and a maximal index `k_max`. -/
theorem exists_isDiskGaussMax (v : Valuation K (WithZero (Multiplicative ℤ)))
    {ρ ρ' : WithZero (Multiplicative ℚ)} {f : ℕ → K}
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < ρ')
    (hbdd : IsDiskBounded v ρ' f)
    (hne : ∃ k₀ : ℕ, f k₀ ≠ 0) :
    ∃ (M : WithZero (Multiplicative ℚ)) (k_min k_max : ℕ),
      IsDiskGaussMax v ρ f M k_min k_max := by
  classical
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨k₀, hk₀⟩ := hne
  have hρ'_pos : 0 < ρ' := lt_trans hρ_pos hρ_lt
  have hρ'_ne : ρ' ≠ 0 := ne_of_gt hρ'_pos
  set q : WithZero (Multiplicative ℚ) := ρ * ρ'⁻¹
  have hq_pos : 0 < q := mul_pos hρ_pos (inv_pos.mpr hρ'_pos)
  have hq_lt : q < 1 := by
    calc ρ * ρ'⁻¹ < ρ' * ρ'⁻¹ := (mul_lt_mul_iff_left₀ (inv_pos.mpr hρ'_pos)).mpr hρ_lt
      _ = 1 := mul_inv_cancel₀ hρ'_ne
  set ε : WithZero (Multiplicative ℚ) := valToRat (v (f k₀)) * ρ ^ k₀
  have hε_pos : 0 < ε :=
    mul_pos ((valToRat_pos_iff _).mpr (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hk₀)))
      (pow_pos hρ_pos k₀)
  obtain ⟨N₀, hN₀⟩ := exists_mul_pow_lt_of_lt_one (B := B) hq_pos hq_lt hε_pos
  set N : ℕ := max N₀ (k₀ + 1)
  have htail : ∀ k ≥ N, valToRat (v (f k)) * ρ ^ k < ε := by
    intro k hk
    have hρ_eq : ρ = ρ' * q := by
      simp only [q]
      rw [mul_left_comm, mul_inv_cancel₀ hρ'_ne, mul_one]
    calc valToRat (v (f k)) * ρ ^ k
        = (valToRat (v (f k)) * ρ' ^ k) * q ^ k := by rw [hρ_eq, mul_pow, mul_assoc]
      _ ≤ B * q ^ k := mul_le_mul_of_nonneg_right (hB k) zero_le
      _ < ε := hN₀ k (le_trans (le_max_left _ _) hk)
  let g : ℕ → WithZero (Multiplicative ℚ) := fun k => valToRat (v (f k)) * ρ ^ k
  set M : WithZero (Multiplicative ℚ) := (Finset.range N).sup g
  have hk₀_mem : k₀ ∈ Finset.range N :=
    Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self k₀) (le_max_right _ _))
  have hε_le_M : ε ≤ M := Finset.le_sup (f := g) hk₀_mem
  have hM_pos : 0 < M := lt_of_lt_of_le hε_pos hε_le_M
  have hle_M : ∀ k, g k ≤ M := by
    intro k
    by_cases hk : k < N
    · exact Finset.le_sup (f := g) (Finset.mem_range.mpr hk)
    · exact le_of_lt (lt_of_lt_of_le (htail k (by omega)) hε_le_M)
  have hne_range : (Finset.range N).Nonempty := ⟨k₀, hk₀_mem⟩
  obtain ⟨k_att, hk_att_mem, hk_att_eq⟩ := Finset.exists_mem_eq_sup (Finset.range N) hne_range g
  let S : Finset ℕ := (Finset.range N).filter (fun k => g k = M)
  have hS_ne : S.Nonempty := ⟨k_att, Finset.mem_filter.mpr ⟨hk_att_mem, hk_att_eq.symm⟩⟩
  let k_min : ℕ := S.min' hS_ne
  let k_max : ℕ := S.max' hS_ne
  have hk_min_mem : k_min ∈ S := Finset.min'_mem S hS_ne
  have hk_max_mem : k_max ∈ S := Finset.max'_mem S hS_ne
  refine ⟨M, k_min, k_max, hM_pos, Finset.min'_le S k_max hk_max_mem, hle_M,
    (Finset.mem_filter.mp hk_min_mem).2, (Finset.mem_filter.mp hk_max_mem).2, ?_, ?_⟩
  · intro k hk
    refine lt_of_le_of_ne (hle_M k) fun heq => ?_
    have hkN : k < N := lt_trans hk (Finset.mem_range.mp (Finset.mem_filter.mp hk_min_mem).1)
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkN, heq⟩
    exact absurd (Finset.min'_le S k hkS) (not_le_of_gt hk)
  · intro k hk
    by_cases hkN : k < N
    · refine lt_of_le_of_ne (hle_M k) fun heq => ?_
      have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkN, heq⟩
      exact absurd (Finset.le_max' S k hkS) (not_le_of_gt hk)
    · exact lt_of_lt_of_le (htail k (by omega)) hε_le_M

end DiskGaussNorm

/-! ### 3. Weighted Disk Gauss's Lemma and Newton Polygon Additivity -/

section DiskGaussMul

variable {K : Type*} [Field K]

/-- Local helper: valuation of a `Finset.sum` under `valRat v` is bounded by `B`. -/
private lemma valRat_finset_sum_le (v : Valuation K (WithZero (Multiplicative ℤ)))
    {ι : Type*} (s : Finset ι) (f : ι → K) (B : WithZero (Multiplicative ℚ))
    (hf : ∀ i ∈ s, valToRat (v (f i)) ≤ B) :
    valToRat (v (∑ i ∈ s, f i)) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans ((valRat v).map_add _ _) (max_le (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Local helper: strict upper bound on a `Finset.sum` under `valRat v` when `0 < B`. -/
private lemma valRat_finset_sum_lt (v : Valuation K (WithZero (Multiplicative ℤ)))
    {ι : Type*} (s : Finset ι) (f : ι → K) {B : WithZero (Multiplicative ℚ)} (hB : 0 < B)
    (hf : ∀ i ∈ s, valToRat (v (f i)) < B) :
    valToRat (v (∑ i ∈ s, f i)) < B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt ((valRat v).map_add _ _) (max_lt (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Local helper: ultrametric strict dominance for `valRat v`. -/
private lemma valRat_add_eq_left_of_lt (v : Valuation K (WithZero (Multiplicative ℤ)))
    {a b : K} (hlt : valToRat (v b) < valToRat (v a)) :
    valToRat (v (a + b)) = valToRat (v a) := by
  have hlt' : v b < v a := (valToRat_lt_iff _ _).mp hlt
  have heq : v (a + b) = v a := by
    apply le_antisymm
    · exact le_trans (v.map_add a b) (max_le le_rfl (le_of_lt hlt'))
    · by_contra hlt2
      push Not at hlt2
      have h1 : v a = v ((a + b) + (-b)) := by rw [add_neg_cancel_right]
      have h2 : v ((a + b) + (-b)) ≤ max (v (a + b)) (v (-b)) := v.map_add _ _
      rw [v.map_neg] at h2
      have h3 : max (v (a + b)) (v b) < v a := max_lt hlt2 hlt'
      exact lt_irrefl (v a) (lt_of_le_of_lt (h1 ▸ h2) h3)
  rw [heq]

/-- Helper: split `valToRat (v (f i * g (k - i))) * ρ ^ k` into factors for `i ≤ k`. -/
private lemma valRat_mul_pow_split (v : Valuation K (WithZero (Multiplicative ℤ)))
    (ρ : WithZero (Multiplicative ℚ)) (f g : ℕ → K) {k i : ℕ} (hik : i ≤ k) :
    valToRat (v (f i * g (k - i))) * ρ ^ k =
      (valToRat (v (f i)) * ρ ^ i) * (valToRat (v (g (k - i))) * ρ ^ (k - i)) := by
  have hρk : ρ ^ k = ρ ^ i * ρ ^ (k - i) := by rw [← pow_add, Nat.add_sub_cancel' hik]
  rw [map_mul, map_mul, hρk, mul_mul_mul_comm]

/-- **Weighted Disk Gauss's Lemma & Newton Polygon Additivity**:
for any `0 < ρ`, if `f` has disk Gauss max `(Mf, af, bf)` and `g` has disk Gauss max
`(Mg, ag, bg)`, then `cauchyMul f g` has disk Gauss max `(Mf * Mg, af + ag, bf + bg)`. -/
theorem isDiskGaussMax_cauchyMul (v : Valuation K (WithZero (Multiplicative ℤ)))
    {ρ : WithZero (Multiplicative ℚ)} {f g : ℕ → K}
    {Mf Mg : WithZero (Multiplicative ℚ)} {af bf ag bg : ℕ}
    (hρ_pos : 0 < ρ)
    (hf : IsDiskGaussMax v ρ f Mf af bf)
    (hg : IsDiskGaussMax v ρ g Mg ag bg) :
    IsDiskGaussMax v ρ (cauchyMul f g) (Mf * Mg) (af + ag) (bf + bg) := by
  have hM_pos : 0 < Mf * Mg := mul_pos hf.1 hg.1
  have hterm_le : ∀ (k i : ℕ), i ≤ k →
      valToRat (v (f i * g (k - i))) * ρ ^ k ≤ Mf * Mg := by
    intro k i hik
    rw [valRat_mul_pow_split v ρ f g hik]
    exact mul_le_mul' (hf.2.2.1 i) (hg.2.2.1 (k - i))
  have hsum_le : ∀ k : ℕ, valToRat (v (cauchyMul f g k)) * ρ ^ k ≤ Mf * Mg := by
    intro k
    have hρk_pos : 0 < ρ ^ k := pow_pos hρ_pos k
    have hρk_ne : ρ ^ k ≠ 0 := ne_of_gt hρk_pos
    have hle : valToRat (v (cauchyMul f g k)) ≤ (Mf * Mg) * (ρ ^ k)⁻¹ := by
      unfold cauchyMul
      refine valRat_finset_sum_le v _ _ _ fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have ht := hterm_le k i hik
      calc valToRat (v (f i * g (k - i)))
          = (valToRat (v (f i * g (k - i))) * ρ ^ k) * (ρ ^ k)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hρk_ne, mul_one]
        _ ≤ (Mf * Mg) * (ρ ^ k)⁻¹ := mul_le_mul_of_nonneg_right ht zero_le
    calc valToRat (v (cauchyMul f g k)) * ρ ^ k
        ≤ ((Mf * Mg) * (ρ ^ k)⁻¹) * ρ ^ k := mul_le_mul_of_nonneg_right hle zero_le
      _ = Mf * Mg := by rw [mul_assoc, inv_mul_cancel₀ hρk_ne, mul_one]
  -- Helper for attaining `Mf * Mg` at `k = i0 + j0` when all other terms are strictly smaller
  have hatt : ∀ (i0 j0 : ℕ),
      valToRat (v (f i0)) * ρ ^ i0 = Mf →
      valToRat (v (g j0)) * ρ ^ j0 = Mg →
      (∀ i ≤ i0 + j0, i ≠ i0 → valToRat (v (f i * g (i0 + j0 - i))) * ρ ^ (i0 + j0) < Mf * Mg) →
      valToRat (v (cauchyMul f g (i0 + j0))) * ρ ^ (i0 + j0) = Mf * Mg := by
    intro i0 j0 hi0 hj0 hother
    have hρk_pos : 0 < ρ ^ (i0 + j0) := pow_pos hρ_pos (i0 + j0)
    have hρk_ne : ρ ^ (i0 + j0) ≠ 0 := ne_of_gt hρk_pos
    have hmem : i0 ∈ Finset.range (i0 + j0 + 1) := Finset.mem_range.mpr (by omega)
    have hsplit : cauchyMul f g (i0 + j0) =
        f i0 * g j0 + ∑ i ∈ (Finset.range (i0 + j0 + 1)).erase i0, f i * g (i0 + j0 - i) := by
      unfold cauchyMul
      rw [← Finset.add_sum_erase _ _ hmem, Nat.add_sub_cancel_left]
    have hmain : valToRat (v (f i0 * g j0)) * ρ ^ (i0 + j0) = Mf * Mg := by
      rw [map_mul, map_mul, pow_add, mul_mul_mul_comm, hi0, hj0]
    have hmain_val : valToRat (v (f i0 * g j0)) = (Mf * Mg) * (ρ ^ (i0 + j0))⁻¹ := by
      rw [← hmain, mul_assoc, mul_inv_cancel₀ hρk_ne, mul_one]
    have hrest_lt : valToRat (v (∑ i ∈ (Finset.range (i0 + j0 + 1)).erase i0,
        f i * g (i0 + j0 - i))) < valToRat (v (f i0 * g j0)) := by
      rw [hmain_val]
      refine valRat_finset_sum_lt v _ _ (mul_pos hM_pos (inv_pos.mpr hρk_pos)) fun i hi => ?_
      have hi_ne : i ≠ i0 := (Finset.mem_erase.mp hi).1
      have hi_le : i ≤ i0 + j0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hi).2)
      have hlt := hother i hi_le hi_ne
      calc valToRat (v (f i * g (i0 + j0 - i)))
          = (valToRat (v (f i * g (i0 + j0 - i))) * ρ ^ (i0 + j0)) * (ρ ^ (i0 + j0))⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hρk_ne, mul_one]
        _ < (Mf * Mg) * (ρ ^ (i0 + j0))⁻¹ :=
              (mul_lt_mul_iff_left₀ (inv_pos.mpr hρk_pos)).mpr hlt
    rw [hsplit, valRat_add_eq_left_of_lt v hrest_lt, hmain]
  refine ⟨hM_pos, Nat.add_le_add hf.2.1 hg.2.1, hsum_le, ?_, ?_, ?_, ?_⟩
  · -- Attainment at `af + ag`
    refine hatt af ag hf.2.2.2.1 hg.2.2.2.1 fun i hik hi_ne => ?_
    rw [valRat_mul_pow_split v ρ f g hik]
    rcases Nat.lt_or_gt_of_ne hi_ne with hlt | hgt
    · exact mul_lt_mul_of_lt_of_le_gd (hf.2.2.2.2.2.1 i hlt) (hg.2.2.1 _) hg.1
    · exact mul_lt_mul_of_le_of_lt_gd (hf.2.2.1 _) (hg.2.2.2.2.2.1 _ (by omega)) hf.1
  · -- Attainment at `bf + bg`
    refine hatt bf bg hf.2.2.2.2.1 hg.2.2.2.2.1 fun i hik hi_ne => ?_
    rw [valRat_mul_pow_split v ρ f g hik]
    rcases Nat.lt_or_gt_of_ne hi_ne with hlt | hgt
    · exact mul_lt_mul_of_le_of_lt_gd (hf.2.2.1 _) (hg.2.2.2.2.2.2 _ (by omega)) hf.1
    · exact mul_lt_mul_of_lt_of_le_gd (hf.2.2.2.2.2.2 i hgt) (hg.2.2.1 _) hg.1
  · -- Strictly smaller for `k < af + ag`
    intro k hk
    have hρk_pos : 0 < ρ ^ k := pow_pos hρ_pos k
    have hρk_ne : ρ ^ k ≠ 0 := ne_of_gt hρk_pos
    have hlt : valToRat (v (cauchyMul f g k)) < (Mf * Mg) * (ρ ^ k)⁻¹ := by
      unfold cauchyMul
      refine valRat_finset_sum_lt v _ _ (mul_pos hM_pos (inv_pos.mpr hρk_pos)) fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hterm_lt : valToRat (v (f i * g (k - i))) * ρ ^ k < Mf * Mg := by
        rw [valRat_mul_pow_split v ρ f g hik]
        by_cases hia : i < af
        · exact mul_lt_mul_of_lt_of_le_gd (hf.2.2.2.2.2.1 i hia) (hg.2.2.1 _) hg.1
        · exact mul_lt_mul_of_le_of_lt_gd (hf.2.2.1 _) (hg.2.2.2.2.2.1 _ (by omega)) hf.1
      calc valToRat (v (f i * g (k - i)))
          = (valToRat (v (f i * g (k - i))) * ρ ^ k) * (ρ ^ k)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hρk_ne, mul_one]
        _ < (Mf * Mg) * (ρ ^ k)⁻¹ := (mul_lt_mul_iff_left₀ (inv_pos.mpr hρk_pos)).mpr hterm_lt
    calc valToRat (v (cauchyMul f g k)) * ρ ^ k
        < ((Mf * Mg) * (ρ ^ k)⁻¹) * ρ ^ k := (mul_lt_mul_iff_left₀ hρk_pos).mpr hlt
      _ = Mf * Mg := by rw [mul_assoc, inv_mul_cancel₀ hρk_ne, mul_one]
  · -- Strictly smaller for `k > bf + bg`
    intro k hk
    have hρk_pos : 0 < ρ ^ k := pow_pos hρ_pos k
    have hρk_ne : ρ ^ k ≠ 0 := ne_of_gt hρk_pos
    have hlt : valToRat (v (cauchyMul f g k)) < (Mf * Mg) * (ρ ^ k)⁻¹ := by
      unfold cauchyMul
      refine valRat_finset_sum_lt v _ _ (mul_pos hM_pos (inv_pos.mpr hρk_pos)) fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hterm_lt : valToRat (v (f i * g (k - i))) * ρ ^ k < Mf * Mg := by
        rw [valRat_mul_pow_split v ρ f g hik]
        by_cases hib : bf < i
        · exact mul_lt_mul_of_lt_of_le_gd (hf.2.2.2.2.2.2 i hib) (hg.2.2.1 _) hg.1
        · exact mul_lt_mul_of_le_of_lt_gd (hf.2.2.1 _) (hg.2.2.2.2.2.2 _ (by omega)) hf.1
      calc valToRat (v (f i * g (k - i)))
          = (valToRat (v (f i * g (k - i))) * ρ ^ k) * (ρ ^ k)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hρk_ne, mul_one]
        _ < (Mf * Mg) * (ρ ^ k)⁻¹ := (mul_lt_mul_iff_left₀ (inv_pos.mpr hρk_pos)).mpr hterm_lt
    calc valToRat (v (cauchyMul f g k)) * ρ ^ k
        < ((Mf * Mg) * (ρ ^ k)⁻¹) * ρ ^ k := (mul_lt_mul_iff_left₀ hρk_pos).mpr hlt
      _ = Mf * Mg := by rw [mul_assoc, inv_mul_cancel₀ hρk_ne, mul_one]

/-- Power version of Weighted Disk Gauss's Lemma: `cauchyPow f m` has disk Gauss max
`(M ^ m, m * k_min, m * k_max)`. -/
theorem isDiskGaussMax_cauchyPow (v : Valuation K (WithZero (Multiplicative ℤ)))
    {ρ : WithZero (Multiplicative ℚ)} {f : ℕ → K}
    {M : WithZero (Multiplicative ℚ)} {a b : ℕ}
    (hρ_pos : 0 < ρ)
    (hf : IsDiskGaussMax v ρ f M a b) (m : ℕ) :
    IsDiskGaussMax v ρ (cauchyPow f m) (M ^ m) (m * a) (m * b) := by
  induction m with
  | zero =>
    simp only [Nat.zero_mul, pow_zero]
    refine ⟨zero_lt_one, le_rfl, ?_, by simp [cauchyPow], by simp [cauchyPow],
      fun k hk => False.elim (Nat.not_lt_zero k hk), ?_⟩
    · intro k
      by_cases hk : k = 0
      · subst hk; simp [cauchyPow]
      · simp [cauchyPow, hk]
    · intro k hk
      have hk0 : k ≠ 0 := by omega
      simp [cauchyPow, hk0]
  | succ m ih =>
    have hmul := isDiskGaussMax_cauchyMul v hρ_pos ih hf
    simpa [cauchyPow, pow_succ, Nat.succ_mul] using hmul

end DiskGaussMul

/-! ### 4. Exact Disk Characterization of `IsUnitLeading` -/

section UnitLeadingDiskChar

variable {K : Type*} [Field K]

/-- Every unit-leading series at order `ν` has constant-slope, zero-free disk Gauss max
`(valToRat (v (f ν)) * ρ ^ ν, ν, ν)` for every `0 < ρ < 1`. -/
theorem isDiskGaussMax_of_isUnitLeading (v : Valuation K (WithZero (Multiplicative ℤ)))
    {f : ℕ → K} {ν : ℕ} (hf : IsUnitLeading v f ν)
    {ρ : WithZero (Multiplicative ℚ)} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) :
    IsDiskGaussMax v ρ f (valToRat (v (f ν)) * ρ ^ ν) ν ν := by
  have hM_pos : 0 < valToRat (v (f ν)) * ρ ^ ν :=
    mul_pos ((valToRat_pos_iff _).mpr (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hf.1)))
      (pow_pos hρ_pos ν)
  have hstrict_gt : ∀ k, ν < k → valToRat (v (f k)) * ρ ^ k < valToRat (v (f ν)) * ρ ^ ν := by
    intro k hk
    have hpow_lt : ρ ^ k < ρ ^ ν := by
      have hdiff : k = ν + (k - ν) := by omega
      rw [hdiff, pow_add]
      have hlt1 : ρ ^ (k - ν) < 1 := by
        have : k - ν = (k - ν - 1) + 1 := by omega
        rw [this, pow_succ]
        calc ρ ^ (k - ν - 1) * ρ ≤ 1 * ρ :=
              mul_le_mul_of_nonneg_right (pow_le_one' (le_of_lt hρ_lt) _) zero_le
          _ = ρ := one_mul ρ
          _ < 1 := hρ_lt
      calc ρ ^ ν * ρ ^ (k - ν) < ρ ^ ν * 1 := (mul_lt_mul_iff_right₀ (pow_pos hρ_pos ν)).mpr hlt1
        _ = ρ ^ ν := mul_one _
    exact mul_lt_mul_of_le_of_lt_gd ((valToRat_le_iff _ _).mpr (hf.2.2 k)) hpow_lt
      ((valToRat_pos_iff _).mpr (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hf.1)))
  refine ⟨hM_pos, le_rfl, ?_, rfl, rfl, ?_, hstrict_gt⟩
  · intro k
    rcases lt_trichotomy k ν with hlt | rfl | hgt
    · rw [hf.2.1 k hlt, map_zero, map_zero, zero_mul]; exact le_of_lt hM_pos
    · exact le_rfl
    · exact le_of_lt (hstrict_gt k hgt)
  · intro k hk
    rw [hf.2.1 k hk, map_zero, map_zero, zero_mul]; exact hM_pos

/-- Helper: in `WithZero (Multiplicative ℚ)`, if `a * ρ ^ m ≤ b` for all `0 < ρ < 1`, then `a ≤ b`. -/
private lemma le_of_mul_pow_le_all_lt_one {a b : WithZero (Multiplicative ℚ)} {m : ℕ}
    (h : ∀ ρ : WithZero (Multiplicative ℚ), 0 < ρ → ρ < 1 → a * ρ ^ m ≤ b) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  cases a with
  | zero => exact absurd hlt (not_lt_of_ge zero_le)
  | coe am =>
    cases b with
    | zero =>
      set ρ₀ : WithZero (Multiplicative ℚ) := WithZero.coe (Multiplicative.ofAdd (-1 : ℚ))
      have hρ₀_pos : 0 < ρ₀ := WithZero.zero_lt_coe _
      have hρ₀_lt : ρ₀ < 1 := WithZero.coe_lt_coe.mpr (by change (-1 : ℚ) < 0; norm_num)
      have hle := h ρ₀ hρ₀_pos hρ₀_lt
      have hpos : 0 < (WithZero.coe am : WithZero (Multiplicative ℚ)) * ρ₀ ^ m :=
        mul_pos (WithZero.zero_lt_coe _) (pow_pos hρ₀_pos m)
      exact not_lt_of_ge hle hpos
    | coe bm =>
      set aq : ℚ := Multiplicative.toAdd am
      set bq : ℚ := Multiplicative.toAdd bm
      have hba : bq < aq := WithZero.coe_lt_coe.mp hlt
      set δ : ℚ := (aq - bq) / (2 * ((m : ℚ) + 1))
      have hδ_pos : 0 < δ := by positivity
      set ρ₀ : WithZero (Multiplicative ℚ) := WithZero.coe (Multiplicative.ofAdd (-δ))
      have hρ₀_pos : 0 < ρ₀ := WithZero.zero_lt_coe _
      have hρ₀_lt : ρ₀ < 1 := WithZero.coe_lt_coe.mpr (by change -δ < 0; linarith)
      have hle := h ρ₀ hρ₀_pos hρ₀_lt
      have hpow : ρ₀ ^ m = WithZero.coe (Multiplicative.ofAdd ((m : ℚ) * (-δ))) := by
        simp only [ρ₀, ← WithZero.coe_pow]
        congr 1
      rw [hpow, ← WithZero.coe_mul, WithZero.coe_le_coe] at hle
      have hle_q : aq + (m : ℚ) * (-δ) ≤ bq := hle
      have hmd : (m : ℚ) * δ < aq - bq := by
        have h1 : (m : ℚ) < 2 * ((m : ℚ) + 1) := by linarith
        have h2 : 0 < 2 * ((m : ℚ) + 1) := by positivity
        calc (m : ℚ) * δ = (m : ℚ) * (aq - bq) / (2 * ((m : ℚ) + 1)) := by
              simp only [δ]; ring
          _ < (2 * ((m : ℚ) + 1)) * (aq - bq) / (2 * ((m : ℚ) + 1)) := by
              gcongr
          _ = aq - bq := by field_simp
      linarith

/-- Converse: if for every `0 < ρ < 1`, `f` has disk Gauss max `(valToRat (v (f ν)) * ρ ^ ν, ν, ν)`,
then `IsUnitLeading v f ν`. -/
theorem isUnitLeading_of_diskGaussMax_const (v : Valuation K (WithZero (Multiplicative ℤ)))
    {f : ℕ → K} {ν : ℕ}
    (h : ∀ ρ : WithZero (Multiplicative ℚ), 0 < ρ → ρ < 1 →
      IsDiskGaussMax v ρ f (valToRat (v (f ν)) * ρ ^ ν) ν ν) :
    IsUnitLeading v f ν := by
  set ρ₀ : WithZero (Multiplicative ℚ) := WithZero.coe (Multiplicative.ofAdd (-1 : ℚ))
  have hρ₀_pos : 0 < ρ₀ := WithZero.zero_lt_coe _
  have hρ₀_lt : ρ₀ < 1 := WithZero.coe_lt_coe.mpr (by change (-1 : ℚ) < 0; norm_num)
  have h0 := h ρ₀ hρ₀_pos hρ₀_lt
  have hfν_ne : f ν ≠ 0 := by
    intro hzero
    have := h0.1
    rw [hzero, map_zero, map_zero, zero_mul] at this
    exact lt_irrefl 0 this
  have hlt_zero : ∀ k < ν, f k = 0 := by
    intro k hk
    by_contra hfk
    have hfk_pos : 0 < valToRat (v (f k)) :=
      (valToRat_pos_iff _).mpr (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hfk))
    have hsub_pos : 1 ≤ ν - k := by omega
    obtain ⟨N, hN⟩ := exists_mul_pow_lt_of_lt_one (B := valToRat (v (f ν))) hρ₀_pos hρ₀_lt hfk_pos
    set ρ₁ : WithZero (Multiplicative ℚ) := ρ₀ ^ (N + 1)
    have hρ₁_pos : 0 < ρ₁ := pow_pos hρ₀_pos _
    have hρ₁_lt : ρ₁ < 1 := by
      simp only [ρ₁, pow_succ]
      calc ρ₀ ^ N * ρ₀ ≤ 1 * ρ₀ :=
            mul_le_mul_of_nonneg_right (pow_le_one' (le_of_lt hρ₀_lt) _) zero_le
        _ = ρ₀ := one_mul _
        _ < 1 := hρ₀_lt
    have h1 := (h ρ₁ hρ₁_pos hρ₁_lt).2.2.1 k
    have hpow_ge : (N + 1) * (ν - k) ≥ N := by nlinarith
    have hlt_step : valToRat (v (f ν)) * ρ₁ ^ (ν - k) < valToRat (v (f k)) := by
      have : ρ₁ ^ (ν - k) = ρ₀ ^ ((N + 1) * (ν - k)) := by simp only [ρ₁, ← pow_mul]
      rw [this]
      exact hN _ hpow_ge
    have hρν_split : ρ₁ ^ ν = ρ₁ ^ (ν - k) * ρ₁ ^ k := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hk)]
    have hcontra : valToRat (v (f ν)) * ρ₁ ^ ν < valToRat (v (f k)) * ρ₁ ^ k := by
      rw [hρν_split, ← mul_assoc]
      exact (mul_lt_mul_iff_left₀ (pow_pos hρ₁_pos k)).mpr hlt_step
    exact not_lt_of_ge h1 hcontra
  refine ⟨hfν_ne, hlt_zero, fun k => ?_⟩
  rcases lt_or_ge k ν with hlt | hge
  · rw [hlt_zero k hlt, map_zero]; exact zero_le
  · rw [← valToRat_le_iff]
    refine le_of_mul_pow_le_all_lt_one (m := k - ν) fun ρ hρ_pos hρ_lt => ?_
    have hle := (h ρ hρ_pos hρ_lt).2.2.1 k
    have hρk_split : ρ ^ k = ρ ^ (k - ν) * ρ ^ ν := by
      rw [← pow_add, Nat.sub_add_cancel hge]
    rw [hρk_split, ← mul_assoc] at hle
    exact (mul_le_mul_iff_left₀ (pow_pos hρ_pos ν)).mp hle

end UnitLeadingDiskChar

/-! ### 5. Sharp Open-Disk Maximum Principle for Algebraic Power Series -/

section OpenDiskMaxPrinciple

variable {K : Type*} [Field K]

/-- Coefficient extraction identity: the `k`-th coefficient of `(bivTrunc c (k + 1) d).eval (seqTrunc y (k + 1))`
equals `cauchyPow y d k + ∑ j ∈ Finset.range d, cauchyMul (c j) (cauchyPow y j) k` when `c` is monic. -/
private lemma bivTrunc_eval_coeff_eq_cauchy {c : ℕ → ℕ → K} {y : ℕ → K} {d k : ℕ}
    (hc_mon : IsMonicSeries c d) :
    ((bivTrunc c (k + 1) d).eval (seqTrunc y (k + 1))).coeff k =
      cauchyPow y d k + ∑ j ∈ Finset.range d, cauchyMul (c j) (cauchyPow y j) k := by
  have hpow_coeff : ∀ (j n : ℕ), n < k + 1 → ((seqTrunc y (k + 1)) ^ j).coeff n = cauchyPow y j n := by
    intro j
    induction j with
    | zero =>
      intro n _
      by_cases hn : n = 0
      · subst hn; simp [cauchyPow]
      · simp [cauchyPow, hn, Polynomial.coeff_one]
    | succ j ih =>
      intro n hn
      rw [pow_succ, Polynomial.coeff_mul, cauchyPow]
      unfold cauchyMul
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => ((seqTrunc y (k + 1)) ^ j).coeff a * (seqTrunc y (k + 1)).coeff b) n]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [ih i (by omega), seqTrunc_coeff, ite_eq_left (by omega)]
  have hmul_coeff : ∀ j ≤ d,
      ((bivTrunc c (k + 1) d).coeff j * (seqTrunc y (k + 1)) ^ j).coeff k =
        cauchyMul (c j) (cauchyPow y j) k := by
    intro j hj
    rw [Polynomial.coeff_mul]
    unfold cauchyMul
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => ((bivTrunc c (k + 1) d).coeff j).coeff a * ((seqTrunc y (k + 1)) ^ j).coeff b) k]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [bivTrunc_coeff_coeff, ite_eq_left ⟨hj, by omega⟩, hpow_coeff j (k - i) (by omega)]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (bivTrunc_natDegree_le c (k + 1) d)),
    Polynomial.finsetSum_coeff, Finset.sum_range_succ, add_comm]
  congr 1
  · rw [hmul_coeff d le_rfl]
    unfold cauchyMul
    rw [Finset.sum_eq_single 0]
    · rw [hc_mon.1 0, ite_eq_left rfl, one_mul, Nat.sub_zero]
    · intro i _ hi
      rw [hc_mon.1 i, ite_eq_right hi, zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.zero_lt_succ k)))
  · refine Finset.sum_congr rfl fun j hj => ?_
    exact hmul_coeff j (le_of_lt (Finset.mem_range.mp hj))

/-- **Disk Gauss Maximum ≤ 1 for Bounded Roots**: for any monic `v`-integral series `c` of degree
`d ≥ 1`, any formal root `y`, and any `0 < ρ < ρ' ≤ 1` with `IsDiskBounded v ρ' y`,
`∀ k, valToRat (v (y k)) * ρ ^ k ≤ 1`. -/
theorem diskGauss_root_le_one (v : Valuation K (WithZero (Multiplicative ℤ)))
    {d : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    {ρ ρ' : WithZero (Multiplicative ℚ)}
    (_hd : 1 ≤ d)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hroot : ∀ M', (Polynomial.X : Polynomial K) ^ M' ∣ (bivTrunc c M' d).eval (seqTrunc y M'))
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < ρ') (hρ'_le : ρ' ≤ 1)
    (hbdd : IsDiskBounded v ρ' y) :
    ∀ k : ℕ, valToRat (v (y k)) * ρ ^ k ≤ 1 := by
  by_cases hy0 : ∀ k, y k = 0
  · intro k; rw [hy0 k, map_zero, map_zero, zero_mul]; exact zero_le
  · push Not at hy0
    obtain ⟨M, k_min, k_max, hM⟩ := exists_isDiskGaussMax v hρ_pos hρ_lt hbdd hy0
    have hM_le_one : M ≤ 1 := by
      by_contra hM_gt
      push Not at hM_gt
      have hρ_le1 : ρ ≤ 1 := le_trans (le_of_lt hρ_lt) hρ'_le
      have hpow_d := isDiskGaussMax_cauchyPow v hρ_pos hM d
      set k : ℕ := d * k_min
      have hlead : valToRat (v (cauchyPow y d k)) * ρ ^ k = M ^ d := hpow_d.2.2.2.1
      have hρk_pos : 0 < ρ ^ k := pow_pos hρ_pos k
      have hρk_ne : ρ ^ k ≠ 0 := ne_of_gt hρk_pos
      have hMd_pos : 0 < M ^ d := pow_pos hM.1 d
      -- Each lower-degree term `c_j * y^j` at index `k` has disk norm `≤ M^j < M^d`
      have hlow_lt : ∀ j ∈ Finset.range d,
          valToRat (v (cauchyMul (c j) (cauchyPow y j) k)) * ρ ^ k < M ^ d := by
        intro j hj
        have hjd : j < d := Finset.mem_range.mp hj
        have hpow_j := isDiskGaussMax_cauchyPow v hρ_pos hM j
        have hle_Mj : valToRat (v (cauchyMul (c j) (cauchyPow y j) k)) * ρ ^ k ≤ M ^ j := by
          have h1 : valToRat (v (cauchyMul (c j) (cauchyPow y j) k)) ≤ M ^ j * (ρ ^ k)⁻¹ := by
            unfold cauchyMul
            refine valRat_finset_sum_le v _ _ _ fun i hi => ?_
            have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hci : valToRat (v (c j i)) * ρ ^ i ≤ 1 := by
              calc valToRat (v (c j i)) * ρ ^ i
                  ≤ 1 * 1 := mul_le_mul' ((valToRat_le_one_iff _).mpr (hc_val j i)) (pow_le_one' hρ_le1 i)
                _ = 1 := mul_one 1
            have hyji : valToRat (v (cauchyPow y j (k - i))) * ρ ^ (k - i) ≤ M ^ j :=
              hpow_j.2.2.1 (k - i)
            have hprod : valToRat (v (c j i * cauchyPow y j (k - i))) * ρ ^ k ≤ M ^ j := by
              rw [valRat_mul_pow_split v ρ (c j) (cauchyPow y j) hik]
              calc (valToRat (v (c j i)) * ρ ^ i) * (valToRat (v (cauchyPow y j (k - i))) * ρ ^ (k - i))
                  ≤ 1 * M ^ j := mul_le_mul' hci hyji
                _ = M ^ j := one_mul _
            calc valToRat (v (c j i * cauchyPow y j (k - i)))
                = (valToRat (v (c j i * cauchyPow y j (k - i))) * ρ ^ k) * (ρ ^ k)⁻¹ := by
                    rw [mul_assoc, mul_inv_cancel₀ hρk_ne, mul_one]
              _ ≤ M ^ j * (ρ ^ k)⁻¹ := mul_le_mul_of_nonneg_right hprod zero_le
          calc valToRat (v (cauchyMul (c j) (cauchyPow y j) k)) * ρ ^ k
              ≤ (M ^ j * (ρ ^ k)⁻¹) * ρ ^ k := mul_le_mul_of_nonneg_right h1 zero_le
            _ = M ^ j := by rw [mul_assoc, inv_mul_cancel₀ hρk_ne, mul_one]
        have hMj_lt : M ^ j < M ^ d := by
          have hdiff : d = j + (d - j) := by omega
          rw [hdiff, pow_add]
          have hsub : 1 < M ^ (d - j) := by
            have : d - j = (d - j - 1) + 1 := by omega
            rw [this, pow_succ]
            calc (1 : WithZero (Multiplicative ℚ)) = 1 * 1 := (mul_one 1).symm
              _ < 1 * M := (mul_lt_mul_iff_right₀ zero_lt_one).mpr hM_gt
              _ ≤ M ^ (d - j - 1) * M :=
                  mul_le_mul_of_nonneg_right (one_le_pow₀ (le_of_lt hM_gt)) zero_le
          calc M ^ j = M ^ j * 1 := (mul_one _).symm
            _ < M ^ j * M ^ (d - j) := (mul_lt_mul_iff_right₀ (pow_pos hM.1 j)).mpr hsub
        exact lt_of_le_of_lt hle_Mj hMj_lt
      -- Sum of lower-degree terms has strictly smaller valuation than `cauchyPow y d k`
      have hsum_lt : valToRat (v (∑ j ∈ Finset.range d, cauchyMul (c j) (cauchyPow y j) k)) <
          valToRat (v (cauchyPow y d k)) := by
        have hlead_val : valToRat (v (cauchyPow y d k)) = M ^ d * (ρ ^ k)⁻¹ := by
          rw [← hlead, mul_assoc, mul_inv_cancel₀ hρk_ne, mul_one]
        rw [hlead_val]
        refine valRat_finset_sum_lt v _ _ (mul_pos hMd_pos (inv_pos.mpr hρk_pos)) fun j hj => ?_
        calc valToRat (v (cauchyMul (c j) (cauchyPow y j) k))
            = (valToRat (v (cauchyMul (c j) (cauchyPow y j) k)) * ρ ^ k) * (ρ ^ k)⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ hρk_ne, mul_one]
          _ < M ^ d * (ρ ^ k)⁻¹ := (mul_lt_mul_iff_left₀ (inv_pos.mpr hρk_pos)).mpr (hlow_lt j hj)
      -- Yet their sum is 0 by `hroot (k + 1)`
      have hzero_coeff : cauchyPow y d k + ∑ j ∈ Finset.range d, cauchyMul (c j) (cauchyPow y j) k = 0 := by
        rw [← bivTrunc_eval_coeff_eq_cauchy hc_mon]
        exact Polynomial.X_pow_dvd_iff.mp (hroot (k + 1)) k (Nat.lt_succ_self k)
      have hval_zero : valToRat (v (cauchyPow y d k)) = 0 := by
        rw [← valRat_add_eq_left_of_lt v hsum_lt, hzero_coeff, map_zero, map_zero]
      rw [hval_zero, zero_mul] at hlead
      exact ne_of_gt hMd_pos hlead.symm
    intro k
    exact le_trans (hM.2.2.1 k) hM_le_one

/-- Helper: midpoint in `WithZero (Multiplicative ℚ)` between `0 < a < b`. -/
private lemma exists_between_pos {a b : WithZero (Multiplicative ℚ)} (ha : 0 < a) (hab : a < b) :
    ∃ c : WithZero (Multiplicative ℚ), a < c ∧ c < b := by
  cases a with
  | zero => exact False.elim (lt_irrefl 0 ha)
  | coe am =>
    cases b with
    | zero => exact False.elim (not_lt_of_ge zero_le hab)
    | coe bm =>
      have hq : Multiplicative.toAdd am < Multiplicative.toAdd bm := WithZero.coe_lt_coe.mp hab
      set mid : ℚ := (Multiplicative.toAdd am + Multiplicative.toAdd bm) / 2
      refine ⟨WithZero.coe (Multiplicative.ofAdd mid), ?_, ?_⟩
      · exact WithZero.coe_lt_coe.mpr (by change Multiplicative.toAdd am < mid; simp only [mid]; linarith)
      · exact WithZero.coe_lt_coe.mpr (by change mid < Multiplicative.toAdd bm; simp only [mid]; linarith)

/-- **Sharp Open-Disk Maximum Principle for Algebraic Power Series** (all `d ≥ 1`, all `ν`,
all non-archimedean places including wild primes):
if `y` is a formal root of a monic `v`-integral series `c` of degree `d ≥ 1` and converges on the
open disk `|T|_v < R₀` (for any `0 < R₀ ≤ 1` in `WithZero (Multiplicative ℚ)`), then
`∀ n, valToRat (v (y n)) * R₀ ^ n ≤ 1` (with sharp constant `B = 1`). -/
theorem series_open_disk_radius_implies_sharp_bound (v : Valuation K (WithZero (Multiplicative ℤ)))
    {d : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    {R₀ : WithZero (Multiplicative ℚ)}
    (hd : 1 ≤ d)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hroot : ∀ M', (Polynomial.X : Polynomial K) ^ M' ∣ (bivTrunc c M' d).eval (seqTrunc y M'))
    (hR₀_pos : 0 < R₀) (hR₀_le : R₀ ≤ 1)
    (hopen : ∀ ρ : WithZero (Multiplicative ℚ), 0 < ρ → ρ < R₀ → IsDiskBounded v ρ y) :
    ∀ n : ℕ, valToRat (v (y n)) * R₀ ^ n ≤ 1 := by
  have hall_ρ : ∀ (n : ℕ) (ρ : WithZero (Multiplicative ℚ)), 0 < ρ → ρ < R₀ →
      valToRat (v (y n)) * ρ ^ n ≤ 1 := by
    intro n ρ hρ_pos hρ_lt
    obtain ⟨ρ', hρ_lt', hρ'_lt⟩ := exists_between_pos hρ_pos hρ_lt
    exact diskGauss_root_le_one v hd hc_mon hc_val hroot hρ_pos hρ_lt' (le_trans (le_of_lt hρ'_lt) hR₀_le)
      (hopen ρ' (lt_trans hρ_pos hρ_lt') hρ'_lt) n
  intro n
  refine le_of_mul_pow_le_all_lt_one (m := n) fun t ht_pos ht_lt => ?_
  have htR_pos : 0 < t * R₀ := mul_pos ht_pos hR₀_pos
  have htR_lt : t * R₀ < R₀ := by
    calc t * R₀ < 1 * R₀ := (mul_lt_mul_iff_left₀ hR₀_pos).mpr ht_lt
      _ = R₀ := one_mul R₀
  calc (valToRat (v (y n)) * R₀ ^ n) * t ^ n
      = valToRat (v (y n)) * (t * R₀) ^ n := by rw [mul_pow, mul_assoc, mul_comm (R₀ ^ n) (t ^ n)]
    _ ≤ 1 := hall_ρ n (t * R₀) htR_pos htR_lt

/-- **Open Unit-Disk Convergence Implies Exact `v`-Integrality** (all `d ≥ 1`, all places including wild):
if a formal root `y` of a monic `v`-integral series `c` of degree `d ≥ 1` is disk-bounded on every
radius `0 < ρ < 1`, then `∀ n, v (y n) ≤ 1`. -/
theorem series_open_unit_disk_implies_integral (v : Valuation K (WithZero (Multiplicative ℤ)))
    {d : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hd : 1 ≤ d)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hroot : ∀ M', (Polynomial.X : Polynomial K) ^ M' ∣ (bivTrunc c M' d).eval (seqTrunc y M'))
    (hopen : ∀ ρ : WithZero (Multiplicative ℚ), 0 < ρ → ρ < 1 → IsDiskBounded v ρ y) :
    ∀ n : ℕ, v (y n) ≤ 1 := by
  intro n
  have h := series_open_disk_radius_implies_sharp_bound v hd hc_mon hc_val hroot zero_lt_one le_rfl hopen n
  rw [one_pow, mul_one, valToRat_le_one_iff] at h
  exact h

end OpenDiskMaxPrinciple

end Smale5
