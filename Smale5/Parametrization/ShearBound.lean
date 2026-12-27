/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Parametrization.Basic
import Smale5.Parametrization.CanonicalDenomReduce

/-! # Size of a unimodular shear

A shear and its inverse preserve the lattice. Explicit coefficient estimates control
substitution into the polynomial and the pullback of a parametrization.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Smale5

/-! ### 1. Ultrametric Valuation Lemma for Unimodular Shears -/

/-- At any place `v : CurvePlace Ω` (which is trivial on `ℚ̄×`), at most one integer `k : ℤ`
can drop the valuation `v(x + k * y)` strictly below `max (v x) (v y)`. -/
theorem valuation_add_mul_lt_max_unique
    {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]
    (v : CurvePlace Ω) (x y : Ω) {k₁ k₂ : ℤ}
    (h1 : v.1 (x + (k₁ : Ω) * y) < max (v.1 x) (v.1 y))
    (h2 : v.1 (x + (k₂ : Ω) * y) < max (v.1 x) (v.1 y)) :
    k₁ = k₂ := by
  by_contra hne
  have hdiff_ne_alg : ((k₁ - k₂ : ℤ) : AlgebraicNumbers) ≠ 0 := by
    intro h0
    have hz : k₁ - k₂ = 0 := Int.cast_eq_zero.mp h0
    exact hne (sub_eq_zero.mp hz)
  have hv_diff : v.1 ((k₁ - k₂ : ℤ) : Ω) = 1 := by
    have hmap : algebraMap AlgebraicNumbers Ω ((k₁ - k₂ : ℤ) : AlgebraicNumbers) =
        ((k₁ - k₂ : ℤ) : Ω) := map_intCast (algebraMap AlgebraicNumbers Ω) (k₁ - k₂)
    rw [← hmap]
    exact v.2.2 _ hdiff_ne_alg
  have hv_k1_le : v.1 ((k₁ : Ω)) ≤ 1 := by
    by_cases hk1 : k₁ = 0
    · simp [hk1]
    · have hk1_alg : (k₁ : AlgebraicNumbers) ≠ 0 := by
        intro h0; exact hk1 (Int.cast_eq_zero.mp h0)
      have hmap : algebraMap AlgebraicNumbers Ω (k₁ : AlgebraicNumbers) = (k₁ : Ω) :=
        map_intCast (algebraMap AlgebraicNumbers Ω) k₁
      rw [← hmap, v.2.2 _ hk1_alg]
  have hy_lt : v.1 y < max (v.1 x) (v.1 y) := by
    have hsub : ((k₁ - k₂ : ℤ) : Ω) * y = (x + (k₁ : Ω) * y) - (x + (k₂ : Ω) * y) := by
      push_cast; ring
    have hmul : v.1 (((k₁ - k₂ : ℤ) : Ω) * y) = v.1 y := by
      rw [map_mul, hv_diff, one_mul]
    calc v.1 y
        = v.1 (((k₁ - k₂ : ℤ) : Ω) * y) := hmul.symm
      _ = v.1 ((x + (k₁ : Ω) * y) - (x + (k₂ : Ω) * y)) := by rw [hsub]
      _ ≤ max (v.1 (x + (k₁ : Ω) * y)) (v.1 (x + (k₂ : Ω) * y)) := v.1.map_sub _ _
      _ < max (v.1 x) (v.1 y) := max_lt h1 h2
  have hx_lt : v.1 x < max (v.1 x) (v.1 y) := by
    have hsub : x = (x + (k₁ : Ω) * y) - (k₁ : Ω) * y := by ring
    have hky : v.1 ((k₁ : Ω) * y) < max (v.1 x) (v.1 y) := by
      rw [map_mul]
      calc v.1 (k₁ : Ω) * v.1 y
          ≤ 1 * v.1 y := mul_le_mul_of_nonneg_right hv_k1_le zero_le
        _ = v.1 y := one_mul _
        _ < max (v.1 x) (v.1 y) := hy_lt
    calc v.1 x
        = v.1 ((x + (k₁ : Ω) * y) - (k₁ : Ω) * y) := congrArg v.1 hsub
      _ ≤ max (v.1 (x + (k₁ : Ω) * y)) (v.1 ((k₁ : Ω) * y)) := v.1.map_sub _ _
      _ < max (v.1 x) (v.1 y) := max_lt h1 hky
  exact lt_irrefl (max (v.1 x) (v.1 y)) (max_lt hx_lt hy_lt)

/-- At any place `v : CurvePlace Ω` and any `k : ℤ`, `v(x + k * y) ≤ max (v x) (v y)`. -/
theorem valuation_add_mul_le_max
    {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]
    (v : CurvePlace Ω) (x y : Ω) (k : ℤ) :
    v.1 (x + (k : Ω) * y) ≤ max (v.1 x) (v.1 y) := by
  have hv_k_le : v.1 (k : Ω) ≤ 1 := by
    by_cases hk : k = 0
    · simp [hk]
    · have hk_alg : (k : AlgebraicNumbers) ≠ 0 := fun h0 => hk (Int.cast_eq_zero.mp h0)
      have hmap : algebraMap AlgebraicNumbers Ω (k : AlgebraicNumbers) = (k : Ω) :=
        map_intCast (algebraMap AlgebraicNumbers Ω) k
      rw [← hmap, v.2.2 _ hk_alg]
  refine le_trans (v.1.map_add _ _) (max_le (le_max_left _ _) ?_)
  rw [map_mul]
  calc v.1 (k : Ω) * v.1 y
      ≤ 1 * v.1 y := mul_le_mul_of_nonneg_right hv_k_le zero_le
    _ = v.1 y := one_mul _
    _ ≤ max (v.1 x) (v.1 y) := le_max_right _ _

/-- For any integer `k : ℤ`, the set of poles of `(x + k y, x + (k + 1) y)` equals the set of
poles of `(x, y)` at every `CurvePlace Ω`. -/
theorem pole_shear_iff
    {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]
    (v : CurvePlace Ω) (x y : Ω) (k : ℤ) :
    (1 < v.1 (x + (k : Ω) * y) ∨ 1 < v.1 (x + ((k + 1 : ℤ) : Ω) * y)) ↔
      (1 < v.1 x ∨ 1 < v.1 y) := by
  constructor
  · intro h
    rcases h with h1 | h2
    · have := lt_of_lt_of_le h1 (valuation_add_mul_le_max v x y k)
      exact lt_max_iff.mp this
    · have := lt_of_lt_of_le h2 (valuation_add_mul_le_max v x y (k + 1))
      exact lt_max_iff.mp this
  · intro h
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h1, h2⟩
    have hm : 1 < max (v.1 x) (v.1 y) := lt_max_iff.mpr h
    have hlt1 : v.1 (x + (k : Ω) * y) < max (v.1 x) (v.1 y) := lt_of_le_of_lt h1 hm
    have hlt2 : v.1 (x + ((k + 1 : ℤ) : Ω) * y) < max (v.1 x) (v.1 y) := lt_of_le_of_lt h2 hm
    have heq := valuation_add_mul_lt_max_unique v x y hlt1 hlt2
    omega

/-- **Pigeonhole shear selection**: Given any finite set `S : Finset (CurvePlace Ω)` of size
`S.card ≤ r`, there exists `j < r + 1` (so `k = 2 * j ≤ 2 * r`) such that at every `v ∈ S`,
both `x + k * y` and `x + (k + 1) * y` achieve `max (v x) (v y)`. -/
theorem exists_good_shear_of_finset
    {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]
    (S : Finset (CurvePlace Ω)) (r : ℕ) (hS : S.card ≤ r) (x y : Ω) :
    ∃ j : ℕ, j < r + 1 ∧
      ∀ v ∈ S,
        v.1 (x + ((2 * (j : ℤ) : ℤ) : Ω) * y) = max (v.1 x) (v.1 y) ∧
        v.1 (x + ((2 * (j : ℤ) + 1 : ℤ) : Ω) * y) = max (v.1 x) (v.1 y) := by
  classical
  let badPair : CurvePlace Ω → Finset ℕ := fun v =>
    (Finset.range (r + 1)).filter fun j =>
      v.1 (x + ((2 * (j : ℤ) : ℤ) : Ω) * y) < max (v.1 x) (v.1 y) ∨
      v.1 (x + ((2 * (j : ℤ) + 1 : ℤ) : Ω) * y) < max (v.1 x) (v.1 y)
  have hcard1 : ∀ v ∈ S, (badPair v).card ≤ 1 := by
    intro v _
    refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
    simp only [badPair, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    rcases hj₁.2 with h1 | h1 <;> rcases hj₂.2 with h2 | h2
    · have := valuation_add_mul_lt_max_unique v x y h1 h2; omega
    · have := valuation_add_mul_lt_max_unique v x y h1 h2; omega
    · have := valuation_add_mul_lt_max_unique v x y h1 h2; omega
    · have := valuation_add_mul_lt_max_unique v x y h1 h2; omega
  let badAll : Finset ℕ := S.biUnion badPair
  have hbad_card : badAll.card ≤ r := by
    calc badAll.card
        ≤ ∑ v ∈ S, (badPair v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ S, 1 := Finset.sum_le_sum hcard1
      _ = S.card := by simp
      _ ≤ r := hS
  have hlt : badAll.card < (Finset.range (r + 1)).card := by
    rw [Finset.card_range]; omega
  obtain ⟨j, hj_mem, hj_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨j, Finset.mem_range.mp hj_mem, fun v hv => ?_⟩
  have hnot_bad : j ∉ badPair v := fun h => hj_not (Finset.mem_biUnion.mpr ⟨v, hv, h⟩)
  simp only [badPair, Finset.mem_filter, hj_mem, true_and, not_or, not_lt] at hnot_bad
  exact ⟨le_antisymm (valuation_add_mul_le_max v x y (2 * (j : ℤ))) hnot_bad.1,
         le_antisymm (valuation_add_mul_le_max v x y (2 * (j : ℤ) + 1)) hnot_bad.2⟩

/-! ### 2. Inverse Shear, Automorphism, Degree and Nonsingularity Preservation -/

/-- Inverse unimodular shear `(x, y) ↦ ((k + 1) x - k y, y - x)` on `ℤ[X, Y]`. -/
def unShearPoly (k : ℤ) (h : IntBivPoly) : IntBivPoly :=
  MvPolynomial.aeval
    ![MvPolynomial.C (k + 1) * varX - MvPolynomial.C k * varY, varY - varX] h

theorem unShearPoly_shearPoly (k : ℤ) (g : IntBivPoly) :
    unShearPoly k (shearPoly k g) = g := by
  unfold unShearPoly shearPoly
  have hhom :
      (MvPolynomial.aeval
        ![MvPolynomial.C (k + 1) * varX - MvPolynomial.C k * varY, varY - varX]).toRingHom.comp
        (MvPolynomial.aeval
          ![varX + MvPolynomial.C k * varY, varX + MvPolynomial.C (k + 1) * varY]).toRingHom =
      RingHom.id IntBivPoly := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; fin_cases i <;> simp [varX, varY] <;> ring
  exact RingHom.congr_fun hhom g

theorem shearPoly_unShearPoly (k : ℤ) (h : IntBivPoly) :
    shearPoly k (unShearPoly k h) = h := by
  unfold unShearPoly shearPoly
  have hhom :
      (MvPolynomial.aeval
        ![varX + MvPolynomial.C k * varY, varX + MvPolynomial.C (k + 1) * varY]).toRingHom.comp
        (MvPolynomial.aeval
          ![MvPolynomial.C (k + 1) * varX - MvPolynomial.C k * varY, varY - varX]).toRingHom =
      RingHom.id IntBivPoly := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; fin_cases i <;> simp [varX, varY] <;> ring
  exact RingHom.congr_fun hhom h

theorem totalDegree_unShearPoly_le (k : ℤ) (h : IntBivPoly) :
    (unShearPoly k h).totalDegree ≤ h.totalDegree := by
  unfold unShearPoly
  have hX : (MvPolynomial.C (k + 1) * varX - MvPolynomial.C k * varY).totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C]; simp [varX]
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C]; simp [varY]
  have hY : (varY - varX).totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
    · simp [varY]
    · simp [varX]
  have h1 := totalDegree_compose_le h
    (MvPolynomial.C (k + 1) * varX - MvPolynomial.C k * varY) (varY - varX)
  have hmax : max 1 (max (MvPolynomial.C (k + 1) * varX - MvPolynomial.C k * varY).totalDegree
      (varY - varX).totalDegree) ≤ 1 :=
    max_le le_rfl (max_le hX hY)
  exact le_trans h1 (by simpa using Nat.mul_le_mul_left h.totalDegree hmax)

theorem totalDegree_shearPoly_eq (k : ℤ) (g : IntBivPoly) :
    (shearPoly k g).totalDegree = g.totalDegree := by
  refine le_antisymm (totalDegree_shearPoly_le k g) ?_
  calc g.totalDegree
      = (unShearPoly k (shearPoly k g)).totalDegree := by rw [unShearPoly_shearPoly]
    _ ≤ (shearPoly k g).totalDegree := totalDegree_unShearPoly_le k _

/-- The unimodular shear induces a ring automorphism on `ℚ̄[X, Y]`. -/
def shearRingEquivAlg (k : ℤ) :
    MvPolynomial (Fin 2) AlgebraicNumbers ≃+* MvPolynomial (Fin 2) AlgebraicNumbers :=
  let fwd := (MvPolynomial.aeval
    ![MvPolynomial.X 0 + MvPolynomial.C (k : AlgebraicNumbers) * MvPolynomial.X 1,
      MvPolynomial.X 0 + MvPolynomial.C ((k + 1 : ℤ) : AlgebraicNumbers) * MvPolynomial.X 1]).toRingHom
  let bwd := (MvPolynomial.aeval
    ![MvPolynomial.C ((k + 1 : ℤ) : AlgebraicNumbers) * MvPolynomial.X 0 -
        MvPolynomial.C (k : AlgebraicNumbers) * MvPolynomial.X 1,
      MvPolynomial.X 1 - MvPolynomial.X 0]).toRingHom
  have hbf : bwd.comp fwd = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [fwd, bwd]
    · intro i; fin_cases i <;> simp [fwd, bwd] <;> ring
  have hfb : fwd.comp bwd = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [fwd, bwd]
    · intro i; fin_cases i <;> simp [fwd, bwd] <;> ring
  { toFun := fwd
    invFun := bwd
    left_inv := RingHom.congr_fun hbf
    right_inv := RingHom.congr_fun hfb
    map_mul' := map_mul fwd
    map_add' := map_add fwd }

theorem toAlgClosure_shearPoly (k : ℤ) (g : IntBivPoly) :
    toAlgClosure (shearPoly k g) = shearRingEquivAlg k (toAlgClosure g) := by
  unfold toAlgClosure shearPoly shearRingEquivAlg
  have hhom :
      (MvPolynomial.map (Int.castRingHom AlgebraicNumbers)).comp
        (MvPolynomial.aeval
          ![varX + MvPolynomial.C k * varY, varX + MvPolynomial.C (k + 1) * varY]).toRingHom =
      (MvPolynomial.aeval
        ![MvPolynomial.X 0 + MvPolynomial.C (k : AlgebraicNumbers) * MvPolynomial.X 1,
          MvPolynomial.X 0 + MvPolynomial.C ((k + 1 : ℤ) : AlgebraicNumbers) * MvPolynomial.X 1]).toRingHom.comp
        (MvPolynomial.map (Int.castRingHom AlgebraicNumbers)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; fin_cases i <;> simp [varX, varY]
  exact RingHom.congr_fun hhom g

private lemma ringEquiv_irreducible_iff {R : Type*} [CommRing R] (e : R ≃+* R) (p : R) :
    Irreducible (e p) ↔ Irreducible p := by
  constructor
  · intro ⟨hnu, hmul⟩
    refine ⟨fun hu => hnu (hu.map e.toMonoidHom), fun a b hab => ?_⟩
    have heab : e p = e a * e b := by rw [hab, map_mul]
    rcases hmul heab with ha | hb
    · left; simpa [e.symm_apply_apply] using ha.map e.symm.toMonoidHom
    · right; simpa [e.symm_apply_apply] using hb.map e.symm.toMonoidHom
  · intro ⟨hnu, hmul⟩
    refine ⟨fun hu => hnu (by simpa [e.symm_apply_apply] using hu.map e.symm.toMonoidHom),
      fun a b hab => ?_⟩
    have hp : p = e.symm a * e.symm b := by
      have := congrArg e.symm hab
      simpa [e.symm_apply_apply, map_mul] using this
    rcases hmul hp with ha | hb
    · left; simpa [e.apply_symm_apply] using ha.map e.toMonoidHom
    · right; simpa [e.apply_symm_apply] using hb.map e.toMonoidHom

theorem isAbsIrreducible_shearPoly_iff (k : ℤ) (g : IntBivPoly) :
    IsAbsIrreducible (shearPoly k g) ↔ IsAbsIrreducible g := by
  unfold IsAbsIrreducible
  rw [toAlgClosure_shearPoly]
  exact ringEquiv_irreducible_iff (shearRingEquivAlg k) (toAlgClosure g)

/-- Chain rule for partial derivatives under `shearPoly k`. -/
theorem evalInt_pderiv_shearPoly (k : ℤ) (g : IntBivPoly) (u v : ℤ) :
    evalInt (MvPolynomial.pderiv 0 (shearPoly k g)) u v =
      evalInt (MvPolynomial.pderiv 0 g) (u + k * v) (u + (k + 1) * v) +
      evalInt (MvPolynomial.pderiv 1 g) (u + k * v) (u + (k + 1) * v) ∧
    evalInt (MvPolynomial.pderiv 1 (shearPoly k g)) u v =
      k * evalInt (MvPolynomial.pderiv 0 g) (u + k * v) (u + (k + 1) * v) +
      (k + 1) * evalInt (MvPolynomial.pderiv 1 g) (u + k * v) (u + (k + 1) * v) := by
  induction g using MvPolynomial.induction_on with
  | C c =>
    have h0 : shearPoly k (MvPolynomial.C c) = MvPolynomial.C c := by
      unfold shearPoly; simp
    rw [h0]
    simp [evalInt]
  | add p q ihp ihq =>
    have hadd : shearPoly k (p + q) = shearPoly k p + shearPoly k q := by
      unfold shearPoly; exact map_add _ p q
    rw [hadd, map_add, map_add, map_add, map_add]
    simp only [evalInt, map_add] at ihp ihq ⊢
    constructor <;> linarith [ihp.1, ihp.2, ihq.1, ihq.2]
  | mul_X p i ih =>
    have hmul : shearPoly k (p * MvPolynomial.X i) =
        shearPoly k p * shearPoly k (MvPolynomial.X i) := by
      unfold shearPoly; exact map_mul _ p _
    rw [hmul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
    have hX : ∀ j : Fin 2, shearPoly k (MvPolynomial.X j) =
        if j = 0 then varX + MvPolynomial.C k * varY
        else varX + MvPolynomial.C (k + 1) * varY := by
      intro j; fin_cases j <;> simp [shearPoly]
    have hev := evalInt_shearPoly k p u v
    unfold evalInt at hev ih ⊢
    fin_cases i
    · dsimp only
      have hX0 : shearPoly k (MvPolynomial.X 0) = varX + MvPolynomial.C k * varY := by
        simpa using hX 0
      change _ ∧ _; rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hX0]
      simp only [map_add, map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
        MvPolynomial.pderiv_C, varX, varY, MvPolynomial.eval_X,
        MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        zero_mul, mul_zero, mul_one, add_zero, zero_add]
      rw [ih.1, ih.2, hev]
      constructor <;> ring
    · dsimp only
      have hX1 : shearPoly k (MvPolynomial.X 1) = varX + MvPolynomial.C (k + 1) * varY := by
        simpa using hX 1
      change _ ∧ _; rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hX1]
      simp only [map_add, map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
        MvPolynomial.pderiv_C, MvPolynomial.pderiv_one, varX, varY, MvPolynomial.eval_X,
        MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        map_one, zero_mul, mul_zero, mul_one, add_zero, zero_add]
      rw [ih.1, ih.2, hev]
      constructor <;> ring

theorem isNonsingularIntZero_shearPoly_iff (k : ℤ) (g : IntBivPoly) (u v : ℤ) :
    IsNonsingularIntZero (shearPoly k g) u v ↔
      IsNonsingularIntZero g (u + k * v) (u + (k + 1) * v) := by
  unfold IsNonsingularIntZero
  rw [evalInt_shearPoly]
  obtain ⟨hd0, hd1⟩ := evalInt_pderiv_shearPoly k g u v
  rw [hd0, hd1]
  set gx := evalInt (MvPolynomial.pderiv 0 g) (u + k * v) (u + (k + 1) * v)
  set gy := evalInt (MvPolynomial.pderiv 1 g) (u + k * v) (u + (k + 1) * v)
  constructor
  · rintro ⟨hz, hne⟩
    refine ⟨hz, ?_⟩
    by_contra h0
    push Not at h0
    rcases hne with h | h <;> apply h <;> rw [h0.1, h0.2] <;> ring
  · rintro ⟨hz, hne⟩
    refine ⟨hz, ?_⟩
    by_contra h0
    push Not at h0
    have hgx : gx = 0 := by linear_combination (k + 1) * h0.1 - h0.2
    have hgy : gy = 0 := by linear_combination h0.2 - k * h0.1
    rcases hne with h | h
    · exact h hgx
    · exact h hgy

/-! ### 3. Coefficient Height Bound for `shearPoly k g` -/

theorem shearPoly_eq_linSubst (k : ℤ) (g : IntBivPoly) :
    shearPoly k g = linSubst 1 k 1 (k + 1) g := by
  unfold shearPoly linSubst
  congr 1
  ext i; fin_cases i <;> simp [varX, varY]

/-- Coefficient bound for `linSubst p q r s g` on an arbitrary (not necessarily homogeneous)
polynomial `g ∈ ℤ[X, Y]`. -/
theorem maxCoeff2_linSubst_any_le (p q r s : ℤ) (g : IntBivPoly) :
    maxCoeff2 (linSubst p q r s g) ≤
      (g.totalDegree + 1) ^ 2 *
        (p.natAbs + q.natAbs + r.natAbs + s.natAbs + 1) ^ g.totalDegree * maxCoeff2 g := by
  have h := maxCoeff2_linSubst_le p q r s g
  have hmul : (g.totalDegree + 1) ^ 2 * maxCoeff2 g *
      (p.natAbs + q.natAbs + r.natAbs + s.natAbs + 1) ^ g.totalDegree =
      (g.totalDegree + 1) ^ 2 *
        (p.natAbs + q.natAbs + r.natAbs + s.natAbs + 1) ^ g.totalDegree * maxCoeff2 g := by ring
  rwa [hmul] at h

theorem maxCoeff2_shearPoly_le (k : ℤ) (g : IntBivPoly) :
    maxCoeff2 (shearPoly k g) ≤
      (g.totalDegree + 1) ^ 2 * (2 * k.natAbs + 4) ^ g.totalDegree * maxCoeff2 g := by
  rw [shearPoly_eq_linSubst]
  have h := maxCoeff2_linSubst_any_le 1 k 1 (k + 1) g
  have hS : Int.natAbs 1 + k.natAbs + Int.natAbs 1 + (k + 1).natAbs + 1 ≤ 2 * k.natAbs + 4 := by
    have hk1 : (k + 1).natAbs ≤ k.natAbs + 1 := Int.natAbs_add_le k 1
    omega
  exact le_trans h (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS _)))

/-! ### 4. Pullback of `CanonicalParam (shearPoly k g)` to `CanonicalParam g` -/

/-- Pull back a `CanonicalParam (shearPoly k g)` to a `CanonicalParam g` via
`(A', B', C') = (A + k B, A + (k + 1) B, C)`, preserving the exact `CanonicalDenom` parameters
and covering every integer point whose sheared preimage is covered. -/
def canonicalParam_of_shear (k : ℤ) (g : IntBivPoly) (cp : CanonicalParam (shearPoly k g)) :
    CanonicalParam g :=
  let A' : IntBivPoly := cp.A + MvPolynomial.C k * cp.B
  let B' : IntBivPoly := cp.A + MvPolynomial.C (k + 1) * cp.B
  have hA'_eval : ∀ u v : ℤ, evalInt A' u v = evalInt cp.A u v + k * evalInt cp.B u v := by
    intro u v; simp [A', evalInt]
  have hB'_eval : ∀ u v : ℤ, evalInt B' u v = evalInt cp.A u v + (k + 1) * evalInt cp.B u v := by
    intro u v; simp [B', evalInt]
  have hdvd_back : ∀ u v : ℤ,
      evalInt cp.C u v ∣ evalInt A' u v → evalInt cp.C u v ∣ evalInt B' u v →
      evalInt cp.C u v ∣ evalInt cp.A u v ∧ evalInt cp.C u v ∣ evalInt cp.B u v := by
    intro u v hA' hB'
    rw [hA'_eval] at hA'
    rw [hB'_eval] at hB'
    have hB : evalInt cp.C u v ∣ evalInt cp.B u v := by
      have hsub := dvd_sub hB' hA'
      have heq : evalInt cp.A u v + (k + 1) * evalInt cp.B u v -
          (evalInt cp.A u v + k * evalInt cp.B u v) = evalInt cp.B u v := by ring
      rwa [heq] at hsub
    have hA : evalInt cp.C u v ∣ evalInt cp.A u v := by
      have hsub := dvd_sub hA' (dvd_mul_of_dvd_right hB k)
      have heq : evalInt cp.A u v + k * evalInt cp.B u v - k * evalInt cp.B u v =
          evalInt cp.A u v := by ring
      rwa [heq] at hsub
    exact ⟨hA, hB⟩
  have hA'_deg : A'.totalDegree ≤ cp.m := by
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le cp.hA_deg ?_)
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]; exact cp.hB_deg
  have hB'_deg : B'.totalDegree ≤ cp.m := by
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le cp.hA_deg ?_)
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]; exact cp.hB_deg
  have hon' : ∀ u v : ℤ, evalInt cp.C u v ≠ 0 →
      evalInt cp.C u v ∣ evalInt A' u v → evalInt cp.C u v ∣ evalInt B' u v →
      evalInt g (evalInt A' u v / evalInt cp.C u v) (evalInt B' u v / evalInt cp.C u v) = 0 := by
    intro u v hC hA' hB'
    obtain ⟨hA, hB⟩ := hdvd_back u v hA' hB'
    obtain ⟨qx, hqx⟩ := hA
    obtain ⟨qy, hqy⟩ := hB
    have hqA' : evalInt A' u v / evalInt cp.C u v = qx + k * qy := by
      rw [hA'_eval, hqx, hqy]
      have : evalInt cp.C u v * qx + k * (evalInt cp.C u v * qy) =
          evalInt cp.C u v * (qx + k * qy) := by ring
      rw [this, Int.mul_ediv_cancel_left _ hC]
    have hqB' : evalInt B' u v / evalInt cp.C u v = qx + (k + 1) * qy := by
      rw [hB'_eval, hqx, hqy]
      have : evalInt cp.C u v * qx + (k + 1) * (evalInt cp.C u v * qy) =
          evalInt cp.C u v * (qx + (k + 1) * qy) := by ring
      rw [this, Int.mul_ediv_cancel_left _ hC]
    rw [hqA', hqB', ← evalInt_shearPoly]
    have hqx' : evalInt cp.A u v / evalInt cp.C u v = qx := by
      rw [hqx, Int.mul_ediv_cancel_left _ hC]
    have hqy' : evalInt cp.B u v / evalInt cp.C u v = qy := by
      rw [hqy, Int.mul_ediv_cancel_left _ hC]
    rw [← hqx', ← hqy']
    exact cp.hon u v hC ⟨qx, hqx⟩ ⟨qy, hqy⟩
  { m := cp.m
    hm := cp.hm
    A := A'
    B := B'
    C := cp.C
    hA_deg := hA'_deg
    hB_deg := hB'_deg
    hC_deg := cp.hC_deg
    hon := hon'
    denom := match cp.denom with
      | .singleLinear c K hc hK hC hbez hnc =>
          .singleLinear c K hc hK hC
            (fun u v hcop hA' hB' => by
              obtain ⟨hA, hB⟩ := hdvd_back u v hA' hB'
              exact hbez u v hcop hA hB)
            (fun v M u₀ hv hM => by
              obtain ⟨t₁, t₂, hne⟩ := hnc v M u₀ hv hM
              refine ⟨t₁, t₂, ?_⟩
              by_contra h0
              push Not at h0
              rcases h0 with ⟨h1, h2⟩
              rw [hA'_eval, hA'_eval] at h1
              rw [hB'_eval, hB'_eval] at h2
              rcases hne with h | h
              · apply h; linear_combination (k + 1) * h1 - k * h2
              · apply h; linear_combination h2 - h1)
      | .splitLinear c Ku Kv a b hc hKu hKv ha hb hab hC hbez =>
          .splitLinear c Ku Kv a b hc hKu hKv ha hb hab hC
            (fun u v hcop hA' hB' => by
              obtain ⟨hA, hB⟩ := hdvd_back u v hA' hB'
              exact hbez u v hcop hA hB)
      | .imagQuad c D K e hc hD hK he hC hbez =>
          .imagQuad c D K e hc hD hK he hC
            (fun u v hcop hA' hB' => by
              obtain ⟨hA, hB⟩ := hdvd_back u v hA' hB'
              exact hbez u v hcop hA hB)
      | .realQuad c D K e hc hD hns hK he hC hbez hnc =>
          .realQuad c D K e hc hD hns hK he hC
            (fun u v hcop hA' hB' => by
              obtain ⟨hA, hB⟩ := hdvd_back u v hA' hB'
              exact hbez u v hcop hA hB)
            (fun M a b lam hM hlam hinf => by
              obtain ⟨z₁, w₁, z₂, w₂, hp1, hp2, hne⟩ := hnc M a b lam hM hlam hinf
              refine ⟨z₁, w₁, z₂, w₂, hp1, hp2, ?_⟩
              by_contra h0
              push Not at h0
              rcases h0 with ⟨h1, h2⟩
              rw [hA'_eval, hA'_eval] at h1
              rw [hB'_eval, hB'_eval] at h2
              rcases hne with h | h
              · apply h; linear_combination (k + 1) * h1 - k * h2
              · apply h; linear_combination h2 - h1) }

/-- Bit-size bound for `canonicalParam_of_shear`: increases `cp.bitSize` by at most
`2 * (maxCoeff2 cp.A).size + 2 * (maxCoeff2 cp.B).size + 2 * k.natAbs.size + 12`,
in particular at most `3 * cp.bitSize + 2 * k.natAbs.size + 12`. -/
theorem bitSize_canonicalParam_of_shear_le (k : ℤ) (g : IntBivPoly)
    (cp : CanonicalParam (shearPoly k g)) :
    (canonicalParam_of_shear k g cp).bitSize ≤
      3 * cp.bitSize + 2 * k.natAbs.size + 12 := by
  have hmc_add : ∀ (c : ℤ) (P Q : IntBivPoly),
      maxCoeff2 (P + MvPolynomial.C c * Q) ≤ maxCoeff2 P + c.natAbs * maxCoeff2 Q := by
    intro c P Q
    unfold maxCoeff2
    refine Finset.sup_le fun e _ => ?_
    have hadd : (P + MvPolynomial.C c * Q).coeff e = P.coeff e + (MvPolynomial.C c * Q).coeff e := by simp
    rw [hadd, MvPolynomial.coeff_C_mul]
    calc (P.coeff e + c * Q.coeff e).natAbs
        ≤ (P.coeff e).natAbs + (c * Q.coeff e).natAbs := Int.natAbs_add_le _ _
      _ = (P.coeff e).natAbs + c.natAbs * (Q.coeff e).natAbs := by rw [Int.natAbs_mul]
      _ ≤ maxCoeff2 P + c.natAbs * maxCoeff2 Q :=
          Nat.add_le_add (natAbs_coeff_le_maxCoeff2 P e)
            (Nat.mul_le_mul_left _ (natAbs_coeff_le_maxCoeff2 Q e))
  have hA'_sz : (maxCoeff2 (cp.A + MvPolynomial.C k * cp.B)).size ≤
      (maxCoeff2 cp.A).size + (maxCoeff2 cp.B).size + k.natAbs.size + 3 := by
    refine le_trans (Nat.size_le_size (hmc_add k cp.A cp.B)) ?_
    have h1 := nat_size_add_le (maxCoeff2 cp.A) (k.natAbs * maxCoeff2 cp.B)
    have h2 := nat_size_mul_le k.natAbs (maxCoeff2 cp.B)
    omega
  have hB'_sz : (maxCoeff2 (cp.A + MvPolynomial.C (k + 1) * cp.B)).size ≤
      (maxCoeff2 cp.A).size + (maxCoeff2 cp.B).size + k.natAbs.size + 5 := by
    refine le_trans (Nat.size_le_size (hmc_add (k + 1) cp.A cp.B)) ?_
    have h1 := nat_size_add_le (maxCoeff2 cp.A) ((k + 1).natAbs * maxCoeff2 cp.B)
    have h2 := nat_size_mul_le (k + 1).natAbs (maxCoeff2 cp.B)
    have hk1 : (k + 1).natAbs.size ≤ k.natAbs.size + 2 := by
      have hka : (k + 1).natAbs ≤ k.natAbs + 1 := Int.natAbs_add_le k 1
      refine le_trans (Nat.size_le_size hka) ?_
      have hadd := nat_size_add_le k.natAbs 1
      have h1s : (1 : ℕ).size = 1 := by decide
      omega
    omega
  have hden : (canonicalParam_of_shear k g cp).denom.paramBitSize = cp.denom.paramBitSize := by
    unfold canonicalParam_of_shear
    cases h : cp.denom <;> simp [CanonicalDenom.paramBitSize]
  have hbit_eq : (canonicalParam_of_shear k g cp).bitSize =
      cp.m + (maxCoeff2 (cp.A + MvPolynomial.C k * cp.B)).size +
        (maxCoeff2 (cp.A + MvPolynomial.C (k + 1) * cp.B)).size +
        cp.denom.paramBitSize + 1 := by
    rw [CanonicalParam.bitSize, hden]
    rfl
  rw [hbit_eq, CanonicalParam.bitSize]
  omega

/-- Coprime coverage transfer for `canonicalParam_of_shear`. -/
theorem cover_canonicalParam_of_shear (k : ℤ) (g : IntBivPoly)
    (cp : CanonicalParam (shearPoly k g))
    (x y : ℤ)
    (hcov : ∃ u v : ℤ, IsCoprime u v ∧
      evalInt cp.C u v ≠ 0 ∧
      evalInt cp.C u v ∣ evalInt cp.A u v ∧
      evalInt cp.C u v ∣ evalInt cp.B u v ∧
      (k + 1) * x - k * y = evalInt cp.A u v / evalInt cp.C u v ∧
      y - x = evalInt cp.B u v / evalInt cp.C u v) :
    let cp' := canonicalParam_of_shear k g cp
    ∃ u v : ℤ, IsCoprime u v ∧
      evalInt cp'.C u v ≠ 0 ∧
      evalInt cp'.C u v ∣ evalInt cp'.A u v ∧
      evalInt cp'.C u v ∣ evalInt cp'.B u v ∧
      x = evalInt cp'.A u v / evalInt cp'.C u v ∧
      y = evalInt cp'.B u v / evalInt cp'.C u v := by
  obtain ⟨u, v, hcop, hC, hA, hB, hx', hy'⟩ := hcov
  refine ⟨u, v, hcop, hC, ?_, ?_, ?_, ?_⟩
  · change evalInt cp.C u v ∣ evalInt (cp.A + MvPolynomial.C k * cp.B) u v
    simp only [evalInt, map_add, map_mul, MvPolynomial.eval_C]
    exact dvd_add hA (dvd_mul_of_dvd_right hB k)
  · change evalInt cp.C u v ∣ evalInt (cp.A + MvPolynomial.C (k + 1) * cp.B) u v
    simp only [evalInt, map_add, map_mul, MvPolynomial.eval_C]
    exact dvd_add hA (dvd_mul_of_dvd_right hB (k + 1))
  · change x = evalInt (cp.A + MvPolynomial.C k * cp.B) u v / evalInt cp.C u v
    obtain ⟨qx, hqx⟩ := hA
    obtain ⟨qy, hqy⟩ := hB
    have h1 : (k + 1) * x - k * y = qx := by
      rw [hx', hqx, Int.mul_ediv_cancel_left _ hC]
    have h2 : y - x = qy := by
      rw [hy', hqy, Int.mul_ediv_cancel_left _ hC]
    simp only [evalInt, map_add, map_mul, MvPolynomial.eval_C]
    change x = (evalInt cp.A u v + k * evalInt cp.B u v) / evalInt cp.C u v
    rw [hqx, hqy]
    have hmul : evalInt cp.C u v * qx + k * (evalInt cp.C u v * qy) =
        evalInt cp.C u v * (qx + k * qy) := by ring
    rw [hmul, Int.mul_ediv_cancel_left _ hC]
    linear_combination h1 + k * h2
  · change y = evalInt (cp.A + MvPolynomial.C (k + 1) * cp.B) u v / evalInt cp.C u v
    obtain ⟨qx, hqx⟩ := hA
    obtain ⟨qy, hqy⟩ := hB
    have h1 : (k + 1) * x - k * y = qx := by
      rw [hx', hqx, Int.mul_ediv_cancel_left _ hC]
    have h2 : y - x = qy := by
      rw [hy', hqy, Int.mul_ediv_cancel_left _ hC]
    simp only [evalInt, map_add, map_mul, MvPolynomial.eval_C]
    change y = (evalInt cp.A u v + (k + 1) * evalInt cp.B u v) / evalInt cp.C u v
    rw [hqx, hqy]
    have hmul : evalInt cp.C u v * qx + (k + 1) * (evalInt cp.C u v * qy) =
        evalInt cp.C u v * (qx + (k + 1) * qy) := by ring
    rw [hmul, Int.mul_ediv_cancel_left _ hC]
    linear_combination h1 + (k + 1) * h2

end Smale5
