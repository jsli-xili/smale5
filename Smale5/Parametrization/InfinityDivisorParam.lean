/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Geometry.AdjointBitSizePoly
import Smale5.Geometry.AdjointKernelDimension
import Smale5.Parametrization.BirationalPoleInvariance

/-! # The divisor at infinity

The divisor retains multiplicities at infinity. Its combination with the conductor gives
the linear conditions on adjoint forms.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Smale5

open MvPolynomial Polynomial Matrix
open scoped Classical

private abbrev QbarI := AlgebraicNumbers
private abbrev QbarFunI := RatFunc AlgebraicNumbers

/-! ### 1. General Non-Squarefree Divisor → Polynomial Bit-Size `CanonicalParam g` -/

/-- **General Non-Squarefree Adjoint Matrix → Polynomial Bit-Size `CanonicalParam g`**:
Upgrades `effective_adjoint_matrix_to_canonicalParam` directly with the uniform polynomial bit-size
collapse `canonicalParamBitSizeBoundArb_adjoint_le`, accepting any nonzero divisor `D ∈ ℚ̄[t]`
(not necessarily squarefree) with `D.eval t₀ ≠ 0` and `(d - 1) * m ≤ D.natDegree + 2`. -/
theorem effective_adjoint_matrix_to_poly_canonicalParam
    {g : IntBivPoly} {d m M H_A C_A e_A : ℕ}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hnh : IsNonhyperbolic g) (hd : g.totalDegree = d) (hd3 : 3 ≤ d)
    (hm : 1 ≤ m) (hmd : m ≤ d)
    (A_mat : Matrix (Fin M) (Fin (ternMonoms (d - 1)).card) ℤ)
    (hA_bound : ∀ i j, (A_mat i j).natAbs ≤ H_A)
    (hH_A_size : H_A.size ≤ C_A * ((encodeDense g).length + 1) ^ e_A)
    (hker_dim : 3 ≤ Module.finrank ℚ
      (LinearMap.ker (Matrix.mulVecLin (A_mat.map (Int.castRingHom ℚ)))))
    {x₀ y₀ : ℤ} (hg0 : evalInt g x₀ y₀ = 0)
    {A B C D : Polynomial QbarI}
    (hA_deg : A.natDegree ≤ m) (hB_deg : B.natDegree ≤ m) (hC_deg : C.natDegree ≤ m)
    (hC_ne : C ≠ 0) (hD_ne : D ≠ 0)
    (htrans : Transcendental QbarI (algebraMap (Polynomial QbarI) QbarFunI A /
        algebraMap (Polynomial QbarI) QbarFunI C) ∨
      Transcendental QbarI (algebraMap (Polynomial QbarI) QbarFunI B /
        algebraMap (Polynomial QbarI) QbarFunI C))
    (hon : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarI) QbarFunI A / algebraMap (Polynomial QbarI) QbarFunI C,
        algebraMap (Polynomial QbarI) QbarFunI B / algebraMap (Polynomial QbarI) QbarFunI C]
      (toAlgClosure g) = 0)
    {t₀ : QbarI}
    (hC_t₀ : C.eval t₀ ≠ 0)
    (hx₀ : A.eval t₀ / C.eval t₀ = (x₀ : QbarI))
    (hy₀ : B.eval t₀ / C.eval t₀ = (y₀ : QbarI))
    (hD_t₀ : D.eval t₀ ≠ 0)
    (hD_deg : (d - 1) * m ≤ D.natDegree + 2)
    (hker_dvd : ∀ P : IntTernPoly, P.IsHomogeneous (d - 1) →
      A_mat *ᵥ vecOfTernPoly (d - 1) P = 0 →
      D ∣ MvPolynomial.aeval ![A, B, C] (P.map (Int.castRingHom QbarI))) :
    ∃ cp : CanonicalParam g,
      cp.bitSize ≤ adjointPolyConst C_A * ((encodeDense g).length + 1) ^ (e_A + 10) ∧
      ∀ x y : ℤ, IsNonsingularIntZero g x y →
        ∃ u' v' : ℤ, IsCoprime u' v' ∧
          evalInt cp.C u' v' ≠ 0 ∧
          evalInt cp.C u' v' ∣ evalInt cp.A u' v' ∧
          evalInt cp.C u' v' ∣ evalInt cp.B u' v' ∧
          x = evalInt cp.A u' v' / evalInt cp.C u' v' ∧
          y = evalInt cp.B u' v' / evalInt cp.C u' v' := by
  have hk_lt : d - 1 < d := by omega
  have h2k : d ≤ 2 * (d - 1) := by omega
  have hdeg_inv : d ≤ (d - 1) * m + 1 := by
    have : (d - 1) * 1 ≤ (d - 1) * m := Nat.mul_le_mul_left (d - 1) hm
    omega
  have hker3 : ∃ v : Fin 3 → Fin (ternMonoms (d - 1)).card → ℚ,
      LinearIndependent ℚ v ∧ ∀ i : Fin 3, A_mat.map (Int.castRingHom ℚ) *ᵥ v i = 0 :=
    exists_linIndep_kernel_of_finrank_ge A_mat hker_dim
  obtain ⟨N', cp, _, hN'_le, hbit, hsurj⟩ :=
    effective_adjoint_matrix_to_canonicalParam
      hg hdegX hdegY hnh hd (le_refl (maxCoeff2 g)) hk_lt h2k hm hdeg_inv
      A_mat hA_bound hker3 hg0
      hA_deg hB_deg hC_deg hC_ne hD_ne htrans hon
      hC_t₀ hx₀ hy₀ hD_t₀ hD_deg hker_dvd
  have hdL : d ≤ (encodeDense g).length + 1 := by
    have := Smale5.Machine.totalDegree_le_encodeDense_length g
    omega
  have hHF_size : (maxCoeff2 g).size ≤ (encodeDense g).length + 1 := by
    have := maxCoeff2_size_le_encodeDense_length g
    omega
  have hcollapse := canonicalParamBitSizeBoundArb_adjoint_le
    (d := d) (m := m) (HF := maxCoeff2 g) (H_A := H_A) (N' := N')
    (L := (encodeDense g).length + 1) (C_A := C_A) (e_A := e_A)
    hd3 hm hmd hdL hHF_size hH_A_size hN'_le
  exact ⟨cp, le_trans hbit hcollapse, hsurj⟩

/-! ### 2. Denominator Root Count `≤ 2` for Nonhyperbolic Parametrizations -/

private lemma ratFuncPlaceFin_pole_of_root_and_ne {α : QbarI} {P C : Polynomial QbarI}
    (hC_ne : C ≠ 0) (hC_root : C.eval α = 0) (hP_ne : P.eval α ≠ 0) :
    1 < (ratFuncPlaceFin α).1
      (algebraMap (Polynomial QbarI) QbarFunI P / algebraMap (Polynomial QbarI) QbarFunI C) := by
  have hP0 : P ≠ 0 := fun h => hP_ne (by rw [h, Polynomial.eval_zero])
  have hrmP : P.rootMultiplicity α = 0 := by
    rw [Polynomial.rootMultiplicity_eq_zero_iff]
    intro hr
    exact False.elim (hP_ne (Polynomial.IsRoot.def.mp hr))
  have hrmC_pos : 0 < C.rootMultiplicity α :=
    (Polynomial.rootMultiplicity_pos hC_ne).mpr (Polynomial.IsRoot.def.mpr hC_root)
  rw [map_div₀]
  rw [ratFuncPlaceFin_toRat α P hP0, ratFuncPlaceFin_toRat α C hC_ne, hrmP]
  simp only [Nat.cast_zero, neg_zero, WithZero.exp_zero]
  rw [show (1 : WithZero (Multiplicative ℤ)) / WithZero.exp (-(C.rootMultiplicity α : ℤ)) =
      WithZero.exp (C.rootMultiplicity α : ℤ) by
    rw [← WithZero.exp_zero, ← WithZero.exp_sub, zero_sub, neg_neg]]
  rw [show (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0 from WithZero.exp_zero.symm,
    WithZero.exp_lt_exp]
  omega

/-- Every root `α ∈ ℚ̄` of `C` in a basepoint-free parametrization `(A, B, C)` yields a finite
place `ratFuncPlaceFin α` at which `A / C` or `B / C` has a pole. Consequently, if the curve
has at most `2` places at infinity, then `C` has at most `2` distinct roots in `ℚ̄`. -/
theorem roots_toFinset_card_le_two_of_placesAtInf_le_two
    {A B C : Polynomial QbarI} (hC_ne : C ≠ 0)
    (hbp : ∀ t : QbarI, ¬(A.eval t = 0 ∧ B.eval t = 0 ∧ C.eval t = 0))
    (hinf : { v : CurvePlace QbarFunI |
      1 < v.1 (algebraMap (Polynomial QbarI) QbarFunI A /
        algebraMap (Polynomial QbarI) QbarFunI C) ∨
      1 < v.1 (algebraMap (Polynomial QbarI) QbarFunI B /
        algebraMap (Polynomial QbarI) QbarFunI C) }.encard ≤ 2) :
    C.roots.toFinset.card ≤ 2 := by
  classical
  have hsub : ratFuncPlaceFin '' (C.roots.toFinset : Set QbarI) ⊆
      { v : CurvePlace QbarFunI |
        1 < v.1 (algebraMap (Polynomial QbarI) QbarFunI A /
          algebraMap (Polynomial QbarI) QbarFunI C) ∨
        1 < v.1 (algebraMap (Polynomial QbarI) QbarFunI B /
          algebraMap (Polynomial QbarI) QbarFunI C) } := by
    rintro v ⟨α, hα, rfl⟩
    have hC_root : C.eval α = 0 :=
      Polynomial.IsRoot.def.mp ((Polynomial.mem_roots hC_ne).mp (Multiset.mem_toFinset.mp hα))
    by_cases hA : A.eval α = 0
    · have hB : B.eval α ≠ 0 := fun hB0 => hbp α ⟨hA, hB0, hC_root⟩
      exact Or.inr (ratFuncPlaceFin_pole_of_root_and_ne hC_ne hC_root hB)
    · exact Or.inl (ratFuncPlaceFin_pole_of_root_and_ne hC_ne hC_root hA)
  have henc : (C.roots.toFinset.card : ENat) ≤ 2 := by
    calc (C.roots.toFinset.card : ENat)
        = (C.roots.toFinset : Set QbarI).encard := (Set.encard_coe_eq_coe_finsetCard _).symm
      _ = (ratFuncPlaceFin '' (C.roots.toFinset : Set QbarI)).encard :=
          (ratFuncPlaceFin_injective.injOn.encard_image).symm
      _ ≤ _ := Set.encard_le_encard hsub
      _ ≤ 2 := hinf
  exact_mod_cast henc

/-! ### 3. Canonical Infinity Divisor `D_∞` of Degree `2 * m - 4` -/

private lemma multiset_eq_replicate_of_toFinset_eq_singleton {α : Type*} [DecidableEq α]
    (s : Multiset α) (a : α) (h : s.toFinset = {a}) :
    s = Multiset.replicate s.card a := by
  ext x
  by_cases hxa : x = a
  · subst hxa
    rw [Multiset.count_replicate_self]
    have hmem : ∀ y ∈ s, x = y := fun y hy =>
      (Finset.mem_singleton.mp (h ▸ Multiset.mem_toFinset.mpr hy)).symm
    rw [Multiset.count_eq_card.mpr hmem]
  · rw [Multiset.count_replicate, ite_eq_right (fun h => hxa h.symm)]
    rw [Multiset.count_eq_zero]
    intro hx
    have : x ∈ ({a} : Finset α) := h ▸ Multiset.mem_toFinset.mpr hx
    exact hxa (Finset.mem_singleton.mp this)

private lemma multiset_eq_add_replicate_of_toFinset_eq_pair {α : Type*} [DecidableEq α]
    (s : Multiset α) (a b : α) (hab : a ≠ b) (h : s.toFinset = {a, b}) :
    s = Multiset.replicate (s.count a) a + Multiset.replicate (s.count b) b := by
  ext x
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
  by_cases hxa : x = a
  · subst hxa
    simp [Ne.symm hab]
  · by_cases hxb : x = b
    · subst hxb
      simp [hab]
    · simp only [ite_eq_right (fun h' : a = x => hxa h'.symm),
        ite_eq_right (fun h' : b = x => hxb h'.symm), add_zero]
      rw [Multiset.count_eq_zero]
      intro hx
      have hmem : x ∈ ({a, b} : Finset α) := h ▸ Multiset.mem_toFinset.mpr hx
      rcases Finset.mem_insert.mp hmem with rfl | hmem'
      · exact hxa rfl
      · exact hxb (Finset.mem_singleton.mp hmem')

/-- **Canonical Infinity Divisor Construction (`r ∈ {1, 2}`)**:
Given any polynomial `C ∈ ℚ̄[t]` of degree `m ≥ 1` with at most `2` distinct roots in `ℚ̄` and
`C.eval t₀ ≠ 0`, there exists a nonzero polynomial `D_∞ ∈ ℚ̄[t]` supported on the roots of `C`
such that:
- `D_∞ ∣ C ^ 2`,
- `D_∞.eval t₀ ≠ 0`,
- `2 * m - 2 ≤ D_∞.natDegree + 2` (in fact `D_∞.natDegree = 2 * m - 4` for `m ≥ 2`, and
  `D_∞ = 1` for `m = 1`). -/
theorem exists_infinity_divisor_of_roots_card_le_two
    {C : Polynomial QbarI} {m : ℕ} (hm : 1 ≤ m) (hC_deg : C.natDegree = m)
    (hroots_card : C.roots.toFinset.card ≤ 2)
    {t₀ : QbarI} (hC_t₀ : C.eval t₀ ≠ 0) :
    ∃ D_inf : Polynomial QbarI,
      D_inf ≠ 0 ∧
      D_inf ∣ C ^ 2 ∧
      D_inf.eval t₀ ≠ 0 ∧
      2 * m - 2 ≤ D_inf.natDegree + 2 := by
  classical
  have hC_ne : C ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hC_deg; omega
  have hsplit : C.Splits := IsAlgClosed.splits C
  have hC_prod : C = Polynomial.C C.leadingCoeff *
      (C.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod :=
    hsplit.eq_prod_roots
  have hcard_roots : C.roots.card = m := by
    rw [hsplit.natDegree_eq_card_roots] at hC_deg
    exact hC_deg
  have hpos_toFinset : 1 ≤ C.roots.toFinset.card := by
    have hne : C.roots ≠ 0 := by
      intro h0
      rw [h0, Multiset.card_zero] at hcard_roots
      omega
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hne
    exact Finset.one_le_card.mpr ⟨r, Multiset.mem_toFinset.mpr hr⟩
  have hcases : C.roots.toFinset.card = 1 ∨ C.roots.toFinset.card = 2 := by omega
  rcases hcases with h1 | h2
  · -- Case `r = 1`: `C = lc(C) * (X - α₁)^m`, take `D_inf = (X - α₁)^(2m - 4)`.
    obtain ⟨α₁, hα₁_eq⟩ := Finset.card_eq_one.mp h1
    have hroots_eq : C.roots = Multiset.replicate m α₁ := by
      have := multiset_eq_replicate_of_toFinset_eq_singleton C.roots α₁ hα₁_eq
      rwa [hcard_roots] at this
    have hC_eq : C = Polynomial.C C.leadingCoeff * (Polynomial.X - Polynomial.C α₁) ^ m := by
      conv_lhs => rw [hC_prod]
      rw [hroots_eq, Multiset.map_replicate, Multiset.prod_replicate]
    have hα₁_ne_t₀ : t₀ - α₁ ≠ 0 := by
      intro h0
      have ht₀ : t₀ = α₁ := sub_eq_zero.mp h0
      apply hC_t₀
      rw [ht₀]
      conv_lhs => rw [hC_eq]
      simp [zero_pow (by omega : m ≠ 0)]
    refine ⟨(Polynomial.X - Polynomial.C α₁) ^ (2 * m - 4), ?_, ?_, ?_, ?_⟩
    · exact pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α₁)
    · rw [hC_eq, mul_pow, ← pow_mul, mul_comm m 2]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega : 2 * m - 4 ≤ 2 * m)) _
    · rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact pow_ne_zero _ hα₁_ne_t₀
    · rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      omega
  · -- Case `r = 2`: `C = lc(C) * (X - α₁)^e₁ * (X - α₂)^e₂`,
    -- take `D_inf = (X - α₁)^(2e₁ - 2) * (X - α₂)^(2e₂ - 2)`.
    obtain ⟨α₁, α₂, hne, hpair⟩ := Finset.card_eq_two.mp h2
    set e₁ : ℕ := C.roots.count α₁
    set e₂ : ℕ := C.roots.count α₂
    have hroots_eq : C.roots = Multiset.replicate e₁ α₁ + Multiset.replicate e₂ α₂ :=
      multiset_eq_add_replicate_of_toFinset_eq_pair C.roots α₁ α₂ hne hpair
    have he_sum : e₁ + e₂ = m := by
      have := congrArg Multiset.card hroots_eq
      rw [hcard_roots, Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate] at this
      exact this.symm
    have he₁_pos : 1 ≤ e₁ := by
      have hmem : α₁ ∈ C.roots :=
        Multiset.mem_toFinset.mp (hpair ▸ Finset.mem_insert_self α₁ {α₂})
      exact Nat.pos_of_ne_zero (mt Multiset.count_eq_zero.mp (not_not.mpr hmem))
    have he₂_pos : 1 ≤ e₂ := by
      have hmem : α₂ ∈ C.roots :=
        Multiset.mem_toFinset.mp (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self α₂))
      exact Nat.pos_of_ne_zero (mt Multiset.count_eq_zero.mp (not_not.mpr hmem))
    have hC_eq : C = Polynomial.C C.leadingCoeff *
        ((Polynomial.X - Polynomial.C α₁) ^ e₁ * (Polynomial.X - Polynomial.C α₂) ^ e₂) := by
      conv_lhs => rw [hC_prod]
      rw [hroots_eq, Multiset.map_add, Multiset.prod_add,
        Multiset.map_replicate, Multiset.map_replicate,
        Multiset.prod_replicate, Multiset.prod_replicate]
    have hα₁_ne_t₀ : t₀ - α₁ ≠ 0 := by
      intro h0
      have ht₀ : t₀ = α₁ := sub_eq_zero.mp h0
      apply hC_t₀
      rw [ht₀]
      conv_lhs => rw [hC_eq]
      simp [zero_pow (by omega : e₁ ≠ 0)]
    have hα₂_ne_t₀ : t₀ - α₂ ≠ 0 := by
      intro h0
      have ht₀ : t₀ = α₂ := sub_eq_zero.mp h0
      apply hC_t₀
      rw [ht₀]
      conv_lhs => rw [hC_eq]
      simp [zero_pow (by omega : e₂ ≠ 0)]
    let p₁ : Polynomial QbarI := (Polynomial.X - Polynomial.C α₁) ^ (2 * e₁ - 2)
    let p₂ : Polynomial QbarI := (Polynomial.X - Polynomial.C α₂) ^ (2 * e₂ - 2)
    have hp₁_ne : p₁ ≠ 0 := pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α₁)
    have hp₂_ne : p₂ ≠ 0 := pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α₂)
    refine ⟨p₁ * p₂, mul_ne_zero hp₁_ne hp₂_ne, ?_, ?_, ?_⟩
    · rw [hC_eq, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm e₁ 2, mul_comm e₂ 2]
      exact dvd_mul_of_dvd_right
        (mul_dvd_mul (pow_dvd_pow _ (by omega : 2 * e₁ - 2 ≤ 2 * e₁))
          (pow_dvd_pow _ (by omega : 2 * e₂ - 2 ≤ 2 * e₂))) _
    · rw [Polynomial.eval_mul]
      exact mul_ne_zero
        (by rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
            exact pow_ne_zero _ hα₁_ne_t₀)
        (by rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
            exact pow_ne_zero _ hα₂_ne_t₀)
    · rw [Polynomial.natDegree_mul hp₁_ne hp₂_ne,
        Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one,
        Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      omega

/-! ### 4. Master Nonhyperbolic Parametrization + Full Divisor `D_adj * D_∞` -/

/-- **Exact-Degree Parametrization with Full Adjoint + Infinity Divisor**:
For any nonhyperbolic absolutely irreducible `g ∈ ℤ[X, Y]` with `1 ≤ deg_X g`, `1 ≤ deg_Y g`,
and a nonsingular integer point `(x₀, y₀)`, produces an exact-degree (`1 ≤ m ≤ d`) basepoint-free
birational parametrization `(A, B, C)` with `C.natDegree = m`, finite lift `t₀` of `(x₀, y₀)`,
Wronskian conductor `D_adj`, and canonical infinity divisor `D_∞ ∣ C ^ 2` such that `D = D_adj * D_∞`
avoids `t₀` and satisfies `(d - 1) * m ≤ (D_adj * D_∞).natDegree + 2`. -/
theorem nonhyperbolic_exists_exact_deg_param_and_full_divisor
    {g : IntBivPoly} (hg : IsAbsIrreducible g)
    (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hnh : IsNonhyperbolic g)
    {x₀ y₀ : ℤ} (hns : IsNonsingularIntZero g x₀ y₀) :
    let d := g.totalDegree
    let F : MvPolynomial (Fin 3) QbarI := (homogBiv g d).map (Int.castRingHom QbarI)
    ∃ (m : ℕ) (A B C D_adj D_inf : Polynomial QbarI) (t₀ : QbarI),
      1 ≤ m ∧ m ≤ d ∧
      A.natDegree ≤ m ∧ B.natDegree ≤ m ∧ C.natDegree = m ∧
      C ≠ 0 ∧ D_adj ≠ 0 ∧ D_inf ≠ 0 ∧
      (∀ t : QbarI, ¬(A.eval t = 0 ∧ B.eval t = 0 ∧ C.eval t = 0)) ∧
      Transcendental QbarI
        (algebraMap (Polynomial QbarI) QbarFunI A / algebraMap (Polynomial QbarI) QbarFunI C) ∧
      IntermediateField.adjoin QbarI
        ({algebraMap (Polynomial QbarI) QbarFunI A / algebraMap (Polynomial QbarI) QbarFunI C,
          algebraMap (Polynomial QbarI) QbarFunI B / algebraMap (Polynomial QbarI) QbarFunI C} :
          Set QbarFunI) = ⊤ ∧
      MvPolynomial.aeval
        ![algebraMap (Polynomial QbarI) QbarFunI A / algebraMap (Polynomial QbarI) QbarFunI C,
          algebraMap (Polynomial QbarI) QbarFunI B / algebraMap (Polynomial QbarI) QbarFunI C]
        (toAlgClosure g) = 0 ∧
      C.eval t₀ ≠ 0 ∧
      A.eval t₀ / C.eval t₀ = (x₀ : QbarI) ∧
      B.eval t₀ / C.eval t₀ = (y₀ : QbarI) ∧
      D_adj.eval t₀ ≠ 0 ∧
      D_inf.eval t₀ ≠ 0 ∧
      D_inf ∣ C ^ 2 ∧
      (∀ i : Fin 3, D_adj ∣ MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv i F)) ∧
      (d - 1) * m ≤ (D_adj * D_inf).natDegree + 2 := by
  intro d F
  obtain ⟨m, A, B, C, D_adj, t₀, hm_pos, hm_le_d, hA_deg, hB_deg, hC_deg, hC_ne, hD_adj_ne,
    hbp, htr, hadj, hon, hCt₀, hx₀, hy₀, hD_adj_t₀, hD_adj_dvd, hD_adj_deg⟩ :=
    nonhyperbolic_exists_exact_deg_param_and_conductor hg hdegX hdegY hnh hns
  have hinf : { v : CurvePlace QbarFunI |
      1 < v.1 (algebraMap (Polynomial QbarI) QbarFunI A /
        algebraMap (Polynomial QbarI) QbarFunI C) ∨
      1 < v.1 (algebraMap (Polynomial QbarI) QbarFunI B /
        algebraMap (Polynomial QbarI) QbarFunI C) }.encard ≤ 2 :=
    placesAtInf_le_two_of_birational_param hg hdegX hdegY hnh (Or.inl htr) hadj hon
  have hroots_card : C.roots.toFinset.card ≤ 2 :=
    roots_toFinset_card_le_two_of_placesAtInf_le_two hC_ne hbp hinf
  obtain ⟨D_inf, hD_inf_ne, hD_inf_dvd, hD_inf_t₀, hD_inf_deg⟩ :=
    exists_infinity_divisor_of_roots_card_le_two hm_pos hC_deg hroots_card hCt₀
  have hfull_deg : (d - 1) * m ≤ (D_adj * D_inf).natDegree + 2 := by
    rw [Polynomial.natDegree_mul hD_adj_ne hD_inf_ne]
    dsimp only [d]
    omega
  exact ⟨m, A, B, C, D_adj, D_inf, t₀, hm_pos, hm_le_d, hA_deg, hB_deg, hC_deg,
    hC_ne, hD_adj_ne, hD_inf_ne, hbp, htr, hadj, hon, hCt₀, hx₀, hy₀,
    hD_adj_t₀, hD_inf_t₀, hD_inf_dvd, hD_adj_dvd, hfull_deg⟩

/-- **Full-Divisor Matrix → `NonhyperbolicParamHyp` Clause 3 Bridge (`d ≥ 3`)**:
If an integer constraint matrix `A_mat` of polynomial entry bit-size has rational kernel
dimension `≥ 3` and enforces `D_adj * D_inf ∣ P(A, B, C)` on degree-`(d - 1)` ternary forms,
then `g` admits a `CanonicalParam g` with uniform polynomial bit-size and full nonsingular
integer-point surjectivity. -/
theorem nonhyperbolic_full_divisor_matrix_to_poly_canonicalParam
    {g : IntBivPoly} {d m M H_A C_A e_A : ℕ}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hnh : IsNonhyperbolic g) (hd : g.totalDegree = d) (hd3 : 3 ≤ d)
    (hm : 1 ≤ m) (hmd : m ≤ d)
    {x₀ y₀ : ℤ} (hg0 : evalInt g x₀ y₀ = 0)
    {A B C D_adj D_inf : Polynomial QbarI}
    (hA_deg : A.natDegree ≤ m) (hB_deg : B.natDegree ≤ m) (hC_deg : C.natDegree = m)
    (hC_ne : C ≠ 0) (hD_adj_ne : D_adj ≠ 0) (hD_inf_ne : D_inf ≠ 0)
    (htrans : Transcendental QbarI (algebraMap (Polynomial QbarI) QbarFunI A /
        algebraMap (Polynomial QbarI) QbarFunI C) ∨
      Transcendental QbarI (algebraMap (Polynomial QbarI) QbarFunI B /
        algebraMap (Polynomial QbarI) QbarFunI C))
    (hon : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarI) QbarFunI A / algebraMap (Polynomial QbarI) QbarFunI C,
        algebraMap (Polynomial QbarI) QbarFunI B / algebraMap (Polynomial QbarI) QbarFunI C]
      (toAlgClosure g) = 0)
    {t₀ : QbarI}
    (hC_t₀ : C.eval t₀ ≠ 0)
    (hx₀ : A.eval t₀ / C.eval t₀ = (x₀ : QbarI))
    (hy₀ : B.eval t₀ / C.eval t₀ = (y₀ : QbarI))
    (hD_adj_t₀ : D_adj.eval t₀ ≠ 0)
    (hD_inf_t₀ : D_inf.eval t₀ ≠ 0)
    (hfull_deg : (d - 1) * m ≤ (D_adj * D_inf).natDegree + 2)
    (A_mat : Matrix (Fin M) (Fin (ternMonoms (d - 1)).card) ℤ)
    (hA_bound : ∀ i j, (A_mat i j).natAbs ≤ H_A)
    (hH_A_size : H_A.size ≤ C_A * ((encodeDense g).length + 1) ^ e_A)
    (hker_dim : 3 ≤ Module.finrank ℚ
      (LinearMap.ker (Matrix.mulVecLin (A_mat.map (Int.castRingHom ℚ)))))
    (hker_dvd : ∀ P : IntTernPoly, P.IsHomogeneous (d - 1) →
      A_mat *ᵥ vecOfTernPoly (d - 1) P = 0 →
      D_adj * D_inf ∣ MvPolynomial.aeval ![A, B, C] (P.map (Int.castRingHom QbarI))) :
    ∃ cp : CanonicalParam g,
      cp.bitSize ≤ adjointPolyConst C_A * ((encodeDense g).length + 1) ^ (e_A + 10) ∧
      ∀ x y : ℤ, IsNonsingularIntZero g x y →
        ∃ u' v' : ℤ, IsCoprime u' v' ∧
          evalInt cp.C u' v' ≠ 0 ∧
          evalInt cp.C u' v' ∣ evalInt cp.A u' v' ∧
          evalInt cp.C u' v' ∣ evalInt cp.B u' v' ∧
          x = evalInt cp.A u' v' / evalInt cp.C u' v' ∧
          y = evalInt cp.B u' v' / evalInt cp.C u' v' :=
  effective_adjoint_matrix_to_poly_canonicalParam
    hg hdegX hdegY hnh hd hd3 hm hmd
    A_mat hA_bound hH_A_size hker_dim hg0
    hA_deg hB_deg (le_of_eq hC_deg) hC_ne (mul_ne_zero hD_adj_ne hD_inf_ne)
    htrans hon hC_t₀ hx₀ hy₀
    (by rw [Polynomial.eval_mul]; exact mul_ne_zero hD_adj_t₀ hD_inf_t₀)
    hfull_deg hker_dvd

end Smale5
