/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Rational.Conductor
import Smale5.Rational.System

/-! # Effective rational-point parametrization in a full-degree chart
The local branch constraints from Clause3Assembly give a parametrization
with explicit height bounds on all three polynomials.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.Paper
open Polynomial

open scoped Classical
private abbrev QbarC := AlgebraicNumbers
private abbrev QbarFunC := RatFunc AlgebraicNumbers
/-- Coefficient vector of a `QbarC`-ternary form of degree `k` on the `ternMonoms k` basis. -/
private noncomputable def vecOfTernPolyQbar (k : ℕ) (P : MvPolynomial (Fin 3) QbarC) :
    Fin (ternMonoms k).card → QbarC :=
  fun j => P.coeff (ternMonomEquiv k j).1

private lemma ternPolyOfVecQbar_vecOfTernPolyQbar {k : ℕ} {P : MvPolynomial (Fin 3) QbarC}
    (hP : P.IsHomogeneous k) :
    ternPolyOfVecQbar k (vecOfTernPolyQbar k P) = P := by
  ext e
  unfold ternPolyOfVecQbar vecOfTernPolyQbar
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ j : Fin (ternMonoms k).card,
      (MvPolynomial.monomial (ternMonomEquiv k j).1 (P.coeff (ternMonomEquiv k j).1)).coeff e =
      if (ternMonomEquiv k j).1 = e then P.coeff e else 0 := by
    intro j
    rw [MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · rfl
  simp_rw [hterm]
  by_cases he : e ∈ ternMonoms k
  · obtain ⟨j₀, hj₀⟩ := (ternMonomEquiv k).surjective ⟨e, he⟩
    have hj₀_eq : (ternMonomEquiv k j₀).1 = e := congrArg Subtype.val hj₀
    have huniq : ∀ j : Fin (ternMonoms k).card, (ternMonomEquiv k j).1 = e ↔ j = j₀ := by
      intro j
      constructor
      · intro h
        have hsub : ternMonomEquiv k j = ⟨e, he⟩ := Subtype.ext h
        exact (ternMonomEquiv k).injective (hsub.trans hj₀.symm)
      · rintro rfl; exact hj₀_eq
    simp_rw [huniq]
    rw [Finset.sum_ite_eq']
    simp
  · have hno : ∀ j : Fin (ternMonoms k).card, (ternMonomEquiv k j).1 ≠ e := fun j h =>
      he (h ▸ (ternMonomEquiv k j).2)
    have hzero : ∀ j : Fin (ternMonoms k).card,
        (if (ternMonomEquiv k j).1 = e then P.coeff e else 0) = 0 :=
      fun j => ite_eq_right (fun h => False.elim (hno j h))
    simp_rw [hzero]
    rw [Finset.sum_const_zero]
    symm
    by_contra hne
    have hdeg := hP hne
    have he_mem : e ∈ ternMonoms k := by
      rw [mem_ternMonoms_iff]
      have hsum : e 0 + e 1 + e 2 = ∑ i : Fin 3, e i := by
        rw [Fin.sum_univ_three]
      rw [hsum]
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg
    exact he he_mem

private lemma ternPolyOfVecQbar_vecOfTernPoly_cast {k : ℕ} {P : IntTernPoly}
    (hP : P.IsHomogeneous k) :
    ternPolyOfVecQbar k (fun j => ((vecOfTernPoly k P j : ℚ) : QbarC)) =
      P.map (Int.castRingHom QbarC) := by
  have hmap_hom : (P.map (Int.castRingHom QbarC)).IsHomogeneous k := hP.map (Int.castRingHom QbarC)
  have hvec : (fun j => ((vecOfTernPoly k P j : ℚ) : QbarC)) =
      vecOfTernPolyQbar k (P.map (Int.castRingHom QbarC)) := by
    ext j
    unfold vecOfTernPoly vecOfTernPolyQbar
    rw [MvPolynomial.coeff_map]
    simp
  rw [hvec, ternPolyOfVecQbar_vecOfTernPolyQbar hmap_hom]

/-- Over the algebraically closed field `QbarC`, a nonzero polynomial `D` divides `f` iff
`(X - C r)^(D.rootMultiplicity r) ∣ f` for every root `r ∈ D.roots.toFinset`. -/
private lemma dvd_of_forall_rootMultiplicity_dvd {D f : Polynomial QbarC} (hD : D ≠ 0)
    (h : ∀ r ∈ D.roots.toFinset, (Polynomial.X - Polynomial.C r) ^ D.rootMultiplicity r ∣ f) :
    D ∣ f := by
  have hsplit : D = Polynomial.C D.leadingCoeff * (D.roots.map fun a => Polynomial.X - Polynomial.C a).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.splits D).natDegree_eq_card_roots.symm).symm
  have hprod_eq : (D.roots.map fun a => Polynomial.X - Polynomial.C a).prod =
      ∏ r ∈ D.roots.toFinset, (Polynomial.X - Polynomial.C r) ^ D.rootMultiplicity r := by
    have hroots_prod : ∀ s : Multiset QbarC,
        (s.map fun a => Polynomial.X - Polynomial.C a).prod =
        ∏ r ∈ s.toFinset, (Polynomial.X - Polynomial.C r) ^ (Multiset.count r s) := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, ih]
        by_cases ha : a ∈ s.toFinset
        · have htf : (a ::ₘ s).toFinset = s.toFinset := by
            ext x
            simp only [Multiset.mem_toFinset, Multiset.mem_cons] at ha ⊢
            exact ⟨fun hx => hx.elim (fun h => h ▸ ha) id, fun hx => Or.inr hx⟩
          rw [htf]
          have h1 := Finset.mul_prod_erase s.toFinset
            (fun r => (Polynomial.X - Polynomial.C r) ^ Multiset.count r (a ::ₘ s)) ha
          have h2 := Finset.mul_prod_erase s.toFinset
            (fun r => (Polynomial.X - Polynomial.C r) ^ Multiset.count r s) ha
          rw [← h1, ← h2, Multiset.count_cons_self, pow_succ', mul_assoc]
          congr 2
          apply Finset.prod_congr rfl
          intro x hx
          have hne : x ≠ a := (Finset.mem_erase.mp hx).1
          rw [Multiset.count_cons_of_ne hne]
        · have ha_not : a ∉ s := fun h => ha (Multiset.mem_toFinset.mpr h)
          have htf : (a ::ₘ s).toFinset = insert a s.toFinset := by
            ext x; simp [Multiset.mem_toFinset]
          rw [htf, Finset.prod_insert ha, Multiset.count_cons_self,
            Multiset.count_eq_zero.mpr ha_not, pow_one]
          congr 1
          apply Finset.prod_congr rfl
          intro x hx
          have hne : x ≠ a := fun h => ha (h ▸ hx)
          rw [Multiset.count_cons_of_ne hne]
    rw [hroots_prod D.roots]
    apply Finset.prod_congr rfl
    intro r _
    rw [Polynomial.count_roots D]
  have hcop : Set.Pairwise (D.roots.toFinset : Set QbarC) fun r₁ r₂ =>
      IsCoprime ((Polynomial.X - Polynomial.C r₁) ^ D.rootMultiplicity r₁)
        ((Polynomial.X - Polynomial.C r₂) ^ D.rootMultiplicity r₂) := by
    intro r₁ _ r₂ _ hne
    have hlin : IsCoprime (Polynomial.X - Polynomial.C r₁) (Polynomial.X - Polynomial.C r₂) := by
      refine ⟨Polynomial.C ((r₂ - r₁)⁻¹), Polynomial.C ((r₁ - r₂)⁻¹), ?_⟩
      have hne1 : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hne.symm
      have hne2 : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hne
      have hneg : (r₁ - r₂)⁻¹ = -(r₂ - r₁)⁻¹ := by
        rw [← inv_neg, neg_sub]
      calc Polynomial.C (r₂ - r₁)⁻¹ * (Polynomial.X - Polynomial.C r₁) +
              Polynomial.C (r₁ - r₂)⁻¹ * (Polynomial.X - Polynomial.C r₂)
          = Polynomial.C (r₂ - r₁)⁻¹ * (Polynomial.X - Polynomial.C r₁) -
              Polynomial.C (r₂ - r₁)⁻¹ * (Polynomial.X - Polynomial.C r₂) := by
            rw [hneg, map_neg]; ring
        _ = Polynomial.C (r₂ - r₁)⁻¹ * Polynomial.C (r₂ - r₁) := by
            rw [map_sub]; ring
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hne1, map_one]
    exact (hlin.pow_left).pow_right
  have hprod_dvd : (∏ r ∈ D.roots.toFinset, (Polynomial.X - Polynomial.C r) ^ D.rootMultiplicity r) ∣ f :=
    Finset.prod_dvd_of_coprime hcop h
  obtain ⟨q, hq⟩ := hprod_dvd
  have hlc : D.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hD
  refine ⟨Polynomial.C D.leadingCoeff⁻¹ * q, ?_⟩
  calc f = (∏ r ∈ D.roots.toFinset, (Polynomial.X - Polynomial.C r) ^ D.rootMultiplicity r) * q := hq
    _ = Polynomial.C D.leadingCoeff *
          (∏ r ∈ D.roots.toFinset, (Polynomial.X - Polynomial.C r) ^ D.rootMultiplicity r) *
          (Polynomial.C D.leadingCoeff⁻¹ * q) := by
        have hinv : Polynomial.C D.leadingCoeff * Polynomial.C D.leadingCoeff⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hlc, map_one]
        calc (∏ r ∈ D.roots.toFinset, (Polynomial.X - Polynomial.C r) ^ D.rootMultiplicity r) * q
            = 1 * ((∏ r ∈ D.roots.toFinset, (Polynomial.X - Polynomial.C r) ^ D.rootMultiplicity r) * q) := by
              rw [one_mul]
          _ = (Polynomial.C D.leadingCoeff * Polynomial.C D.leadingCoeff⁻¹) *
                ((∏ r ∈ D.roots.toFinset, (Polynomial.X - Polynomial.C r) ^ D.rootMultiplicity r) * q) := by
              rw [hinv]
          _ = _ := by ring
    _ = D * (Polynomial.C D.leadingCoeff⁻¹ * q) := by rw [← hprod_eq, ← hsplit]

set_option maxHeartbeats 1200000 in
theorem bounded_fullY (hEis : BranchCommonDenomHyp) :
    ∃ C_fy e_fy : ℕ,
      ∀ (g : IntBivPoly),
        IsAbsIrreducible g →
        1 ≤ g.degreeOf 0 →
        1 ≤ g.degreeOf 1 →
        3 ≤ g.totalDegree →
        g.coeff (Finsupp.single 1 g.totalDegree) ≠ 0 →
        IsNonhyperbolic g →
        (∃ x₀ y₀ : ℚ, SmoothRat g x₀ y₀) →
        BoundedForms g (C_fy * ((encodeDense g).length + 1) ^ e_fy) := by
  obtain ⟨C_blk, e_blk, hBlk⟩ := exists_branch_alg_block hEis
  set C_A : ℕ := 16 * (C_blk * 3 ^ e_blk + 8)
  set e_A : ℕ := e_blk + 4
  refine ⟨adjointPolyConst C_A, e_A + 10, ?_⟩
  intro g hg hdegX hdegY hd3 hYd hnh ⟨x₀, y₀, hns⟩
  set d : ℕ := g.totalDegree
  have htd : g.totalDegree = d := rfl
  obtain ⟨A, B, C, D_cond, t₀, hA_deg, hB_deg, hC_deg, hC_ne, hD_ne, hC_roots_le, hbp, htr, hadj,
    hon, hF_zero, hC_t₀, hx₀, hy₀, hD_t₀, hDinf_t₀, hD_deg, hDinf_deg, hF₁_eq, _hD_dvd_pderiv⟩ :=
    rational_conductor hg hdegX hdegY htd hd3 hYd hnh hns
  set D_inf : Polynomial QbarC := canonInfDivisor C
  set D_full : Polynomial QbarC := D_cond * D_inf
  have hDinf_ne : D_inf ≠ 0 := canonInfDivisor_ne_zero C
  have hDfull_ne : D_full ≠ 0 := mul_ne_zero hD_ne hDinf_ne
  set S_roots : Finset QbarC := D_full.roots.toFinset
  set T : ℕ := S_roots.card
  let r_enum : Fin T ≃ S_roots := S_roots.equivFin.symm
  -- Choose the algebraic block `(f_r, θ_r, P_r)` at every root `r ∈ S_roots`
  have hBlk_at : ∀ t : Fin T,
      ∃ (f_r : ℤ[X]) (θ_r : QbarC)
        (P_r : Fin (d ^ 2) → Fin (ternMonoms (d - 1)).card → ℤ[X]),
        1 ≤ f_r.natDegree ∧ f_r.natDegree ≤ 2 * d ^ 3 ∧
        Irreducible (f_r.map (Int.castRingHom ℚ)) ∧
        Squarefree (f_r.map (Int.castRingHom QbarC)) ∧
        (f_r.map (Int.castRingHom QbarC)).eval θ_r = 0 ∧
        (∀ i j, (P_r i j).natDegree ≤ 2 * d ^ 3) ∧
        (maxCoeff1 f_r).size ≤ C_blk * (d + (max 1 (maxCoeff2 g)).size + 1) ^ e_blk ∧
        (∀ i j b, ((P_r i j).coeff b).natAbs.size ≤
          C_blk * (d + (max 1 (maxCoeff2 g)).size + 1) ^ e_blk) ∧
        (∀ w : Fin (ternMonoms (d - 1)).card → QbarC,
          (∀ i : Fin (d ^ 2),
            ∑ j : Fin (ternMonoms (d - 1)).card,
              ((P_r i j).map (Int.castRingHom QbarC)).eval θ_r * w j = 0) ↔
          (Polynomial.X - Polynomial.C (r_enum t).1) ^ D_full.rootMultiplicity (r_enum t).1 ∣
            MvPolynomial.aeval ![A, B, C] (ternPolyOfVecQbar (d - 1) w)) ∧
        (∀ w : Fin (ternMonoms (d - 1)).card → QbarC,
          D_full ∣ MvPolynomial.aeval ![A, B, C] (ternPolyOfVecQbar (d - 1) w) →
          ∀ θ : QbarC, (f_r.map (Int.castRingHom QbarC)).eval θ = 0 →
          ∀ i : Fin (d ^ 2),
            ∑ j : Fin (ternMonoms (d - 1)).card,
              ((P_r i j).map (Int.castRingHom QbarC)).eval θ * w j = 0) :=
    fun t => hBlk g d A B C D_cond (r_enum t).1 hg hdegX hdegY htd hd3 hYd
      hA_deg hB_deg hC_deg hC_roots_le hbp htr hadj hon hF_zero hD_ne hD_deg hF₁_eq (r_enum t).2
  choose f_fam θ_fam P_fam hf_pos hf_le hf_irred hf_sqf hθ_root hP_deg hf_sz hP_sz hiff_r hgal_r
    using hBlk_at
  -- Stack into a single integer matrix `A_mat`
  set A_mat : Matrix (Fin (T * (d ^ 2 * (2 * d ^ 3)))) (Fin (ternMonoms (d - 1)).card) ℤ :=
    stackAlgBlocksToIntMatrix (D_max := 2 * d ^ 3) (2 * d ^ 3) f_fam P_fam
  set B_sz : ℕ := C_blk * (d + (max 1 (maxCoeff2 g)).size + 1) ^ e_blk
  set H_blk : ℕ := 2 ^ B_sz
  set H_A : ℕ := algBlockEntryBound (2 * d ^ 3) H_blk H_blk
  have hHf_le : ∀ t, maxCoeff1 (f_fam t) ≤ H_blk := fun t =>
    le_of_lt (Nat.size_le.mp (hf_sz t))
  have hHp_le : ∀ t i j b, ((P_fam t i j).coeff b).natAbs ≤ H_blk := fun t i j b =>
    le_of_lt (Nat.size_le.mp (hP_sz t i j b))
  have hA_bound : ∀ i j, (A_mat i j).natAbs ≤ H_A :=
    stackAlgBlocks_entry_bound f_fam hHf_le P_fam hHp_le
  -- Bound `H_A.size ≤ C_A * ((encodeDense g).length + 1) ^ e_A`
  set L : ℕ := (encodeDense g).length + 1
  have hL_pos : 1 ≤ L := Nat.succ_pos _
  have hd_le_L : d ≤ L := le_trans (Machine.totalDegree_le_encodeDense_length g) (Nat.le_succ _)
  have hmc_le_L : (max 1 (maxCoeff2 g)).size ≤ L := by
    rcases max_choice 1 (maxCoeff2 g) with h | h
    · rw [h]
      have h1s : (1 : ℕ).size = 1 := by decide
      omega
    · rw [h]
      exact le_trans (maxCoeff2_size_le_encodeDense_length g) (Nat.le_succ _)
  have hbase_le : d + (max 1 (maxCoeff2 g)).size + 1 ≤ 3 * L := by omega
  have hBsz_le : B_sz ≤ C_blk * 3 ^ e_blk * L ^ e_blk := by
    calc B_sz = C_blk * (d + (max 1 (maxCoeff2 g)).size + 1) ^ e_blk := rfl
      _ ≤ C_blk * (3 * L) ^ e_blk := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase_le e_blk)
      _ = C_blk * 3 ^ e_blk * L ^ e_blk := by rw [mul_pow]; ring
  have hHblk_pos : 1 ≤ H_blk := Nat.one_le_two_pow
  have hHblk_sz : H_blk.size ≤ B_sz + 1 := by
    have hlt : H_blk < 2 ^ (B_sz + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self B_sz)
    exact Nat.size_le.mpr hlt
  have hHA_size : H_A.size ≤ C_A * L ^ e_A := by
    have h1 := size_algBlockEntryBound_le (2 * d ^ 3) H_blk H_blk
    have hmax1 : max 1 H_blk = H_blk := max_eq_right hHblk_pos
    rw [hmax1] at h1
    have hdeg_sz : (2 * d ^ 3 + 1).size ≤ 2 * L ^ 3 + 1 := by
      refine le_trans (nat_size_le_self _) ?_
      have : d ^ 3 ≤ L ^ 3 := Nat.pow_le_pow_left hd_le_L 3
      omega
    have h2d3 : 2 * d ^ 3 ≤ 2 * L ^ 3 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hd_le_L 3)
    have hmul_term : (2 * d ^ 3) * (2 * H_blk.size + 3) ≤
        (2 * L ^ 3) * (2 * (C_blk * 3 ^ e_blk * L ^ e_blk + 1) + 3) := by
      exact Nat.mul_le_mul h2d3 (by omega)
    have hL_e : L ^ e_blk ≤ L ^ e_A := Nat.pow_le_pow_right hL_pos (by omega)
    have hL3 : L ^ 3 ≤ L ^ e_A := Nat.pow_le_pow_right hL_pos (by omega)
    have h1L : 1 ≤ L ^ e_A := Nat.pow_pos hL_pos
    have hLe3 : L ^ 3 * L ^ e_blk ≤ L ^ e_A := by
      rw [← pow_add]; exact Nat.pow_le_pow_right hL_pos (by omega)
    have hmul_exp : (2 * L ^ 3) * (2 * (C_blk * 3 ^ e_blk * L ^ e_blk + 1) + 3) =
        4 * (C_blk * 3 ^ e_blk) * (L ^ 3 * L ^ e_blk) + 10 * L ^ 3 := by ring
    have hmul_le : (2 * d ^ 3) * (2 * H_blk.size + 3) ≤
        (4 * (C_blk * 3 ^ e_blk) + 10) * L ^ e_A := by
      calc (2 * d ^ 3) * (2 * H_blk.size + 3)
          ≤ 4 * (C_blk * 3 ^ e_blk) * (L ^ 3 * L ^ e_blk) + 10 * L ^ 3 := hmul_exp ▸ hmul_term
        _ ≤ 4 * (C_blk * 3 ^ e_blk) * L ^ e_A + 10 * L ^ e_A :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hLe3) (Nat.mul_le_mul_left 10 hL3)
        _ = (4 * (C_blk * 3 ^ e_blk) + 10) * L ^ e_A := by ring
    have hHblk_le : H_blk.size ≤ (C_blk * 3 ^ e_blk + 1) * L ^ e_A := by
      calc H_blk.size ≤ C_blk * 3 ^ e_blk * L ^ e_blk + 1 := by omega
        _ ≤ C_blk * 3 ^ e_blk * L ^ e_A + L ^ e_A :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hL_e) h1L
        _ = (C_blk * 3 ^ e_blk + 1) * L ^ e_A := by ring
    have hdeg_le : (2 * d ^ 3 + 1).size ≤ 3 * L ^ e_A := by
      calc (2 * d ^ 3 + 1).size ≤ 2 * L ^ 3 + 1 := hdeg_sz
        _ ≤ 2 * L ^ e_A + L ^ e_A := Nat.add_le_add (Nat.mul_le_mul_left 2 hL3) h1L
        _ = 3 * L ^ e_A := by ring
    have hcoeff : 5 * (C_blk * 3 ^ e_blk) + 15 ≤ C_A := by dsimp only [C_A]; omega
    calc H_A.size
        ≤ (2 * d ^ 3 + 1).size + H_blk.size + (2 * d ^ 3) * (2 * H_blk.size + 3) + 1 := h1
      _ ≤ 3 * L ^ e_A + (C_blk * 3 ^ e_blk + 1) * L ^ e_A +
            (4 * (C_blk * 3 ^ e_blk) + 10) * L ^ e_A + L ^ e_A := by
          exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hdeg_le hHblk_le) hmul_le) h1L
      _ = (5 * (C_blk * 3 ^ e_blk) + 15) * L ^ e_A := by ring
      _ ≤ C_A * L ^ e_A := Nat.mul_le_mul_right _ hcoeff
  -- Rational kernel dimension `≥ 3` via `exists_conductor_divisor_with_adjunction`
  have hker_dim : 3 ≤ Module.finrank ℚ
      (LinearMap.ker (Matrix.mulVecLin (A_mat.map (Int.castRingHom ℚ)))) := by
    obtain ⟨D_cond', hD'_ne, _hF0', hF1', _hF2', hsurj⟩ :=
      exists_conductor_divisor_with_adjunction hg htd (by omega) hYd (by omega : 1 ≤ d) (le_refl d)
        hA_deg hB_deg hC_deg hbp htr hadj hon
    -- `D_cond' = D_cond` since both satisfy `F₁(A, B, C) = D * (C * A' - A * C')` and `C * A' - A * C' ≠ 0`
    have hW1_ne : C * Polynomial.derivative A - A * Polynomial.derivative C ≠ 0 := by
      intro h0
      have hF1_zero : MvPolynomial.aeval ![A, B, C]
          (MvPolynomial.pderiv 1 ((homogBiv g d).map (Int.castRingHom QbarC))) = 0 := by
        rw [hF₁_eq, h0, mul_zero]
      -- Contradicts `htr` via `C * A' - A * C' = 0` → `A/C` has derivative `0`
      have hcopAC : IsCoprime A C ∨ True := Or.inr trivial
      -- A vanishing Wronskian would make the rational function constant.
      have hCA_eq : C * Polynomial.derivative A = A * Polynomial.derivative C := sub_eq_zero.mp h0
      have hA_ne : A ≠ 0 := by
        intro hA0
        rw [hA0, map_zero, zero_div] at htr
        exact htr isAlgebraic_zero
      have hconst : ∃ c : QbarC, A = Polynomial.C c * C := by
        -- Divide out the common factor. Coprimality forces the reduced denominator to divide
        -- its derivative, hence to be constant in characteristic zero.
        set G := EuclideanDomain.gcd A C
        have hG_ne : G ≠ 0 := fun hG0 => hC_ne (zero_dvd_iff.mp (hG0 ▸ EuclideanDomain.gcd_dvd_right A C))
        obtain ⟨A₁, hA₁⟩ := EuclideanDomain.gcd_dvd_left A C
        obtain ⟨C₁, hC₁⟩ := EuclideanDomain.gcd_dvd_right A C
        have hC₁_ne : C₁ ≠ 0 := fun h0 => hC_ne (by rw [hC₁, h0, mul_zero])
        have hcop : IsCoprime A₁ C₁ := by
          have hbez := EuclideanDomain.gcd_eq_gcd_ab A C
          refine ⟨EuclideanDomain.gcdA A C, EuclideanDomain.gcdB A C, ?_⟩
          apply mul_left_cancel₀ hG_ne
          calc G * (EuclideanDomain.gcdA A C * A₁ + EuclideanDomain.gcdB A C * C₁)
              = G * A₁ * EuclideanDomain.gcdA A C + G * C₁ * EuclideanDomain.gcdB A C := by ring
            _ = A * EuclideanDomain.gcdA A C + C * EuclideanDomain.gcdB A C := by rw [← hA₁, ← hC₁]
            _ = G := hbez.symm
            _ = G * 1 := (mul_one G).symm
        have hwr₁ : C₁ * Polynomial.derivative A₁ = A₁ * Polynomial.derivative C₁ := by
          apply mul_left_cancel₀ (pow_ne_zero 2 hG_ne)
          have h1 : C * Polynomial.derivative A = G ^ 2 * (C₁ * Polynomial.derivative A₁) +
              G * Polynomial.derivative G * (C₁ * A₁) := by
            calc C * Polynomial.derivative A
                = (G * C₁) * Polynomial.derivative (G * A₁) := by
                  exact congrArg₂ (· * Polynomial.derivative ·) hC₁ hA₁
              _ = G ^ 2 * (C₁ * Polynomial.derivative A₁) +
                    G * Polynomial.derivative G * (C₁ * A₁) := by
                  rw [Polynomial.derivative_mul]; ring
          have h2 : A * Polynomial.derivative C = G ^ 2 * (A₁ * Polynomial.derivative C₁) +
              G * Polynomial.derivative G * (C₁ * A₁) := by
            calc A * Polynomial.derivative C
                = (G * A₁) * Polynomial.derivative (G * C₁) := by
                  exact congrArg₂ (· * Polynomial.derivative ·) hA₁ hC₁
              _ = G ^ 2 * (A₁ * Polynomial.derivative C₁) +
                    G * Polynomial.derivative G * (C₁ * A₁) := by
                  rw [Polynomial.derivative_mul]; ring
          rw [h1, h2] at hCA_eq
          exact add_right_cancel hCA_eq
        have hdvdC₁ : C₁ ∣ Polynomial.derivative C₁ :=
          hcop.symm.dvd_of_dvd_mul_left ⟨Polynomial.derivative A₁, hwr₁.symm⟩
        have hC₁_der0 : Polynomial.derivative C₁ = 0 := by
          by_contra hne
          have hle := Polynomial.natDegree_le_of_dvd hdvdC₁ hne
          have hlt := Polynomial.natDegree_derivative_lt (fun h0 => hne (by
            have hC0 : C₁ = Polynomial.C (C₁.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
            rw [hC0, Polynomial.derivative_C]))
          omega
        have hC₁_deg0 : C₁.natDegree = 0 := (Polynomial.derivative_eq_zero (p := C₁)).mp hC₁_der0
        have hA₁_der0 : Polynomial.derivative A₁ = 0 := by
          rw [hC₁_der0, mul_zero] at hwr₁
          exact (mul_eq_zero.mp hwr₁).resolve_left hC₁_ne
        have hA₁_deg0 : A₁.natDegree = 0 := (Polynomial.derivative_eq_zero (p := A₁)).mp hA₁_der0
        set a₀ : QbarC := A₁.coeff 0
        set c₀ : QbarC := C₁.coeff 0
        have hA₁C : A₁ = Polynomial.C a₀ := Polynomial.eq_C_of_natDegree_eq_zero hA₁_deg0
        have hC₁C : C₁ = Polynomial.C c₀ := Polynomial.eq_C_of_natDegree_eq_zero hC₁_deg0
        have hc₀ : c₀ ≠ 0 := fun h0 => hC₁_ne (by rw [hC₁C, h0, map_zero])
        refine ⟨a₀ * c₀⁻¹, ?_⟩
        calc A = G * A₁ := hA₁
          _ = G * Polynomial.C a₀ := by rw [hA₁C]
          _ = Polynomial.C a₀ * (Polynomial.C c₀⁻¹ * Polynomial.C c₀) * G := by
              rw [← map_mul, inv_mul_cancel₀ hc₀, map_one, mul_one, mul_comm]
          _ = Polynomial.C (a₀ * c₀⁻¹) * (G * Polynomial.C c₀) := by rw [map_mul]; ring
          _ = Polynomial.C (a₀ * c₀⁻¹) * C := by rw [← hC₁C, ← hC₁]
      obtain ⟨c, hc⟩ := hconst
      have hrat : algebraMap (Polynomial QbarC) QbarFunC A / algebraMap (Polynomial QbarC) QbarFunC C =
          algebraMap QbarC QbarFunC c := by
        rw [hc, map_mul, mul_div_cancel_right₀ _ ((map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarC)).mpr hC_ne)]
        rfl
      rw [hrat] at htr
      exact htr (isAlgebraic_algebraMap c)
    have hD_eq : D_cond' = D_cond := mul_right_cancel₀ hW1_ne (hF1'.symm.trans hF₁_eq)
    rw [hD_eq] at hsurj
    have hdeg_k : ∀ k : Fin 3, (D_inf * Polynomial.X ^ k.1).natDegree ≤ 2 * d - 2 := fun k => by
      calc (D_inf * Polynomial.X ^ k.1).natDegree
          ≤ D_inf.natDegree + (Polynomial.X ^ k.1 : Polynomial QbarC).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ (2 * d - 4) + k.1 := by
            rw [Polynomial.natDegree_X_pow]; exact Nat.add_le_add_right (le_of_eq hDinf_deg) _
        _ ≤ 2 * d - 2 := by omega
    choose P3 hP3 using fun k : Fin 3 => hsurj (D_inf * Polynomial.X ^ k.1) (hdeg_k k)
    have hP3_li : LinearIndependent QbarC P3 := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hev := congrArg (MvPolynomial.aeval ![A, B, C]) hc
      rw [map_sum, map_zero] at hev
      have hsum_eq : ∑ k : Fin 3, MvPolynomial.aeval ![A, B, C] (c k • P3 k) =
          D_full * (∑ k : Fin 3, Polynomial.C (c k) * Polynomial.X ^ k.1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [Algebra.smul_def, map_mul, AlgHom.commutes, (hP3 k).2]
        change Polynomial.C (c k) * (D_cond * (D_inf * Polynomial.X ^ k.1)) =
          (D_cond * D_inf) * (Polynomial.C (c k) * Polynomial.X ^ k.1)
        ring
      rw [hsum_eq] at hev
      have hpoly0 : ∑ k : Fin 3, Polynomial.C (c k) * Polynomial.X ^ k.1 = 0 :=
        (mul_eq_zero.mp hev).resolve_left hDfull_ne
      intro k
      have hck := congrArg (fun p : Polynomial QbarC => p.coeff k.1) hpoly0
      rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hck
      have hsingle : ∀ j : Fin 3, (Polynomial.C (c j) * Polynomial.X ^ j.1).coeff k.1 =
          if j = k then c k else 0 := by
        intro j
        rw [Polynomial.coeff_C_mul_X_pow]
        by_cases hjk : j = k
        · subst hjk; simp
        · have hne : k.1 ≠ j.1 := fun h => hjk (Fin.ext h.symm)
          simp [hjk, hne]
      simp_rw [hsingle] at hck
      simpa using hck
    let w3 : Fin 3 → (Fin (ternMonoms (d - 1)).card → QbarC) :=
      fun k => vecOfTernPolyQbar (d - 1) (P3 k)
    have hw3_li : LinearIndependent QbarC w3 := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hP_sum : ∑ k : Fin 3, c k • P3 k = 0 := by
        have h1 : ternPolyOfVecQbar (d - 1) (∑ k : Fin 3, c k • w3 k) =
            ∑ k : Fin 3, c k • P3 k := by
          have hlin : ∀ s : Finset (Fin 3),
              ternPolyOfVecQbar (d - 1) (∑ k ∈ s, c k • w3 k) =
                ∑ k ∈ s, c k • P3 k := by
            intro s
            induction s using Finset.induction_on with
            | empty =>
              simp [ternPolyOfVecQbar]
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, ternPolyOfVecQbar_add, ternPolyOfVecQbar_smul,
                ternPolyOfVecQbar_vecOfTernPolyQbar (hP3 a).1, ih, Finset.sum_insert ha,
                MvPolynomial.smul_eq_C_mul]
          exact hlin Finset.univ
        rw [hc] at h1
        have h0 : ternPolyOfVecQbar (d - 1) 0 = 0 := by simp [ternPolyOfVecQbar]
        rw [h0] at h1
        exact h1.symm
      exact Fintype.linearIndependent_iff.mp hP3_li c hP_sum
    set W : Submodule QbarC (Fin (ternMonoms (d - 1)).card → QbarC) :=
      Submodule.span QbarC (Set.range w3)
    have hW_dim : 3 ≤ Module.finrank QbarC W := by
      rw [finrank_span_eq_card hw3_li, Fintype.card_fin]
    have hW_dvd : ∀ w ∈ W, D_full ∣ MvPolynomial.aeval ![A, B, C] (ternPolyOfVecQbar (d - 1) w) := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨k, rfl⟩
        rw [ternPolyOfVecQbar_vecOfTernPolyQbar (hP3 k).1, (hP3 k).2]
        exact ⟨Polynomial.X ^ k.1, by dsimp only [D_full]; ring⟩
      · have h0 : ternPolyOfVecQbar (d - 1) 0 = 0 := by simp [ternPolyOfVecQbar]
        rw [h0, map_zero]; exact dvd_zero _
      · intro u v _ _ hu hv
        rw [ternPolyOfVecQbar_add, map_add]
        exact dvd_add hu hv
      · intro c u _ hu
        rw [ternPolyOfVecQbar_smul, map_mul]
        exact dvd_mul_of_dvd_right hu _
    exact finrank_ker_stackAlgBlocks_ge_of_qbar_subspace (D_max := 2 * d ^ 3) f_fam hf_pos hf_le
      hf_sqf P_fam hP_deg W hW_dim (fun w hw t θ hθ i => hgal_r t w (hW_dvd w hw) θ hθ i)
  -- Kernel divisibility: `A_mat *ᵥ vecOfTernPoly (d - 1) P = 0 → D_full ∣ P(A, B, C)`
  have hker_dvd : ∀ P : IntTernPoly, P.IsHomogeneous (d - 1) →
      Matrix.mulVec A_mat (vecOfTernPoly (d - 1) P) = 0 →
      D_full ∣ MvPolynomial.aeval ![A, B, C] (P.map (Int.castRingHom QbarC)) := by
    intro P hP_hom hzero
    let v : Fin (ternMonoms (d - 1)).card → ℚ := fun j => (vecOfTernPoly (d - 1) P j : ℚ)
    have hrat_zero : Matrix.mulVec (A_mat.map (Int.castRingHom ℚ)) v = 0 := by
      ext i
      have hi := congrFun hzero i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map_apply,
        eq_intCast] at hi ⊢
      have hcast := congrArg (Int.cast (R := ℚ)) hi
      simpa [v] using hcast
    have hall := (stackAlgBlocks_mulVec_eq_zero_iff_rat (D_max := 2 * d ^ 3)
      f_fam hf_irred hf_le θ_fam hθ_root P_fam hP_deg v).mp hrat_zero
    rw [← ternPolyOfVecQbar_vecOfTernPoly_cast hP_hom]
    apply dvd_of_forall_rootMultiplicity_dvd hDfull_ne
    intro r hr
    obtain ⟨t, ht⟩ := r_enum.surjective ⟨r, hr⟩
    have hrt : (r_enum t).1 = r := congrArg Subtype.val ht
    have hdvd_t := (hiff_r t (fun j => (v j : QbarC))).mp (hall t)
    simpa [hrt, v] using hdvd_t
  -- Degree check `(d - 1) * d ≤ (D_cond * D_inf).natDegree + 2`
  have hfull_deg : (d - 1) * d ≤ (D_cond * D_inf).natDegree + 2 := by
    rw [Polynomial.natDegree_mul hD_ne hDinf_ne, hD_deg, hDinf_deg]
    have h1 : (d - 1) * (d - 2) + 2 * (d - 1) = (d - 1) * d := by
      rw [mul_comm 2 (d - 1), ← mul_add, Nat.sub_add_cancel (by omega : 2 ≤ d)]
    omega
  exact bounded_of_full_divisor hg hdegX hdegY hnh htd hd3
    (by omega : 1 ≤ d) (le_refl d) hns.1 hA_deg hB_deg hC_deg hC_ne hD_ne hDinf_ne
    (Or.inl htr) hon hC_t₀ hx₀ hy₀ hD_t₀ hDinf_t₀ hfull_deg A_mat hA_bound hHA_size
    hker_dim hker_dvd

end Smale5.Paper
