/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Paper.Lemma4
import Smale5.Complexity.Theorem2FromClause3

/-! # From the manuscript's rational-point parametrization to short integral witnesses

The form height and degree bounds are uniform in the equation. No bound
on the point supplied to Lemma 4 enters the calculation. -/
set_option autoImplicit false
namespace Smale5.Paper

-- Elementary bit estimates adapted from Smale5.Geometry.AdjointBitSizePoly.
private lemma nat_size_max_le (a b : ℕ) : (max a b).size ≤ max a.size b.size := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact le_max_right _ _
  · rw [max_eq_left h]; exact le_max_left _ _

private lemma nat_size_max_one_le (a : ℕ) : (max 1 a).size ≤ a.size + 1 := by
  refine le_trans (nat_size_max_le 1 a) ?_
  have h1 : (1 : ℕ).size = 1 := by decide
  rw [h1]; omega

private lemma nat_size_denomFactorHeightBound_le (N H_C : ℕ) :
    (denomFactorHeightBound N H_C).size ≤
      2 * (2 * N + 1) + 4 * N * (4 * N + 2) + H_C.size + 3 := by
  unfold denomFactorHeightBound
  refine le_trans (nat_size_mul_le _ _) ?_
  refine le_trans (Nat.add_le_add (nat_size_mul_le _ _) (nat_size_max_one_le H_C)) ?_
  have h1 : ((2 * N + 1) ^ 2).size ≤ 2 * (2 * N + 1) + 1 :=
    le_trans (nat_size_pow_le _ 2) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (nat_size_le_self _)) 1)
  have h2 : ((4 * N + 2) ^ (4 * N)).size ≤ 4 * N * (4 * N + 2) + 1 :=
    le_trans (nat_size_pow_le _ _) (Nat.add_le_add_right (Nat.mul_le_mul_left _ (nat_size_le_self _)) 1)
  omega

private lemma nat_size_denomFactorHeightBoundArb_le (N H : ℕ) :
    (denomFactorHeightBoundArb N H).size ≤
      16 * N ^ 2 + 13 * N + 2 * H.size + 8 := by
  unfold denomFactorHeightBoundArb
  refine le_trans (nat_size_denomFactorHeightBound_le N ((N + 1) * H ^ 2 + 1)) ?_
  have hinner : ((N + 1) * H ^ 2 + 1).size ≤ (N + 1) + 2 * H.size + 2 := by
    refine le_trans (nat_size_add_le _ 1) ?_
    have h1 : (1 : ℕ).size = 1 := by decide
    rw [h1]
    have hmul : ((N + 1) * H ^ 2).size ≤ (N + 1) + (2 * H.size + 1) :=
      le_trans (nat_size_mul_le _ _) (Nat.add_le_add (nat_size_le_self _) (nat_size_pow_le H 2))
    omega
  nlinarith

theorem normalization_size {m H L : ℕ} (hm : 1 ≤ m) (hmL : m ≤ L) (hh : H.size ≤ L) :
    canonicalParamBitSizeBoundArb m H ≤ 512 * L ^ 3 := by
  have hl : 1 ≤ L := hm.trans hmL
  have hl2 : L ≤ L^2 := by nlinarith
  have hl3 : L^2 ≤ L^3 := Nat.pow_le_pow_right hl (by decide)
  have hm2 := Nat.pow_le_pow_left hmL 2
  have hden : (denomFactorHeightBoundArb m H).size ≤ 39 * L^2 :=
    (nat_size_denomFactorHeightBoundArb_le _ _).trans (by omega)
  have hprod : (7*m+4) * (denomFactorHeightBoundArb m H).size ≤ 429 * L^3 := by
    calc
      _ ≤ (11 * L) * (39 * L^2) := Nat.mul_le_mul (by omega) hden
      _ = _ := by ring
  unfold canonicalParamBitSizeBoundArb
  omega

/-- A lift to a primitive pair on the original base-point-free parametrization. -/
theorem Forms.lift {g : IntBivPoly} {m H : ℕ} (p : Forms g m H)
    (hg : IsAbsIrreducible g) (hx : 1 ≤ g.degreeOf 0) (hy : 1 ≤ g.degreeOf 1)
    {x y : ℤ} (hs : IsNonsingularIntZero g x y) :
    ∃ u v : ℤ, IsCoprime u v ∧ evalInt p.C u v ≠ 0 ∧
      evalInt p.A u v = x * evalInt p.C u v ∧ evalInt p.B u v = y * evalInt p.C u v :=
  birational_basepointFree_surj_on_nonsingular hg hx hy p.positive p.homA p.homB p.homC
    p.generic p.free (aeval_toAlgClosure_eq_zero_of_pullback3 le_rfl p.generic p.onCurve)
    p.birational hs

theorem Forms.cover {g : IntBivPoly} {m H L : ℕ} (p : Forms g m H)
    (hg : IsAbsIrreducible g) (hx : 1 ≤ g.degreeOf 0) (hy : 1 ≤ g.degreeOf 1)
    (hn : IsNonhyperbolic g) (hm : m ≤ L) (hh : H.size ≤ L) :
    ∃ cp : CanonicalParam g, cp.bitSize ≤ 512 * L^3 ∧
      ∀ x y : ℤ, IsNonsingularIntZero g x y →
        ∃ u v : ℤ, IsCoprime u v ∧ evalInt cp.C u v ≠ 0 ∧
          evalInt cp.C u v ∣ evalInt cp.A u v ∧ evalInt cp.C u v ∣ evalInt cp.B u v ∧
          x = evalInt cp.A u v / evalInt cp.C u v ∧
          y = evalInt cp.B u v / evalInt cp.C u v := by
  have hc : p.C ≠ 0 := by
    intro hz
    exact p.generic (by rw [hz]; simp [dehomog])
  have hon := (onCurve_of_remove_basepoints (G := 1) le_rfl one_ne_zero
    (one_mul p.A).symm (one_mul p.B).symm (one_mul p.C).symm p.onCurve).2
  have hinf := placesAtInf_le_two_of_birational_param hg hx hy hn
    (transcendental_or_of_adjoin_eq_top p.birational) p.birational
    (aeval_toAlgClosure_eq_zero_of_pullback3 le_rfl p.generic p.onCurve)
  obtain ⟨cp,hsize,hcov⟩ := canonicalParam_of_step4_placesAtInf_le_two_surj_arbDeg
    p.positive p.homA p.homB p.homC hc p.heightA p.heightB p.heightC hon p.free
    p.nonconstant hinf
  refine ⟨cp,hsize.trans (normalization_size p.positive hm hh),fun x y hs => ?_⟩
  obtain ⟨u,v,_,hC,hA,hB⟩ := p.lift hg hx hy hs
  obtain ⟨i,j,hij,hc',ha,hb,hx',hy'⟩ := hcov u v hC
    ⟨x,hA.trans (mul_comm _ _)⟩ ⟨y,hB.trans (mul_comm _ _)⟩
  exact ⟨i,j,hij,hc',ha,hb,by rw [hx',hA,Int.mul_ediv_cancel _ hC],
    by rw [hy',hB,Int.mul_ediv_cancel _ hC]⟩

/-- The rational point in Lemma 4 can be chosen to be the nonsingular
integer point used in the paper. All output constants are independent of it. -/
theorem clause3_of_lemma4 (h4 : Lemma4) : Clause3Hyp := by
  obtain ⟨c,e,h4⟩ := h4
  refine ⟨512*c^3,e*3,?_⟩
  intro g hg hx hy hn hs
  obtain ⟨x,y,hxy⟩ := hs
  obtain ⟨r,hr,hct⟩ := genus_eq_zero_of_isNonhyperbolic hx hy hn
  obtain ⟨m,H,p,hm,hh,_⟩ := h4 g r hct (by omega) (by omega)
    ⟨x,y,(smoothRat_int_iff _ _ _).mpr hxy⟩
  obtain ⟨cp,hsize,hcov⟩ := p.cover hg hx hy hn hm hh
  refine ⟨cp,?_,hcov⟩
  rw [mul_pow,← pow_mul,← mul_assoc] at hsize
  exact hsize

end Smale5.Paper
