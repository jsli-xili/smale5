/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.NewtonCluster

/-!
# The root at a strict corner has a proper Newton cluster in residue characteristic

Both signs of the leading-discriminant valuation comparison are covered.
The result concerns the reduction only. At a pure constant specialization the
Newton slope is positive. If a lower constant is a unit we use slope zero.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.ResidueNewton
open Polynomial

local instance {E : Type*} [Field E] (W : ValuationSubring E) :
    IsLocalRing W.toSubring := W.isLocalRing

variable {d : ℕ} (M : StrictUnitLeadingCornerModel d)

abbrev CoeffRing := (M.w.valuation M.L).valuationSubring
abbrev Constants := IsLocalRing.ResidueField (CoeffRing M)

def ReducesTo (G : Polynomial (Polynomial (Constants M))) : Prop :=
  ∀ j k, (G.coeff j).coeff k =
    if j ≤ d ∧ k < d * M.a + 1 then
      IsLocalRing.residue (CoeffRing M)
        (⟨M.c₁ j k, (Valuation.mem_valuationSubring_iff _ _).2
          (M.hc₁_val j k)⟩ : CoeffRing M)
    else 0

theorem reduction_monic_depressed {G : Polynomial (Polynomial (Constants M))}
    (hGcoeff : ReducesTo M G) :
    G.Monic ∧ G.natDegree = d ∧ G.coeff (d-1) = 0 := by
  let q := IsLocalRing.residue (CoeffRing M)
  unfold ReducesTo at hGcoeff
  have hGtop : G.coeff d = 1 := by
    ext k
    rw [hGcoeff d k]
    by_cases hk0 : k = 0
    · subst k
      simp [M.hc₁_mon.1]
      exact map_one q
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      by_cases hkN : k < d * M.a + 1
      · simp [hkN, M.hc₁_mon.1 k, hk0, Polynomial.coeff_one]
        exact not_isUnit_zero
      · simp [hkN, hk0, Polynomial.coeff_one]
  have hGdeg_le : G.natDegree ≤ d := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    ext k
    rw [hGcoeff j k]
    simp [Nat.not_le_of_gt hj]
  have hGdeg : G.natDegree = d :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hGdeg_le (by
      rw [hGtop]
      simp)
  have hGmon : G.Monic := by
    change G.leadingCoeff = 1
    rw [Polynomial.leadingCoeff, hGdeg, hGtop]
  refine ⟨hGmon, hGdeg, ?_⟩
  apply Polynomial.ext
  intro k
  rw [hGcoeff, coeff_zero]
  split
  · have hz : (⟨M.c₁ (d - 1) k, (Valuation.mem_valuationSubring_iff _ _).2
        (M.hc₁_val (d - 1) k)⟩ : CoeffRing M) = 0 := Subtype.ext (M.hc₁_tr k)
    rw [hz, map_zero]
  · rfl

lemma coeff_nonzero_iff_unit {G : Polynomial (Polynomial (Constants M))}
    (hg : ReducesTo M G) {j : ℕ} (hj : j < d) (k : ℕ) :
    (G.coeff j).coeff k ≠ 0 ↔ M.w.valuation M.L (M.c₁ j k) = 1 := by
  let v := M.w.valuation M.L
  rw [hg j k]
  by_cases hk : k < d * M.a + 1
  · rw [ite_eq_left ⟨hj.le, hk⟩, Ne, IsLocalRing.residue_eq_zero_iff,
      Valuation.mem_maximalIdeal_iff _ v, not_lt]
    exact ⟨fun h => (M.hc₁_val j k).antisymm h, fun h => h.ge⟩
  · rw [ite_eq_right (fun h => hk h.2)]
    have hlt := cornerModel_all_coeffs_eventuallyValLt_one_explicit M j k (by omega)
    exact iff_of_false (not_not.mpr rfl) (ne_of_lt hlt)

theorem exists_corner_face {G : Polynomial (Polynomial (Constants M))}
    (hg : ReducesTo M G) :
    ∃ a b : ℕ, 1 ≤ b ∧ b ≤ d ∧ Nat.Coprime a b ∧
      a * M.b < M.a * b ∧ OnFace G d a b := by
  classical
  let v := M.w.valuation M.L
  obtain ⟨j, hj, k, hlow, hv⟩ := M.hlow_unit
  by_cases h : ∃ i < d, v (M.c₁ i 0) = 1
  · obtain ⟨i, hi, hui⟩ := h
    refine ⟨0, 1, le_rfl, M.hb.trans M.hbd, by simp, ?_, Nat.zero_lt_one, ?_,
      i, hi, 0, by simp, (coeff_nonzero_iff_unit M hg hi 0).mpr hui⟩
    · simpa using (show 0 < M.a from M.ha)
    · simp
  have hlt : ∀ i < d, v (M.c₁ i 0) < 1 :=
    fun i hi => lt_of_le_of_ne (M.hc₁_val i 0) (fun e => h ⟨i, hi, e⟩)
  obtain ⟨a, b, _, hb, hbd, hcop, hbelow, i, hi, l, hl, hunit⟩ :=
    exists_minimal_unit_newton_slope v M.hc₁_val hlt ⟨j, hj, k, hv⟩
  have hw : (d-j)*a ≤ b*k :=
    le_of_not_gt (fun he => (ne_of_lt (hbelow j hj k he)) hv)
  have hs : a * M.b < M.a * b := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (d-j))
    calc
      (d-j) * (a * M.b) = (d-j)*a*M.b := by ring
      _ ≤ b*k*M.b := Nat.mul_le_mul_right _ hw
      _ = M.b*k*b := by ring
      _ < (d-j)*M.a*b := Nat.mul_lt_mul_of_pos_right hlow hb
      _ = (d-j) * (M.a*b) := by ring
  refine ⟨a, b, hb, hbd, hcop, hs, hb, ?_, i, hi, l, hl,
    (coeff_nonzero_iff_unit M hg hi l).mpr hunit⟩
  intro i hi k hk
  exact not_ne_iff.mp (fun hn =>
    (ne_of_lt (hbelow i hi k hk)) ((coeff_nonzero_iff_unit M hg hi k).mp hn))

/-- The first residue and the chosen Laurent embedding are preserved. In an
algebraic closure of that residue field the scaled root specializes to a
proper coprime cluster over a finite separable extension of degree at most d. -/
theorem cornerModel_actual_root_newton_cluster :
    ∃ (G : Polynomial (Polynomial (Constants M)))
      (V : ValuationSubring (LaurentSeries M.L))
      (σ : LaurentSeries (Constants M) →+* IsLocalRing.ResidueField V.toSubring)
      (yV : V.toSubring) (a b : ℕ),
      ReducesTo M G ∧ G.Monic ∧ G.natDegree = d ∧
      (yV : LaurentSeries M.L) = algebraMap (PowerSeries M.L) (LaurentSeries M.L)
        (PowerSeries.mk M.y₁) ∧
      (∃ fV : PowerSeries (CoeffRing M) →+* V.toSubring,
        (algebraMap V.toSubring (LaurentSeries M.L)).comp fV =
          powerSeriesToLaurentSeries (CoeffRing M).subtype ∧
        ∀ z, σ (algebraMap (PowerSeries (Constants M)) (LaurentSeries (Constants M))
          (PowerSeries.map (IsLocalRing.residue (CoeffRing M)) z)) =
          IsLocalRing.residue V.toSubring (fV z)) ∧
      1 ≤ b ∧ b ≤ d ∧ Nat.Coprime a b ∧ a*M.b < M.a*b ∧ OnFace G d a b ∧
      let E := IsLocalRing.ResidueField V.toSubring
      let e := algebraMap E (AlgebraicClosure E)
      HasNewtonCluster (e.comp σ) (e (IsLocalRing.residue V.toSubring yV)) G d a b := by
  obtain ⟨G, hcoeff, _, V, ρ, α, _, _, hroot, σ, hρ, yV, hy, hα, hcompat⟩ :=
    exists_corner_actual_residue_root M
  obtain ⟨hmon, hdeg, htr⟩ := reduction_monic_depressed M hcoeff
  obtain ⟨a, b, hb, hbd, hcop, hs, hf⟩ := exists_corner_face M hcoeff
  refine ⟨G, V, σ, yV, a, b, hcoeff, hmon, hdeg, hy, hcompat, hb, hbd, hcop, hs, hf, ?_⟩
  let E := IsLocalRing.ResidueField V.toSubring
  let e := algebraMap E (AlgebraicClosure E)
  have hcast : ∀ n : ℕ, 0 < n → n ≤ d → (n : Constants M) ≠ 0 := by
    intro n hn hnd
    obtain ⟨x, hx, hres⟩ :=
      residue_natCast_ne_zero_of_factorial_unit (M.w.valuation M.L) hn hnd M.hwfac
    have hx' : x = (n : CoeffRing M) := by
      apply Subtype.ext
      simpa using hx
    simpa [hx', CoeffRing, Constants] using hres
  apply hasNewtonCluster_of_face (e.comp σ) _ hmon hdeg (hb.trans hbd) htr hf hcast
  have hmap : polyLift (e.comp σ) = e.comp ρ := by rw [hρ]; rfl
  rw [hmap, ← hα, ← Polynomial.map_map, eval_map_apply, hroot, map_zero]

end Smale5.ResidueNewton
