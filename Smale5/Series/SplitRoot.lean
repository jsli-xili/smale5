/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.IntegralCorner

/-!
# Coefficientwise reduction of an integral split-corner root

When the degree induction has supplied integrality of the chosen root, no
extension valuation is needed for its reduction. Its image is an actual
power series over the coefficient residue field. The constant coefficient
selects a proper coprime cluster over that field itself.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.ResidueNewton
open Polynomial
variable {d : ℕ} (M : StrictUnitLeadingCornerModel d)

def integralRoot (hy : ∀ n, M.w.valuation M.L (M.y₁ n) ≤ 1) :
    PowerSeries (CoeffRing M) :=
  PowerSeries.mk fun k =>
    ⟨M.y₁ k, (Valuation.mem_valuationSubring_iff _ _).mpr (hy k)⟩

def baseRoot (hy : ∀ n, M.w.valuation M.L (M.y₁ n) ≤ 1) :
    PowerSeries (Constants M) :=
  PowerSeries.map (IsLocalRing.residue (CoeffRing M)) (integralRoot M hy)

theorem baseRoot_coeff (hy : ∀ n, M.w.valuation M.L (M.y₁ n) ≤ 1) (k : ℕ) :
    PowerSeries.coeff k (baseRoot M hy) =
      IsLocalRing.residue (CoeffRing M)
        (⟨M.y₁ k, (Valuation.mem_valuationSubring_iff _ _).mpr (hy k)⟩ : CoeffRing M) := by
  rw [baseRoot, PowerSeries.coeff_map, integralRoot, PowerSeries.coeff_mk]

theorem baseRoot_eval {G : Polynomial (Polynomial (Constants M))}
    (hg : ReducesTo M G) (hy : ∀ n, M.w.valuation M.L (M.y₁ n) ≤ 1) :
    (G.map Polynomial.coeToPowerSeries.ringHom).eval (baseRoot M hy) = 0 := by
  let A := CoeffRing M
  let v := M.w.valuation M.L
  let c : ℕ → ℕ → A := fun j k =>
    ⟨M.c₁ j k, (Valuation.mem_valuationSubring_iff _ _).mpr (M.hc₁_val j k)⟩
  let P := powerSeriesBivPoly c d
  let i := PowerSeries.map A.subtype
  let q := IsLocalRing.residue A
  have hP : P.map i = powerSeriesBivPoly M.c₁ d :=
    powerSeriesBivPoly_map A.subtype c d
  have hY : i (integralRoot M hy) = PowerSeries.mk M.y₁ := by
    apply PowerSeries.ext
    intro k
    rw [integralRoot, PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    rfl
  have hroot : P.eval (integralRoot M hy) = 0 := by
    apply PowerSeries.map_injective A.subtype Subtype.val_injective
    change i _ = i 0
    rw [map_zero, ← eval_map_apply, hP, hY]
    exact powerSeriesBivPoly_eval_eq_zero_of_bivTrunc_root M.hc₁_mon M.hroot₁
  have hred : G.map Polynomial.coeToPowerSeries.ringHom = P.map (PowerSeries.map q) := by
    ext j k
    unfold P
    rw [coeff_map, coeff_map, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe,
      hg j k, powerSeriesBivPoly_coeff]
    by_cases hj : j ≤ d
    · rw [ite_eq_left hj, PowerSeries.coeff_map, PowerSeries.coeff_mk]
      by_cases hk : k < d*M.a + 1
      · rw [ite_eq_left ⟨hj, hk⟩]
      · rw [ite_eq_right (fun h => hk h.2)]
        symm
        exact (IsLocalRing.residue_eq_zero_iff (c j k)).mpr
          ((Valuation.mem_maximalIdeal_iff _ v).mpr
            (cornerModel_all_coeffs_eventuallyValLt_one_explicit M j k (by omega)))
    · rw [ite_eq_right hj, ite_eq_right (fun h => hj h.1), map_zero, map_zero]
  rw [hred]
  change (P.map (PowerSeries.map q)).eval ((PowerSeries.map q) (integralRoot M hy)) = 0
  rw [eval_map_apply, hroot, map_zero]

theorem baseRoot_split {G : Polynomial (Polynomial (Constants M))}
    (hg : ReducesTo M G) (hs : SplitCorner M)
    (hy : ∀ n, M.w.valuation M.L (M.y₁ n) ≤ 1) :
    let β := PowerSeries.constantCoeff (baseRoot M hy)
    let P := G.map (evalRingHom (0 : Constants M))
    ∃ (m : ℕ) (Q : Polynomial (Constants M)), 0 < m ∧ m < d ∧
      Q.Monic ∧ 0 < Q.natDegree ∧ P = (X - C β) ^ m * Q ∧ Q.eval β ≠ 0 ∧
      IsCoprime ((X - C β) ^ m) Q ∧ ((X - C β) ^ m).resultant Q ≠ 0 := by
  obtain ⟨hmon, hdeg, htr⟩ := reduction_monic_depressed M hg
  let P := G.map (evalRingHom (0 : Constants M))
  let β := PowerSeries.constantCoeff (baseRoot M hy)
  have hroot : P.eval β = 0 := by
    have h := congrArg PowerSeries.constantCoeff (baseRoot_eval M hg hy)
    have hc : (PowerSeries.constantCoeff (R := Constants M)).comp
        Polynomial.coeToPowerSeries.ringHom = evalRingHom (0 : Constants M) := by
      apply RingHom.ext
      intro p
      change PowerSeries.constantCoeff (p : PowerSeries (Constants M)) = p.eval 0
      rw [Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero]
    rw [map_zero, ← eval_map_apply, Polynomial.map_map, hc] at h
    exact h
  have hd : 0 < d := M.hb.trans M.hbd
  have hcast : (d : Constants M) ≠ 0 := by
    obtain ⟨x, hx, hres⟩ :=
      residue_natCast_ne_zero_of_factorial_unit (M.w.valuation M.L) hd le_rfl M.hwfac
    have hx' : x = (d : CoeffRing M) := by
      apply Subtype.ext
      simpa using hx
    simpa [hx', CoeffRing, Constants] using hres
  have hPmon : P.Monic := hmon.map _
  have hPdeg : P.natDegree = d := (hmon.natDegree_map _).trans hdeg
  have ht : P.coeff (d-1) = 0 := by unfold P; rw [coeff_map, htr, map_zero]
  rcases constantCluster_of_depressed hPmon hPdeg hd hcast ht hroot with
    ⟨_, hpure⟩ | ⟨m, Q, hm, hmd, hQ, hQd, hfac, he, hc⟩
  · obtain ⟨j, hj, hu⟩ := hs.2
    apply False.elim
    apply (coeff_nonzero_iff_unit M hg hj 0).mpr hu
    have h : P.coeff j = (G.coeff j).coeff 0 := by
      unfold P
      rw [coeff_map, coeff_zero_eq_eval_zero]
      rfl
    rw [← h, hpure, coeff_X_pow, ite_eq_right (by omega)]
  · refine ⟨m, Q, hm, hmd, hQ, hQd, hfac, he, hc, ?_⟩
    intro hz
    exact (resultant_eq_zero_iff.mp hz).2 hc

end Smale5.ResidueNewton
