/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Tame.Slope

/-! # Rescale a centered polynomial on its first Newton face -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
open scoped PowerSeries
variable {k : Type*} [Field k] {d : ℕ}

theorem normalize {f : Polynomial (PowerSeries k)} (hf : f.Monic) (hfd : f.natDegree = d)
    (hd : 0 < d) (ht : f.coeff (d-1) = 0) (h0 : f.coeff 0 ≠ 0) :
    ∃ (a : ℕ) (g : Polynomial (PowerSeries k)), g.Monic ∧ g.natDegree = d ∧
      g.coeff (d-1) = 0 ∧ (∃ j < d, PowerSeries.constantCoeff (g.coeff j) ≠ 0) ∧
      (f.map (ram k (Nat.factorial_ne_zero d))).comp (C (PowerSeries.X ^ a) * X) =
        C (PowerSeries.X ^ (a*d)) * g := by
  classical
  let F := f.map (ram k (Nat.factorial_ne_zero d))
  have hF : F.Monic := hf.map _
  have hFd : F.natDegree = d := (hf.natDegree_map _).trans hfd
  obtain ⟨a, hdiv, i, hi, hui⟩ := first_slope f hd h0
  choose r hr using hdiv
  let g : Polynomial (PowerSeries k) := ofFn (d+1) (fun j => r j.val)
  have he (j : ℕ) : F.coeff j = PowerSeries.X ^ (a*(d-j)) * g.coeff j := by
    by_cases hj : j < d+1
    · unfold g
      rw [ofFn_coeff_eq_val_of_lt _ hj]
      exact hr j
    · unfold g
      rw [ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hj),mul_zero,
        coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < j)]
  have hg : g.coeff d = 1 := by
    have h := hF.coeff_natDegree
    rw [hFd,he, Nat.sub_self,mul_zero,pow_zero,one_mul] at h
    exact h
  have hgd : g.natDegree = d := natDegree_eq_of_le_of_coeff_ne_zero
    (Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega : 1 ≤ d+1) (fun j => r j.val))) (hg.trans_ne one_ne_zero)
  refine ⟨a,g,by rw [Monic,leadingCoeff,hgd,hg],hgd,?_,⟨i,hi,?_⟩,?_⟩
  · have hz : F.coeff (d-1) = 0 := by unfold F; rw [coeff_map,ht,map_zero]
    rw [he] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)
  · change PowerSeries.coeff _ (F.coeff i) ≠ 0 at hui
    rw [he] at hui
    have hcoe := PowerSeries.coeff_X_pow_mul (g.coeff i) (a*(d-i)) 0
    rw [zero_add,PowerSeries.coeff_zero_eq_constantCoeff] at hcoe
    exact hcoe ▸ hui
  · change F.comp _ = _
    ext1 j
    rw [comp_C_mul_X_coeff,coeff_C_mul]
    by_cases hj : j ≤ d
    · rw [he, ← pow_mul, mul_right_comm, ← pow_add, ← Nat.mul_add,
        Nat.sub_add_cancel hj]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < j),
        coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < j),zero_mul,mul_zero]

end Smale5.TameBranches
