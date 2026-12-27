/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.EulerFilter
import Mathlib.Algebra.Ring.Subring.Basic

/-! # Iterated Euler factors in a subring stable under a scaled additive operator -/
set_option autoImplicit false
namespace Smale5.WildBranches
variable {E : Type*} [CommRing E] (S : Subring E) (D : E →+ E)
  (c : ℕ) (hD : ∀ z ∈ S, (c : E) * D z ∈ S)

include hD in
theorem block_integral {x : E} {N : ℕ} (hx : (c : E)^N*x ∈ S) (b j : ℕ) :
    (c : E)^(N+j) * block D b x j ∈ S := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    let z := block D b x j
    have hc : D ((c : E)^(N+j)*z) = (c : E)^(N+j)*D z := by
      rw [← Nat.cast_pow,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]
    have hg := hD _ ih
    rw [hc] at hg
    have he := S.sub_mem (S.mul_mem (natCast_mem S b) hg)
      (S.mul_mem (natCast_mem S j) (S.mul_mem (natCast_mem S c) ih))
    rw [← add_assoc,pow_succ,block]
    convert he using 1
    dsimp [z]
    ring

include hD in
theorem filter_integral {x : E} (hx : x ∈ S) (n d : ℕ) :
    (c : E)^cost d n * filterEuler D n x d ∈ S := by
  induction d with
  | zero => simpa [cost,filterEuler] using hx
  | succ d ih =>
    rw [filterEuler,cost,Finset.sum_range_succ]
    exact block_integral S D c hD ih _ _

theorem cubic_budget (d n ν : ℕ) :
    d * cost d n + d*d*n ≤ (d+ν+1)^3*n := by
  calc
    _ ≤ d * (d*d*n) + d*d*n :=
      Nat.add_le_add_right (Nat.mul_le_mul_left d (cost_bound d n)) _
    _ = (d+1)*d*d*n := by ring
    _ ≤ (d+ν+1)*(d+ν+1)*(d+ν+1)*n := by gcongr <;> omega
    _ = _ := by ring

end Smale5.WildBranches
