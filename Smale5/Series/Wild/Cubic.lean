/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.EulerBudget
import Smale5.Series.Wild.Diagonal

/-! # Conversion of a scaled coefficient bound into a cubic exponent -/
set_option autoImplicit false
namespace Smale5.WildBranches
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) {d p : ℕ}

theorem wild_cubic_of_scaled (hp : p.Prime) (hpv : v (p : K) < 1) (hpd : p ≤ d)
    (ν n : ℕ) {y : K}
    (h : v ((d.factorial : K)^(d * cost d n) * ((diagonal d n : K) * y)) ≤ 1) :
    v y * (v ((d.factorial : K)^((d+ν+1)^3)))^n ≤ 1 := by
  rw [map_pow,← pow_mul]
  rw [map_mul,map_mul,map_pow,← mul_assoc,mul_comm _ (v y)] at h
  refine le_trans (mul_le_mul_of_nonneg_left ?_ zero_le) h
  apply le_trans (pow_le_pow_of_le_one zero_le (nat_size v d.factorial) (cubic_budget d n ν))
  rw [pow_add]
  exact mul_le_mul_of_nonneg_left (diagonal_floor v hp hpv hpd n) zero_le

end Smale5.WildBranches
