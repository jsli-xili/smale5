/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.FiniteClosure

/-! # Exact truncation equations from a power series root -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
open scoped PowerSeries
variable {K : Type*} [Field K] {d : ℕ}

theorem truncations_of_root {F : Polynomial (Polynomial K)}
    (hd : F.natDegree = d) {r : PowerSeries K}
    (hr : (F.map coeToPowerSeries.ringHom).eval r = 0) (M : ℕ) :
    (X : K[X]) ^ M ∣ (bivTrunc (polyToSeries F) M d).eval
      (seqTrunc (fun n => PowerSeries.coeff n r) M) := by
  let y := fun n => PowerSeries.coeff n r
  let i : K[X] →+* PowerSeries K := coeToPowerSeries.ringHom
  have he : PowerSeries.X ^ M ∣ i (seqTrunc y M) - r := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [map_sub]
    change PowerSeries.coeff n ((seqTrunc y M : K[X]) : PowerSeries K) - _ = _
    rw [coeff_coe,seqTrunc_coeff,ite_eq_left hn]
    exact sub_self _
  have hv := he.trans (sub_dvd_eval_sub _ r (F.map i))
  change (F.map i).eval r = 0 at hr
  rw [hr,sub_zero,eval_map_apply,PowerSeries.X_pow_dvd_iff] at hv
  apply (polyToSeries_root_iff hd M).mp
  rw [Polynomial.X_pow_dvd_iff]
  intro n hn
  exact (coeff_coe _ n).symm.trans (hv n hn)

end Smale5.TameBranches
