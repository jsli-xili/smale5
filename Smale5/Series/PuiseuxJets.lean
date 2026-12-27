/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Tame.Splitting
import Smale5.Series.SeparatedJets
import Mathlib.RingTheory.PowerSeries.Trunc

/-! # Exact coefficients of a product of truncated tame branches -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
open scoped PowerSeries
variable {k : Type*} [Field k] {d e : ℕ}

def jets (r : Fin d → PowerSeries k) (B : ℕ) (i : Fin d) : k[X] :=
  PowerSeries.trunc (B+1) (r i)

theorem jets_degree (r : Fin d → PowerSeries k) (B : ℕ) (i : Fin d) :
    (jets r B i).natDegree ≤ B :=
  Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt (r i) B)

/-- A single quotient ring controls all factors simultaneously. -/
theorem jets_product (r : Fin d → PowerSeries k) (B j n : ℕ) (hn : n ≤ B) :
    ((SeparatedJets.product (jets r B)).coeff j).coeff n =
      PowerSeries.coeff n ((∏ i, (X - C (r i))).coeff j) := by
  let I : Ideal (PowerSeries k) := Ideal.span {PowerSeries.X ^ (B+1)}
  let q := Ideal.Quotient.mk I
  let a : k[X] →+* PowerSeries k := coeToPowerSeries.ringHom
  have he (i : Fin d) : (q.comp a) (jets r B i) = q (r i) := by
    apply Ideal.Quotient.eq.mpr
    rw [Ideal.mem_span_singleton,PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub]
    change PowerSeries.coeff m ((PowerSeries.trunc (B+1) (r i) : k[X]) : PowerSeries k) - _ = _
    rw [PowerSeries.coeff_coe_trunc_of_lt hm,sub_self]
  have hp : (SeparatedJets.product (jets r B)).map (q.comp a) =
      (∏ i, (X - C (r i))).map q := by
    unfold SeparatedJets.product
    rw [Polynomial.map_prod,Polynomial.map_prod]
    refine Finset.prod_congr rfl ?_
    intro i _
    rw [Polynomial.map_sub,Polynomial.map_sub,map_X,map_X,map_C,map_C,he]
  have hc := congrArg (fun p => Polynomial.coeff p j) hp
  simp only [coeff_map,RingHom.comp_apply] at hc
  have hd := Ideal.Quotient.eq.mp hc
  rw [Ideal.mem_span_singleton,PowerSeries.X_pow_dvd_iff] at hd
  specialize hd n (Nat.lt_succ_of_le hn)
  rw [map_sub,sub_eq_zero] at hd
  exact (Polynomial.coeff_coe _ _).symm.trans hd

theorem jets_coeff {P : Polynomial (Polynomial k)}
    {he : e ≠ 0} (r : Fin d → PowerSeries k)
    (hs : (P.map coeToPowerSeries.ringHom).map (ram k he) =
      ∏ i, (X - C (r i))) (B j n : ℕ) (hn : n ≤ B) :
    ((SeparatedJets.product (jets r B)).coeff j).coeff n =
      if e ∣ n then (P.coeff j).coeff (n/e) else 0 := by
  rw [jets_product r B j n hn,← hs,coeff_map,coeff_map]
  change PowerSeries.coeff n (PowerSeries.expand e he (P.coeff j : PowerSeries k)) = _
  rw [PowerSeries.coeff_expand,Polynomial.coeff_coe]

end Smale5.TameBranches
