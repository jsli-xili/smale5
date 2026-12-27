/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.HasseRatio
import Smale5.Series.ChartEuler
import Smale5.Series.RootImage

/-! # From constant logarithmic products to vanishing derivatives of every row -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
open scoped PowerSeries
variable {k : Type*} [Field k] {d : ℕ}

theorem separated_derivative [Infinite k] (r : Fin d → PowerSeries k)
    (h : ∀ c : k, ∃ z, ratio r 1 c = PowerSeries.C z) (i j : Fin d)
    (hne : PowerSeries.constantCoeff (r i) ≠ PowerSeries.constantCoeff (r j)) :
    PowerSeries.derivative (r i) = PowerSeries.derivative (r j) := by
  classical
  have hn : PowerSeries.constantCoeff (r i - r j) ≠ 0 := by
    rw [map_sub]; exact sub_ne_zero.mpr hne
  have hc : ∃ c, logHasse 1 (r i - r j) = PowerSeries.C c := by
    by_contra! hall
    have hm : (i,j) ∈ differentPairs r := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, fun he => hne (congrArg _ he)⟩
    obtain ⟨c,hc⟩ := varies_in_product (fun p => logHasse 1 (gap r p)) hm hall
    obtain ⟨a,ha⟩ := h c
    exact hc a ha
  obtain ⟨c,hc⟩ := hc
  have he := logHasse_spec 1 (r i - r j)
  rw [hc,one_euler] at he
  have hh := congrArg PowerSeries.constantCoeff he
  rw [map_mul,PowerSeries.constantCoeff_X,zero_mul,map_mul,PowerSeries.constantCoeff_C] at hh
  have hz := (mul_eq_zero.mp hh.symm).resolve_left hn
  rw [hz,map_zero,mul_zero,map_sub] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left PowerSeries.X_ne_zero)

theorem all_derivatives_zero [Infinite k] (r : Fin d → PowerSeries k)
    (hd : (d : k) ≠ 0) (ht : (branchPoly r).coeff (d-1) = 0)
    (hb : ∃ j < d, PowerSeries.constantCoeff ((branchPoly r).coeff j) ≠ 0)
    (h : ∀ c : k, ∃ z, ratio r 1 c = PowerSeries.C z) :
    ∀ i, PowerSeries.derivative (r i) = 0 := by
  obtain ⟨l,hl,hl'⟩ := hb
  have htrace : ∑ i, r i = 0 := by
    have he := prod_X_sub_C_coeff_card_pred Finset.univ r (by simpa using
      (show 0 < d by omega))
    rw [Finset.card_univ,Fintype.card_fin] at he
    rw [branchPoly,he,neg_eq_zero] at ht
    exact ht
  have hp : ∃ i j, PowerSeries.constantCoeff (r i) ≠ PowerSeries.constantCoeff (r j) := by
    by_contra! hh
    have hz (i : Fin d) : PowerSeries.constantCoeff (r i) = 0 := by
      have he := congrArg PowerSeries.constantCoeff htrace
      rw [map_sum,map_zero] at he
      have heq : ∑ j, PowerSeries.constantCoeff (r j) =
          ∑ _j : Fin d, PowerSeries.constantCoeff (r i) :=
        Finset.sum_congr rfl (fun j _ => hh j i)
      rw [heq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
      exact (mul_eq_zero.mp he).resolve_left hd
    apply hl'
    rw [← coeff_map]
    simp [branchPoly, Polynomial.map_prod, hz, coeff_X_pow, hl.ne]
  obtain ⟨a,b,hab⟩ := hp
  have ha (j : Fin d) : PowerSeries.derivative (r j) = PowerSeries.derivative (r a) := by
    by_cases hj : PowerSeries.constantCoeff (r j) = PowerSeries.constantCoeff (r a)
    · exact (separated_derivative r h j b (hj ▸ hab)).trans
        (separated_derivative r h a b hab).symm
    exact separated_derivative r h j a hj
  have he := congrArg PowerSeries.derivative htrace
  rw [map_sum,map_zero] at he
  have heq : ∑ j, PowerSeries.derivative (r j) =
      ∑ _j : Fin d, PowerSeries.derivative (r a) := Finset.sum_congr rfl (fun j _ => ha j)
  rw [heq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  have hdn : (d : PowerSeries k) ≠ 0 := by
    intro hz
    exact hd (by simpa using congrArg PowerSeries.constantCoeff hz)
  exact fun i => (ha i).trans ((mul_eq_zero.mp he).resolve_left hdn)

theorem derivative_rows (r : Fin d → PowerSeries k)
    (hr : ∀ i, PowerSeries.derivative (r i) = 0) (j : ℕ) :
    PowerSeries.derivative ((branchPoly r).coeff j) = 0 := by
  unfold branchPoly
  generalize (Finset.univ : Finset (Fin d)) = s
  induction s using Finset.induction_on generalizing j with
  | empty => rw [Finset.prod_empty,coeff_one]; split <;> simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,sub_mul,coeff_sub,coeff_C_mul,map_sub,
      Derivation.leibniz,ih,hr,smul_zero,smul_zero,add_zero,sub_zero]
    cases j with
    | zero => simp
    | succ j => rw [coeff_X_mul]; exact ih _

end Smale5.TameBranches
