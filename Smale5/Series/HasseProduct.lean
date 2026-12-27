/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.LogHasse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators

/-! # A nonconstant branch quotient forces a nonconstant symmetric product -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
open scoped PowerSeries
variable {k ι : Type*} [Field k] {s : Finset ι}

theorem varies_in_product [Infinite k] (f : ι → k⟦X⟧)
    {i : ι} (hi : i ∈ s) (h : ∀ a : k, f i ≠ PowerSeries.C a) :
    ∃ c : k, ∀ b : k, ∏ j ∈ s, (PowerSeries.C c - f j) ≠ PowerSeries.C b := by
  classical
  by_contra! hconst
  let P : Polynomial (PowerSeries k) := ∏ j ∈ s, (X - C (f j))
  let g : k⟦X⟧ →+* k⟦X⟧ := PowerSeries.C.comp PowerSeries.constantCoeff
  have he : P = P.map g := by
    apply eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (PowerSeries.C_injective (R := k))).mono ?_
    rintro _ ⟨c,rfl⟩
    change P.eval (PowerSeries.C c) = (P.map g).eval (PowerSeries.C c)
    have hg (b : k) : g (PowerSeries.C b) = PowerSeries.C b := by
      simp [g]
    conv_rhs => rw [← hg c,eval_map_apply]
    obtain ⟨b,hb⟩ := hconst c
    have hh : P.eval (PowerSeries.C c) = PowerSeries.C b := by
      simpa only [P,eval_prod,eval_sub,eval_X,eval_C] using hb
    rw [hh,hg]
  have hz : P.eval (f i) = 0 := by
    simp only [P,eval_prod,eval_sub,eval_X,eval_C]
    exact Finset.prod_eq_zero hi (sub_self _)
  rw [he] at hz
  simp only [P,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C,
    eval_prod,eval_sub,eval_X,eval_C] at hz
  obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp hz
  exact h _ (sub_eq_zero.mp hj)

variable {d : ℕ}

def differentPairs (r : Fin d → PowerSeries k) : Finset (Fin d × Fin d) := by
  classical
  exact Finset.univ.filter (fun ij => r ij.1 ≠ r ij.2)

def gap (r : Fin d → PowerSeries k) (p : Fin d × Fin d) := r p.1 - r p.2

def reducedProduct (r : Fin d → PowerSeries k) :=
  ∏ p ∈ differentPairs r, gap r p

def perturb (r : Fin d → PowerSeries k) (m : ℕ) (c : k) (i : Fin d) :=
  PowerSeries.C c * r i - eulerHasse m (r i)

def changedProduct (r : Fin d → PowerSeries k) (m : ℕ) (c : k) :=
  ∏ p ∈ differentPairs r, gap (perturb r m c) p

theorem reducedProduct_ne (r : Fin d → PowerSeries k) : reducedProduct r ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact sub_ne_zero.mpr (Finset.mem_filter.mp hp).2

theorem changedProduct_eq (r : Fin d → PowerSeries k) (m : ℕ) (c : k) :
    changedProduct r m c = reducedProduct r *
      ∏ p ∈ differentPairs r, (PowerSeries.C c - logHasse m (gap r p)) := by
  unfold changedProduct reducedProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  unfold gap perturb
  rw [mul_sub,← logHasse_spec,eulerHasse_sub]
  ring

theorem changedProduct_varies [Infinite k] (r : Fin d → PowerSeries k)
    {i j : Fin d} {m : ℕ} (hm : 0 < m)
    (h0 : PowerSeries.constantCoeff (r i - r j) ≠ 0)
    (hn : PowerSeries.coeff m (r i - r j) ≠ 0) :
    ∃ c : k, ∀ b : k, changedProduct r m c ≠ reducedProduct r * PowerSeries.C b := by
  classical
  have hmem : (i,j) ∈ differentPairs r := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change r i ≠ r j
    intro he
    exact h0 (by rw [he,sub_self,map_zero])
  obtain ⟨c,hc⟩ := varies_in_product (fun p => logHasse m (gap r p)) hmem
    (logHasse_nonconstant hm h0 hn)
  refine ⟨c,fun b hb => hc b ?_⟩
  rw [changedProduct_eq] at hb
  exact mul_left_cancel₀ (reducedProduct_ne r) hb

end Smale5.TameBranches
