/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Tame.Splitting
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Data.Fintype.Pigeonhole

/-! # Denominators of individual exponents on a common parameter -/
set_option autoImplicit false
noncomputable section
namespace Smale5.WildBranches
open Polynomial TameBranches
open scoped PowerSeries
variable {k : Type*} [Field k] {e d : ℕ}

theorem fix_ram (he : e ≠ 0) {z : k} (hz : z^e = 1) :
    (PowerSeries.rescale z).comp (ram k he) = ram k he := by
  apply RingHom.ext
  intro f
  ext n
  rw [RingHom.comp_apply,PowerSeries.coeff_rescale]
  change z^n * PowerSeries.coeff n (PowerSeries.expand e he f) = _
  by_cases hn : e ∣ n
  · obtain ⟨b,rfl⟩ := hn
    rw [pow_mul,hz,one_pow,one_mul]; rfl
  · rw [PowerSeries.coeff_expand_of_not_dvd e he _ hn, mul_zero]
    exact (PowerSeries.coeff_expand_of_not_dvd e he f hn).symm

theorem rotate_root {he : e ≠ 0} (F : Polynomial (PowerSeries k))
    {r : PowerSeries k} (hr : (F.map (ram k he)).eval r = 0)
    {z : k} (hz : z^e = 1) :
    (F.map (ram k he)).eval (PowerSeries.rescale z r) = 0 := by
  have hh := congrArg (PowerSeries.rescale z) hr
  rw [map_zero,← eval_map_apply,Polynomial.map_map,fix_ram he hz] at hh
  exact hh

/-- A branch admits a single denominator b at most d, even when the
parameter shared by all branches has much higher degree. -/
theorem branch_denominator [IsAlgClosed k]
    {he : e ≠ 0} (hek : (e : k) ≠ 0) {F : Polynomial (PowerSeries k)}
    {r : Fin d → PowerSeries k}
    (hs : F.map (ram k he) = ∏ i, (X - C (r i))) (i : Fin d) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ d ∧ ∀ n : ℕ, PowerSeries.coeff n (r i) ≠ 0 → e ∣ b*n := by
  classical
  let _ : NeZero (e : k) := ⟨hek⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k e
  have hr : (F.map (ram k he)).eval (r i) = 0 := by
    rw [hs,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have horbit (a : Fin (d+1)) :
      ∃ j : Fin d, PowerSeries.rescale (ζ^a.val) (r i) = r j := by
    have hh := rotate_root F hr (z := ζ^a.val) (by
      rw [← pow_mul,Nat.mul_comm,pow_mul,hζ.pow_eq_one,one_pow])
    rw [hs,eval_prod] at hh
    obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp hh
    exact ⟨j,sub_eq_zero.mp (by simpa only [eval_sub,eval_X,eval_C] using hj)⟩
  choose f hf using horbit
  obtain ⟨a,b,hab,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  obtain ⟨a,b,hab,heq⟩ : ∃ a b : Fin (d+1), a.val < b.val ∧ f a = f b := by
    rcases lt_or_gt_of_ne hab with h|h
    · exact ⟨a,b,h,heq⟩
    · exact ⟨b,a,h,heq.symm⟩
  refine ⟨b.val-a.val,by omega,by omega,?_⟩
  intro n hn
  have hh := (hf b).trans ((congrArg r heq.symm).trans (hf a).symm)
  have hc := congrArg (PowerSeries.coeff n) hh
  rw [PowerSeries.coeff_rescale,PowerSeries.coeff_rescale] at hc
  have hp := mul_right_cancel₀ hn hc
  have hz : ζ ≠ 0 := hζ.ne_zero he
  apply (hζ.pow_eq_one_iff_dvd _).mp
  rw [pow_mul,pow_sub₀ _ hz hab.le,← div_eq_mul_inv,div_pow,hp,
    div_self (pow_ne_zero _ (pow_ne_zero _ hz))]

end Smale5.WildBranches
