/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Wild.Chain
import Smale5.Series.EulerFilter
import Mathlib.Tactic.LinearCombination

/-! # Clearing a single power of the resultant at each Euler step -/
set_option autoImplicit false
noncomputable section
namespace Smale5.WildBranches
open Polynomial TameBranches
variable {A E : Type*} [CommRing A] [CommRing E] (g : A →+* E)
  (D : E →+ E) (hD : ∀ a c, D (a * c) = D a * c + a * D c)
  (hA : ∀ a : A, ∃ a' : A, D (g a) = g a')
  {d : ℕ} {P : A[X]} (hd : P.natDegree = d) (hd0 : 0 < d)

def numerator (g : A →+* E) (P : A[X]) (d m : ℕ) (w : E → E) : Prop :=
  ∃ Q : A[X], ∀ x : E, (P.map g).eval x = 0 →
    (Q.map g).eval x = g (discrRes P d)^m * w x

include hD hA hd hd0 in
theorem numerator_step {m : ℕ} {w : E → E} (hw : numerator g P d m w) (b j : ℕ) :
    numerator g P d (m+1) (fun x => (b : E)*D (w x) - (j : E)*w x) := by
  let Δ := discrRes P d
  obtain ⟨Q,hQ⟩ := hw
  obtain ⟨V,hV⟩ := derivative_numerator g D hD hA hd hd0
  obtain ⟨B,hB⟩ := chain_polynomial g D hD hA Q
  obtain ⟨a,ha⟩ := hA Δ
  refine ⟨C (b : A) * (C Δ * B + Q.derivative * V - C ((m : A)*a) * Q)
    - C ((j : A)*Δ) * Q,fun x hx => ?_⟩
  have he := log_pow D hD (g Δ) (w x) m
  rw [← hQ x hx,hB,ha,hQ x hx] at he
  simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_add,map_C,
    eval_sub,eval_mul,eval_add,eval_C,hV x hx,hQ x hx]
  simp only [map_mul,map_natCast]
  have he' := congrArg (fun t => (b : E) * t) he
  dsimp only [Δ] at he' ⊢
  linear_combination he'

include hD hA hd hd0 in
theorem numerator_block {m : ℕ} {w : E → E} (hw : numerator g P d m w) (b l : ℕ) :
    numerator g P d (m+l) (fun x => block D b (w x) l) := by
  induction l with
  | zero => exact hw
  | succ l ih => exact numerator_step g D hD hA hd hd0 ih b l

include hD hA hd hd0 in
theorem numerator_filter (n t : ℕ) :
    numerator g P d (cost t n) (fun x => filterEuler D n x t) := by
  induction t with
  | zero => exact ⟨X, by simp [cost,filterEuler]⟩
  | succ t ih =>
    rw [cost,Finset.sum_range_succ]
    exact numerator_block g D hD hA hd hd0 ih (t+1) ((t+1)*n)

end Smale5.WildBranches
