/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic.Abel

/-!
# Minimizing the weighted coefficient size on the unit circle

There is no compactness assumption. A finite list of unit roots plus
one reference point suffices for the minimization, in any value group.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) {d : ℕ}

lemma closer_product (x y : K) (l : Multiset K)
    (h : ∀ a ∈ l, v (x-a) ≤ v (y-a)) :
    v ((l.map (x - ·)).prod) ≤ v ((l.map (y - ·)).prod) := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,map_mul,map_mul]
    exact mul_le_mul' (h a (Multiset.mem_cons_self _ _))
      (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))

theorem finite_min_set [IsAlgClosed K] (F : Fin d → K[X]) :
    ∃ S : Finset K, S.Nonempty ∧ (∀ x ∈ S, v x = 1) ∧
      ∀ y : K, v y = 1 → ∃ x ∈ S, ∀ j, v ((F j).eval x) ≤ v ((F j).eval y) := by
  classical
  let R := Finset.univ.biUnion (fun j => (F j).roots.toFinset)
  let S := insert (1 : K) (R.filter (fun a => v a = 1))
  have h1 : (1 : K) ∈ S := Finset.mem_insert_self _ _
  have hs : S.Nonempty := ⟨_,h1⟩
  refine ⟨S,hs,?_,?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact map_one _
    · exact (Finset.mem_filter.mp hx).2
  intro y hy
  obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image S (fun a => v (y-a)) hs
  have hx1 : v (y-x) ≤ 1 := (hmin _ h1).trans ((v.map_sub _ _).trans (by rw [hy,map_one,max_self]))
  refine ⟨x,hx,fun j => ?_⟩
  rw [(IsAlgClosed.splits (F j)).eval_eq_prod_roots x,
    (IsAlgClosed.splits (F j)).eval_eq_prod_roots y,map_mul,map_mul]
  apply mul_le_mul_of_nonneg_left _ zero_le
  apply closer_product
  intro a ha
  have hh : v (y-x) ≤ v (y-a) := by
    by_cases h : v (y-a) < 1
    · have hunit : v a = 1 := by
        have h' : v (a-y) < v y := by rw [v.map_sub_swap,hy]; exact h
        exact (v.map_eq_of_sub_lt h').trans hy
      exact hmin a (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Multiset.mem_toFinset.mpr ha⟩,hunit⟩))
    · exact hx1.trans (le_of_not_gt h)
  rw [show x-a = (y-a)-(y-x) by abel]
  exact (v.map_sub _ _).trans (max_le le_rfl hh)

theorem minimum_diameter [IsAlgClosed K] (hd : 0 < d) (F : Fin d → K[X]) :
    ∃ x s : K, v x = 1 ∧ (∀ j : Fin d, v ((F j).eval x) ≤ v s ^ (d-j.val)) ∧
      ∀ y : K, v y = 1 → ∃ j : Fin d, v s ^ (d-j.val) ≤ v ((F j).eval y) := by
  classical
  obtain ⟨S,hS,hu,hm⟩ := finite_min_set v F
  have hh (x : K) : ∃ s : K, (∀ j : Fin d, v ((F j).eval x) ≤ v s ^ (d-j.val)) ∧
      ∃ j : Fin d, v s ^ (d-j.val) = v ((F j).eval x) := by
    choose z hz using fun j : Fin d =>
      IsAlgClosed.exists_pow_nat_eq ((F j).eval x) (Nat.sub_pos_of_lt j.isLt)
    obtain ⟨i,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun j => v (z j))
      ⟨⟨0,hd⟩,Finset.mem_univ _⟩
    refine ⟨z i,?_,i,by rw [← map_pow,hz]⟩
    intro j
    rw [← hz j,map_pow]
    exact pow_le_pow_left' (hmax _ (Finset.mem_univ _)) _
  choose s hs hq using hh
  obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image S (fun x => v (s x)) hS
  refine ⟨x,s x,hu x hx,hs x,?_⟩
  intro y hy
  obtain ⟨z,hz,hzy⟩ := hm y hy
  obtain ⟨i,hi⟩ := hq z
  exact ⟨i,(pow_le_pow_left' (hmin _ hz) _).trans (hi.trans_le (hzy i))⟩

end Smale5.TameBranches
