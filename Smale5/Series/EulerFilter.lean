/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# An integral Euler operator for the wild estimate

Each factor is bD-j. No division by the common ramification index
occurs in the operator on the base field.
-/
set_option autoImplicit false
namespace Smale5.WildBranches
open Finset
variable {A : Type*} [CommRing A]

def block (D : A → A) (b : ℕ) (x : A) : ℕ → A
  | 0 => x
  | j+1 => (b : A) * D (block D b x j) - (j : A) * block D b x j

def filterEuler (D : A → A) (n : ℕ) (x : A) : ℕ → A
  | 0 => x
  | d+1 => block D (d+1) (filterEuler D n x d) ((d+1)*n)

def weight (d n : ℕ) (t : A) : A :=
  ∏ i ∈ range d, ∏ j ∈ range ((i+1)*n), ((↑(i+1 : ℕ) : A)*t - (j : A))

def cost (d n : ℕ) : ℕ := ∑ i ∈ range d, (i+1)*n

def diagonal (d n : ℕ) : ℕ := ∏ i ∈ range d, ((i+1)*n).factorial

theorem cost_bound (d n : ℕ) : cost d n ≤ d*d*n := by
  calc
    cost d n ≤ ∑ _i ∈ range d, d*n :=
      Finset.sum_le_sum (fun i hi => Nat.mul_le_mul_right _ (Finset.mem_range.mp hi))
    _ = _ := by rw [sum_const,card_range,smul_eq_mul,mul_assoc]

theorem weight_diagonal (d n : ℕ) :
    weight d n (n : A) = (diagonal d n : A) := by
  unfold weight diagonal
  rw [Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Nat.descFactorial_self,Nat.descFactorial_eq_prod_range,Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro j hj
  rw [Nat.cast_sub (Finset.mem_range.mp hj).le,Nat.cast_mul]

theorem weight_vanish (d n b j : ℕ) (t : A)
    (hb : 1 ≤ b) (hbd : b ≤ d) (hj : j < b*n) (he : (b : A)*t = (j : A)) :
    weight d n t = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : b-1 < d))
  rw [Nat.sub_add_cancel hb]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hj) (sub_eq_zero.mpr he)

theorem diagonal_pos (d n : ℕ) : 0 < diagonal d n :=
  Finset.prod_pos (fun _ _ => Nat.factorial_pos _)

theorem block_map {B : Type*} [CommRing B] (f : A →+* B)
    (D : A → A) (E : B → B) (h : ∀ a, f (D a) = E (f a)) (b : ℕ) (x : A) (l : ℕ) :
    f (block D b x l) = block E b (f x) l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [block,block,map_sub,map_mul,map_mul,h,ih,map_natCast,map_natCast]

theorem filter_map {B : Type*} [CommRing B] (f : A →+* B)
    (D : A → A) (E : B → B) (h : ∀ a, f (D a) = E (f a)) (n : ℕ) (x : A) (d : ℕ) :
    f (filterEuler D n x d) = filterEuler E n (f x) d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [filterEuler,filterEuler,block_map f D E h,ih]

end Smale5.WildBranches
