/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Paper.Affine
import Smale5.Arithmetic.PseudoDivision

/-! # Polynomial cost of clearing q(T) in a coefficient of I(X,p(T)/q(T)) -/
set_option autoImplicit false
noncomputable section
namespace Smale5.Paper
open Polynomial

def clearCoeff (n : ℕ) (P Q f : ℤ[X]) : ℤ[X] :=
  ∑ i ∈ Finset.range (n+1), C (f.coeff i) * (P^i * Q^(n-i))

private theorem scaled_product (P Q : ℤ[X]) (n i : ℕ) (hi : i ≤ n) :
    P^i * Q^(n-i) = ∏ j ∈ Finset.range n, if j < i then P else Q := by
  let f (j : ℕ) := if j < i then P else Q
  have e := Finset.prod_range_add f i (n-i)
  rw [Nat.add_sub_of_le hi] at e
  have e₁ : ∏ j ∈ Finset.range i, f j = P^i := by
    rw [Finset.prod_congr rfl (g := fun _ => P) (fun j hj => ite_eq_left (Finset.mem_range.mp hj))]
    simp
  rw [e₁] at e
  simpa [f] using e.symm

private theorem scale_bits (n : ℕ) :
    ((n+1)*(2^n*((n+1)^n*(2^n)^n))).size ≤ 10*(n+1)^2 := by
  have h := nat_size_mul_le (n+1) (2^n*((n+1)^n*(2^n)^n))
  have ha := nat_size_mul_le (2^n) ((n+1)^n*(2^n)^n)
  have hb := nat_size_mul_le ((n+1)^n) ((2^n)^n)
  have hc := (nat_size_pow_le (n+1) n).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left n (nat_size_le_self _)) 1)
  have hd := (nat_size_pow_le 2 n).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left n (by decide : (2:ℕ).size ≤ 2)) 1)
  have he := (nat_size_pow_le (2^n) n).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left n hd) 1)
  have hl := nat_size_le_self (n+1)
  nlinarith

theorem clearCoeff_bounds {n : ℕ} {P Q f : ℤ[X]}
    (hp : P.natDegree ≤ n) (hq : Q.natDegree ≤ n)
    (hP : (maxCoeff1 P).size ≤ n) (hQ : (maxCoeff1 Q).size ≤ n)
    (hf : (maxCoeff1 f).size ≤ n) :
    (clearCoeff n P Q f).natDegree ≤ n*n ∧
    (maxCoeff1 (clearCoeff n P Q f)).size ≤ 10*(n+1)^2 := by
  have bits {u : ℕ} (h : u.size ≤ n) : u ≤ 2^n :=
    (Nat.lt_size_self u).le.trans (Nat.pow_le_pow_right (by decide) h)
  have deg (i j : ℕ) : (if j < i then P else Q).natDegree ≤ n := by
    split <;> assumption
  have height (i j : ℕ) : maxCoeff1 (if j < i then P else Q) ≤ 2^n := by
    split
    · exact bits hP
    · exact bits hQ
  unfold clearCoeff
  constructor
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    rw [scaled_product _ _ _ _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    exact (Finset.sum_le_sum (fun j _ => deg i j)).trans_eq (by simp)
  · refine (Nat.size_le_size ((maxCoeff1_sum_le _ _).trans ?_)).trans (scale_bits n)
    calc
      _ ≤ ∑ _i ∈ Finset.range (n+1), 2^n*((n+1)^n*(2^n)^n) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [scaled_product _ _ _ _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
        apply (maxCoeff1_C_mul_le _ _).trans
        apply Nat.mul_le_mul ((natAbs_coeff_le_maxCoeff1 _ _).trans (bits hf))
        simpa using maxCoeff1_prod_le (Finset.range n) (fun j => if j < i then P else Q) n (2^n)
          (fun j _ => deg i j) (fun j _ => height i j)
      _ = _ := by simp

end Smale5.Paper
