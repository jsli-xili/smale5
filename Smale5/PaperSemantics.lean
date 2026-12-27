/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Statements

/-! # Decision problems on dense encodings

The equivalences below relate the encoded languages to integer zeros and the geometric
promise. The final estimates compare the encoding length with the logarithmic size in
the paper.
-/
set_option autoImplicit false
namespace Smale5.Paper

theorem feasible (f : IntBivPoly) : FeasibilityLang (encodeDense f) ↔
    ∃ x y : ℤ, MvPolynomial.eval ![x,y] f = 0 := by
  simp only [FeasibilityLang,decodeDense_encodeDense,Option.some.injEq,hasIntZero_iff,evalInt]
  simp

theorem infinite (f : IntBivPoly) : InfinitudeLang (encodeDense f) ↔
    {p : ℤ × ℤ | MvPolynomial.eval ![p.1,p.2] f = 0}.Infinite := by
  simp [InfinitudeLang,decodeDense_encodeDense,HasInfinitelyManyIntZeros,IntZeros,evalInt]

theorem finite (f : IntBivPoly) :
    (∀ g : IntBivPoly, decodeDense (encodeDense f) = some g → HasFinitelyManyIntZeros g) ↔
      {p : ℤ × ℤ | MvPolynomial.eval ![p.1,p.2] f = 0}.Finite := by
  simp [decodeDense_encodeDense,HasFinitelyManyIntZeros,IntZeros,evalInt]

theorem promise (f : IntBivPoly) : NonhyperbolicPromise (encodeDense f) ↔
    Irreducible (MvPolynomial.map (Int.castRingHom AlgebraicNumbers) f) ∧
    ∃ g r : ℕ, HasCurveType f g r ∧ 2 * (g : ℤ) - 2 + r ≤ 0 := by
  have he (g r : ℕ) : 2 * (g : ℤ) - 2 + r ≤ 0 ↔ 2 * g + r ≤ 2 := by omega
  simp only [NonhyperbolicPromise,decodeDense_encodeDense,Option.some.injEq,he,
    IsAbsIrreducible,toAlgClosure,IsNonhyperbolic]
  simp

def InputHasZero (x : List Bool) : Prop :=
  ∃ f : MvPolynomial (Fin 2) ℤ, decodeDense x = some f ∧
    ∃ a b : ℤ, MvPolynomial.eval ![a,b] f = 0

theorem input_iff (x : List Bool) : FeasibilityLang x ↔ InputHasZero x := by
  simp only [FeasibilityLang,InputHasZero,hasIntZero_iff,evalInt]

def MachineClaims : Prop :=
  (∃ (M : FiniteAlphabetMachine) (Cw Dw Ct Dt : ℕ) (acc : List Bool → List Bool → Bool),
    (∀ x w : List Bool, MachineDecidesInTime M (pairBits x w) (acc x w)
      (Ct * (x.length + w.length + 1)^Dt)) ∧
    (∀ x : List Bool, InputHasZero x ↔
      ∃ w : List Bool, w.length ≤ Cw * (x.length + 1)^Dw ∧ acc x w = true)) ∧
  (∃ (M : FiniteAlphabetMachine) (C D : ℕ) (dec : List Bool → Bool),
    (∀ x : List Bool, MachineDecidesInTime M x (dec x) (2 ^ (C * (x.length + 1)^D))) ∧
    (∀ x : List Bool, InputHasZero x ↔ dec x = true))

theorem corollary3_iff_machines : Corollary3Statement ↔ MachineClaims := by
  have h : FeasibilityLang = InputHasZero := funext (fun x => propext (input_iff x))
  rw [Corollary3Statement,h]
  exact Iff.rfl

theorem time_and_size (f : IntBivPoly) (w : List Bool) (C D : ℕ) :
    C * ((encodeDense f).length+1)^D ≤ C * (5*denseSize f+3)^D ∧
    C * ((encodeDense f).length+w.length+1)^D ≤ C * (5*denseSize f+w.length+3)^D ∧
    2 ^ (C * ((encodeDense f).length+1)^D) ≤ (2 : ℕ) ^ (C * (5*denseSize f+3)^D) := by
  have h := encodeDense_length_le_denseSize f
  have h₁ : C * ((encodeDense f).length+1)^D ≤ C * (5*denseSize f+3)^D :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) D)
  exact ⟨h₁,Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) D),
    Nat.pow_le_pow_right (by decide) h₁⟩

noncomputable def paperSize (f : IntBivPoly) : ℝ :=
  ∑ k ∈ Finset.range (f.totalDegree+1), ∑ i ∈ Finset.range (k+1),
    (1 + Real.log (1 + ((coeffIJ f i (k-i)).natAbs : ℝ)))

theorem log_size (n : ℕ) :
    1 + Real.log (1 + (n : ℝ)) ≤ 1 + (n.size : ℝ) ∧
    1 + (n.size : ℝ) ≤ 2 * (1 + Real.log (1 + (n : ℝ))) := by
  have ht : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hb : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith
  constructor
  · have he : 1 + (n : ℝ) ≤ 2^n.size := by
      exact_mod_cast (show 1+n ≤ 2^n.size from by have := Nat.lt_size_self n; omega)
    have h := Real.log_le_log (by positivity) he
    rw [Real.log_pow] at h
    linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) n.size)]
  · by_cases hn : n.size = 0
    · rw [hn,Nat.cast_zero]
      linarith [Real.log_nonneg (show (1:ℝ) ≤ 1+(n:ℝ) by simp)]
    have he : (2:ℝ)^(n.size-1) ≤ 1+(n:ℝ) := by
      exact_mod_cast (Nat.lt_size.mp (by omega : n.size-1 < n.size)).trans (Nat.le_add_left n 1)
    have h := Real.log_le_log (by positivity) he
    rw [Real.log_pow] at h
    have hh := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (n.size-1))
    rw [Nat.cast_sub (by omega),Nat.cast_one] at h hh
    linarith

theorem paperSize_bounds (f : IntBivPoly) :
    paperSize f ≤ (denseSize f : ℝ) ∧ (denseSize f : ℝ) ≤ 2 * paperSize f := by
  unfold paperSize denseSize
  simp only [Nat.cast_sum,Nat.cast_add,Nat.cast_one,Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ =>
      (log_size (coeffIJ f i (k-i)).natAbs).1
  · exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ =>
      (log_size (coeffIJ f i (k-i)).natAbs).2

end Smale5.Paper
