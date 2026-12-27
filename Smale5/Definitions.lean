/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Nat.Size
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # Integer zeros, curve type and bit complexity

A polynomial has two variables and integer coefficients. The curve type uses the
function-field formulation of Alpöge, his anonymous collaborator and Claude. The
decision problems use dense binary inputs. The complexity classes below quantify over a
fixed finite-alphabet machine and uniform bounds.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Smale5

/-- A bivariate polynomial with integer coefficients `f ∈ ℤ[X, Y]`. -/
abbrev IntBivPoly : Type := MvPolynomial (Fin 2) ℤ

/-- Variable `X` in `ℤ[X, Y]`. -/
noncomputable abbrev varX : IntBivPoly := MvPolynomial.X 0

/-- Variable `Y` in `ℤ[X, Y]`. -/
noncomputable abbrev varY : IntBivPoly := MvPolynomial.X 1

/-- Evaluation of `f ∈ ℤ[X, Y]` at an integer point `(x, y) ∈ ℤ²`. -/
noncomputable def evalInt (f : IntBivPoly) (x y : ℤ) : ℤ :=
  MvPolynomial.eval ![x, y] f

/-- The set of integer solutions `{(x, y) ∈ ℤ² | f(x, y) = 0}`. -/
def IntZeros (f : IntBivPoly) : Set (ℤ × ℤ) :=
  { p | evalInt f p.1 p.2 = 0 }

/-- Feasibility: `f(x, y) = 0` has at least one integer solution. -/
def HasIntZero (f : IntBivPoly) : Prop :=
  (IntZeros f).Nonempty

/-- Infinitude: `f(x, y) = 0` has infinitely many integer solutions. -/
def HasInfinitelyManyIntZeros (f : IntBivPoly) : Prop :=
  (IntZeros f).Infinite

/-- Finitude: `f(x, y) = 0` has finitely many integer solutions. -/
def HasFinitelyManyIntZeros (f : IntBivPoly) : Prop :=
  (IntZeros f).Finite

theorem hasFinitelyManyIntZeros_iff_not_infinite (f : IntBivPoly) :
    HasFinitelyManyIntZeros f ↔ ¬ HasInfinitelyManyIntZeros f := by
  rw [HasFinitelyManyIntZeros, HasInfinitelyManyIntZeros, Set.not_infinite]

theorem hasIntZero_iff (f : IntBivPoly) :
    HasIntZero f ↔ ∃ x y : ℤ, evalInt f x y = 0 := by
  constructor
  · rintro ⟨⟨x, y⟩, h⟩; exact ⟨x, y, h⟩
  · rintro ⟨x, y, h⟩; exact ⟨(x, y), h⟩

/-- The monomial `X^i Y^j` as a `Fin 2 →₀ ℕ` exponent vector. -/
noncomputable def monomialExp (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

/-- Coefficient `a_{i, j}` of `X^i Y^j` in `f ∈ ℤ[X, Y]`. -/
noncomputable def coeffIJ (f : IntBivPoly) (i j : ℕ) : ℤ :=
  f.coeff (monomialExp i j)

/-- Dense total-degree size `s(f) = ∑_{k=0}^d ∑_{i=0}^k (1 + bitLength(|a_{i, k-i}|))`,
where `d = f.totalDegree`. Internal zero coefficients each contribute `1`, matching
`∑_{i+j ≤ d} (1 + log(1 + |a_{i,j}|))` up to absolute constant factors. -/
noncomputable def denseSize (f : IntBivPoly) : ℕ :=
  ∑ k ∈ Finset.range (f.totalDegree + 1),
    ∑ i ∈ Finset.range (k + 1),
      (1 + (coeffIJ f i (k - i)).natAbs.size)

theorem denseSize_pos (f : IntBivPoly) : 1 ≤ denseSize f := by
  unfold denseSize
  have h0 : 0 ∈ Finset.range (f.totalDegree + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  have hle :
      (∑ i ∈ Finset.range (0 + 1), (1 + (coeffIJ f i (0 - i)).natAbs.size)) ≤
      (∑ k ∈ Finset.range (f.totalDegree + 1),
        ∑ i ∈ Finset.range (k + 1), (1 + (coeffIJ f i (k - i)).natAbs.size)) :=
    Finset.single_le_sum (f := fun k => ∑ i ∈ Finset.range (k + 1),
      (1 + (coeffIJ f i (k - i)).natAbs.size)) (fun _ _ => Nat.zero_le _) h0
  have h1 : 1 ≤ ∑ i ∈ Finset.range (0 + 1), (1 + (coeffIJ f i (0 - i)).natAbs.size) := by
    simp
  exact le_trans h1 hle

/-- Logarithmic height `h(x, y) = log(2 + max(|x|, |y|))` as defined in Section 1 of the paper. -/
noncomputable def logHeight (x y : ℤ) : ℝ :=
  Real.log (2 + (max x.natAbs y.natAbs : ℝ))

/-! ### Genus and places at infinity

This is the function-field model from the quantitative Siegel theorem
of Alpöge, his anonymous collaborator and Claude. Either coordinate may
be transcendental. In particular, a vertical line has genus zero and one
place at infinity.
-/

section Geometry

open scoped WithZero

/-- The algebraic closure `ℚ̄` of `ℚ`. -/
abbrev AlgebraicNumbers : Type := AlgebraicClosure ℚ

/-- A place (surjective discrete valuation trivial on `ℚ̄×`) of a function field `Ω / ℚ̄`. -/
def CurvePlace (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] : Type :=
  { v : Valuation Ω ℤᵐ⁰ //
      Function.Surjective v ∧
      ∀ a : AlgebraicNumbers, a ≠ 0 → v (algebraMap AlgebraicNumbers Ω a) = 1 }

/-- Riemann–Roch genus `g` of a function field `Ω / ℚ̄`. -/
def FunctionFieldGenus (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (g : ℕ) : Prop :=
  ∃ N : ℤ, ∀ D : CurvePlace Ω →₀ ℤ, N ≤ D.degree →
    (Module.finrank AlgebraicNumbers
      (Submodule.span AlgebraicNumbers
        { z : Ω | ∀ v : CurvePlace Ω, v.1 z ≤ WithZero.exp (D v) }) : ℤ) + (g : ℤ) =
      D.degree + 1

/-- Base-change of `f ∈ ℤ[X, Y]` to `ℚ̄[X, Y]`. -/
noncomputable def toAlgClosure (f : IntBivPoly) : MvPolynomial (Fin 2) AlgebraicNumbers :=
  MvPolynomial.map (Int.castRingHom AlgebraicNumbers) f

/-- `f ∈ ℤ[X, Y]` is absolutely irreducible if its base-change to `ℚ̄[X, Y]` is irreducible. -/
def IsAbsIrreducible (f : IntBivPoly) : Prop :=
  Irreducible (toAlgClosure f)

/-- `f ∈ ℤ[X, Y]` is absolutely irreducible and its smooth projective model has genus `g`
and `r` places at infinity (poles of `x` or `y` on the normalization). -/
def HasCurveType (f : IntBivPoly) (g r : ℕ) : Prop :=
  IsAbsIrreducible f ∧
  ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicNumbers Ω) (x y : Ω),
    (Transcendental AlgebraicNumbers x ∨ Transcendental AlgebraicNumbers y) ∧
    IntermediateField.adjoin AlgebraicNumbers ({x, y} : Set Ω) = ⊤ ∧
    MvPolynomial.aeval ![x, y] (toAlgClosure f) = 0 ∧
    FunctionFieldGenus Ω g ∧
    { v : CurvePlace Ω | 1 < v.1 x ∨ 1 < v.1 y }.encard = r

/-- Nonhyperbolic curve: `2g - 2 + r ≤ 0`, equivalently `2g + r ≤ 2`. -/
def IsNonhyperbolic (f : IntBivPoly) : Prop :=
  ∃ g r : ℕ, HasCurveType f g r ∧ 2 * g + r ≤ 2

/-- Hyperbolic curve: `2g - 2 + r > 0`, equivalently `2 < 2g + r`. -/
def IsHyperbolic (f : IntBivPoly) : Prop :=
  ∃ g r : ℕ, HasCurveType f g r ∧ 2 < 2 * g + r

end Geometry

/-! ### Machine model and complexity classes

As in Jiashuo Li's matching-mimicking-networks, each stack has a finite
alphabet. Input and output use bits. The machine and the constants in the
time and witness bounds are fixed independently of the input.
-/

section Complexity

/-- A fixed `Turing.FinTM2` machine whose every stack has a finite alphabet,
with `Bool` input and output alphabets. -/
structure FiniteAlphabetMachine where
  tm : Turing.FinTM2
  finiteStackAlphabet : ∀ i : tm.K, Fintype (tm.Γ i)
  inputAlphabet : tm.Γ tm.k₀ ≃ Bool
  outputAlphabet : tm.Γ tm.k₁ ≃ Bool

/-- Self-delimiting pairing of an input bitstring `x` and a certificate bitstring `w`:
unary length of `x`, separator `false`, `x`, then `w`. -/
def pairBits (x w : List Bool) : List Bool :=
  List.replicate x.length true ++ [false] ++ x ++ w

/-- Acceptance predicate on a fixed `FiniteAlphabetMachine`:
on input `inp`, the machine halts within `t` steps outputting `[b]`. -/
def MachineDecidesInTime (M : FiniteAlphabetMachine) (inp : List Bool) (b : Bool) (t : ℕ) : Prop :=
  Nonempty (Turing.TM2OutputsInTime M.tm
    (inp.map M.inputAlphabet.invFun)
    (some ([b].map M.outputAlphabet.invFun))
    t)

/-- A language `L : List Bool → Prop` belongs to **NP** if there is a fixed finite-alphabet
`Turing.FinTM2` verifier `M` and uniform polynomial bounds `C_w (|x|+1)^D_w` (certificate length)
and `C_t (|x|+|w|+1)^D_t` (running time on all inputs `(x, w)`) that is sound on all inputs
and complete for `L`. -/
def InNP (L : List Bool → Prop) : Prop :=
  ∃ (M : FiniteAlphabetMachine) (Cw Dw Ct Dt : ℕ) (acc : List Bool → List Bool → Bool),
    (∀ x w : List Bool,
      MachineDecidesInTime M (pairBits x w) (acc x w) (Ct * (x.length + w.length + 1) ^ Dt)) ∧
    (∀ x : List Bool,
      L x ↔ ∃ w : List Bool, w.length ≤ Cw * (x.length + 1) ^ Dw ∧ acc x w = true)

/-- A language `L : List Bool → Prop` belongs to **coNP** if its complement belongs to **NP**. -/
def InCoNP (L : List Bool → Prop) : Prop :=
  InNP (fun x => ¬ L x)

/-- A promise problem `(P, L)` belongs to **promise-NP** if there is a fixed finite-alphabet
`Turing.FinTM2` verifier `M` running in uniform polynomial time on all inputs `(x, w)` that is:
- **sound on all inputs**: if `acc x w = true` for some `w`, then `L x` holds;
- **complete on the promise**: if `P x ∧ L x`, then there exists a polynomial-size certificate `w`
  with `acc x w = true`. -/
def InPromiseNP (P L : List Bool → Prop) : Prop :=
  ∃ (M : FiniteAlphabetMachine) (Cw Dw Ct Dt : ℕ) (acc : List Bool → List Bool → Bool),
    (∀ x w : List Bool,
      MachineDecidesInTime M (pairBits x w) (acc x w) (Ct * (x.length + w.length + 1) ^ Dt)) ∧
    (∀ x w : List Bool, acc x w = true → L x) ∧
    (∀ x : List Bool, P x → L x →
      ∃ w : List Bool, w.length ≤ Cw * (x.length + 1) ^ Dw ∧ acc x w = true)

/-- A language `L : List Bool → Prop` is deterministically decidable in `2^{poly(|x|)}` bit-time
on a fixed finite-alphabet `Turing.FinTM2`. -/
def InExpTime (L : List Bool → Prop) : Prop :=
  ∃ (M : FiniteAlphabetMachine) (C D : ℕ) (dec : List Bool → Bool),
    (∀ x : List Bool,
      MachineDecidesInTime M x (dec x) (2 ^ (C * (x.length + 1) ^ D))) ∧
    (∀ x : List Bool, L x ↔ dec x = true)

end Complexity

end Smale5
