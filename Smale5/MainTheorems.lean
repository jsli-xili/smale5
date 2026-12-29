/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Smale5.Paper.IntegralPlaces
import Smale5.Rational.Conclusions
import Smale5.Local.LocalPrefixNuTwoGeneral
import Statements.EffectiveMordellSharpProvedB

/-! # Smale's fifth problem and its stronger NP formulation

`smale_fifth` and `feasibility_np` give the two machine statements of Corollary 3.
-/

set_option autoImplicit false
namespace Smale5

theorem siegel_statement_eq :
    EffectiveMordellSharpSiegel =
      EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Siegel := rfl

theorem quantitativeSiegel_proved : QuantitativeSiegelHyp :=
  quantitativeSiegelHyp_of_effectiveMordellSharp
    (siegel_statement_eq.mpr EffectiveMordellSharpProofB.theoremProved.2)

/-- Theorem 1. Infinitude is in NP and finiteness is in coNP on valid encodings. -/
theorem theorem1 :
    InNP InfinitudeLang ∧
    InCoNP (fun x => ∀ f : IntBivPoly, decodeDense x = some f → HasFinitelyManyIntZeros f) :=
  Paper.theorem1_via_lemma4 quantitativeSiegel_proved

/-- Theorem 2. Integer feasibility for absolutely irreducible nonhyperbolic curves is in promise-NP. -/
theorem theorem2 : InPromiseNP NonhyperbolicPromise FeasibilityLang :=
  Paper.theorem2_via_lemma4_frozen

/-- Corollary 3. Integer feasibility is in NP and in deterministic exponential time. -/
theorem corollary3 : InNP FeasibilityLang ∧ InExpTime FeasibilityLang :=
  Paper.corollary3_via_lemma4 quantitativeSiegel_proved

/-- Lemma 4. Polynomial-size parametrization with the Galois action at infinity. -/
theorem lemma4 : Paper.Lemma4WithPlaces :=
  Paper.lemma4_iff_places.mp Paper.lemma4_unconditional

/-- The length of the dense encoding is linear in the logarithmic size from Section 1. -/
theorem dense_length_bounds (f : IntBivPoly) :
    Paper.paperSize f ≤ ((encodeDense f).length : ℝ) ∧
    ((encodeDense f).length : ℝ) ≤ 10 * Paper.paperSize f + 2 := by
  obtain ⟨lo, hi⟩ := Paper.paperSize_bounds f
  have h₁ : (denseSize f : ℝ) ≤ ((encodeDense f).length : ℝ) := by
    exact_mod_cast denseSize_le_encodeDense_length f
  have h₂ : ((encodeDense f).length : ℝ) ≤ 5 * (denseSize f : ℝ) + 2 := by
    exact_mod_cast encodeDense_length_le_denseSize f
  exact ⟨lo.trans h₁, by linarith⟩

/-- Smale's fifth problem. One finite-alphabet machine decides whether `f` has an
integer zero in at most `2^(C * (n + 1)^D)` steps on inputs of length `n`. -/
theorem smale_fifth :
    ∃ (M : FiniteAlphabetMachine) (C D : ℕ) (dec : List Bool → Bool),
      (∀ x, MachineDecidesInTime M x (dec x) (2 ^ (C * (x.length + 1)^D))) ∧
      ∀ f : MvPolynomial (Fin 2) ℤ,
        (∃ a b : ℤ, MvPolynomial.eval ![a,b] f = 0) ↔ dec (encodeDense f) = true := by
  obtain ⟨M, C, D, dec, time, correct⟩ := corollary3.2
  exact ⟨M, C, D, dec, time, fun f => (Paper.feasible f).symm.trans (correct (encodeDense f))⟩

/-- The stronger NP statement. The certificate length is polynomial in the input length.
One fixed machine verifies certificates in time polynomial in the combined length. -/
theorem feasibility_np :
    ∃ (M : FiniteAlphabetMachine) (Cw Dw Ct Dt : ℕ) (acc : List Bool → List Bool → Bool),
      (∀ x w : List Bool, MachineDecidesInTime M (pairBits x w) (acc x w)
        (Ct * (x.length + w.length + 1)^Dt)) ∧
      ∀ f : MvPolynomial (Fin 2) ℤ,
        (∃ a b : ℤ, MvPolynomial.eval ![a,b] f = 0) ↔
          ∃ w : List Bool, w.length ≤ Cw * ((encodeDense f).length + 1)^Dw ∧
            acc (encodeDense f) w = true := by
  obtain ⟨M, Cw, Dw, Ct, Dt, acc, time, correct⟩ := corollary3.1
  exact ⟨M, Cw, Dw, Ct, Dt, acc, time, fun f =>
    (Paper.feasible f).symm.trans (correct (encodeDense f))⟩

/-- On malformed inputs the decider rejects and no certificate within the length bound is accepted. -/
theorem machines : Paper.MachineClaims :=
  Paper.corollary3_iff_machines.mp corollary3

/-- Theorems 1 and 2, Corollary 3 and the machine bounds. -/
theorem main :
    Theorem1Statement ∧ Theorem2Statement ∧ Corollary3Statement ∧ Paper.MachineClaims :=
  ⟨theorem1, theorem2, corollary3, machines⟩

/-- An absolutely irreducible curve with infinitely many integer points has genus zero
and either one rational place or a real conjugate pair at infinity. -/
theorem infinite_places {F : IntBivPoly} (hf : IsAbsIrreducible F)
    (hi : HasInfinitelyManyIntZeros F) : Paper.Places.OneOrRealPair F :=
  Paper.Places.infinite_places (Paper.geometry_of_height_bound quantitativeSiegel_proved)
    lemma4 hf hi

/-- The four results, including the arithmetic classification in Lemma 4, and both machine bounds. -/
theorem paper :
    Theorem1Statement ∧ Theorem2Statement ∧ Corollary3Statement ∧
      Paper.Lemma4WithPlaces ∧ Paper.MachineClaims :=
  ⟨theorem1, theorem2, corollary3, lemma4, machines⟩

end Smale5
