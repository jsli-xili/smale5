/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5

/-! # Paper statements and machine bounds

The examples compare integer solvability and infinitude with their encoded languages.
They also identify the two machine bounds and the Galois action in Lemma 4.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Smale5.Verification

-- Corollary 3 applies to every bivariate integer polynomial.
example (f : MvPolynomial (Fin 2) ℤ) :
    Smale5.FeasibilityLang (Smale5.encodeDense f) ↔
      ∃ a b : ℤ, MvPolynomial.eval ![a,b] f = 0 :=
  Smale5.Paper.feasible f

example (f : Smale5.IntBivPoly) :
    Smale5.Paper.paperSize f ≤ ((Smale5.encodeDense f).length : ℝ) ∧
    ((Smale5.encodeDense f).length : ℝ) ≤ 10 * Smale5.Paper.paperSize f + 2 :=
  Smale5.dense_length_bounds f

example (f : Smale5.IntBivPoly) :
    Smale5.Paper.smaleSize f ≤ ((Smale5.encodeDense f).length : ℝ) ∧
    ((Smale5.encodeDense f).length : ℝ) ≤ 30 * Smale5.Paper.smaleSize f + 2 :=
  Smale5.Paper.smale_length_bounds f

example : Smale5.InNP Smale5.FeasibilityLang ∧ Smale5.InExpTime Smale5.FeasibilityLang :=
  Smale5.corollary3

-- The same decision problem on arbitrary bit strings, including invalid encodings.
example (x : List Bool) :
    Smale5.FeasibilityLang x ↔ ∃ f : MvPolynomial (Fin 2) ℤ,
      Smale5.decodeDense x = some f ∧ ∃ a b : ℤ, MvPolynomial.eval ![a,b] f = 0 :=
  Smale5.Paper.input_iff x

example : Smale5.Corollary3Statement ↔ Smale5.Paper.MachineClaims :=
  Smale5.Paper.corollary3_iff_machines

-- Theorems 1 and 2. Finiteness is the complement of infinitude on valid inputs.
example (f : Smale5.IntBivPoly) :
    Smale5.InfinitudeLang (Smale5.encodeDense f) ↔
      {p : ℤ × ℤ | MvPolynomial.eval ![p.1,p.2] f = 0}.Infinite :=
  Smale5.Paper.infinite f

example (f : Smale5.IntBivPoly) :
    (∀ g : Smale5.IntBivPoly, Smale5.decodeDense (Smale5.encodeDense f) = some g →
      Smale5.HasFinitelyManyIntZeros g) ↔
      {p : ℤ × ℤ | MvPolynomial.eval ![p.1,p.2] f = 0}.Finite :=
  Smale5.Paper.finite f

example (f : Smale5.IntBivPoly) :
    Smale5.NonhyperbolicPromise (Smale5.encodeDense f) ↔
    Irreducible (MvPolynomial.map (Int.castRingHom Smale5.AlgebraicNumbers) f) ∧
      ∃ g r : ℕ, Smale5.HasCurveType f g r ∧ 2 * (g : ℤ) - 2 + r ≤ 0 :=
  Smale5.Paper.promise f

-- The four statements and the machine bounds
example : Smale5.Paper.Lemma4WithPlaces := Smale5.lemma4
example : Smale5.Theorem1Statement := Smale5.theorem1
example : Smale5.Theorem2Statement := Smale5.theorem2
example : Smale5.Corollary3Statement := Smale5.corollary3
example : Smale5.Paper.MachineClaims := Smale5.machines

example : Smale5.Theorem1Statement ∧ Smale5.Theorem2Statement ∧
    Smale5.Corollary3Statement ∧ Smale5.Paper.MachineClaims :=
  Smale5.main

-- Lemma 4 with the Galois action on the places at infinity
example : Smale5.Theorem1Statement ∧ Smale5.Theorem2Statement ∧
    Smale5.Corollary3Statement ∧ Smale5.Paper.Lemma4WithPlaces ∧
    Smale5.Paper.MachineClaims := Smale5.paper

example : Smale5.Paper.Lemma4 ↔ Smale5.Paper.Lemma4WithPlaces :=
  Smale5.Paper.lemma4_iff_places

example (F : Smale5.IntBivPoly) (hf : Smale5.IsAbsIrreducible F)
    (hi : Smale5.HasInfinitelyManyIntZeros F) :
    Smale5.Paper.Places.OneOrRealPair F := Smale5.infinite_places hf hi

open Smale5.Paper.Places in
example {F : Smale5.IntBivPoly} {m H k : ℕ}
    {Ω : Type} [Field Ω] [Algebra K Ω] {x y : Ω}
    (hf : Smale5.IsAbsIrreducible F) (h : Model F x y)
    (p : Smale5.Paper.Forms F m H) (hd : Smale5.Paper.Denominator p.C m 2 k) :
    (SplitRat x y ↔ SplitShape p.C m) ∧ (Pair x y ↔ PairShape p.C m k) :=
  two_place_cases hf h p hd

open Smale5.Paper.Places in
example {F : Smale5.IntBivPoly} {m H : ℕ}
    {Ω : Type} [Field Ω] [Algebra K Ω] {x y : Ω}
    (hf : Smale5.IsAbsIrreducible F) (h : Model F x y)
    (p : Smale5.Paper.Forms F m H) :
    ∃ e : Ω ≃ₐ[K] R, Set.BijOn (pointAt e) (Smale5.projRoots p.C) (infinity x y) ∧
      ∀ (σ : G) (q t : Option K), Moves x y σ (pointAt e q) (pointAt e t) ↔ q.map σ = t := by
  obtain ⟨e,he⟩ := correspondence hf h p
  exact ⟨e,he.2.2.1,he.2.2.2.2⟩

-- Integer zeros and finiteness
example : Smale5.IntBivPoly = MvPolynomial (Fin 2) ℤ := rfl
example (f : Smale5.IntBivPoly) :
    Smale5.HasIntZero f ↔ ∃ x y : ℤ, Smale5.evalInt f x y = 0 :=
  Smale5.hasIntZero_iff f
example (f : Smale5.IntBivPoly) :
    Smale5.HasFinitelyManyIntZeros f ↔ ¬ Smale5.HasInfinitelyManyIntZeros f :=
  Smale5.hasFinitelyManyIntZeros_iff_not_infinite f

-- Dense encoding faithfulness and edge cases
example (f : Smale5.IntBivPoly) :
    Smale5.decodeDense (Smale5.encodeDense f) = some f ∧
    Smale5.denseSize f ≤ (Smale5.encodeDense f).length ∧
    (Smale5.encodeDense f).length ≤ 5 * Smale5.denseSize f + 2 :=
  Smale5.dense_encoding_faithful f

example : Smale5.decodeDense [] = none := Smale5.decodeDense_nil
example : Smale5.decodeDense (Smale5.encodeDense 0) = some 0 := Smale5.decodeDense_zero
example : Smale5.decodeDense (Smale5.encodeNatBits 1 ++ Smale5.encodeIntList [0, 0, 0]) = none :=
  Smale5.decodeDense_padded_zero_rejected

-- Complexity classes in Theorems 1 and 2 and Corollary 3
example : Smale5.Theorem1Statement =
    (Smale5.InNP Smale5.InfinitudeLang ∧
     Smale5.InCoNP (fun x => ∀ f : Smale5.IntBivPoly,
       Smale5.decodeDense x = some f → Smale5.HasFinitelyManyIntZeros f)) := rfl

example : Smale5.Theorem2Statement =
    Smale5.InPromiseNP Smale5.NonhyperbolicPromise Smale5.FeasibilityLang := rfl

example : Smale5.Corollary3Statement =
    (Smale5.InNP Smale5.FeasibilityLang ∧ Smale5.InExpTime Smale5.FeasibilityLang) := rfl

example : Smale5.ConditionalCorollary3Statement =
    (Smale5.QuantitativeSiegelHyp → Smale5.Corollary3Statement) := rfl

-- Divisibility, certificate soundness and the Siegel bound
example (A L S₁ T₁ S₂ T₂ : Smale5.IntBivPoly) (K lam u v : ℤ) (m : ℕ)
    (hcop : IsCoprime u v)
    (h1 : S₁ * A + T₁ * L = MvPolynomial.C K * Smale5.varX ^ (m + 1))
    (h2 : S₂ * A + T₂ * L = MvPolynomial.C K * Smale5.varY ^ (m + 1))
    (hL : Smale5.evalInt L u v = lam)
    (hdivA : lam ∣ Smale5.evalInt A u v) :
    lam ∣ K :=
  Smale5.section3_bezout_divisibility A L S₁ T₁ S₂ T₂ K lam u v m hcop h1 h2 hL hdivA

example (A : Smale5.IntBivPoly) (m : ℕ) (hA : A.IsHomogeneous m) (u v : ℤ)
    (hcop : IsCoprime u v) (hdvd : v ∣ Smale5.evalInt A u v) :
    v ∣ Smale5.evalInt A 1 0 :=
  Smale5.dvd_eval_one_zero_of_homog_coprime A m hA u v hcop hdvd

example (f : Smale5.IntBivPoly) (P Q : Polynomial ℤ)
    (hnonconst : 1 ≤ P.natDegree ∨ 1 ≤ Q.natDegree)
    (hzero : ∀ t : ℤ, Smale5.evalInt f (P.eval t) (Q.eval t) = 0) :
    Smale5.HasInfinitelyManyIntZeros f :=
  Smale5.section3_affine_line_sound f P Q hnonconst hzero

example (hSiegel : Smale5.QuantitativeSiegelHyp)
    (f : Smale5.IntBivPoly) (H : ℝ) (hhyp : Smale5.IsHyperbolic f)
    (hcoeff : ∀ e : Fin 2 →₀ ℕ, Smale5.intAbsLogHeight (f.coeff e) ≤ H)
    (x y : ℤ) (hzero : Smale5.evalInt f x y = 0) :
    Smale5.logHeight x y ≤ Real.log 3 + (f.totalDegree : ℝ) ^ (2 ^ 420) * (H + 1) ∧
    x.natAbs.size ≤ Nat.ceil (((f.totalDegree : ℝ) ^ (2 ^ 420) * (H + 1)) / Real.log 2) + 1 ∧
    y.natAbs.size ≤ Nat.ceil (((f.totalDegree : ℝ) ^ (2 ^ 420) * (H + 1)) / Real.log 2) + 1 :=
  Smale5.siegel_height_and_bit_length_bridge hSiegel f H hhyp hcoeff x y hzero

-- The geometric hypotheses used in each result
example : Smale5.Paper.Lemma4 := Smale5.Paper.lemma4_unconditional
example : Smale5.Theorem2Statement := Smale5.Paper.theorem2_via_lemma4_frozen
example (h : Smale5.QuantitativeSiegelHyp) : Smale5.Theorem1Statement :=
  Smale5.Paper.theorem1_via_lemma4 h
example (h : Smale5.QuantitativeSiegelHyp) : Smale5.Corollary3Statement :=
  Smale5.Paper.corollary3_via_lemma4 h
example (h : Smale5.QuantitativeSiegelHyp) :
    Smale5.Theorem1Statement ∧ Smale5.Theorem2Statement ∧
    Smale5.Corollary3Statement ∧ Smale5.Paper.MachineClaims :=
  Smale5.Paper.all_via_lemma4 h

end Smale5.Verification
