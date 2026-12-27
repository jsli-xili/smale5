/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Rational.High
import Smale5.Local.BranchBounds

/-! # Lemma 4 from the branch estimates

The bound on the initial coefficients of a branch supplies the denominator estimate in
the adjoint construction. The proof of Lemma 4 uses a rational point without bounding
its height.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.Paper
open Polynomial


open Smale5.Machine

theorem lemma4_unconditional : Lemma4 :=
  lemma4_of_prefix branchInitialPrefix_all

theorem higher_one_unconditional : HigherOne :=
  lemma4_iff_one.mp lemma4_unconditional

theorem higher_relations_unconditional : HigherRelations :=
  lemma4_iff_relations.mp lemma4_unconditional

theorem full_rational_clause : Clause3Hyp :=
  clause3_of_lemma4 lemma4_unconditional

theorem theorem2_via_lemma4 : InPromiseNP NonhyperbolicPromise FeasibilityLang :=
  section4_promise lemma4_unconditional

theorem theorem1_via_finiteness (h : QualitativeFiniteness) : Section3Goal :=
  section3 (geometry_iff_finiteness.mpr h) lemma4_unconditional

theorem promise_bits_via_lemma4 :
    ∃ C D : ℕ, ∀ g : IntBivPoly, IsAbsIrreducible g → IsNonhyperbolic g →
      ((∃ x y : ℤ, evalInt g x y = 0) ↔
        ∃ w : List Bool, w.length ≤ C * ((encodeDense g).length+1)^D ∧
          feasibilityVerifyBits (encodeDense g) w = true) :=
  promise_certificates lemma4_unconditional

end Smale5.Paper
