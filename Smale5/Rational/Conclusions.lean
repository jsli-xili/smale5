/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Rational.Complete
import Smale5.Paper.Route

/-! # Theorems 1 and 2 and Corollary 3

Lemma 4 supplies the parametrization. Theorem 2 requires no height bound on hyperbolic
curves. The combined statement takes the quantitative Siegel bound as its only input.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.Paper
open Polynomial


open Smale5.Machine

theorem theorem2_via_lemma4_frozen : Theorem2Statement := theorem2_via_lemma4

theorem theorem1_via_lemma4 (h : QuantitativeSiegelHyp) : Theorem1Statement :=
  theorem1_from_manuscript lemma4_unconditional (geometry_of_height_bound h)

theorem corollary3_via_lemma4 (h : QuantitativeSiegelHyp) : Corollary3Statement :=
  corollary3_from_manuscript lemma4_unconditional h

theorem infinitude_bits_via_lemma4 (h : QuantitativeSiegelHyp) :
    ∃ C D : ℕ, ∀ g : IntBivPoly, HasInfinitelyManyIntZeros g ↔
      ∃ w : List Bool, w.length ≤ C * ((encodeDense g).length+1)^D ∧
        infinitudeVerifyBits (encodeDense g) w = true :=
  infinitude_certificates (geometry_of_height_bound h) lemma4_unconditional

theorem all_via_lemma4 (h : QuantitativeSiegelHyp) :
    Theorem1Statement ∧ Theorem2Statement ∧ Corollary3Statement ∧ MachineClaims :=
  ⟨theorem1_via_lemma4 h,theorem2_via_lemma4_frozen,corollary3_via_lemma4 h,
    corollary3_iff_machines.mp (corollary3_via_lemma4 h)⟩

theorem all_via_external_siegel (h : EffectiveMordellSharpSiegel) :
    Theorem1Statement ∧ Theorem2Statement ∧ Corollary3Statement ∧ MachineClaims :=
  all_via_lemma4 (quantitativeSiegelHyp_of_effectiveMordellSharp h)

end Smale5.Paper
