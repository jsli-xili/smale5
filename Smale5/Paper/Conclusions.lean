/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Paper.Sections34
import Smale5.PaperSemantics
import Smale5.SiegelTypeBridge

/-! # The published complexity statements with their separate mathematical inputs -/
set_option autoImplicit false
namespace Smale5.Paper
open Smale5.Machine

/-- This type check compares the Siegel-free version with the statement in Section 1. -/
theorem section3_goal_eq : Section3Goal = Theorem1Statement := rfl

theorem theorem1_from_manuscript (h4 : Lemma4) (hgeom : InfinitudeGeometry) :
    Theorem1Statement := section3 hgeom h4

theorem theorem2_from_manuscript (h4 : Lemma4) :
    Theorem2Statement := section4_promise h4

theorem geometry_of_height_bound (h : QuantitativeSiegelHyp) : InfinitudeGeometry := by
  intro g hg hx hy hi
  exact genus_eq_zero_of_isNonhyperbolic hx hy (clause2_of_quantitativeSiegelHyp h g hg hi)

theorem corollary3_from_manuscript (h4 : Lemma4) (h : QuantitativeSiegelHyp) :
    Corollary3Statement := by
  have hp := parameter_input (geometry_of_height_bound h) (clause3_of_lemma4 h4)
  obtain ⟨c,e,hc⟩ := feasibility_witness_completeness_of_paramHyp_and_siegel hp h
  exact ⟨inNP_feasibility_of_witness_completeness c e hc,
    inExpTime_feasibility_of_witness_completeness c e hc⟩

theorem manuscript_machines (h4 : Lemma4) (h : EffectiveMordellSharpSiegel) :
    MachineClaims :=
  corollary3_iff_machines.mp (corollary3_from_manuscript h4
    (quantitativeSiegelHyp_of_effectiveMordellSharp h))

/-- The first conclusion uses the qualitative input alone besides Lemma 4.
The second does not require either finiteness input. -/
theorem manuscript_reduction (h4 : Lemma4) :
    (InfinitudeGeometry → Theorem1Statement) ∧ Theorem2Statement ∧
      (QuantitativeSiegelHyp → Corollary3Statement) :=
  ⟨theorem1_from_manuscript h4, theorem2_from_manuscript h4,
    corollary3_from_manuscript h4⟩

end Smale5.Paper
