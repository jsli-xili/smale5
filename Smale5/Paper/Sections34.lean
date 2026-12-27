/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Paper.Section2
import Smale5.Geometry.RiemannRochGenus

/-! # The qualitative and promise reductions of Sections 3 and 4

No quantitative height bound for hyperbolic curves is imported here.
The only part of the classification of infinitely many integral points
used below is written out in the type of InfinitudeGeometry. -/
set_option autoImplicit false
namespace Smale5.Paper
open Smale5.Machine

def InfinitudeGeometry : Prop :=
  ∀ g : IntBivPoly, IsAbsIrreducible g → 1 ≤ g.degreeOf 0 → 1 ≤ g.degreeOf 1 →
    HasInfinitelyManyIntZeros g →
      ∃ r : ℕ, (r = 1 ∨ r = 2) ∧ HasCurveType g 0 r

def QualitativeFiniteness : Prop :=
  ∀ g : IntBivPoly, IsAbsIrreducible g → 1 ≤ g.degreeOf 0 → 1 ≤ g.degreeOf 1 →
    ¬ IsNonhyperbolic g → HasFinitelyManyIntZeros g

theorem geometry_iff_finiteness : InfinitudeGeometry ↔ QualitativeFiniteness := by
  constructor
  · intro h g hg hx hy hn
    rw [hasFinitelyManyIntZeros_iff_not_infinite]
    intro hi
    obtain ⟨r,hr,hct⟩ := h g hg hx hy hi
    exact hn ⟨0,r,hct,by omega⟩
  · intro h g hg hx hy hi
    apply genus_eq_zero_of_isNonhyperbolic hx hy
    by_contra hn
    exact (hasFinitelyManyIntZeros_iff_not_infinite g).mp (h g hg hx hy hn) hi

/-- Only the qualitative geometry of infinite components enters this step. -/
theorem parameter_input (hgeom : InfinitudeGeometry) (hp : Clause3Hyp) :
    NonhyperbolicParamHyp := by
  obtain ⟨c,e,hp⟩ := hp
  refine ⟨c,e,fun g hg hx hy => ⟨clause1_dichotomy g hg,?_,hp g hg hx hy⟩⟩
  intro hi
  obtain ⟨r,hr,hct⟩ := hgeom g hg hx hy hi
  exact ⟨0,r,hct,by omega⟩

/-- The irreducible-component step. The rational point supplied to
Lemma 4 comes from deleting the finite set of singular points. -/
theorem infinite_component (hgeom : InfinitudeGeometry)
    {g : IntBivPoly} (hirr : Irreducible (toQ g))
    (hx : 1 ≤ g.degreeOf 0) (hy : 1 ≤ g.degreeOf 1)
    (hi : HasInfinitelyManyIntZeros g) :
    IsAbsIrreducible g ∧ (∃ x y : ℤ, IsNonsingularIntZero g x y) ∧
      (∃ x y : ℚ, SmoothRat g x y) ∧
      ∃ r : ℕ, (r = 1 ∨ r = 2) ∧ HasCurveType g 0 r := by
  obtain ⟨⟨a,b,h0,hgrad⟩,hg⟩ := exists_nonsingular_intZero_of_infinite g hirr hx hi
  have hs := (isNonsingularIntZero_iff_toQ g a b).mpr ⟨h0,hgrad⟩
  exact ⟨hg,⟨a,b,hs⟩,⟨a,b,(smoothRat_int_iff g a b).mpr hs⟩,hgeom g hg hx hy hi⟩

/-- Same statement as Theorem 1, expressed without importing the module
that also contains the quantitative Siegel bridge. -/
def Section3Goal : Prop :=
  InNP InfinitudeLang ∧
    InCoNP (fun x => ∀ g : IntBivPoly, decodeDense x = some g → HasFinitelyManyIntZeros g)

theorem section3_of_clause3 (hgeom : InfinitudeGeometry) (hp : Clause3Hyp) :
    Section3Goal := by
  have h := parameter_input hgeom hp
  exact ⟨theorem1_infinitude_inNP_of_paramHyp h,theorem1_finitude_valid_inCoNP_of_paramHyp h⟩

theorem section3 (hgeom : InfinitudeGeometry) (h4 : Lemma4) : Section3Goal :=
  section3_of_clause3 hgeom (clause3_of_lemma4 h4)

theorem section4_promise (h4 : Lemma4) :
    InPromiseNP NonhyperbolicPromise FeasibilityLang :=
  theorem2_of_clause3 (clause3_of_lemma4 h4)

/-- Both directions for the bit-level verifier on canonical inputs. -/
theorem infinitude_certificates (hgeom : InfinitudeGeometry) (h4 : Lemma4) :
    ∃ C D : ℕ, ∀ g : IntBivPoly, HasInfinitelyManyIntZeros g ↔
      ∃ w : List Bool, w.length ≤ C * ((encodeDense g).length + 1)^D ∧
        infinitudeVerifyBits (encodeDense g) w = true := by
  obtain ⟨C,D,h⟩ := infinitude_witness_completeness_of_paramHyp
    (parameter_input hgeom (clause3_of_lemma4 h4))
  refine ⟨C,D,fun g => ⟨fun hg => h _ ⟨g,decodeDense_encodeDense g,hg⟩,?_⟩⟩
  rintro ⟨w,_,hw⟩
  obtain ⟨f,hf,hf'⟩ := infinitudeVerifyBits_sound _ w hw
  rw [decodeDense_encodeDense,Option.some.injEq] at hf
  exact hf.symm ▸ hf'

theorem promise_certificates (h4 : Lemma4) :
    ∃ C D : ℕ, ∀ g : IntBivPoly, IsAbsIrreducible g → IsNonhyperbolic g →
      ((∃ x y : ℤ, evalInt g x y = 0) ↔
        ∃ w : List Bool, w.length ≤ C * ((encodeDense g).length+1)^D ∧
          feasibilityVerifyBits (encodeDense g) w = true) := by
  obtain ⟨C,D,h⟩ := nonhyperbolic_feasibility_witness_completeness_of_clause3
    (clause3_of_lemma4 h4)
  refine ⟨C,D,fun g hg hn => ?_⟩
  rw [← hasIntZero_iff]
  constructor
  · intro hz
    exact h _ ⟨g,decodeDense_encodeDense g,hg,hn⟩ ⟨g,decodeDense_encodeDense g,hz⟩
  · rintro ⟨w,_,hw⟩
    obtain ⟨f,hf,hf'⟩ := feasibilityVerifyBits_sound _ w hw
    rw [decodeDense_encodeDense,Option.some.injEq] at hf
    exact hf.symm ▸ hf'

end Smale5.Paper
