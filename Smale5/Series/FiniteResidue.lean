/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.FiniteCorner
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Reduction of a finite corner over the algebraic closure of its residue field -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) {d ν a : ℕ} {G : Polynomial (Polynomial K)}

abbrev ResField := IsLocalRing.ResidueField v.valuationSubring
abbrev ResClosure := AlgebraicClosure (ResField v)

def reduce : v.valuationSubring →+* ResClosure v :=
  (algebraMap (ResField v) (ResClosure v)).comp (IsLocalRing.residue _)

theorem reduce_ne_zero (x : v.valuationSubring) : reduce v x ≠ 0 ↔ v (x : K) = 1 := by
  have hx := (Valuation.mem_valuationSubring_iff v _).mp x.property
  rw [reduce,RingHom.comp_apply,_root_.map_ne_zero,Ne,IsLocalRing.residue_eq_zero_iff,
    Valuation.mem_maximalIdeal_iff _ v,not_lt]
  exact ⟨hx.antisymm,fun h => h.ge⟩

theorem tame_residue (hw : v (d.factorial : K) = 1) :
    (d.factorial : ResClosure v) ≠ 0 := by
  rw [← map_natCast (reduce v),reduce_ne_zero]
  simpa using hw

theorem lift_integral (h : ∀ j n, v ((G.coeff j).coeff n) ≤ 1) :
    ∃ H : Polynomial (Polynomial v.valuationSubring), mapBivPoly v.valuationSubring.subtype H = G := by
  let f := v.valuationSubring.subtype
  apply (mem_lifts (f := mapRingHom f) G).mp
  rw [lifts_iff_coeff_lifts]
  intro j
  apply (mem_lifts (f := f) (G.coeff j)).mp
  rw [lifts_iff_coeff_lifts]
  intro n
  exact ⟨⟨_,(Valuation.mem_valuationSubring_iff v _).mpr (h j n)⟩,rfl⟩

/-- Keep the lift so identities involving the resultant can use the same
residue map as the factorization. -/
theorem finite_residue (hf : FiniteSplitCorner v G d ν a) :
    ∃ H : Polynomial (Polynomial v.valuationSubring),
      mapBivPoly v.valuationSubring.subtype H = G ∧ H.Monic ∧ H.natDegree = d ∧
      ∀ j n, ((mapBivPoly (reduce v) H).coeff j).coeff n ≠ 0 ↔ v ((G.coeff j).coeff n) = 1 := by
  obtain ⟨H,hH⟩ := lift_integral v hf.integral
  have he (j n : ℕ) :
      v.valuationSubring.subtype ((H.coeff j).coeff n) = (G.coeff j).coeff n := by
    rw [← hH,mapBivPoly_coeff]
  have htop : H.coeff d = 1 := by
    have hu := hf.monic.coeff_natDegree
    rw [hf.degree] at hu
    ext1 n
    apply Subtype.ext
    change v.valuationSubring.subtype _ = v.valuationSubring.subtype _
    rw [he,hu,coeff_one,coeff_one]
    split <;> simp
  have hdeg : H.natDegree = d := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (htop.trans_ne one_ne_zero)
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    ext1 n
    apply Subtype.ext
    change v.valuationSubring.subtype ((H.coeff j).coeff n) =
      v.valuationSubring.subtype ((0 : Polynomial v.valuationSubring).coeff n)
    rw [he,coeff_eq_zero_of_natDegree_lt (hf.degree.trans_lt hj),coeff_zero,coeff_zero,map_zero]
  refine ⟨H,hH,by rw [Monic,leadingCoeff,hdeg,htop],hdeg,?_⟩
  intro j n
  rw [mapBivPoly_coeff,reduce_ne_zero,← he]
  rfl

end Smale5.TameBranches
