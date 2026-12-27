/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Complexity.Theorem12
import Smale5.Parametrization.Clause3Assembly
import Smale5.Local.EffectiveEisenstein

/-! # Theorem 2 from the parametrization bound

The verifier for the promise problem uses only the third clause of
NonhyperbolicParamHyp. Neither a quantitative height bound nor a finiteness theorem is
required.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Smale5.Machine

namespace Smale5

/-- **Clause 3 of `NonhyperbolicParamHyp`**: effective polynomial-size canonical
parametrization for nonhyperbolic absolutely irreducible curves with a nonsingular integer zero. -/
def Clause3Hyp : Prop :=
  ∃ Cp Dp : ℕ, ∀ g : IntBivPoly,
    IsAbsIrreducible g →
    1 ≤ g.degreeOf 0 →
    1 ≤ g.degreeOf 1 →
    IsNonhyperbolic g →
    (∃ x₀ y₀ : ℤ, IsNonsingularIntZero g x₀ y₀) →
    ∃ cp : CanonicalParam g,
      cp.bitSize ≤ Cp * ((encodeDense g).length + 1) ^ Dp ∧
      ∀ x y : ℤ, IsNonsingularIntZero g x y →
        ∃ u v : ℤ, IsCoprime u v ∧
          evalInt cp.C u v ≠ 0 ∧
          evalInt cp.C u v ∣ evalInt cp.A u v ∧
          evalInt cp.C u v ∣ evalInt cp.B u v ∧
          x = evalInt cp.A u v / evalInt cp.C u v ∧
          y = evalInt cp.B u v / evalInt cp.C u v

/-- Uniform polynomial-size witness completeness for `feasibilityVerifyBits` on
`NonhyperbolicPromise` from `Clause3Hyp` alone (completely Siegel-free). -/
theorem nonhyperbolic_feasibility_witness_completeness_of_clause3 (hC3 : Clause3Hyp) :
    ∃ Cw Dw : ℕ, ∀ x : List Bool, NonhyperbolicPromise x → FeasibilityLang x →
      ∃ w : List Bool, w.length ≤ Cw * (x.length + 1) ^ Dw ∧
        feasibilityVerifyBits x w = true := by
  obtain ⟨Cp, Dp, hP⟩ := hC3
  refine ⟨100000000 * (Cp * 101 ^ Dp + 4) ^ 10, 60 * Dp + 10, ?_⟩
  intro x ⟨f, hdec, habs, hnonhyp⟩ ⟨f', hdec', hzero⟩
  rw [hdec] at hdec'
  cases Option.some.inj hdec'
  have hx_eq : x = encodeDense f := encodeDense_eq_of_decodeDense hdec
  rw [hx_eq]
  set L := (encodeDense f).length
  set N := L + 1
  have hN1 : 1 ≤ N := by omega
  have hpow_ge : ∀ a b : ℕ, a ≤ b → N ^ a ≤ N ^ b := fun a b hab => Nat.pow_le_pow_right hN1 hab
  have hC_ge : 100000000 ≤ 100000000 * (Cp * 101 ^ Dp + 4) ^ 10 :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  obtain ⟨hirr, hfne⟩ := irreducible_toQ_of_isAbsIrreducible habs
  obtain ⟨⟨a, b⟩, hab⟩ := hzero
  by_cases hdx : f.degreeOf 0 = 0
  · obtain ⟨hb_le, hline⟩ := exists_horizontal_line_of_degreeOf_zero f hfne hdx hab
    have h0b : evalInt f 0 b = 0 := hline 0
    refine ⟨false :: encodePointWitness f 0 b, ?_, pointVerifyBits_encodePointWitness f 0 b h0b⟩
    have hb_sz : b.natAbs.size ≤ 2 * N := by
      refine le_trans (Nat.size_le_size hb_le) (le_trans (nat_size_mul_le _ _) ?_)
      have hd_sz : (f.totalDegree + 1).size ≤ N :=
        le_trans (nat_size_le_self _) (by have := totalDegree_le_encodeDense_length f; omega)
      have hm_sz : (maxCoeff2 f).size ≤ L := maxCoeff2_size_le_encodeDense_length f
      omega
    have hpt : (encodePointWitness f 0 b).length ≤
        4 * N ^ 3 + 2 * (0 : ℤ).natAbs.size + b.natAbs.size + 20 := encodePointWitness_length_le f 0 b
    have h0s : (0 : ℤ).natAbs.size = 0 := by decide
    have hN3 : N ^ 3 ≤ N ^ (60 * Dp + 10) := hpow_ge 3 _ (by omega)
    have hN1_p : N ≤ N ^ (60 * Dp + 10) := le_trans (by simp) (hpow_ge 1 _ (by omega))
    have h1_p : 1 ≤ N ^ (60 * Dp + 10) := Nat.one_le_pow _ _ hN1
    simp only [List.length_cons]
    have hbig : 4 * N ^ 3 + 2 * (0 : ℤ).natAbs.size + b.natAbs.size + 21 ≤
        100 * N ^ (60 * Dp + 10) := by omega
    exact le_trans (by omega) (le_trans hbig (Nat.mul_le_mul_right _ (by omega)))
  · by_cases hdy : f.degreeOf 1 = 0
    · obtain ⟨ha_le, hline⟩ := exists_vertical_line_of_degreeOf_zero f hfne hdy hab
      have ha0 : evalInt f a 0 = 0 := hline 0
      refine ⟨false :: encodePointWitness f a 0, ?_, pointVerifyBits_encodePointWitness f a 0 ha0⟩
      have ha_sz : a.natAbs.size ≤ 2 * N := by
        refine le_trans (Nat.size_le_size ha_le) (le_trans (nat_size_mul_le _ _) ?_)
        have hd_sz : (f.totalDegree + 1).size ≤ N :=
          le_trans (nat_size_le_self _) (by have := totalDegree_le_encodeDense_length f; omega)
        have hm_sz : (maxCoeff2 f).size ≤ L := maxCoeff2_size_le_encodeDense_length f
        omega
      have hpt : (encodePointWitness f a 0).length ≤
          4 * N ^ 3 + 2 * a.natAbs.size + (0 : ℤ).natAbs.size + 20 := encodePointWitness_length_le f a 0
      have h0s : (0 : ℤ).natAbs.size = 0 := by decide
      have hN3 : N ^ 3 ≤ N ^ (60 * Dp + 10) := hpow_ge 3 _ (by omega)
      have hN1_p : N ≤ N ^ (60 * Dp + 10) := le_trans (by simp) (hpow_ge 1 _ (by omega))
      have h1_p : 1 ≤ N ^ (60 * Dp + 10) := Nat.one_le_pow _ _ hN1
      simp only [List.length_cons]
      have hbig : 4 * N ^ 3 + 2 * a.natAbs.size + (0 : ℤ).natAbs.size + 21 ≤
          100 * N ^ (60 * Dp + 10) := by omega
      exact le_trans (by omega) (le_trans hbig (Nat.mul_le_mul_right _ (by omega)))
    · have hdx1 : 1 ≤ f.degreeOf 0 := Nat.pos_of_ne_zero hdx
      have hdy1 : 1 ≤ f.degreeOf 1 := Nat.pos_of_ne_zero hdy
      by_cases hns : IsNonsingularIntZero f a b
      · obtain ⟨cp, hcp_sz, hcover⟩ := hP f habs hdx1 hdy1 hnonhyp ⟨a, b, hns⟩
        obtain ⟨u₀, v₀, hcop, hC0, hdivA, hdivB, _, _⟩ := hcover a b hns
        obtain ⟨w, hw_len, hw_acc⟩ :=
          feasibility_witness_poly_of_canonicalParam dvd_rfl cp hcop hC0 hdivA hdivB
        refine ⟨w, ?_, hw_acc⟩
        have hS : cp.bitSize ≤ Cp * (101 * N ^ 6) ^ Dp := by
          refine le_trans hcp_sz (Nat.mul_le_mul_left Cp (Nat.pow_le_pow_left ?_ Dp))
          have hN_le6 : N ≤ N ^ 6 := le_trans (by simp) (hpow_ge 1 6 (by norm_num))
          omega
        exact le_trans hw_len (canonicalWitnessLengthBound_poly_of_factor hS)
      · have hp0 : MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (MvPolynomial.pderiv 0 (toQ f)) = 0 := by
          by_contra hne
          exact hns ((isNonsingularIntZero_iff_toQ f a b).mpr ⟨hab, Or.inl hne⟩)
        obtain ⟨x₀, y₀, hf0, hx_sz, hy_sz⟩ :=
          singular_zero_size_bound dvd_rfl hfne hirr hdx1 hab hp0
        refine ⟨false :: encodePointWitness f x₀ y₀, ?_, pointVerifyBits_encodePointWitness f x₀ y₀ hf0⟩
        have hpt : (encodePointWitness f x₀ y₀).length ≤
            4 * N ^ 3 + 2 * x₀.natAbs.size + y₀.natAbs.size + 20 := encodePointWitness_length_le f x₀ y₀
        have hx_sz' : x₀.natAbs.size ≤ 2000 * N ^ 6 := hx_sz
        have hy_sz' : y₀.natAbs.size ≤ 200 * N ^ 5 := hy_sz
        have hN6 : N ^ 6 ≤ N ^ (60 * Dp + 10) := hpow_ge 6 _ (by omega)
        have hN5 : N ^ 5 ≤ N ^ (60 * Dp + 10) := hpow_ge 5 _ (by omega)
        have hN3 : N ^ 3 ≤ N ^ (60 * Dp + 10) := hpow_ge 3 _ (by omega)
        have h1_p : 1 ≤ N ^ (60 * Dp + 10) := Nat.one_le_pow _ _ hN1
        simp only [List.length_cons]
        have hbig : 4 * N ^ 3 + 2 * x₀.natAbs.size + y₀.natAbs.size + 21 ≤
            10000 * N ^ (60 * Dp + 10) := by omega
        exact le_trans (by omega) (le_trans hbig (Nat.mul_le_mul_right _ (by omega)))

/-- **Theorem 2**: `InPromiseNP NonhyperbolicPromise FeasibilityLang`
follows from `Clause3Hyp` alone. -/
theorem theorem2_of_clause3 (hC3 : Clause3Hyp) :
    InPromiseNP NonhyperbolicPromise FeasibilityLang := by
  obtain ⟨Cw, Dw, hcomp⟩ := nonhyperbolic_feasibility_witness_completeness_of_clause3 hC3
  exact inPromiseNP_nonhyperbolic_of_witness_completeness Cw Dw hcomp

end Smale5
