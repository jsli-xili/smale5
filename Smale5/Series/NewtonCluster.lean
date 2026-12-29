/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.NewtonRoot

/-! # Separating roots after reduction

The transformed root and the scaling parameter lie in one valuation ring. Adjoining the
residue of the root gives a finite extension of the constant field over which the face
polynomial factors into two coprime polynomials.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.ResidueNewton

open Polynomial
variable {κ L : Type*} [Field κ] [Field L]

local instance {E : Type*} [Field E] (W : ValuationSubring E) :
    IsLocalRing W.toSubring := W.isLocalRing

def HasFaceCluster (r : κ →+* L) (β : L) (P : κ[X]) (d : ℕ) : Prop :=
  letI : Algebra κ L := r.toAlgebra
  let K := IntermediateField.adjoin κ ({β} : Set L)
  let b₀ : K := ⟨β, IntermediateField.subset_adjoin κ _ (Set.mem_singleton β)⟩
  IsIntegral κ β ∧ (minpoly κ β).Separable ∧ minpoly κ β ∣ P ∧
    FiniteDimensional κ K ∧ 0 < Module.finrank κ K ∧ Module.finrank κ K ≤ d ∧
    (Module.finrank κ K : κ) ≠ 0 ∧
    ∃ (m : ℕ) (Q : K[X]), 0 < m ∧ m < d ∧ Q.Monic ∧ 0 < Q.natDegree ∧
      P.map (algebraMap κ K) = (X - C b₀) ^ m * Q ∧ Q.eval b₀ ≠ 0 ∧
      IsCoprime ((X - C b₀) ^ m) Q ∧
      ((X - C b₀) ^ m).resultant Q ≠ 0

theorem hasFaceCluster_of_root (r : κ →+* L) (β : L)
    {P : κ[X]} {d : ℕ} (hmon : P.Monic) (hdeg : P.natDegree = d)
    (hd : 0 < d) (htr : P.coeff (d - 1) = 0) (hne : P ≠ X ^ d)
    (hcast : ∀ n : ℕ, 0 < n → n ≤ d → (n : κ) ≠ 0)
    (hroot : (P.map r).eval β = 0) : HasFaceCluster r β P d := by
  letI : Algebra κ L := r.toAlgebra
  let K := IntermediateField.adjoin κ ({β} : Set L)
  let b₀ : K := ⟨β, IntermediateField.subset_adjoin κ _ (Set.mem_singleton β)⟩
  have hae : aeval β P = 0 := by
    rw [aeval_def, ← eval_map]
    exact hroot
  obtain ⟨hi, _, hdv, hs, hf, hpos, hle, hnz⟩ :=
    residue_root_finite_separable_le hmon hdeg.le hae hcast
  have hb : (P.map (algebraMap κ K)).eval b₀ = 0 := by
    apply (algebraMap K L).injective
    rw [map_zero, ← eval_map_apply, Polynomial.map_map]
    exact hroot
  refine ⟨hi, hs, hdv, hf, hpos, hle, hnz, ?_⟩
  have hK : (d : K) ≠ 0 := by
    simpa using (map_ne_zero (algebraMap κ K)).mpr (hcast d hd le_rfl)
  rcases constantCluster_of_depressed (hmon.map _)
    ((hmon.natDegree_map _).trans hdeg) hd hK
    (by rw [coeff_map, htr, map_zero]) hb with ⟨_, hp⟩ | ⟨m, Q, hm, hmd, hQ, hQd, he, hβ, hc⟩
  · apply False.elim
    apply hne
    apply Polynomial.map_injective (algebraMap κ K) (algebraMap κ K).injective
    rw [hp, Polynomial.map_pow, Polynomial.map_X]
  · refine ⟨m, Q, hm, hmd, hQ, hQd, he, hβ, hc, ?_⟩
    intro hz
    exact (Polynomial.resultant_eq_zero_iff.mp hz).2 hc

def HasNewtonCluster (σ : LaurentSeries κ →+* L) (α : L)
    (G : Polynomial (Polynomial κ)) (d a b : ℕ) : Prop :=
  ∃ (W : ValuationSubring L) (g : PowerSeries κ →+* W.toSubring)
      (s z : W.toSubring),
    W.toSubring.subtype.comp g = σ.comp (algebraMap (PowerSeries κ) (LaurentSeries κ)) ∧
    IsLocalHom g ∧ s ≠ 0 ∧ s ^ b = g PowerSeries.X ∧
    IsLocalRing.residue W.toSubring s = 0 ∧
    (z : L) * (s : L) ^ a = α ∧
    (scaled (g.comp PowerSeries.C) s G d a b).eval z = 0 ∧
    let r := (IsLocalRing.residue W.toSubring).comp (g.comp PowerSeries.C)
    HasFaceCluster r (IsLocalRing.residue W.toSubring z) (scaled (RingHom.id κ) 0 G d a b) d

theorem hasNewtonCluster_of_face [IsAlgClosed L] (σ : LaurentSeries κ →+* L) (α : L)
    {G : Polynomial (Polynomial κ)} {d a b : ℕ}
    (hmon : G.Monic) (hdeg : G.natDegree = d) (hd : 0 < d)
    (htr : G.coeff (d - 1) = 0) (hf : OnFace G d a b)
    (hcast : ∀ n : ℕ, 0 < n → n ≤ d → (n : κ) ≠ 0)
    (hroot : (G.map (polyLift σ)).eval α = 0) :
    HasNewtonCluster σ α G d a b := by
  obtain ⟨W, g, s, z, hc, hl, hs, ht, hr, hz, hrootZ, hβ⟩ :=
    transformedRoot_of_face σ α hmon hdeg hf hroot
  refine ⟨W, g, s, z, hc, hl, hs, ht, hr, hz, hrootZ, ?_⟩
  obtain ⟨hm, he⟩ := scaled_monic_degree (RingHom.id κ) 0 hmon hdeg a b
  have htr' : (scaled (RingHom.id κ) 0 G d a b).coeff (d - 1) = 0 := by
    rw [scaled_coeff, htr]
    simp [scaledCoeff]
  exact hasFaceCluster_of_root _ _ hm he hd htr' (face_not_pure hf) hcast hβ

end Smale5.ResidueNewton
