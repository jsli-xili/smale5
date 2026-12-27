/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.SplitRoot
import Smale5.Series.CornerGrowth

/-!
# Retaining geometric decay in the degree-preserving descent

A strict discriminant alone only controls a single power series. Geometric
decay of all lower coefficient rows comes from the original horizontal
rescaling and is retained when a clean corner is ramified and shifted.
-/
namespace Smale5.ResidueNewton
variable {d : ℕ}

def Decaying (M : StrictUnitLeadingCornerModel d) : Prop :=
  GeometricBound (M.w.valuation M.L) M.c₁ d

theorem Decaying.reweighted_bound {M : StrictUnitLeadingCornerModel d}
    (h : Decaying M) (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    GeometricBound (M.w.valuation M.L) (reweighted M a b) d := by
  exact GeometricBound.reindex h (Nat.mul_pos hb M.hb)
    (fun j => (d-j)*(a*M.b)) (fun _ hj k => reweighted_coeff M a b hj k)

theorem minimum_decaying_corner (M : StrictUnitLeadingCornerModel d) (hg : Decaying M) :
    ∃ N : StrictUnitLeadingCornerModel d, Decaying N ∧
      ∀ P : StrictUnitLeadingCornerModel d, Decaying P → ¬ P.a*N.b < N.a*P.b := by
  classical
  let Q : ℕ → Prop := fun n => ∃ P : StrictUnitLeadingCornerModel d,
    Decaying P ∧ cornerRank P = n
  have h : ∃ n, Q n := ⟨cornerRank M, M, hg, rfl⟩
  obtain ⟨N, hn, he⟩ := Nat.find_spec h
  refine ⟨N, hn, fun P hp hlt => ?_⟩
  exact (not_lt_of_ge (Nat.find_min' h (show Q (cornerRank P) from ⟨P, hp, rfl⟩)))
    ((cornerRank_lt N P hlt).trans_eq he)

end Smale5.ResidueNewton
