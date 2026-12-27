/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.FiniteCorner
import Smale5.Series.SeparatedJets

/-! # A finite-order obstruction at a corner

Only the support of a factorization modulo U^(d*a*e + 1) enters the argument. A
factorization of the full power series after ramification is unnecessary.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.SeparatedJets
open Polynomial
variable {K Γ k : Type*} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {G : Polynomial (Polynomial K)} {d ν a e : ℕ}

/-- Matching the support of the reduction under T = U^e up to the stated
order. In particular no spurious exponents occur in the trace row. -/
def MatchesSupport (v : Valuation K Γ) (G : Polynomial (Polynomial K))
    (r : Fin d → k[X]) (e B : ℕ) : Prop :=
  ∀ j ≤ d, ∀ n ≤ B, ((product r).coeff j).coeff n ≠ 0 ↔
    ∃ t, n = t*e ∧ v ((G.coeff j).coeff t) = 1

theorem corner_witness (hf : FiniteSplitCorner v G d ν a)
    (h : (d : k) ≠ 0) (he : 0 < e) (r : Fin d → k[X])
    (hdeg : ∀ i, (r i).natDegree ≤ d*a*e) (hr : MatchesSupport v G r e (d*a*e)) :
    ∃ i j, (r i - r j).coeff 0 ≠ 0 ∧
      ∃ m, 0 < m ∧ m ≤ d*a*e ∧ (r i - r j).coeff m ≠ 0 ∧
        ∀ c : k, ∃ n ≤ m, (hasseDeriv m (r i - r j) * X^m).coeff n ≠
          (C c * (r i - r j)).coeff n := by
  obtain ⟨j,hj,h0⟩ := hf.bottom
  have hb : ∃ j < d, ((product r).coeff j).coeff 0 ≠ 0 :=
    ⟨j,hj,(hr j hj.le 0 (Nat.zero_le _)).mpr ⟨0, (zero_mul e).symm, h0⟩⟩
  have ht : ∑ i, r i = 0 := by
    ext n
    rw [finsetSum_coeff, coeff_zero]
    by_cases hn : n ≤ d*a*e
    · have hz : ((product r).coeff (d-1)).coeff n = 0 := by
        by_contra hnz
        obtain ⟨t,_,hu⟩ := (hr _ (Nat.sub_le d 1) _ hn).mp hnz
        rw [hf.traceZero,coeff_zero,map_zero] at hu
        exact zero_ne_one hu
      rwa [trace_eq r (by omega), coeff_neg, finsetSum_coeff, neg_eq_zero] at hz
    · exact Finset.sum_eq_zero (fun i _ =>
        coeff_eq_zero_of_natDegree_lt ((hdeg i).trans_lt (by omega : d*a*e < n)))
  obtain ⟨l,hl,hl'⟩ := hf.top
  have hpos := Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt hl) hf.pos) he
  have hle := Nat.mul_le_mul_right e (Nat.mul_le_mul_right a (Nat.sub_le d l))
  obtain ⟨i,j',hz,m,hm,hm',hu⟩ := varying_pair r h hdeg ht hb
    ⟨l, (d-l)*a*e, hpos, (hr l hl.le _ hle).mpr ⟨_,rfl,hl'⟩⟩
  exact ⟨i,j',hz,m,hm,hm',hu,hasse_witness hm hz hu⟩

end Smale5.SeparatedJets
