/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Tame.Puiseux
import Mathlib.Algebra.BigOperators.Fin

/-! # A common tame parameter for all branches, including repeated ones -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
open scoped PowerSeries
variable {k : Type*} [Field k] [IsAlgClosed k] {d : ℕ}

theorem split_after_ramification {f : Polynomial (PowerSeries k)}
    (hf : f.Monic) (hfd : f.natDegree = d) (hk : (d.factorial : k) ≠ 0) :
    ∃ e : ℕ, ∃ he : e ≠ 0, (e : k) ≠ 0 ∧
      ∃ r : Fin d → PowerSeries k,
        f.map (ram k he) = ∏ i, (X - C (r i)) := by
  induction d generalizing f with
  | zero =>
    have h : f = 1 := (hf.degree_le_zero_iff_eq_one).mp
      (natDegree_eq_zero_iff_degree_le_zero.mp hfd)
    exact ⟨1,one_ne_zero,by simp,fun _ => 0,by simp [h]⟩
  | succ d ih =>
    obtain ⟨b,hb,hb',x,hx⟩ := root_after_ramification hf hfd (Nat.succ_pos d) hk
    obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr (show IsRoot (f.map (ram k hb)) x from hx)
    have hmon := hf.map (ram k hb)
    have hdeg := (hf.natDegree_map (ram k hb)).trans hfd
    rw [hg] at hmon hdeg
    have hgmon := (monic_X_sub_C x).of_mul_monic_left hmon
    rw [(monic_X_sub_C x).natDegree_mul hgmon,natDegree_X_sub_C] at hdeg
    obtain ⟨e,he,he',r,hr⟩ := ih hgmon (by omega) (tame_lower hk (Nat.le_succ d))
    refine ⟨e*b,mul_ne_zero he hb,by rw [Nat.cast_mul]; exact mul_ne_zero he' hb',
      Fin.cons (ram k he x) r, ?_⟩
    rw [ram_mul he hb,← Polynomial.map_map,hg,Polynomial.map_mul,hr,Fin.prod_univ_succ]
    simp

end Smale5.TameBranches
