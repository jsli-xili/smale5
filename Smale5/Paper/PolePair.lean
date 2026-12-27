/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Definitions
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

/-! # The pair of consecutive directions in the opening of Lemma 4 -/
set_option autoImplicit false
namespace Smale5.Paper
variable {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]

private theorem nat_le (v : CurvePlace Ω) (n : ℕ) : v.1 (n : Ω) ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  have h := v.2.2 (n : AlgebraicNumbers) (Nat.cast_ne_zero.mpr hn)
  rw [map_natCast] at h
  exact h.le

theorem at_most_one_bad_direction (v : CurvePlace Ω) (x y : Ω) {k m : ℕ}
    (hk : v.1 (x + (k:Ω)*y) < max (v.1 x) (v.1 y))
    (hm : v.1 (x + (m:Ω)*y) < max (v.1 x) (v.1 y)) : k = m := by
  by_contra hn
  have hc := v.2.2 ((k:AlgebraicNumbers) - (m:AlgebraicNumbers))
    (sub_ne_zero.mpr (fun h => hn (Nat.cast_injective h)))
  rw [map_sub,map_natCast,map_natCast] at hc
  have hy : v.1 y < max (v.1 x) (v.1 y) := by
    have h := (v.1.map_sub _ _).trans_lt (max_lt hk hm)
    rw [show x + (k:Ω)*y - (x+(m:Ω)*y) = ((k:Ω)-m)*y by ring,map_mul,hc,one_mul] at h
    exact h
  have hky : v.1 ((k:Ω)*y) < max (v.1 x) (v.1 y) := by
    rw [map_mul]
    exact ((mul_le_mul_of_nonneg_right (nat_le v k) zero_le).trans_eq (one_mul _)).trans_lt hy
  have hx := (v.1.map_sub _ _).trans_lt (max_lt hk hky)
  rw [add_sub_cancel_right] at hx
  exact (lt_irrefl _ (max_lt hx hy))

theorem consecutive_pole_pair (x y : Ω) {r : ℕ}
    (hr : {v : CurvePlace Ω | 1 < v.1 x ∨ 1 < v.1 y}.encard = r) :
    ∃ j : ℕ, j ≤ r ∧ ∀ v : CurvePlace Ω, (1 < v.1 x ∨ 1 < v.1 y) →
      ∀ k : ℕ, k = 2*j ∨ k = 2*j+1 →
        v.1 (x + (k:Ω)*y) = max (v.1 x) (v.1 y) := by
  classical
  by_contra! h
  have bad (i : Fin (r+1)) :
      ∃ (v : CurvePlace Ω) (k : ℕ), (1 < v.1 x ∨ 1 < v.1 y) ∧
        (k = 2*i.val ∨ k = 2*i.val+1) ∧
        v.1 (x + (k:Ω)*y) < max (v.1 x) (v.1 y) := by
    obtain ⟨v,hv,k,hk,hne⟩ := h i.val (by omega)
    refine ⟨v,k,hv,hk,lt_of_le_of_ne ?_ hne⟩
    refine (v.1.map_add _ _).trans (max_le_max le_rfl ?_)
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right (nat_le v k) zero_le).trans_eq (one_mul _)
  choose v k hbad using bad
  have hinj : Function.Injective v := by
    intro i j he
    obtain ⟨_,hi,hi'⟩ := hbad i
    obtain ⟨_,hj,hj'⟩ := hbad j
    rw [he] at hi'
    have hsame := at_most_one_bad_direction (v j) x y hi' hj'
    exact Fin.ext (by omega)
  have hmap : Set.MapsTo v Set.univ {w : CurvePlace Ω | 1 < w.1 x ∨ 1 < w.1 y} :=
    fun i _ => (hbad i).1
  have hle := Set.encard_le_encard_of_injOn hmap hinj.injOn
  have hu : (Set.univ : Set (Fin (r+1))).encard = ((r+1 : ℕ) : ENat) := by simp
  rw [hr,hu] at hle
  have : r+1 ≤ r := by exact_mod_cast hle
  omega

end Smale5.Paper
