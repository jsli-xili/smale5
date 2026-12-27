/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Paper.PoleCount
import Smale5.Paper.Section2

/-! # Exact pole count and polynomial size after the three changes of variables -/
set_option autoImplicit false
namespace Smale5.Paper
open scoped WithZero

theorem Forms.normalize_at {g : IntBivPoly} {m H r : ℕ} (p : Forms g m H)
    (hx : 1 ≤ g.degreeOf 0) (hy : 1 ≤ g.degreeOf 1)
    (ht : HasCurveType g 0 r) (hr : 1 ≤ r) (hr' : r ≤ 2) :
    let L := denomFactorHeightBoundArb m H
    ∃ Q : Forms g m (changeHeight m H (2*L)),
      Denominator Q.C m r (2*L.size + 5) := by
  intro L
  have hc : (projRoots p.C).encard ≤ 2 := by
    refine p.few_roots.trans ?_
    rw [p.count hx hy ht]
    exact_mod_cast hr'
  obtain ⟨Q,s,hq⟩ := p.normalize hc
  refine ⟨Q,?_⟩
  suffices hs : s = r by rw [← hs]; exact hq
  have hv := Q.count hx hy ht
  by_cases hs : s = 2
  · subst s
    have hh := (double_pole hq).trans Q.few_roots
    rw [hv] at hh
    have : 2 ≤ r := by exact_mod_cast hh
    omega
  · obtain ⟨c,hc',⟨hs1,hform⟩ | ⟨he,_⟩ | ⟨he,_⟩⟩ := hq
    · have hh := single_pole (A := Q.A) (B := Q.B) hc' hform
      rw [hv] at hh
      have : r ≤ 1 := by exact_mod_cast hh
      omega
    · exact (hs he).elim
    · exact (hs he).elim

theorem change_size {m H n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hh : H.size ≤ n) :
    let L := denomFactorHeightBoundArb m H
    (changeHeight m H (2*L)).size ≤ 1100*n^4 ∧ 2*L.size+5 ≤ 1100*n^4 := by
  intro L
  have hn := hm.trans hmn
  have hn3 : n ≤ n^3 := by simpa using Nat.pow_le_pow_right hn (by decide : 1 ≤ 3)
  have hn4 : n^3 ≤ n^4 := Nat.pow_le_pow_right hn (by decide)
  have hL : L.size ≤ 512*n^3 := by
    have h := normalization_size hm hmn hh
    change 5*H.size + (7*m+4)*L.size + 44*m + 34 ≤ 512*n^3 at h
    have hmin : L.size ≤ (7*m+4)*L.size := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h2 : (2:ℕ).size = 2 := by decide
  have h4 : (4:ℕ).size = 3 := by decide
  have h1 : (1:ℕ).size = 1 := by decide
  have hsum : (4*(2*L)+1).size ≤ 520*n^3 := by
    have a := nat_size_mul_le 2 L
    have b := nat_size_mul_le 4 (2*L)
    have c := nat_size_add_le (4*(2*L)) 1
    omega
  have hp : ((4*(2*L)+1)^m).size ≤ 520*n^4+1 := by
    refine (nat_size_pow_le _ _).trans (Nat.add_le_add_right ?_ 1)
    exact (Nat.mul_le_mul hmn hsum).trans_eq (by ring)
  have hs := nat_size_le_self (m+1)
  have ha := nat_size_pow_le (m+1) 2
  have hb := nat_size_mul_le ((m+1)^2) H
  have hc := nat_size_mul_le ((m+1)^2*H) ((4*(2*L)+1)^m)
  unfold changeHeight
  constructor <;> omega

theorem Denominator.mono {C : IntBivPoly} {m r b b' : ℕ}
    (h : Denominator C m r b) (hbb : b ≤ b') : Denominator C m r b' := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,?_⟩
  rcases h with h | h | ⟨h,e,D,he,hm,hD,hs,hC⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h,e,D,he,hm,hD,hs.trans hbb,hC⟩)

theorem normalized_forms {g : IntBivPoly} {m H r n : ℕ} (p : Forms g m H)
    (hx : 1 ≤ g.degreeOf 0) (hy : 1 ≤ g.degreeOf 1)
    (ht : HasCurveType g 0 r) (hr : 1 ≤ r) (hr' : r ≤ 2)
    (hmn : m ≤ n) (hh : H.size ≤ n) :
    ∃ (H' : ℕ) (Q : Forms g m H'), H'.size ≤ 1100*n^4 ∧
      Denominator Q.C m r (1100*n^4) := by
  obtain ⟨Q,hQ⟩ := p.normalize_at hx hy ht hr hr'
  obtain ⟨hH,hD⟩ := change_size p.positive hmn hh
  exact ⟨_,Q,hH,hQ.mono hD⟩

end Smale5.Paper
