/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Cubic.Finite

/-! # Transport of the polynomial disk contradiction through a dominating valuation -/
set_option autoImplicit false
noncomputable section
namespace Smale5.CubicDisk
open Polynomial
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) {P Q : K[X]}

theorem no_peak (h2 : v 2 = 1) (h3 : v 3 = 1)
    (hp : Bounded v P) (hu : HasUnit v P) (hp0 : v (P.eval 0) = 1)
    {n : ℕ} (h : Peak v (disc P Q) n) : False := by
  let L := AlgebraicClosure K
  let f := algebraMap K L
  let g := f.comp v.valuationSubring.subtype
  obtain ⟨W, hw, hloc⟩ := IsLocalRing.exists_factor_valuationRing g
  let i := g.codRestrict W.toSubring hw
  letI : IsLocalHom i := hloc
  let w := W.valuation
  have hle (x : K) (hx : v x ≤ 1) : w (f x) ≤ 1 := by
    exact (W.valuation_le_one_iff _).mpr (hw ⟨x, hx⟩)
  have hlt (x : K) (hx : v x < 1) : w (f x) < 1 := by
    let x₀ : v.valuationSubring := ⟨x, hx.le⟩
    have hm : x₀ ∈ IsLocalRing.maximalIdeal v.valuationSubring :=
      (Valuation.mem_maximalIdeal_iff _ v).mpr hx
    apply (W.valuation_lt_one_iff (i x₀)).mp
    intro hunit
    exact hm (isUnit_of_map_unit i x₀ hunit)
  have heq (x : K) (hx : v x = 1) : w (f x) = 1 := by
    have hm : v x⁻¹ ≤ 1 := by rw [map_inv₀, hx, inv_one]
    have hn : x ≠ 0 := by intro hz; simp [hz] at hx
    have hn' : 0 < w (f x) :=
      zero_lt_iff.mpr (w.ne_zero_iff.mpr ((map_ne_zero f).mpr hn))
    have hi := hle _ hm
    rw [map_inv₀, map_inv₀, inv_le_one₀ hn'] at hi
    exact (hle x hx.le).antisymm hi
  have hlt' (x y : K) (hy : 0 < v y) (hx : v x < v y) : w (f x) < w (f y) := by
    have hy' : 0 < w (f y) :=
      zero_lt_iff.mpr (w.ne_zero_iff.mpr ((map_ne_zero f).mpr (v.ne_zero_iff.mp hy.ne')))
    have hxy : v (x / y) < 1 := by rw [map_div₀, div_lt_one₀ hy]; exact hx
    have h' := hlt _ hxy
    rwa [map_div₀, map_div₀, div_lt_one₀ hy'] at h'
  apply no_peak_closed w (P := P.map f) (Q := Q.map f) (n := n)
  · rw [← map_ofNat f 2]; exact heq _ h2
  · rw [← map_ofNat f 3]; exact heq _ h3
  · intro j
    rw [coeff_map]
    exact hle _ (hp j)
  · obtain ⟨j,hj,hunit⟩ := hu
    exact ⟨j, hj, by rw [coeff_map]; exact heq _ hunit⟩
  · rw [← map_zero f, eval_map_apply]
    exact heq _ hp0
  · have hd : disc (P.map f) (Q.map f) = (disc P Q).map f := by
      simp only [disc, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C]
      rw [map_ofNat f, map_ofNat f]
    rw [hd]
    unfold Peak
    simp only [coeff_map]
    exact ⟨zero_lt_iff.mpr (w.ne_zero_iff.mpr ((map_ne_zero f).mpr (v.ne_zero_iff.mp h.1.ne'))),
      hlt _ h.2.1, fun j hj => hlt' _ _ h.1 (h.2.2 j hj)⟩

end Smale5.CubicDisk
