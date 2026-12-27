/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.InfinitySplit
import Smale5.Series.VelocityInvariant

/-! # A comparison lemma for a monomial discriminant -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
open scoped PowerSeries
universe u
variable {k : Type u} [Field k] {e w d : ℕ}

theorem compare_disks (he : e ≠ 0) (hw : w ≠ 0)
    {A : k[X]} {N : ℕ} {q s : PowerSeries k}
    (h0 : atPoint (coord k^e) A = (coord k^e)^N * inc k q)
    (hi : atPoint ((coord k^w)⁻¹) A = ((coord k^w)⁻¹)^N * inc k s) :
    RegularAtBoth he q := by
  refine ⟨A,N,w,hw,s,?_,?_⟩
  · apply inc_injective
    rw [atPoint_disk he,RingHom.comp_apply] at h0
    rw [map_mul,map_pow,pow_mul]
    exact h0
  · apply inc_injective
    have hz : coord k ^ w ≠ 0 := pow_ne_zero _ coord_ne
    have hr := atPoint_reflect (coord k^w) hz A A.natDegree le_rfl
    change atPoint (coord k^w) A.reverse = _ at hr
    rw [hi,inv_pow,atPoint_disk hw,RingHom.comp_apply] at hr
    rw [map_mul,map_pow,pow_mul,map_mul,map_pow,pow_mul,hr]
    change (coord k^w)^A.natDegree * inc k s =
      (coord k^w)^N * (((coord k^w)^N)⁻¹ * inc k s * (coord k^w)^A.natDegree)
    rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hz),one_mul,mul_comm]

def normalizeNumerator (J : k[X]) (u : k) (d : ℕ) : k[X] :=
  C ((u ^ velocityDegree d)⁻¹) * J

theorem normalize_eval {L : Type u} [Field L] [Algebra k L] {J Δ : k[X]}
    {u : k} (hu : u ≠ 0) {n : ℕ} (hΔ : Δ = C u * X^n)
    {t q : L} (h : atPoint t J = atPoint t Δ ^ (d*(d-1)) * (atPoint t Δ * q)) :
    atPoint t (normalizeNumerator J u d) = t ^ (n*velocityDegree d) * q := by
  have hc : atPoint (k := k) t X = t := aeval_X t
  rw [normalizeNumerator,map_mul,h,← mul_assoc (atPoint t Δ ^ _),← pow_succ,
    hΔ,map_mul (atPoint t),map_pow,hc,mul_pow,← pow_mul]
  have hx (x : k) : atPoint (k := k) t (C x) = algebraMap k L x := aeval_C _ _
  rw [hx,hx,map_inv₀,map_pow,← mul_assoc,← mul_assoc]
  unfold velocityDegree
  rw [inv_mul_cancel₀ (pow_ne_zero _ ((_root_.map_ne_zero _).mpr hu)),one_mul]

end Smale5.TameBranches
