/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Tame.Slope
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Comparing regular expansions at zero and infinity

The same Laurent polynomial A(T)/T^N may be sampled at either end
with unrelated positive ramification indices. If both expansions
have no negative powers, the Laurent polynomial is constant.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
open scoped PowerSeries
variable {k : Type*} [Field k] {e w : ℕ}

def toDisk (k : Type*) [Field k] {e : ℕ} (he : e ≠ 0) : k[X] →+* PowerSeries k :=
  (ram k he).comp coeToPowerSeries.ringHom

theorem toDisk_coeff (he : e ≠ 0) (A : k[X]) (i : ℕ) :
    PowerSeries.coeff (e*i) (toDisk k he A) = A.coeff i := by
  change PowerSeries.coeff _ (PowerSeries.expand e he (A : PowerSeries k)) = _
  rw [PowerSeries.coeff_expand_mul,Polynomial.coeff_coe]

theorem toDisk_injective (he : e ≠ 0) : Function.Injective (toDisk k he) := by
  intro p q hh
  ext i
  rw [← toDisk_coeff he,hh,toDisk_coeff he]

theorem toDisk_monomial (he : e ≠ 0) (c : k) (n : ℕ) :
    toDisk k he (C c * X^n) = PowerSeries.X ^ (e*n) * PowerSeries.C c := by
  have hc : toDisk k he (C c) = PowerSeries.C c := by
    change PowerSeries.expand e he ((C c : k[X]) : PowerSeries k) = _
    rw [Polynomial.coe_C,PowerSeries.expand_C]
  have hx : toDisk k he X = PowerSeries.X ^ e := by
    change PowerSeries.expand e he ((X : k[X]) : PowerSeries k) = _
    rw [Polynomial.coe_X,PowerSeries.expand_X]
  rw [map_mul,map_pow,hc,hx,← pow_mul,mul_comm]

/-- Numerator and pole order of one Laurent polynomial, together with a
regular value in the coordinate T = V^(-w) at infinity. -/
def RegularAtBoth (he : e ≠ 0) (q : PowerSeries k) : Prop :=
  ∃ (A : k[X]) (N w : ℕ) (hw : w ≠ 0) (s : PowerSeries k),
    toDisk k he A = PowerSeries.X ^ (e*N) * q ∧
    PowerSeries.X ^ (w*A.natDegree) * s =
      PowerSeries.X ^ (w*N) * toDisk k hw A.reverse

theorem degree_bound_at_infinity {A : k[X]} {N : ℕ} (hw : w ≠ 0)
    {s : PowerSeries k} (h : PowerSeries.X ^ (w*A.natDegree) * s =
      PowerSeries.X ^ (w*N) * toDisk k hw A.reverse) :
    A.natDegree ≤ N := by
  by_contra! hN
  have hn : A ≠ 0 := by intro hz; rw [hz,natDegree_zero] at hN; omega
  have hlt := Nat.mul_lt_mul_of_pos_left hN (Nat.pos_of_ne_zero hw)
  have he := congrArg (PowerSeries.coeff (w*N)) h
  have h0 := toDisk_coeff hw A.reverse 0
  rw [mul_zero,coeff_zero_reverse] at h0
  rw [PowerSeries.coeff_X_pow_mul',ite_eq_right hlt.not_ge,
    PowerSeries.coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,h0] at he
  exact leadingCoeff_ne_zero.mpr hn he.symm

theorem RegularAtBoth.constant {he : e ≠ 0} {q : PowerSeries k} (h : RegularAtBoth he q) :
    ∃ c : k, q = PowerSeries.C c := by
  obtain ⟨A,N,w,hw,s,h0,hinf⟩ := h
  have hd := degree_bound_at_infinity hw hinf
  have heq : A = C (A.coeff N) * X^N := by
    ext i
    rw [coeff_C_mul_X_pow]
    rcases lt_trichotomy i N with hi | rfl | hi
    · have hlt := Nat.mul_lt_mul_of_pos_left hi (Nat.pos_of_ne_zero he)
      rw [← toDisk_coeff he A i,h0,PowerSeries.coeff_X_pow_mul',ite_eq_right hlt.not_ge]
      simp [hi.ne]
    · simp
    · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)]
      simp [hi.ne']
  refine ⟨A.coeff N,mul_left_cancel₀ (pow_ne_zero (e*N) PowerSeries.X_ne_zero) ?_⟩
  rw [← h0,← toDisk_monomial he,← heq]

end Smale5.TameBranches
