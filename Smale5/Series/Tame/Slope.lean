/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Factorial.Basic

/-! # Integral Newton slope after a factorial change of parameter -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
open scoped PowerSeries
variable {k : Type*} [Field k] {d e : ℕ}

def ram (k : Type*) [Field k] {e : ℕ} (he : e ≠ 0) : k⟦X⟧ →+* k⟦X⟧ :=
  (PowerSeries.expand e he).toRingHom

lemma ram_mul {b : ℕ} (he : e ≠ 0) (hb : b ≠ 0) :
    ram k (mul_ne_zero he hb) = (ram k he).comp (ram k hb) := by
  apply RingHom.ext
  intro u
  exact PowerSeries.expand_mul e he b hb u

lemma ram_one : ram k one_ne_zero = RingHom.id _ := by
  apply RingHom.ext
  intro u
  exact PowerSeries.expand_one_apply u

/-- At height j every nonzero term after ramification has exponent
divisible by d-j. This avoids comparing rational slopes. -/
lemma slope_at (f : Polynomial (PowerSeries k)) (j : ℕ) (hj : j < d)
    (n : ℕ) (hn : PowerSeries.coeff n ((f.map (ram k (Nat.factorial_ne_zero d))).coeff j) ≠ 0) :
    (d-j) ∣ n := by
  refine dvd_trans (Nat.dvd_factorial (Nat.sub_pos_of_lt hj) (Nat.sub_le _ _)) ?_
  by_contra he
  rw [coeff_map] at hn
  exact hn (PowerSeries.coeff_expand_of_not_dvd _ _ _ he)

/-- Choose the first occupied slope, with exact divisibility and
one nonvanishing coefficient on its face. -/
theorem first_slope (f : Polynomial (PowerSeries k)) (hd : 0 < d)
    (h0 : f.coeff 0 ≠ 0) :
    let F := f.map (ram k (Nat.factorial_ne_zero d))
    ∃ a : ℕ, (∀ j, PowerSeries.X ^ (a*(d-j)) ∣ F.coeff j) ∧
      ∃ j < d, PowerSeries.coeff (a*(d-j)) (F.coeff j) ≠ 0 := by
  classical
  intro F
  let S := fun a : ℕ => ∃ j < d, PowerSeries.coeff (a*(d-j)) (F.coeff j) ≠ 0
  have hex : ∃ a, S a := by
    let m := (f.coeff 0).order.toNat
    have hn : PowerSeries.coeff (d.factorial*m) (F.coeff 0) ≠ 0 := by
      unfold F
      rw [coeff_map]
      change PowerSeries.coeff _ (PowerSeries.expand _ _ (f.coeff 0)) ≠ 0
      rw [PowerSeries.coeff_expand_mul]
      exact PowerSeries.coeff_order h0
    obtain ⟨b,hb⟩ := slope_at f 0 hd _ hn
    exact ⟨b,0,hd,by rw [mul_comm, ← hb]; exact hn⟩
  let a := Nat.find hex
  refine ⟨a,?_,Nat.find_spec hex⟩
  intro j
  rw [PowerSeries.X_pow_dvd_iff]
  intro n hn
  have hj : j < d := by
    by_contra hh
    rw [Nat.sub_eq_zero_of_le (le_of_not_gt hh),mul_zero] at hn
    omega
  by_contra hz
  obtain ⟨b,hb⟩ := slope_at f j hj n hz
  have hs : S b := ⟨j,hj,by rw [mul_comm, ← hb]; exact hz⟩
  have hle : a ≤ b := Nat.find_min' hex hs
  rw [hb,mul_comm (d-j)] at hn
  exact hn.not_ge (Nat.mul_le_mul_right _ hle)

end Smale5.TameBranches
