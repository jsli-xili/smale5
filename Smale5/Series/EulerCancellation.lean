/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.EulerFilter
import Smale5.Series.OrbitDenominator
import Smale5.Series.LogHasse

/-! # Cancellation of every exponent strictly below the requested coefficient -/
set_option autoImplicit false
noncomputable section
namespace Smale5.WildBranches
open TameBranches
open scoped PowerSeries
variable {k : Type*} [Field k] {e d : ℕ}

def theta (e : ℕ) (f : PowerSeries k) : PowerSeries k :=
  PowerSeries.C (e : k)⁻¹ * eulerHasse 1 f

lemma coeff_theta (e i : ℕ) (f : PowerSeries k) :
    PowerSeries.coeff i (theta e f) = ((i : k) / (e : k)) * PowerSeries.coeff i f := by
  rw [theta,PowerSeries.coeff_C_mul,eulerHasse_coeff,Nat.choose_one_right,
    div_eq_mul_inv,← mul_assoc,mul_comm (e : k)⁻¹]

lemma coeff_nat_mul (a i : ℕ) (f : PowerSeries k) :
    PowerSeries.coeff i ((a : PowerSeries k)*f) = (a : k)*PowerSeries.coeff i f := by
  rw [← map_natCast (PowerSeries.C (R := k)) a,PowerSeries.coeff_C_mul]

lemma coeff_block (e i b m : ℕ) (f : PowerSeries k) :
    PowerSeries.coeff i (block (theta e) b f m) =
      (∏ j ∈ Finset.range m, ((b : k) * ((i : k)/(e : k)) - j)) * PowerSeries.coeff i f := by
  induction m with
  | zero => simp [block]
  | succ m ih =>
    rw [block,map_sub,coeff_nat_mul,coeff_nat_mul,coeff_theta,ih,Finset.prod_range_succ]
    ring

theorem coeff_filter (e i d n : ℕ) (f : PowerSeries k) :
    PowerSeries.coeff i (filterEuler (theta e) n f d) =
      weight d n ((i : k)/(e : k)) * PowerSeries.coeff i f := by
  induction d with
  | zero => simp [filterEuler,weight]
  | succ d ih =>
    rw [filterEuler,coeff_block,ih]
    unfold weight
    rw [Finset.prod_range_succ,mul_comm _ (∏ j ∈ Finset.range ((d+1)*n), _),mul_assoc]

theorem coeff_target (he : e ≠ 0) (hek : (e : k) ≠ 0) (d n : ℕ) (f : PowerSeries k) :
    PowerSeries.coeff (e*n) (filterEuler (theta e) n (ram k he f) d) =
      (diagonal d n : k) * PowerSeries.coeff n f := by
  rw [coeff_filter,Nat.cast_mul,mul_comm (e : k),mul_div_cancel_right₀ _ hek,weight_diagonal]
  exact congrArg ((diagonal d n : k) * ·) (PowerSeries.coeff_expand_mul e he f n)

theorem filtered_divisible [IsAlgClosed k]
    {he : e ≠ 0} (hek : (e : k) ≠ 0) {F : Polynomial (PowerSeries k)}
    {r : Fin d → PowerSeries k}
    (hs : F.map (ram k he) = ∏ i, (Polynomial.X - Polynomial.C (r i)))
    (i : Fin d) (n : ℕ) :
    PowerSeries.X ^ (e*n) ∣ filterEuler (theta e) n (r i) d := by
  obtain ⟨b,hb,hbd,h⟩ := branch_denominator hek hs i
  rw [PowerSeries.X_pow_dvd_iff]
  intro j hj
  rw [coeff_filter]
  by_cases hz : PowerSeries.coeff j (r i) = 0
  · rw [hz,mul_zero]
  obtain ⟨l,hl⟩ := h j hz
  have hlt : l < b*n := by
    have hh := Nat.mul_lt_mul_of_pos_left hj hb
    rw [hl,← mul_assoc b, Nat.mul_comm b e, mul_assoc] at hh
    exact Nat.lt_of_mul_lt_mul_left hh
  have heq : (b : k) * ((j : k) / (e : k)) = (l : k) := by
    rw [← mul_div_assoc,div_eq_iff hek,mul_comm (l : k)]
    rw [← Nat.cast_mul,← Nat.cast_mul,hl]
  rw [weight_vanish d n b l _ hb hbd hlt heq,zero_mul]

end Smale5.WildBranches
