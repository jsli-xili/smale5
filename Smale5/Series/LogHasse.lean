/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Nat.Choose.Basic

/-!
# Logarithmic Hasse coefficients on a formal disk

The coefficient of z^m in f(U (1+z)) is divisible by f, even at a
zero of positive order. No factorial denominators are needed.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open PowerSeries
open scoped PowerSeries
variable {k : Type*} [Field k]

def eulerHasse (m : ℕ) (f : PowerSeries k) : PowerSeries k :=
  mk (fun n => (n.choose m : k) * coeff n f)

theorem eulerHasse_coeff (m n : ℕ) (f : PowerSeries k) :
    coeff n (eulerHasse m f) = (n.choose m : k) * coeff n f := coeff_mk _ _

theorem eulerHasse_sub (m : ℕ) (f g : PowerSeries k) :
    eulerHasse m (f - g) = eulerHasse m f - eulerHasse m g := by
  ext n
  rw [eulerHasse_coeff,map_sub,map_sub,eulerHasse_coeff,eulerHasse_coeff,mul_sub]

theorem eulerHasse_dvd (m : ℕ) (f : PowerSeries k) : f ∣ eulerHasse m f := by
  by_cases hf : f = 0
  · have hh : eulerHasse m f = 0 := by ext n; simp [hf,eulerHasse_coeff]
    rw [hh]; exact dvd_zero _
  have hu : IsUnit f.divXPowOrder :=
    isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr
      (mt constantCoeff_divXPowOrder_eq_zero_iff.mp hf))
  have hd : X ^ f.order.toNat ∣ eulerHasse m f := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [eulerHasse_coeff,coeff_of_lt_order_toNat i hi,mul_zero]
  have hdiv : f ∣ X ^ f.order.toNat := by
    calc
      f = X ^ f.order.toNat * f.divXPowOrder := X_pow_order_mul_divXPowOrder.symm
      _ ∣ X ^ f.order.toNat := by
        obtain ⟨u,hu'⟩ := hu
        exact ⟨↑u⁻¹,by rw [← hu',mul_assoc,Units.mul_inv, mul_one]⟩
  exact hdiv.trans hd

def logHasse (m : ℕ) (f : PowerSeries k) : PowerSeries k :=
  (eulerHasse_dvd m f).choose

theorem logHasse_spec (m : ℕ) (f : PowerSeries k) :
    eulerHasse m f = f * logHasse m f := (eulerHasse_dvd m f).choose_spec

theorem logHasse_nonconstant {f : PowerSeries k} {m : ℕ} (hm : 0 < m)
    (h0 : constantCoeff f ≠ 0) (hn : coeff m f ≠ 0) (c : k) :
    logHasse m f ≠ C c := by
  intro hc
  have he := logHasse_spec m f
  rw [hc] at he
  have hz := congrArg (coeff 0) he
  rw [eulerHasse_coeff,Nat.choose_eq_zero_of_lt hm, Nat.cast_zero,zero_mul,coeff_mul_C,
    coeff_zero_eq_constantCoeff] at hz
  have hcz := (mul_eq_zero.mp hz.symm).resolve_left h0
  rw [hcz,map_zero,mul_zero] at he
  apply hn
  simpa only [eulerHasse_coeff,Nat.choose_self,Nat.cast_one,one_mul,map_zero] using
    congrArg (coeff m) he

end Smale5.TameBranches
