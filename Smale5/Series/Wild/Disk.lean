/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.EulerCancellation
import Smale5.Series.ChartEuler

/-! # The ramified disk, the base Euler derivative and extraction of constant terms -/
set_option autoImplicit false
noncomputable section
namespace Smale5.WildBranches
open TameBranches PowerSeries
open scoped PowerSeries
variable {O k : Type*} [CommRing O] [Field k] (φ : O →+* k) {e : ℕ} (he : e ≠ 0)

def chart : O⟦X⟧ →+* DiskField k :=
  (inc k).comp ((ram k he).comp (PowerSeries.map φ))

theorem chart_inj (hφ : Function.Injective φ) : Function.Injective (chart φ he) := by
  apply inc_injective.comp
  have hi : Function.Injective (ram k he) := by
    intro a b h
    ext n
    rw [← coeff_expand_mul e he a n,← coeff_expand_mul e he b n]
    exact congrArg (coeff (e*n)) h
  apply hi.comp
  intro a b h
  ext n
  apply hφ
  rw [← coeff_map,← coeff_map,h]

theorem chart_X : chart φ he X = inc k (X^e) := by
  rw [chart,RingHom.comp_apply,RingHom.comp_apply,PowerSeries.map_X]
  exact congrArg (inc k) (PowerSeries.expand_X _ _)

theorem chart_extract (a : O⟦X⟧) (w : k⟦X⟧) (M : ℕ)
    (h : chart φ he a = chart φ he X^M * inc k w) :
    φ (coeff M a) = constantCoeff w := by
  rw [chart_X,← map_pow,← map_mul,← pow_mul] at h
  have heq : expand e he (PowerSeries.map φ a) = X^(e*M)*w := inc_injective h
  rw [← coeff_map,← coeff_expand_mul e he,heq,← coeff_zero_eq_constantCoeff_apply]
  simpa only [zero_add] using coeff_X_pow_mul w (e*M) 0

theorem theta_ram (hek : (e : k) ≠ 0) (a : O⟦X⟧) :
    theta e (ram k he (PowerSeries.map φ a)) =
      ram k he (PowerSeries.map φ (PowerSeries.mk fun i => (i : O) * coeff i a)) := by
  ext j
  rw [coeff_theta]
  change ((j : k) / (e : k)) * coeff j (expand e he _) = coeff j (expand e he _)
  by_cases hj : e ∣ j
  · obtain ⟨l,rfl⟩ := hj
    rw [coeff_expand_mul,coeff_expand_mul,coeff_map,coeff_map,coeff_mk,map_mul,
      map_natCast,Nat.cast_mul,mul_comm (e : k),mul_div_cancel_right₀ _ hek]
  · rw [coeff_expand_of_not_dvd e he _ hj,coeff_expand_of_not_dvd e he _ hj,mul_zero]

theorem chart_derivative (hek : (e : k) ≠ 0) :
    ∃ D : DiskField k →+ DiskField k,
      (∀ a b, D (a * b) = D a * b + a * D b) ∧
      (∀ a, ∃ b, D (chart φ he a) = chart φ he b) ∧
      (∀ w, inc k (theta e w) = D (inc k w)) := by
  obtain ⟨δ,hδ⟩ := disk_derivation (e : k)⁻¹
  refine ⟨δ.toLinearMap.toAddMonoidHom,?_,?_,fun w => (hδ w).symm⟩
  · intro a b
    change δ (a*b) = δ a*b + a*δ b
    rw [δ.leibniz,smul_eq_mul,smul_eq_mul,add_comm,mul_comm b]
  · intro a
    refine ⟨PowerSeries.mk (fun i => (i : O) * coeff i a),?_⟩
    exact (hδ _).trans (congrArg (inc k) (theta_ram φ he hek a))

end Smale5.WildBranches
