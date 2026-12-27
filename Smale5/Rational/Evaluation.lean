/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Rational.Lift
import Smale5.Paper.ConicPoint
import Smale5.Geometry.AdjointStep34Auto

/-! # Evaluation at a rational point on the source curve
The two evaluations needed in the effective adjoint argument are over ℚ.
No bound on the rational point, including its denominator, is used.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.Paper
open Polynomial

private abbrev QbarS := AlgebraicNumbers

def ev3 (x y : ℚ) : IntTernPoly →+* ℚ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℚ) ![x,y,1]

theorem ev3_cast (x y : ℚ) (P : IntTernPoly) :
    (algebraMap ℚ QbarS) (ev3 x y P) =
      MvPolynomial.eval ![(x : QbarS), (y : QbarS), 1] (P.map (Int.castRingHom QbarS)) := by
  change algebraMap ℚ QbarS (MvPolynomial.eval₂ (Int.castRingHom ℚ) ![x,y,1] P) = _
  rw [MvPolynomial.hom_eval₂,MvPolynomial.eval_map]
  have hc : (algebraMap ℚ QbarS).comp (Int.castRingHom ℚ) = Int.castRingHom QbarS := by ext; simp
  rw [hc]
  congr 1
  ext i; fin_cases i <;> simp

theorem ev3_homog {g : IntBivPoly} {x y : ℚ} {d : ℕ} (hd : g.totalDegree ≤ d)
    (h : MvPolynomial.eval ![x,y] (toQ g) = 0) : ev3 x y (homogBiv g d) = 0 := by
  have he := eval_homogBiv_map_eq g hd x y 1 one_ne_zero
  unfold toQ at h
  rw [one_pow,one_mul,div_one,div_one,h,MvPolynomial.eval_map] at he
  exact he

theorem ev3_compose (x y : ℚ) (P A B C : IntTernPoly) :
    ev3 x y (compose3 P A B C) =
      MvPolynomial.eval ![ev3 x y A,ev3 x y B,ev3 x y C] (P.map (Int.castRingHom ℚ)) := by
  have hh : (ev3 x y).comp (MvPolynomial.aeval ![A,B,C]).toRingHom =
      MvPolynomial.eval₂Hom (Int.castRingHom ℚ) ![ev3 x y A,ev3 x y B,ev3 x y C] := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro i; fin_cases i <;> simp
  rw [MvPolynomial.eval_map]
  exact RingHom.congr_fun hh P

theorem ev3_dehomog (x y : ℚ) (P : IntTernPoly) :
    MvPolynomial.eval ![(x : QbarS), (y : QbarS)] (dehomog3 (P.map (Int.castRingHom QbarS))) =
      (algebraMap ℚ QbarS) (ev3 x y P) := by
  rw [ev3_cast]
  have h : (MvPolynomial.eval ![(x : QbarS), (y : QbarS)]).comp
      (MvPolynomial.aeval ![MvPolynomial.X (0:Fin 2),MvPolynomial.X 1,
        (1 : MvPolynomial (Fin 2) QbarS)]).toRingHom =
          MvPolynomial.eval ![(x : QbarS),(y : QbarS),1] := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro i; fin_cases i <;> simp
  exact RingHom.congr_fun h _

theorem rat_pullback_ne_zero
    {g : IntBivPoly} {d m : ℕ} (hg : IsAbsIrreducible g) (hd : g.totalDegree ≤ d)
    {P₀ P₁ P₂ R_Q ψ₂ : IntTernPoly} (hψ₂ : ψ₂.IsHomogeneous m)
    {a b c d' e f : ℤ}
    (hQ_ne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d' ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0)
    (hQ_rel : MvPolynomial.C a * (P₀ * P₀) + MvPolynomial.C b * (P₀ * P₁) +
      MvPolynomial.C c * (P₁ * P₁) + MvPolynomial.C d' * (P₀ * P₂) +
      MvPolynomial.C e * (P₁ * P₂) + MvPolynomial.C f * (P₂ * P₂) = homogBiv g d * R_Q)
    (hli_mod : ∀ c₀ c₁ c₂ : QbarS,
      toAlgClosure g ∣ dehomog3 (MvPolynomial.C c₀ * P₀.map (Int.castRingHom QbarS) +
        MvPolynomial.C c₁ * P₁.map (Int.castRingHom QbarS) +
        MvPolynomial.C c₂ * P₂.map (Int.castRingHom QbarS)) →
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0)
    {p : ℤ × ℤ × ℤ} (hp_ne : p ≠ (0, 0, 0)) (hp_zero : ternaryQuad a b c d' e f p = 0)
    {x₀ y₀ : ℚ} (hg0 : MvPolynomial.eval ![x₀,y₀] (toQ g) = 0)
    (hψ₂_ne : MvPolynomial.eval
      ![ev3 x₀ y₀ P₀, ev3 x₀ y₀ P₁, ev3 x₀ y₀ P₂]
      (ψ₂.map (Int.castRingHom ℚ)) ≠ 0) :
    let (w₁, w₂) := conicDirectionBasis p
    let (U, V, W) := conicProjectPoly a b c d' e f p w₁ w₂
    dehomog (pullback3 ψ₂ U V W) ≠ 0 := by
  rcases hdir : conicDirectionBasis p with ⟨w₁, w₂⟩
  rcases hcp : conicProjectPoly a b c d' e f p w₁ w₂ with ⟨U, V, W⟩
  dsimp only
  rw [hcp]
  dsimp only
  intro hdehom0
  have hUVW := isHomogeneous_conicProjectPoly a b c d' e f p w₁ w₂
  rw [hcp] at hUVW
  have hC_hom : (pullback3 ψ₂ U V W).IsHomogeneous (2 * m) := by
    simpa [mul_comm] using isHomogeneous_pullback3 hψ₂ hUVW.1 hUVW.2.1 hUVW.2.2
  have hC0 : pullback3 ψ₂ U V W = 0 :=
    (dehomog_eq_zero_iff_eq_zero_of_isHomogeneous hC_hom).mp hdehom0
  have hdvd : toAlgClosure g ∣ dehomog3 ((compose3 ψ₂ P₀ P₁ P₂).map (Int.castRingHom QbarS)) :=
    dvd_compose3_of_pullback3_eq_zero hg hd hψ₂ hQ_ne hQ_rel hli_mod hp_ne hp_zero
      (by rw [hdir]; dsimp only; rw [hcp]; exact hC0)
  rcases hdvd with ⟨q, hq⟩
  have heval_zero := congrArg (MvPolynomial.eval ![(x₀ : QbarS), (y₀ : QbarS)]) hq
  rw [map_mul,rat_eval_cast,hg0,map_zero,zero_mul,ev3_dehomog,ev3_compose] at heval_zero
  exact hψ₂_ne ((map_eq_zero_iff _ (algebraMap ℚ QbarS).injective).mp heval_zero)

end Smale5.Paper
