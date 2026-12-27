/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Geometry.AdjointToCanonicalParam
import Smale5.Parametrization.ConicParamPipeline

/-! # Pullback along the adjoint conic

The inverse identities imply that the pullback lies on the original curve. Cassels's
bound controls the height of the resulting forms.
-/

namespace Smale5

open Polynomial

private abbrev QbarS := AlgebraicNumbers

/-! ### 1. Basic Algebraic Identities -/

/-- For any homogeneous bivariate polynomial `P` of degree `N`, `dehomog P = 0 ↔ P = 0`. -/
lemma dehomog_eq_zero_iff_eq_zero_of_isHomogeneous {P : IntBivPoly} {N : ℕ}
    (hP : P.IsHomogeneous N) :
    dehomog P = 0 ↔ P = 0 := by
  constructor
  · intro h0
    rw [← homogUniv_dehomog hP, h0]
    simp [homogUniv]
  · intro h0
    rw [h0]
    simp [dehomog]

/-- Associativity of `pullback3` and `compose3`:
`pullback3 (compose3 F ψ₀ ψ₁ ψ₂) U V W = pullback3 F (pullback3 ψ₀ U V W) (pullback3 ψ₁ U V W) (pullback3 ψ₂ U V W)`. -/
lemma pullback3_compose3 (F ψ₀ ψ₁ ψ₂ : IntTernPoly) (U V W : IntBivPoly) :
    pullback3 (compose3 F ψ₀ ψ₁ ψ₂) U V W =
      pullback3 F (pullback3 ψ₀ U V W) (pullback3 ψ₁ U V W) (pullback3 ψ₂ U V W) := by
  unfold pullback3 compose3
  have h : (MvPolynomial.aeval ![U, V, W]).comp (MvPolynomial.aeval ![ψ₀, ψ₁, ψ₂]) =
      MvPolynomial.aeval ![(MvPolynomial.aeval ![U, V, W]) ψ₀,
        (MvPolynomial.aeval ![U, V, W]) ψ₁, (MvPolynomial.aeval ![U, V, W]) ψ₂] := by
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i <;> simp
  exact AlgHom.congr_fun h F

/-- Associativity of `compose3`:
`compose3 (compose3 F ψ₀ ψ₁ ψ₂) P₀ P₁ P₂ = compose3 F (compose3 ψ₀ P₀ P₁ P₂) (compose3 ψ₁ P₀ P₁ P₂) (compose3 ψ₂ P₀ P₁ P₂)`. -/
lemma compose3_compose3 (F ψ₀ ψ₁ ψ₂ P₀ P₁ P₂ : IntTernPoly) :
    compose3 (compose3 F ψ₀ ψ₁ ψ₂) P₀ P₁ P₂ =
      compose3 F (compose3 ψ₀ P₀ P₁ P₂) (compose3 ψ₁ P₀ P₁ P₂) (compose3 ψ₂ P₀ P₁ P₂) := by
  unfold compose3
  have h : (MvPolynomial.aeval ![P₀, P₁, P₂]).comp (MvPolynomial.aeval ![ψ₀, ψ₁, ψ₂]) =
      MvPolynomial.aeval ![(MvPolynomial.aeval ![P₀, P₁, P₂]) ψ₀,
        (MvPolynomial.aeval ![P₀, P₁, P₂]) ψ₁, (MvPolynomial.aeval ![P₀, P₁, P₂]) ψ₂] := by
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i <;> simp
  exact AlgHom.congr_fun h F

/-- `dehomog3` is compatible with `compose3` mapped to `Qbar`. -/
private lemma dehomog3_compose3_map (F A B C : IntTernPoly) :
    dehomog3 ((compose3 F A B C).map (Int.castRingHom QbarS)) =
      MvPolynomial.aeval
        ![dehomog3 (A.map (Int.castRingHom QbarS)),
          dehomog3 (B.map (Int.castRingHom QbarS)),
          dehomog3 (C.map (Int.castRingHom QbarS))]
        (F.map (Int.castRingHom QbarS)) := by
  let lhs : IntTernPoly →+* MvPolynomial (Fin 2) QbarS :=
    (MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1,
      (1 : MvPolynomial (Fin 2) QbarS)]).toRingHom.comp
      ((MvPolynomial.map (Int.castRingHom QbarS)).comp
        (MvPolynomial.aeval ![A, B, C]).toRingHom)
  let rhs : IntTernPoly →+* MvPolynomial (Fin 2) QbarS :=
    (MvPolynomial.aeval
      ![dehomog3 (A.map (Int.castRingHom QbarS)),
        dehomog3 (B.map (Int.castRingHom QbarS)),
        dehomog3 (C.map (Int.castRingHom QbarS))]).toRingHom.comp
      (MvPolynomial.map (Int.castRingHom QbarS))
  have h : lhs = rhs := by
    apply MvPolynomial.ringHom_ext
    · intro n; simp [lhs, rhs]
    · intro i; fin_cases i <;> simp [lhs, rhs, dehomog3]
  exact RingHom.congr_fun h F

/-- Evaluating `dehomog3 ((homogBiv g d).map (Int.castRingHom QbarS))` recovers `toAlgClosure g`. -/
private lemma dehomog3_homogBiv_eq {g : IntBivPoly} {d : ℕ} (_hd : g.totalDegree ≤ d) :
    dehomog3 ((homogBiv g d).map (Int.castRingHom QbarS)) = toAlgClosure g := by
  unfold dehomog3 homogBiv toAlgClosure
  rw [map_sum, map_sum]
  conv_rhs => rw [MvPolynomial.as_sum g, map_sum]
  apply Finset.sum_congr rfl
  intro e _he
  rw [MvPolynomial.map_monomial, MvPolynomial.map_monomial, MvPolynomial.aeval_monomial,
    MvPolynomial.algebraMap_eq, MvPolynomial.monomial_eq]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three, Fin.prod_univ_two]
  simp [monomialExp3]

/-! ### 2. `dehomog (pullback3 ψ₂ U V W) ≠ 0` -/

/-- **Non-Vanishing of `dehomog (pullback3 ψ₂ U V W)`**:
If `ψ₂` does not vanish at `(P₀(x₀, y₀, 1), P₁(x₀, y₀, 1), P₂(x₀, y₀, 1))` for some integer zero
`(x₀, y₀)` of `g`, then `dehomog (pullback3 ψ₂ U V W) ≠ 0`. -/
theorem dehomog_pullback3_ne_zero_of_eval_ne_zero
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
    {x₀ y₀ : ℤ} (hg0 : evalInt g x₀ y₀ = 0)
    (hψ₂_ne : MvPolynomial.eval
      ![(evalInt3 P₀ x₀ y₀ 1 : ℚ), (evalInt3 P₁ x₀ y₀ 1 : ℚ), (evalInt3 P₂ x₀ y₀ 1 : ℚ)]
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
  have hg_qbar : MvPolynomial.eval ![(x₀ : QbarS), (y₀ : QbarS)] (toAlgClosure g) = 0 := by
    unfold toAlgClosure
    rw [MvPolynomial.eval_map]
    have : MvPolynomial.eval₂ (Int.castRingHom QbarS) ![(x₀ : QbarS), (y₀ : QbarS)] g =
        (evalInt g x₀ y₀ : QbarS) := by
      unfold evalInt
      change _ = (Int.castRingHom QbarS) (MvPolynomial.eval₂ (RingHom.id ℤ) ![x₀, y₀] g)
      rw [MvPolynomial.hom_eval₂]
      congr 1; ext i; fin_cases i <;> simp
    rw [this, hg0, Int.cast_zero]
  rw [map_mul, hg_qbar, zero_mul] at heval_zero
  -- Meanwhile `dehomog3 ((compose3 ψ₂ P₀ P₁ P₂).map _)` evaluated at `(x₀, y₀)` equals
  -- `(evalInt3 (compose3 ψ₂ P₀ P₁ P₂) x₀ y₀ 1 : QbarS)`.
  have heval_lhs : MvPolynomial.eval ![(x₀ : QbarS), (y₀ : QbarS)]
      (dehomog3 ((compose3 ψ₂ P₀ P₁ P₂).map (Int.castRingHom QbarS))) =
      (evalInt3 ψ₂ (evalInt3 P₀ x₀ y₀ 1) (evalInt3 P₁ x₀ y₀ 1) (evalInt3 P₂ x₀ y₀ 1) : QbarS) := by
    rw [← evalInt3_compose3 ψ₂ P₀ P₁ P₂ x₀ y₀ 1]
    unfold dehomog3 evalInt3
    have hcomp : (MvPolynomial.eval ![(x₀ : QbarS), (y₀ : QbarS)]).comp
        ((MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1,
          (1 : MvPolynomial (Fin 2) QbarS)]).toRingHom.comp
          (MvPolynomial.map (Int.castRingHom QbarS))) =
        MvPolynomial.eval₂Hom (Int.castRingHom QbarS) ![(x₀ : QbarS), (y₀ : QbarS), 1] := by
      apply MvPolynomial.ringHom_ext
      · intro n; simp
      · intro i; fin_cases i <;> simp
    change ((MvPolynomial.eval ![(x₀ : QbarS), (y₀ : QbarS)]).comp
        ((MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1,
          (1 : MvPolynomial (Fin 2) QbarS)]).toRingHom.comp
          (MvPolynomial.map (Int.castRingHom QbarS)))) (compose3 ψ₂ P₀ P₁ P₂) = _
    rw [hcomp]
    change MvPolynomial.eval₂ (Int.castRingHom QbarS) ![(x₀ : QbarS), (y₀ : QbarS), 1]
        (compose3 ψ₂ P₀ P₁ P₂) =
      (Int.castRingHom QbarS) (MvPolynomial.eval₂ (RingHom.id ℤ) ![x₀, y₀, 1] (compose3 ψ₂ P₀ P₁ P₂))
    rw [MvPolynomial.hom_eval₂]
    congr 1; ext i; fin_cases i <;> simp
  rw [heval_lhs] at heval_zero
  have hint0 : evalInt3 ψ₂ (evalInt3 P₀ x₀ y₀ 1) (evalInt3 P₁ x₀ y₀ 1) (evalInt3 P₂ x₀ y₀ 1) = 0 :=
    Int.cast_eq_zero.mp heval_zero
  apply hψ₂_ne
  rw [MvPolynomial.eval_map]
  have hrat_eq : MvPolynomial.eval₂ (Int.castRingHom ℚ)
      ![(evalInt3 P₀ x₀ y₀ 1 : ℚ), (evalInt3 P₁ x₀ y₀ 1 : ℚ), (evalInt3 P₂ x₀ y₀ 1 : ℚ)] ψ₂ =
      (evalInt3 ψ₂ (evalInt3 P₀ x₀ y₀ 1) (evalInt3 P₁ x₀ y₀ 1) (evalInt3 P₂ x₀ y₀ 1) : ℚ) := by
    unfold evalInt3
    change _ = (Int.castRingHom ℚ) (MvPolynomial.eval₂ (RingHom.id ℤ) ![evalInt3 P₀ x₀ y₀ 1, evalInt3 P₁ x₀ y₀ 1, evalInt3 P₂ x₀ y₀ 1] ψ₂)
    rw [MvPolynomial.hom_eval₂]
    congr 1; ext i; fin_cases i <;> simp [evalInt3]
  rw [hrat_eq, hint0, Int.cast_zero]

/-! ### 3. `pullback3 (homogBiv g d) A B C = 0` -/

/-- Homogeneous scaling identity for `MvPolynomial.aeval` over any commutative `QbarS`-algebra. -/
private lemma aeval_homog_scale {R : Type*} [CommRing R] [Algebra QbarS R]
    {F : MvPolynomial (Fin 3) QbarS} {d : ℕ} (hF : F.IsHomogeneous d) (s a b c : R) :
    MvPolynomial.aeval ![s * a, s * b, s * c] F = s ^ d * MvPolynomial.aeval ![a, b, c] F := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.aeval_eq_eval₂Hom]
  change MvPolynomial.eval₂ (algebraMap QbarS R) ![s * a, s * b, s * c] F =
    s ^ d * MvPolynomial.eval₂ (algebraMap QbarS R) ![a, b, c] F
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_pow]
  have hdeg : e 0 + e 1 + e 2 = d := by
    have hmem := hF (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using hmem
  have hpow : s ^ e 0 * s ^ e 1 * s ^ e 2 = s ^ d := by
    rw [← pow_add, ← pow_add, hdeg]
  calc (algebraMap QbarS R) (F.coeff e) * (s ^ e 0 * a ^ e 0 * (s ^ e 1 * b ^ e 1) * (s ^ e 2 * c ^ e 2))
      = (s ^ e 0 * s ^ e 1 * s ^ e 2) *
          ((algebraMap QbarS R) (F.coeff e) * (a ^ e 0 * b ^ e 1 * c ^ e 2)) := by ring
    _ = s ^ d * ((algebraMap QbarS R) (F.coeff e) * (a ^ e 0 * b ^ e 1 * c ^ e 2)) := by rw [hpow]

/-- Congruence of `MvPolynomial.aeval` modulo an element `g` in a commutative `QbarS`-algebra. -/
private lemma dvd_aeval_sub_aeval {R : Type*} [CommRing R] [Algebra QbarS R]
    (F : MvPolynomial (Fin 3) QbarS) (g : R) (a₀ a₁ a₂ b₀ b₁ b₂ : R)
    (h0 : g ∣ a₀ - b₀) (h1 : g ∣ a₁ - b₁) (h2 : g ∣ a₂ - b₂) :
    g ∣ MvPolynomial.aeval ![a₀, a₁, a₂] F - MvPolynomial.aeval ![b₀, b₁, b₂] F := by
  let I : Ideal R := Ideal.span {g}
  rw [← Ideal.mem_span_singleton] at h0 h1 h2 ⊢
  change (MvPolynomial.aeval ![a₀, a₁, a₂] F - MvPolynomial.aeval ![b₀, b₁, b₂] F) ∈ I
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  have hq0 : Ideal.Quotient.mk I a₀ = Ideal.Quotient.mk I b₀ :=
    sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr h0)
  have hq1 : Ideal.Quotient.mk I a₁ = Ideal.Quotient.mk I b₁ :=
    sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr h1)
  have hq2 : Ideal.Quotient.mk I a₂ = Ideal.Quotient.mk I b₂ :=
    sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr h2)
  have h : (Ideal.Quotient.mkₐ QbarS I).comp (MvPolynomial.aeval ![a₀, a₁, a₂]) =
      (Ideal.Quotient.mkₐ QbarS I).comp (MvPolynomial.aeval ![b₀, b₁, b₂]) := by
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i <;> simp [hq0, hq1, hq2]
  exact AlgHom.congr_fun h F

/-- **Divisibility of `F(ψ(P))` by `g`**:
From the Step 3b left-inverse identities `ψ₀(P) Z - ψ₂(P) X = F * R₀` and
`ψ₁(P) Z - ψ₂(P) Y = F * R₁`, we immediately get
`toAlgClosure g ∣ dehomog3 ((compose3 (compose3 (homogBiv g d) ψ₀ ψ₁ ψ₂) P₀ P₁ P₂).map _)`. -/
theorem dvd_dehomog3_compose3_homogBiv
    {g : IntBivPoly} {d : ℕ} (hd : g.totalDegree ≤ d)
    {P₀ P₁ P₂ ψ₀ ψ₁ ψ₂ R₀ R₁ : IntTernPoly}
    (hinv0 : compose3 ψ₀ P₀ P₁ P₂ * MvPolynomial.X 2 - compose3 ψ₂ P₀ P₁ P₂ * MvPolynomial.X 0 =
      homogBiv g d * R₀)
    (hinv1 : compose3 ψ₁ P₀ P₁ P₂ * MvPolynomial.X 2 - compose3 ψ₂ P₀ P₁ P₂ * MvPolynomial.X 1 =
      homogBiv g d * R₁) :
    toAlgClosure g ∣ dehomog3 ((compose3 (compose3 (homogBiv g d) ψ₀ ψ₁ ψ₂) P₀ P₁ P₂).map
      (Int.castRingHom QbarS)) := by
  rw [compose3_compose3, dehomog3_compose3_map]
  set A₀ := dehomog3 ((compose3 ψ₀ P₀ P₁ P₂).map (Int.castRingHom QbarS))
  set A₁ := dehomog3 ((compose3 ψ₁ P₀ P₁ P₂).map (Int.castRingHom QbarS))
  set A₂ := dehomog3 ((compose3 ψ₂ P₀ P₁ P₂).map (Int.castRingHom QbarS))
  set X₀ : MvPolynomial (Fin 2) QbarS := MvPolynomial.X 0
  set X₁ : MvPolynomial (Fin 2) QbarS := MvPolynomial.X 1
  have hF_hom : ((homogBiv g d).map (Int.castRingHom QbarS)).IsHomogeneous d :=
    (isHomogeneous_homogBiv hd).map (Int.castRingHom QbarS)
  have hdvd0 : toAlgClosure g ∣ A₀ - A₂ * X₀ := by
    have h1 := congrArg (fun T : IntTernPoly => dehomog3 (T.map (Int.castRingHom QbarS))) hinv0
    simp only [dehomog3, map_sub, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one] at h1
    change A₀ - A₂ * X₀ = dehomog3 ((homogBiv g d).map (Int.castRingHom QbarS)) *
      dehomog3 (R₀.map (Int.castRingHom QbarS)) at h1
    rw [dehomog3_homogBiv_eq hd] at h1
    exact ⟨dehomog3 (R₀.map (Int.castRingHom QbarS)), h1⟩
  have hdvd1 : toAlgClosure g ∣ A₁ - A₂ * X₁ := by
    have h1 := congrArg (fun T : IntTernPoly => dehomog3 (T.map (Int.castRingHom QbarS))) hinv1
    simp only [dehomog3, map_sub, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_one] at h1
    change A₁ - A₂ * X₁ = dehomog3 ((homogBiv g d).map (Int.castRingHom QbarS)) *
      dehomog3 (R₁.map (Int.castRingHom QbarS)) at h1
    rw [dehomog3_homogBiv_eq hd] at h1
    exact ⟨dehomog3 (R₁.map (Int.castRingHom QbarS)), h1⟩
  have hdvd2 : toAlgClosure g ∣ A₂ - A₂ * (1 : MvPolynomial (Fin 2) QbarS) := by
    rw [mul_one, sub_self]; exact dvd_zero _
  have hdiff := dvd_aeval_sub_aeval ((homogBiv g d).map (Int.castRingHom QbarS))
    (toAlgClosure g) A₀ A₁ A₂ (A₂ * X₀) (A₂ * X₁) (A₂ * 1) hdvd0 hdvd1 hdvd2
  have hscale : MvPolynomial.aeval ![A₂ * X₀, A₂ * X₁, A₂ * 1]
      ((homogBiv g d).map (Int.castRingHom QbarS)) = A₂ ^ d * toAlgClosure g := by
    rw [aeval_homog_scale hF_hom A₂ X₀ X₁ 1]
    congr 1
    exact dehomog3_homogBiv_eq hd
  rw [hscale] at hdiff
  have h2 : toAlgClosure g ∣ A₂ ^ d * toAlgClosure g := dvd_mul_left _ _
  have h3 := dvd_add hdiff h2
  simpa using h3

/-- **On-Curve Vanishing `pullback3 (homogBiv g d) A B C = 0`**:
From the Step 3 conic relation, linear independence modulo `g`, Step 3b left-inverse identities,
and any nonzero zero `p` on `Q = 0`, the pulled-back parametrization `(A, B, C) = ψ(U, V, W)`
automatically annihilates `homogBiv g d` identically. -/
theorem pullback3_homogBiv_eq_zero_of_step3_step3b
    {g : IntBivPoly} {d m : ℕ}
    (hg : IsAbsIrreducible g) (hdegY : 1 ≤ g.degreeOf 1) (hd : g.totalDegree ≤ d)
    {P₀ P₁ P₂ R_Q ψ₀ ψ₁ ψ₂ R₀ R₁ : IntTernPoly}
    (hψ₀ : ψ₀.IsHomogeneous m) (hψ₁ : ψ₁.IsHomogeneous m) (hψ₂ : ψ₂.IsHomogeneous m)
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
    (hinv0 : compose3 ψ₀ P₀ P₁ P₂ * MvPolynomial.X 2 - compose3 ψ₂ P₀ P₁ P₂ * MvPolynomial.X 0 =
      homogBiv g d * R₀)
    (hinv1 : compose3 ψ₁ P₀ P₁ P₂ * MvPolynomial.X 2 - compose3 ψ₂ P₀ P₁ P₂ * MvPolynomial.X 1 =
      homogBiv g d * R₁)
    {p : ℤ × ℤ × ℤ} (hp_ne : p ≠ (0, 0, 0)) (hp_zero : ternaryQuad a b c d' e f p = 0) :
    let (w₁, w₂) := conicDirectionBasis p
    let (U, V, W) := conicProjectPoly a b c d' e f p w₁ w₂
    pullback3 (homogBiv g d) (pullback3 ψ₀ U V W) (pullback3 ψ₁ U V W) (pullback3 ψ₂ U V W) = 0 := by
  rcases hdir : conicDirectionBasis p with ⟨w₁, w₂⟩
  rcases hcp : conicProjectPoly a b c d' e f p w₁ w₂ with ⟨U, V, W⟩
  dsimp only
  rw [hcp]
  dsimp only
  set H : IntTernPoly := compose3 (homogBiv g d) ψ₀ ψ₁ ψ₂
  have hH_hom : H.IsHomogeneous (m * d) :=
    isHomogeneous_compose3 (m := d) (k := m) (isHomogeneous_homogBiv hd) hψ₀ hψ₁ hψ₂
  have hUVW := isHomogeneous_conicProjectPoly a b c d' e f p w₁ w₂
  rw [hcp] at hUVW
  have hpull_hom : (pullback3 H U V W).IsHomogeneous (2 * (m * d)) := by
    simpa [mul_comm] using isHomogeneous_pullback3 hH_hom hUVW.1 hUVW.2.1 hUVW.2.2
  rw [← pullback3_compose3 (homogBiv g d) ψ₀ ψ₁ ψ₂ U V W]
  change pullback3 H U V W = 0
  rw [← dehomog_eq_zero_iff_eq_zero_of_isHomogeneous hpull_hom]
  by_contra hne
  have hnot_dvd := not_dvd_compose3_of_dehomog_pullback3_ne_zero hg hdegY hd hH_hom
    hQ_ne hQ_rel hli_mod hp_ne hp_zero (by rw [hdir]; dsimp only; rw [hcp]; exact hne)
  exact hnot_dvd (dvd_dehomog3_compose3_homogBiv hd hinv0 hinv1)

/-! ### 4. Canonical parametrization from the adjoint conic -/

/-- **Effective Step 3 + Step 3b + Step 4 → Full `CanonicalParam g`**:
Given an absolutely irreducible nonhyperbolic curve `g ∈ ℤ[X, Y]` (`1 ≤ deg_X g`, `1 ≤ deg_Y g`,
`d = g.totalDegree`, `maxCoeff2 g ≤ HF`), three `ℚ`-linearly independent homogeneous degree-`k`
forms `(P₀, P₁, P₂)` (`k < d`, `d ≤ 2 * k`, `d ≤ k * m + 1`, `1 ≤ m`, `maxCoeff3 Pᵢ ≤ HP`),
an integer zero `(x₀, y₀)` of `g` with `(P₀, P₁, P₂)(x₀, y₀, 1) ≠ (0, 0, 0)`, and pure **rational**
existence of:
- Step 3: a nontrivial quadratic relation `Q(P₀, P₁, P₂) = F * R_Q` over `ℚ`,
- Step 3b: a homogeneous degree-`m` birational inverse `(ψ₀Q, ψ₁Q, ψ₂Q)` over `ℚ` non-vanishing at
  `q₀ = (P₀, P₁, P₂)(x₀, y₀, 1)`,

unconditionally constructs a canonical parametrization `cp : CanonicalParam g` of degree
`1 ≤ N' ≤ 2 * m` with **explicit height & bit-size bound independent of `(x₀, y₀)`** and
**full nonsingular integer-point surjectivity** (zero exceptional points). -/
theorem effective_step3_step3b_step4_to_canonicalParam
    {g : IntBivPoly} {d k m HF HP : ℕ}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hnh : IsNonhyperbolic g) (hd : g.totalDegree = d) (hHF : maxCoeff2 g ≤ HF)
    (hk_lt : k < d) (h2k : d ≤ 2 * k) (hm : 1 ≤ m) (hdeg_inv : d ≤ k * m + 1)
    {P₀ P₁ P₂ : IntTernPoly}
    (hP₀_hom : P₀.IsHomogeneous k) (hP₁_hom : P₁.IsHomogeneous k) (hP₂_hom : P₂.IsHomogeneous k)
    (hHP₀ : maxCoeff3 P₀ ≤ HP) (hHP₁ : maxCoeff3 P₁ ≤ HP) (hHP₂ : maxCoeff3 P₂ ≤ HP)
    (hli_rat : LinearIndependent ℚ (fun i : Fin 3 =>
      (![P₀, P₁, P₂] i).map (Int.castRingHom ℚ)))
    {x₀ y₀ : ℤ} (hg0 : evalInt g x₀ y₀ = 0)
    (hP_pt : (evalInt3 P₀ x₀ y₀ 1, evalInt3 P₁ x₀ y₀ 1, evalInt3 P₂ x₀ y₀ 1) ≠ (0, 0, 0))
    (hrat_Q : ∃ (q : Fin 6 → ℚ) (RQ : MvPolynomial (Fin 3) ℚ),
      q ≠ 0 ∧ RQ.IsHomogeneous (2 * k - d) ∧
      let fQ : IntTernPoly →+* MvPolynomial (Fin 3) ℚ := MvPolynomial.map (Int.castRingHom ℚ)
      MvPolynomial.C (q 0) * (fQ P₀ * fQ P₀) +
      MvPolynomial.C (q 1) * (fQ P₀ * fQ P₁) +
      MvPolynomial.C (q 2) * (fQ P₁ * fQ P₁) +
      MvPolynomial.C (q 3) * (fQ P₀ * fQ P₂) +
      MvPolynomial.C (q 4) * (fQ P₁ * fQ P₂) +
      MvPolynomial.C (q 5) * (fQ P₂ * fQ P₂) = fQ (homogBiv g d) * RQ)
    (hrat_inv : ∃ (ψ₀Q ψ₁Q ψ₂Q R₀Q R₁Q : MvPolynomial (Fin 3) ℚ),
      ψ₀Q.IsHomogeneous m ∧ ψ₁Q.IsHomogeneous m ∧ ψ₂Q.IsHomogeneous m ∧
      R₀Q.IsHomogeneous (k * m + 1 - d) ∧ R₁Q.IsHomogeneous (k * m + 1 - d) ∧
      MvPolynomial.eval
        ![(evalInt3 P₀ x₀ y₀ 1 : ℚ), (evalInt3 P₁ x₀ y₀ 1 : ℚ), (evalInt3 P₂ x₀ y₀ 1 : ℚ)]
        ψ₂Q ≠ 0 ∧
      MvPolynomial.aeval ![P₀.map (Int.castRingHom ℚ), P₁.map (Int.castRingHom ℚ),
          P₂.map (Int.castRingHom ℚ)] ψ₀Q * MvPolynomial.X 2 -
        MvPolynomial.aeval ![P₀.map (Int.castRingHom ℚ), P₁.map (Int.castRingHom ℚ),
          P₂.map (Int.castRingHom ℚ)] ψ₂Q * MvPolynomial.X 0 =
        (homogBiv g d).map (Int.castRingHom ℚ) * R₀Q ∧
      MvPolynomial.aeval ![P₀.map (Int.castRingHom ℚ), P₁.map (Int.castRingHom ℚ),
          P₂.map (Int.castRingHom ℚ)] ψ₁Q * MvPolynomial.X 2 -
        MvPolynomial.aeval ![P₀.map (Int.castRingHom ℚ), P₁.map (Int.castRingHom ℚ),
          P₂.map (Int.castRingHom ℚ)] ψ₂Q * MvPolynomial.X 1 =
        (homogBiv g d).map (Int.castRingHom ℚ) * R₁Q) :
    let N_Q : ℕ := 6 + (2 * k - d + 1) ^ 2
    let H_Q : ℕ := (N_Q * max 1 (max HF ((k + 1) ^ 2 * HP ^ 2))) ^ (N_Q - 1)
    let N_ψ : ℕ := 3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card
    let H_mat_ψ : ℕ := max (((k + 1) ^ 2 * HP) ^ m) HF
    let H_ψ : ℕ := N_ψ.factorial * (max 1 H_mat_ψ) ^ N_ψ
    let P_cas : ℕ := (5 * H_Q + 1) ^ 2
    let H_proj : ℕ := 72 * H_Q * P_cas
    let H_pull : ℕ := (m + 1) ^ 3 * H_ψ * (9 * H_proj) ^ m
    let H' : ℕ := (2 * m + 1) ^ 2 * (4 * m + 2) ^ (4 * m) * H_pull
    ∃ (N' : ℕ) (cp : CanonicalParam g),
      1 ≤ N' ∧ N' ≤ 2 * m ∧
      cp.bitSize ≤ canonicalParamBitSizeBoundArb N' H' ∧
      (∀ x y : ℤ, IsNonsingularIntZero g x y →
        ∃ u' v' : ℤ, IsCoprime u' v' ∧
          evalInt cp.C u' v' ≠ 0 ∧
          evalInt cp.C u' v' ∣ evalInt cp.A u' v' ∧
          evalInt cp.C u' v' ∣ evalInt cp.B u' v' ∧
          x = evalInt cp.A u' v' / evalInt cp.C u' v' ∧
          y = evalInt cp.B u' v' / evalInt cp.C u' v') := by
  dsimp only
  have hd_le : g.totalDegree ≤ d := hd.le
  have hg_ne : g ≠ 0 := by
    intro h0; subst h0; simp at hdegX
  have hF_ne : homogBiv g d ≠ 0 := homogBiv_ne_zero hg_ne
  have hF_hom : (homogBiv g d).IsHomogeneous d := isHomogeneous_homogBiv hd_le
  have hFH : maxCoeff3 (homogBiv g d) ≤ HF := le_trans (maxCoeff3_homogBiv_le g d) hHF
  -- 1. Linear independence modulo `g` over `Qbar` from `k < d` and `hli_rat`.
  have hli_mod : ∀ c₀ c₁ c₂ : QbarS,
      toAlgClosure g ∣ dehomog3 (MvPolynomial.C c₀ * P₀.map (Int.castRingHom QbarS) +
        MvPolynomial.C c₁ * P₁.map (Int.castRingHom QbarS) +
        MvPolynomial.C c₂ * P₂.map (Int.castRingHom QbarS)) →
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 :=
    linIndep_mod_g_of_linIndep_rat_lt_deg (g := g) (P := ![P₀, P₁, P₂]) (k := k)
      (by omega) (fun i => by fin_cases i <;> assumption) hli_rat
  -- 2. Effective Step 3 conic implicitization.
  obtain ⟨a, b, c, d', e, f, R_Q, hQ_ne, _, hQ_rel, hQ_eval, ha, hb, hc, hd', he, hf⟩ :=
    effective_conic_implicitization (homogBiv g d) P₀ P₁ P₂ hF_ne hF_hom hFH
      hP₀_hom hP₁_hom hP₂_hom hHP₀ hHP₁ hHP₂ h2k hrat_Q
  -- 3. Effective Step 3b birational inverse.
  let q₀ : Fin 3 → ℚ :=
    ![(evalInt3 P₀ x₀ y₀ 1 : ℚ), (evalInt3 P₁ x₀ y₀ 1 : ℚ), (evalInt3 P₂ x₀ y₀ 1 : ℚ)]
  obtain ⟨ψ₀, ψ₁, ψ₂, R₀, R₁, hψ₀, hψ₁, hψ₂, _, _, hq₀_ne, hinv0, hinv1, _, hψ₀H, hψ₁H, hψ₂H⟩ :=
    effective_birational_inverse (homogBiv g d) P₀ P₁ P₂ d k m HF HP
      hF_hom hFH hP₀_hom hP₁_hom hP₂_hom hHP₀ hHP₁ hHP₂ hdeg_inv q₀ hrat_inv
  -- 4. Effective Step 4 Cassels small zero on `Q = 0`.
  have hF_pt : evalInt3 (homogBiv g d) x₀ y₀ 1 = 0 := by
    rw [evalInt3_homogBiv_one]; exact hg0
  have hp₀_zero : ternaryQuad a b c d' e f
      (evalInt3 P₀ x₀ y₀ 1, evalInt3 P₁ x₀ y₀ 1, evalInt3 P₂ x₀ y₀ 1) = 0 :=
    hQ_eval x₀ y₀ 1 hF_pt
  obtain ⟨p, hp_ne, hp_zero, hp_sup⟩ :=
    cassels_ternaryQuad_small_zero a b c d' e f
      (evalInt3 P₀ x₀ y₀ 1, evalInt3 P₁ x₀ y₀ 1, evalInt3 P₂ x₀ y₀ 1) hP_pt hp₀_zero
  -- 5. Height bounds on `conicProjectPoly` and `pullback3 ψᵢ U V W`.
  set N_Q : ℕ := 6 + (2 * k - d + 1) ^ 2
  set H_Q : ℕ := (N_Q * max 1 (max HF ((k + 1) ^ 2 * HP ^ 2))) ^ (N_Q - 1)
  have hH_Q_pos : 1 ≤ H_Q := Nat.pow_pos (Nat.mul_pos (by omega) (le_max_left 1 _))
  have hqh : quadFormHeight a b c d' e f ≤ H_Q := by
    unfold quadFormHeight
    omega
  have hp_sup' : tripleSup p ≤ (5 * H_Q + 1) ^ 2 :=
    le_trans hp_sup (Nat.pow_le_pow_left (by omega) 2)
  set P_cas : ℕ := (5 * H_Q + 1) ^ 2
  have hP_cas_pos : 1 ≤ P_cas := Nat.pow_pos (by omega)
  have hp1 : p.1.natAbs ≤ P_cas := le_trans (by unfold tripleSup; omega) hp_sup'
  have hp2 : p.2.1.natAbs ≤ P_cas := le_trans (by unfold tripleSup; omega) hp_sup'
  have hp3 : p.2.2.natAbs ≤ P_cas := le_trans (by unfold tripleSup; omega) hp_sup'
  rcases hdir : conicDirectionBasis p with ⟨w₁, w₂⟩
  have hwh := conicDirectionBasis_height p
  rw [hdir] at hwh
  rcases hwh with ⟨hw11, hw12, hw13, hw21, hw22, hw23⟩
  have hproj := maxCoeff2_conicProjectPoly_le a b c d' e f p w₁ w₂ H_Q P_cas 1
    ha hb hc hd' he hf hp1 hp2 hp3 hw11 hw12 hw13 hw21 hw22 hw23
  rcases hcp : conicProjectPoly a b c d' e f p w₁ w₂ with ⟨U, V, W⟩
  rw [hcp] at hproj
  dsimp only at hproj
  simp only [one_pow, mul_one] at hproj
  have hUVW := isHomogeneous_conicProjectPoly a b c d' e f p w₁ w₂
  rw [hcp] at hUVW
  set H_proj : ℕ := 72 * H_Q * P_cas
  have hH_proj_pos : 1 ≤ H_proj := by
    dsimp only [H_proj]
    exact Nat.mul_pos (Nat.mul_pos (by omega) hH_Q_pos) hP_cas_pos
  have hUdeg : U.totalDegree ≤ 2 := hUVW.1.totalDegree_le
  have hVdeg : V.totalDegree ≤ 2 := hUVW.2.1.totalDegree_le
  have hWdeg : W.totalDegree ≤ 2 := hUVW.2.2.totalDegree_le
  have hAH : maxCoeff2 (pullback3 ψ₀ U V W) ≤
      (m + 1) ^ 3 * (3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card).factorial *
        (max 1 (max (((k + 1) ^ 2 * HP) ^ m) HF)) ^
          (3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card) *
        (9 * H_proj) ^ m := by
    have h := maxCoeff2_pullback3_le ψ₀ U V W m 2
      ((3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card).factorial *
        (max 1 (max (((k + 1) ^ 2 * HP) ^ m) HF)) ^
          (3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card))
      H_proj hψ₀.totalDegree_le hψ₀H hUdeg hVdeg hWdeg hproj.1 hproj.2.1 hproj.2.2 hH_proj_pos
    simpa [mul_assoc] using h
  have hBH : maxCoeff2 (pullback3 ψ₁ U V W) ≤
      (m + 1) ^ 3 * (3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card).factorial *
        (max 1 (max (((k + 1) ^ 2 * HP) ^ m) HF)) ^
          (3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card) *
        (9 * H_proj) ^ m := by
    have h := maxCoeff2_pullback3_le ψ₁ U V W m 2
      ((3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card).factorial *
        (max 1 (max (((k + 1) ^ 2 * HP) ^ m) HF)) ^
          (3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card))
      H_proj hψ₁.totalDegree_le hψ₁H hUdeg hVdeg hWdeg hproj.1 hproj.2.1 hproj.2.2 hH_proj_pos
    simpa [mul_assoc] using h
  have hCH : maxCoeff2 (pullback3 ψ₂ U V W) ≤
      (m + 1) ^ 3 * (3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card).factorial *
        (max 1 (max (((k + 1) ^ 2 * HP) ^ m) HF)) ^
          (3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card) *
        (9 * H_proj) ^ m := by
    have h := maxCoeff2_pullback3_le ψ₂ U V W m 2
      ((3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card).factorial *
        (max 1 (max (((k + 1) ^ 2 * HP) ^ m) HF)) ^
          (3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card))
      H_proj hψ₂.totalDegree_le hψ₂H hUdeg hVdeg hWdeg hproj.1 hproj.2.1 hproj.2.2 hH_proj_pos
    simpa [mul_assoc] using h
  -- 6. Automatic `dehomog C ≠ 0` and `pullback3 F A B C = 0`.
  have hC_dehomog := dehomog_pullback3_ne_zero_of_eval_ne_zero hg hd_le hψ₂ hQ_ne hQ_rel hli_mod
    hp_ne hp_zero hg0 hq₀_ne
  have hpoly := pullback3_homogBiv_eq_zero_of_step3_step3b hg hdegY hd_le hψ₀ hψ₁ hψ₂
    hQ_ne hQ_rel hli_mod hinv0 hinv1 hp_ne hp_zero
  -- 7. Invoke `canonicalParam_of_step3_step3b_step4`.
  exact canonicalParam_of_step3_step3b_step4 hg hdegX hdegY hnh hd_le hm hψ₀ hψ₁ hψ₂
    hQ_ne hQ_rel hli_mod hinv0 hinv1 hp_ne hp_zero hC_dehomog
    (by rw [hdir]; dsimp only; rw [hcp]; simpa [mul_assoc] using hAH)
    (by rw [hdir]; dsimp only; rw [hcp]; simpa [mul_assoc] using hBH)
    (by rw [hdir]; dsimp only; rw [hcp]; simpa [mul_assoc] using hCH)
    hpoly

end Smale5
