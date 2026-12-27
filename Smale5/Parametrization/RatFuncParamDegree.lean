/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import Smale5.Geometry.GenusZeroRatFunc
import Smale5.Parametrization.BirationalNonsingularSurj

/-! # Degree bounds and lifting nonsingular points

The rational function description bounds the degree of the parametrizing forms and the
fibers over nonsingular points.
-/

namespace Smale5

private abbrev QbarP := AlgebraicNumbers
private abbrev QbarFunP := RatFunc AlgebraicNumbers
private noncomputable abbrev rfX : QbarFunP :=
  algebraMap (Polynomial QbarP) QbarFunP Polynomial.X

private noncomputable def swapIntBivP (g : IntBivPoly) : IntBivPoly :=
  MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) g

private noncomputable def swapEquivQbarP :
    MvPolynomial (Fin 2) QbarP ≃ₐ[QbarP] MvPolynomial (Fin 2) QbarP :=
  MvPolynomial.renameEquiv QbarP (Equiv.swap (0 : Fin 2) 1)

private noncomputable def bivEquivXP :
    MvPolynomial (Fin 2) QbarP ≃ₐ[QbarP] Polynomial (Polynomial QbarP) :=
  (MvPolynomial.finSuccEquiv QbarP 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv QbarP (Fin 1)))

private noncomputable def bivEquivYP :
    MvPolynomial (Fin 2) QbarP ≃ₐ[QbarP] Polynomial (Polynomial QbarP) :=
  swapEquivQbarP.trans bivEquivXP

private lemma bivEquivXP_X0 : bivEquivXP (MvPolynomial.X 0) = Polynomial.X := by
  simp [bivEquivXP, MvPolynomial.finSuccEquiv_X_zero]

private lemma bivEquivXP_X1 : bivEquivXP (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
  change Polynomial.map (MvPolynomial.uniqueAlgEquiv QbarP (Fin 1)).toRingHom
    ((MvPolynomial.finSuccEquiv QbarP 1) (MvPolynomial.X (Fin.succ 0))) = Polynomial.C Polynomial.X
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  simp [MvPolynomial.uniqueAlgEquiv]

private lemma bivEquivXP_C (a : QbarP) :
    bivEquivXP (MvPolynomial.C a) = Polynomial.C (Polynomial.C a) := by
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
  rw [IsScalarTower.algebraMap_apply QbarP (Polynomial QbarP) (Polynomial (Polynomial QbarP))]
  simp [Polynomial.algebraMap_eq]

private lemma degreeOf_swapEquivQbarP_zero (f : MvPolynomial (Fin 2) QbarP) :
    (swapEquivQbarP f).degreeOf 0 = f.degreeOf 1 := by
  unfold swapEquivQbarP
  rw [MvPolynomial.renameEquiv_apply]
  simpa using MvPolynomial.degreeOf_rename_of_injective (Equiv.swap (0 : Fin 2) 1).injective 1 (p := f)

private lemma degreeOf_swapEquivQbarP_one (f : MvPolynomial (Fin 2) QbarP) :
    (swapEquivQbarP f).degreeOf 1 = f.degreeOf 0 := by
  unfold swapEquivQbarP
  rw [MvPolynomial.renameEquiv_apply]
  simpa using MvPolynomial.degreeOf_rename_of_injective (Equiv.swap (0 : Fin 2) 1).injective 0 (p := f)

private lemma bivEquivYP_X0 : bivEquivYP (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
  simp [bivEquivYP, swapEquivQbarP, bivEquivXP_X1]

private lemma bivEquivYP_X1 : bivEquivYP (MvPolynomial.X 1) = Polynomial.X := by
  simp [bivEquivYP, swapEquivQbarP, bivEquivXP_X0]

private lemma bivEquivYP_C (a : QbarP) :
    bivEquivYP (MvPolynomial.C a) = Polynomial.C (Polynomial.C a) := by
  simp [bivEquivYP, swapEquivQbarP, bivEquivXP_C]

private lemma natDegree_bivEquivYP (f : MvPolynomial (Fin 2) QbarP) :
    (bivEquivYP f).natDegree = f.degreeOf 1 := by
  change (Polynomial.map (MvPolynomial.uniqueAlgEquiv QbarP (Fin 1)).toRingHom
    ((MvPolynomial.finSuccEquiv QbarP 1) (swapEquivQbarP f))).natDegree = f.degreeOf 1
  rw [Polynomial.natDegree_map_eq_of_injective (MvPolynomial.uniqueAlgEquiv QbarP (Fin 1)).injective]
  rw [MvPolynomial.natDegree_finSuccEquiv]
  exact degreeOf_swapEquivQbarP_zero f

private lemma adjoin_singleton_eq_div_local {u : QbarFunP} (hu : Transcendental QbarP u)
    (z : IntermediateField.adjoin QbarP ({u} : Set QbarFunP)) :
    ∃ a b : Polynomial QbarP, b ≠ 0 ∧
      (z : QbarFunP) = Polynomial.aeval u a / Polynomial.aeval u b := by
  let S : IntermediateField QbarP QbarFunP :=
    { carrier := {w | ∃ a b : Polynomial QbarP, b ≠ 0 ∧
        w = Polynomial.aeval u a / Polynomial.aeval u b}
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        have hb₁' : Polynomial.aeval u b₁ ≠ 0 := fun h => hu ⟨b₁, hb₁, h⟩
        have hb₂' : Polynomial.aeval u b₂ ≠ 0 := fun h => hu ⟨b₂, hb₂, h⟩
        simp only [map_add, map_mul]
        field_simp [hb₁', hb₂']
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        simp only [map_mul]; ring
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      inv_mem' := by
        rintro _ ⟨a, b, hb, rfl⟩
        by_cases ha : a = 0
        · refine ⟨0, 1, one_ne_zero, by simp [ha]⟩
        · exact ⟨b, a, ha, by simp [inv_div]⟩
      algebraMap_mem' := fun c => ⟨Polynomial.C c, 1, one_ne_zero, by simp⟩ }
  have hle : IntermediateField.adjoin QbarP ({u} : Set QbarFunP) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    intro w hw
    rw [Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
  exact hle z.2

/-! ### 1. Both Coordinates Are Transcendental on an Absolutely Irreducible Curve -/

/-- On an absolutely irreducible curve `g` with `1 ≤ deg_X g` and `1 ≤ deg_Y g`, if
`(x, y)` in `RatFunc ℚ̄` satisfies `g(x, y) = 0` and at least one of `x, y` is transcendental
over `ℚ̄`, then **both** `x` and `y` are transcendental over `ℚ̄`. -/
theorem transcendental_both_of_isAbsIrreducible
    {g : IntBivPoly} (hg : IsAbsIrreducible g)
    (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    {x y : QbarFunP} (htrans : Transcendental QbarP x ∨ Transcendental QbarP y)
    (hon : MvPolynomial.aeval ![x, y] (toAlgClosure g) = 0) :
    Transcendental QbarP x ∧ Transcendental QbarP y := by
  -- Helper: if `x` is algebraic over `ℚ̄` (which is algebraically closed), then `x ∈ ℚ̄`,
  -- forcing `(X - c) ∣ toAlgClosure g`, impossible since `g` is abs. irreducible with `deg_Y ≥ 1`.
  have hnot_alg_first : ∀ {g' : IntBivPoly} {u v : QbarFunP},
      IsAbsIrreducible g' → 1 ≤ g'.degreeOf 1 → Transcendental QbarP v →
      MvPolynomial.aeval ![u, v] (toAlgClosure g') = 0 → Transcendental QbarP u := by
    intro g' u v hg' hdegY' hv hon' hu_alg
    -- Since `QbarP = AlgebraicNumbers` is algebraically closed and `u` is algebraic over `QbarP`,
    -- `u = algebraMap QbarP QbarFunP c` for some `c : QbarP`.
    have hu_mem : ∃ c : QbarP, u = algebraMap QbarP QbarFunP c := by
      rcases hu_alg with ⟨p, hp0, hpeval⟩
      -- Every root of a nonzero polynomial over an algebraically closed field lies in the field.
      have hsplit : Polynomial.Splits (p.map (algebraMap QbarP QbarFunP)) :=
        (IsAlgClosed.splits p).map (algebraMap QbarP QbarFunP)
      -- Over the algebraic closure, factor the polynomial into linear factors.
      have hroots := IsAlgClosed.splits p
      -- Use `Polynomial.aeval_eq_zero_of_splits` by induction on `p.natDegree`:
      have hmem_aux : ∀ q : Polynomial QbarP, q ≠ 0 → Polynomial.aeval u q = 0 →
          ∃ c : QbarP, u = algebraMap QbarP QbarFunP c := by
        intro q
        induction hn : q.natDegree using Nat.strong_induction_on generalizing q with
        | _ n ih =>
          intro hq0 hqev
          by_cases h0 : q.natDegree = 0
          · exfalso
            rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hq0 hqev
            rw [Polynomial.aeval_C] at hqev
            have hc0 : q.coeff 0 ≠ 0 := fun h => hq0 (by rw [h, map_zero])
            exact hc0 ((algebraMap QbarP QbarFunP).injective (by simpa using hqev))
          · obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q (by rw [Polynomial.degree_eq_natDegree hq0]; intro h; exact h0 (Nat.cast_injective (WithBot.coe_injective h)))
            obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hr
            rw [hq₁, map_mul, Polynomial.aeval_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hqev
            rcases mul_eq_zero.mp hqev with hlin | hq₁_ev
            · exact ⟨r, sub_eq_zero.mp hlin⟩
            · have hq₁_ne : q₁ ≠ 0 := fun h => hq0 (by rw [hq₁, h, mul_zero])
              have hlt : q₁.natDegree < n := by
                have hdeg_mul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq₁_ne
                rw [← hq₁, Polynomial.natDegree_X_sub_C] at hdeg_mul
                omega
              exact ih q₁.natDegree hlt q₁ rfl hq₁_ne hq₁_ev
      exact hmem_aux p hp0 hpeval
    rcases hu_mem with ⟨c, rfl⟩
    -- Substitute `u = algebraMap c` into `toAlgClosure g'`: get a univariate polynomial in `Y`
    -- over `QbarP` vanishing at the transcendental `v`, hence identically zero.
    let evX : MvPolynomial (Fin 2) QbarP →ₐ[QbarP] Polynomial QbarP :=
      MvPolynomial.aeval ![Polynomial.C c, Polynomial.X]
    have hev_v : Polynomial.aeval v (evX (toAlgClosure g')) = 0 := by
      have hcomp : (Polynomial.aeval v).comp evX =
          MvPolynomial.aeval ![algebraMap QbarP QbarFunP c, v] := by
        apply MvPolynomial.algHom_ext
        intro i; fin_cases i <;> simp [evX]
      rw [← AlgHom.congr_fun hcomp (toAlgClosure g')] at hon'
      exact hon'
    have hev_zero : evX (toAlgClosure g') = 0 := by
      by_contra hne
      exact hv ⟨evX (toAlgClosure g'), hne, hev_v⟩
    -- Hence `(X - C c) ∣ toAlgClosure g'` in `MvPolynomial (Fin 2) QbarP`.
    have hdvd : (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C c) ∣ toAlgClosure g' := by
      have hroot : Polynomial.eval (Polynomial.C c) (bivEquivXP (toAlgClosure g')) = 0 := by
        have hcomp : (Polynomial.evalRingHom (Polynomial.C c)).comp bivEquivXP.toRingHom =
            evX.toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp [bivEquivXP_C, evX]
          · intro i; fin_cases i
            · simp [bivEquivXP_X0, evX]
            · simp [bivEquivXP_X1, evX]
        have h := RingHom.congr_fun hcomp (toAlgClosure g')
        exact h.trans hev_zero
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
      refine ⟨bivEquivXP.symm q, ?_⟩
      apply bivEquivXP.injective
      rw [map_mul, map_sub, bivEquivXP_X0, bivEquivXP_C, AlgEquiv.apply_symm_apply]
      exact hq
    -- Since `toAlgClosure g'` is irreducible and `X 0 - C c` is not a unit, `toAlgClosure g'`
    -- is associated to `X 0 - C c`, forcing `degreeOf 1 (toAlgClosure g') = 0`, contradicting `hdegY'`.
    rcases hdvd with ⟨q, hq⟩
    have hlin_nu : ¬ IsUnit (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C c) := by
      intro hu
      have hdeg0 : (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C c).totalDegree = 0 := by
        rcases hu.exists_right_inv with ⟨b, hb⟩
        have h1 : (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C c : MvPolynomial (Fin 2) QbarP) ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hb; exact zero_ne_one hb
        have h2 : b ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hb; exact zero_ne_one hb
        -- Evaluate at `![c, 0]` gives `0 * b(c, 0) = 1`, contradiction.
        have hev := congrArg (MvPolynomial.eval ![c, 0]) hb
        simp at hev
      have hev := congrArg (MvPolynomial.eval ![c, 0]) (hu.exists_right_inv.choose_spec)
      simp at hev
    rcases hg'.isUnit_or_isUnit hq with hu | hq_u
    · exact hlin_nu hu
    · -- `q` is a unit in `MvPolynomial (Fin 2) QbarP`, hence a nonzero constant `C a`.
      have hq_deg1 : q.degreeOf 1 = 0 := by
        by_contra hne
        have hpos : 0 < q.degreeOf 1 := Nat.pos_of_ne_zero hne
        -- A unit in `MvPolynomial (Fin 2) QbarP` has `totalDegree = 0`.
        rcases hq_u.exists_right_inv with ⟨b, hb⟩
        have hq0 : q ≠ 0 := fun h => by rw [h, zero_mul] at hb; exact zero_ne_one hb
        have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hb; exact zero_ne_one hb
        have h1 : (q * b).degreeOf 1 = 0 := by rw [hb]; simp
        -- In the univariate presentation, the degree in the second variable is additive on
        -- nonzero products.
        have hY : (bivEquivYP (q * b)).natDegree = 0 := by rw [hb, map_one]; simp
        rw [map_mul, Polynomial.natDegree_mul
          ((map_ne_zero_iff _ bivEquivYP.injective).mpr hq0)
          ((map_ne_zero_iff _ bivEquivYP.injective).mpr hb0)] at hY
        have hqY : (bivEquivYP q).natDegree = q.degreeOf 1 := by
          rw [natDegree_bivEquivYP]
        omega
      have hlin_deg1 : (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C c : MvPolynomial (Fin 2) QbarP).degreeOf 1 = 0 := by
        have h1 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) QbarP).degreeOf 1 = 0 := by
          simp [MvPolynomial.degreeOf_X]
        have h2 : (MvPolynomial.C c : MvPolynomial (Fin 2) QbarP).degreeOf 1 = 0 := by simp
        have hle := MvPolynomial.degreeOf_sub_le (1 : Fin 2) (MvPolynomial.X 0) (MvPolynomial.C c)
        omega
      have htot : (toAlgClosure g').degreeOf 1 = 0 := by
        have hle := MvPolynomial.degreeOf_mul_le (1 : Fin 2)
          (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C c) q
        rw [← hq, hlin_deg1, hq_deg1] at hle
        omega
      rw [degreeOf_toAlgClosure] at htot
      omega
  rcases htrans with hx | hy
  · refine ⟨hx, ?_⟩
    -- Swap `X ↔ Y` and apply `hnot_alg_first`.
    let g' := swapIntBivP g
    have hto : toAlgClosure g' = swapEquivQbarP (toAlgClosure g) := by
      unfold toAlgClosure g' swapIntBivP swapEquivQbarP
      rw [MvPolynomial.renameEquiv_apply]
      exact MvPolynomial.map_rename (Int.castRingHom QbarP) (Equiv.swap (0 : Fin 2) 1) g
    have hg' : IsAbsIrreducible g' := by
      unfold IsAbsIrreducible; rw [hto]
      exact (MulEquiv.irreducible_iff swapEquivQbarP.toMulEquiv).mpr hg
    have hdegY' : 1 ≤ g'.degreeOf 1 := by
      rw [← degreeOf_toAlgClosure, hto, degreeOf_swapEquivQbarP_one, degreeOf_toAlgClosure]
      exact hdegX
    have hon' : MvPolynomial.aeval ![y, x] (toAlgClosure g') = 0 := by
      rw [hto]
      have hcomp : (MvPolynomial.aeval ![y, x]).comp swapEquivQbarP.toAlgHom =
          MvPolynomial.aeval ![x, y] := by
        apply MvPolynomial.algHom_ext
        intro i; fin_cases i <;> simp [swapEquivQbarP]
      exact (AlgHom.congr_fun hcomp (toAlgClosure g)).trans hon
    exact hnot_alg_first hg' hdegY' hx hon'
  · exact ⟨hnot_alg_first hg hdegY hy hon, hy⟩

/-! ### 2. Coprime Polynomial Representation and Degree Bound via Linear Independence -/

/-- Any rational function `u : RatFunc ℚ̄` admits a coprime polynomial representation
`u = algebraMap p / algebraMap q` with `q ≠ 0` and `IsCoprime p q`. -/
theorem exists_coprime_rep_ratFunc (u : QbarFunP) :
    ∃ p q : Polynomial QbarP,
      q ≠ 0 ∧ IsCoprime p q ∧
      u = algebraMap (Polynomial QbarP) QbarFunP p / algebraMap (Polynomial QbarP) QbarFunP q := by
  classical
  obtain ⟨p₀, q₀, hq₀_ne, hu⟩ := IsFractionRing.div_surjective (A := Polynomial QbarP) u
  have hq₀ : q₀ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq₀_ne
  set g := EuclideanDomain.gcd p₀ q₀ with hg_def
  have hg_ne : g ≠ 0 := fun h0 => hq₀ (by
    have hd : g ∣ q₀ := EuclideanDomain.gcd_dvd_right p₀ q₀
    rw [h0, zero_dvd_iff] at hd; exact hd)
  obtain ⟨p, hp⟩ : g ∣ p₀ := EuclideanDomain.gcd_dvd_left p₀ q₀
  obtain ⟨q, hq⟩ : g ∣ q₀ := EuclideanDomain.gcd_dvd_right p₀ q₀
  have hq_ne : q ≠ 0 := fun h0 => hq₀ (by rw [hq, h0, mul_zero])
  have hcop : IsCoprime p q := by
    -- Write `g = a * p₀ + b * q₀ = g * (a * p + b * q)` via Bezout's identity.
    refine ⟨EuclideanDomain.gcdA p₀ q₀, EuclideanDomain.gcdB p₀ q₀, ?_⟩
    have hbez : g = p₀ * EuclideanDomain.gcdA p₀ q₀ + q₀ * EuclideanDomain.gcdB p₀ q₀ :=
      EuclideanDomain.gcd_eq_gcd_ab p₀ q₀
    have hbez' : g * 1 = g * (EuclideanDomain.gcdA p₀ q₀ * p + EuclideanDomain.gcdB p₀ q₀ * q) := by
      calc g * 1 = g := mul_one g
        _ = p₀ * EuclideanDomain.gcdA p₀ q₀ + q₀ * EuclideanDomain.gcdB p₀ q₀ := hbez
        _ = (g * p) * EuclideanDomain.gcdA p₀ q₀ + (g * q) * EuclideanDomain.gcdB p₀ q₀ := by rw [← hp, ← hq]
        _ = g * (EuclideanDomain.gcdA p₀ q₀ * p + EuclideanDomain.gcdB p₀ q₀ * q) := by ring
    exact (mul_left_cancel₀ hg_ne hbez').symm
  refine ⟨p, q, hq_ne, hcop, ?_⟩
  rw [← hu, hp, hq, map_mul, map_mul]
  have hg_rf : algebraMap (Polynomial QbarP) QbarFunP g ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarP)).mpr hg_ne
  rw [mul_div_mul_left _ _ hg_rf]

/-- **Lower Bound on Field Extension Degree**:
If `u = p / q ∈ RatFunc ℚ̄` with `q ≠ 0`, `IsCoprime p q`, and `Transcendental ℚ̄ u`, then
`{1, X, ..., X^(M-1)}` (where `M = max p.natDegree q.natDegree`) is linearly independent over
the intermediate field `ℚ̄(u)`. Consequently `max p.natDegree q.natDegree ≤ finrank ℚ̄(u) (RatFunc ℚ̄)`. -/
theorem max_natDegree_le_finrank_of_isCoprime
    {p q : Polynomial QbarP} (hq_ne : q ≠ 0) (hcop : IsCoprime p q)
    (htrans : Transcendental QbarP
      (algebraMap (Polynomial QbarP) QbarFunP p / algebraMap (Polynomial QbarP) QbarFunP q))
    [Module.Finite
      (IntermediateField.adjoin QbarP
        ({algebraMap (Polynomial QbarP) QbarFunP p / algebraMap (Polynomial QbarP) QbarFunP q} :
          Set QbarFunP)) QbarFunP] :
    let u := algebraMap (Polynomial QbarP) QbarFunP p / algebraMap (Polynomial QbarP) QbarFunP q
    max p.natDegree q.natDegree ≤
      Module.finrank (IntermediateField.adjoin QbarP ({u} : Set QbarFunP)) QbarFunP := by
  classical
  intro u
  set M : ℕ := max p.natDegree q.natDegree
  set Ku := IntermediateField.adjoin QbarP ({u} : Set QbarFunP)
  have hli : LinearIndependent Ku (fun j : Fin M => rfX ^ j.1) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    by_contra hne_f
    -- Clear denominators of each `f j ∈ Ku = QbarP(u)`: write `f j = a j (u) / b j (u)`.
    have hrep : ∀ j : Fin M, ∃ a b : Polynomial QbarP, b ≠ 0 ∧
        (f j : QbarFunP) = Polynomial.aeval u a / Polynomial.aeval u b := by
      intro j
      obtain ⟨a, b, hb, hab⟩ := adjoin_singleton_eq_div_local htrans (f j)
      exact ⟨a, b, hb, hab⟩
    choose a b hb_ne hab using hrep
    let B : Polynomial QbarP := ∏ j : Fin M, b j
    have hB_ne : B ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hb_ne j)
    let A : Fin M → Polynomial QbarP := fun j => a j * ∏ i ∈ Finset.univ.erase j, b i
    have hB_ev_ne : Polynomial.aeval u B ≠ 0 := fun h0 => htrans ⟨B, hB_ne, h0⟩
    have hA_eq : ∀ j : Fin M, Polynomial.aeval u (A j) = Polynomial.aeval u B * (f j : QbarFunP) := by
      intro j
      have hb_ev_ne : Polynomial.aeval u (b j) ≠ 0 := fun h0 => htrans ⟨b j, hb_ne j, h0⟩
      have hB_split : B = b j * ∏ i ∈ Finset.univ.erase j, b i :=
        (Finset.mul_prod_erase Finset.univ b (Finset.mem_univ j)).symm
      rw [hab j, hB_split]
      simp only [A, map_mul]
      field_simp [hb_ev_ne]
    -- `∑ j, A j (u) * X^j = B(u) * ∑ j, f j * X^j = 0`.
    have hsum_A : ∑ j : Fin M, Polynomial.aeval u (A j) * rfX ^ j.1 = 0 := by
      have hf_val : ∑ j : Fin M, (f j : QbarFunP) * rfX ^ j.1 = 0 := by
        simpa [Algebra.smul_def] using hf
      calc ∑ j : Fin M, Polynomial.aeval u (A j) * rfX ^ j.1
          = ∑ j : Fin M, Polynomial.aeval u B * ((f j : QbarFunP) * rfX ^ j.1) := by
            apply Finset.sum_congr rfl; intro j _; rw [hA_eq j, mul_assoc]
        _ = Polynomial.aeval u B * ∑ j : Fin M, (f j : QbarFunP) * rfX ^ j.1 :=
            (Finset.mul_sum _ _ _).symm
        _ = 0 := by rw [hf_val, mul_zero]
    -- Not all `A j` are zero (since some `f j ≠ 0`).
    have hA_ne : ∃ j : Fin M, A j ≠ 0 := by
      have ⟨j, hj⟩ : ∃ j : Fin M, f j ≠ 0 := by
        by_contra hall; push Not at hall; exact hne_f hall
      refine ⟨j, fun h0 => hj ?_⟩
      have hmul := hA_eq j
      rw [h0, map_zero] at hmul
      have hf0 : (f j : QbarFunP) = 0 := (mul_eq_zero.mp hmul.symm).resolve_left hB_ev_ne
      exact Subtype.ext hf0
    -- Collect coefficients by powers of `u`: let `N = sup_j (A j).natDegree`,
    -- `c i (T) = ∑ j, C ((A j).coeff i) * T^j ∈ QbarP[T]`.
    let N : ℕ := Finset.univ.sup (fun j : Fin M => (A j).natDegree)
    let c : ℕ → Polynomial QbarP := fun i =>
      ∑ j : Fin M, Polynomial.C ((A j).coeff i) * Polynomial.X ^ j.1
    have hc_deg : ∀ i, (c i).natDegree < M := by
      intro i
      have hM_pos : 0 < M := by
        rcases hA_ne with ⟨j, _⟩; exact Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
      -- `c i` is a sum of terms `C _ * X^j` with `j < M`.
      have hle : (c i).natDegree ≤ M - 1 := by
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro j _
        calc (Polynomial.C ((A j).coeff i) * Polynomial.X ^ j.1).natDegree
            ≤ (Polynomial.C ((A j).coeff i)).natDegree + (Polynomial.X ^ j.1 : Polynomial QbarP).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + j.1 := by simp
          _ ≤ M - 1 := by omega
      omega
    have hc_ne_exists : ∃ i ≤ N, c i ≠ 0 := by
      rcases hA_ne with ⟨j₀, hj₀⟩
      refine ⟨(A j₀).natDegree, Finset.le_sup (f := fun j : Fin M => (A j).natDegree) (Finset.mem_univ j₀), ?_⟩
      intro h0
      have hcoeff := congrArg (fun P : Polynomial QbarP => P.coeff j₀.1) h0
      simp only [c, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_zero] at hcoeff
      rw [Finset.sum_eq_single j₀] at hcoeff
      · simp only [↓reduceIte, mul_one] at hcoeff
        exact Polynomial.leadingCoeff_ne_zero.mpr hj₀ hcoeff
      · intro j _ hne
        have hne' : j₀.1 ≠ j.1 := fun h => hne (Fin.ext h.symm)
        simp [hne']
      · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
    -- Let `k_min` be the smallest index `≤ N` with `c k_min ≠ 0`, and `k_max` the largest.
    let S_nz : Finset ℕ := (Finset.range (N + 1)).filter (fun i => c i ≠ 0)
    have hS_ne : S_nz.Nonempty := by
      rcases hc_ne_exists with ⟨i, hiN, hci⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hiN), hci⟩⟩
    let k_min : ℕ := S_nz.min' hS_ne
    let k_max : ℕ := S_nz.max' hS_ne
    have hk_min_mem : k_min ∈ S_nz := Finset.min'_mem S_nz hS_ne
    have hk_max_mem : k_max ∈ S_nz := Finset.max'_mem S_nz hS_ne
    have hk_min_ne : c k_min ≠ 0 := (Finset.mem_filter.mp hk_min_mem).2
    have hk_max_ne : c k_max ≠ 0 := (Finset.mem_filter.mp hk_max_mem).2
    have hk_le : k_min ≤ k_max := Finset.min'_le S_nz k_max hk_max_mem
    -- Express `∑ i ∈ range (N + 1), algebraMap (c i) * u^i = 0` in `QbarFunP`.
    have hsum_c : ∑ i ∈ Finset.range (N + 1),
        algebraMap (Polynomial QbarP) QbarFunP (c i) * u ^ i = 0 := by
      have hswap : ∑ i ∈ Finset.range (N + 1),
          algebraMap (Polynomial QbarP) QbarFunP (c i) * u ^ i =
          ∑ j : Fin M, Polynomial.aeval u (A j) * rfX ^ j.1 := by
        have h1 : ∀ i, algebraMap (Polynomial QbarP) QbarFunP (c i) * u ^ i =
            ∑ j : Fin M, (algebraMap QbarP QbarFunP ((A j).coeff i) * u ^ i) *
              rfX ^ j.1 := by
          intro i
          simp only [c, map_sum, map_mul, map_pow, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          have hC : algebraMap (Polynomial QbarP) QbarFunP (Polynomial.C ((A j).coeff i)) =
              algebraMap QbarP QbarFunP ((A j).coeff i) :=
            (IsScalarTower.algebraMap_apply QbarP (Polynomial QbarP) QbarFunP _).symm
          have hX : algebraMap (Polynomial QbarP) QbarFunP Polynomial.X = rfX := rfl
          rw [hC, hX]; ring
        simp_rw [h1]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.sum_mul]
        congr 1
        have hdeg_j : (A j).natDegree < N + 1 :=
          Nat.lt_succ_of_le (Finset.le_sup (f := fun j : Fin M => (A j).natDegree) (Finset.mem_univ j))
        rw [Polynomial.aeval_eq_sum_range' hdeg_j]
        apply Finset.sum_congr rfl
        intro i _
        rw [Algebra.smul_def]
      rw [hswap, hsum_A]
    -- Restrict the sum to `i ∈ [k_min, k_max]` (outside `S_nz`, `c i = 0`).
    have hp_ne : p ≠ 0 := by
      intro hp0
      have hu0 : u = 0 := by simp [u, hp0]
      exact htrans ⟨Polynomial.X, Polynomial.X_ne_zero, by change Polynomial.aeval u Polynomial.X = 0; rw [Polynomial.aeval_X, hu0]⟩
    have hp_rf_ne : algebraMap (Polynomial QbarP) QbarFunP p ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarP)).mpr hp_ne
    have hq_rf_ne : algebraMap (Polynomial QbarP) QbarFunP q ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarP)).mpr hq_ne
    let d_span : ℕ := k_max - k_min
    -- Clear denominators: `∑ r ∈ range (d_span + 1), c (k_min + r) * p^r * q^(d_span - r) = 0` in `QbarP[T]`.
    have hpoly_eq : ∑ r ∈ Finset.range (d_span + 1),
        c (k_min + r) * p ^ r * q ^ (d_span - r) = 0 := by
      apply RatFunc.algebraMap_injective QbarP
      rw [map_zero, map_sum]
      have hfactor :
          (algebraMap (Polynomial QbarP) QbarFunP p) ^ k_min *
            (∑ r ∈ Finset.range (d_span + 1),
              algebraMap (Polynomial QbarP) QbarFunP (c (k_min + r) * p ^ r * q ^ (d_span - r))) =
          (algebraMap (Polynomial QbarP) QbarFunP q) ^ k_max *
            (∑ i ∈ Finset.range (N + 1), algebraMap (Polynomial QbarP) QbarFunP (c i) * u ^ i) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        have hsub : ∀ i ∈ Finset.range (N + 1),
            c i ≠ 0 → k_min ≤ i ∧ i ≤ k_max := by
          intro i hi hci
          have hmem : i ∈ S_nz := Finset.mem_filter.mpr ⟨hi, hci⟩
          exact ⟨Finset.min'_le S_nz i hmem, Finset.le_max' S_nz i hmem⟩
        -- Rewrite RHS sum to `i ∈ Icc k_min k_max`, then reindex `i = k_min + r`.
        have hrhs :
            ∑ i ∈ Finset.range (N + 1),
              algebraMap (Polynomial QbarP) QbarFunP q ^ k_max *
                (algebraMap (Polynomial QbarP) QbarFunP (c i) * u ^ i) =
            ∑ i ∈ Finset.Icc k_min k_max,
              algebraMap (Polynomial QbarP) QbarFunP q ^ k_max *
                (algebraMap (Polynomial QbarP) QbarFunP (c i) * u ^ i) := by
          symm
          apply Finset.sum_subset
          · intro i hi
            rw [Finset.mem_Icc] at hi
            have hk_max_lt : k_max < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk_max_mem).1
            exact Finset.mem_range.mpr (by omega)
          · intro i hi hnot
            by_cases hci : c i = 0
            · simp [hci]
            · exfalso
              exact hnot (Finset.mem_Icc.mpr (hsub i hi hci))
        rw [hrhs]
        apply Finset.sum_bij (fun r _ => k_min + r)
        · intro r hr
          rw [Finset.mem_range] at hr
          rw [Finset.mem_Icc]; omega
        · intro r₁ _ r₂ _ h; omega
        · intro i hi
          rw [Finset.mem_Icc] at hi
          exact ⟨i - k_min, Finset.mem_range.mpr (by omega), by omega⟩
        · intro r hr
          rw [Finset.mem_range] at hr
          simp only [map_mul, map_pow, u, div_pow]
          have hk1 : k_min + r ≤ k_max := by omega
          have hq_pow : algebraMap (Polynomial QbarP) QbarFunP q ^ k_max =
              algebraMap (Polynomial QbarP) QbarFunP q ^ (k_min + r) *
                algebraMap (Polynomial QbarP) QbarFunP q ^ (d_span - r) := by
            rw [← pow_add]; congr 1; omega
          rw [hq_pow]
          have hq_r_ne : algebraMap (Polynomial QbarP) QbarFunP q ^ (k_min + r) ≠ 0 :=
            pow_ne_zero _ hq_rf_ne
          rw [pow_add]
          field_simp [hq_r_ne]
          ring
      rw [hsum_c, mul_zero] at hfactor
      exact (mul_eq_zero.mp hfactor).resolve_left (pow_ne_zero k_min hp_rf_ne)
    -- If `d_span = 0`, `c k_min = 0`, contradiction.
    by_cases hd0 : d_span = 0
    · rw [hd0] at hpoly_eq
      simp at hpoly_eq
      exact hk_min_ne hpoly_eq
    · -- `d_span ≥ 1`:
      -- (1) Modulo `q`: `q ∣ c k_max * p^d_span`, hence `q ∣ c k_max`, so `q.natDegree < M`.
      have hq_dvd_max : q ∣ c k_max := by
        have hsplit : ∑ r ∈ Finset.range (d_span + 1), c (k_min + r) * p ^ r * q ^ (d_span - r) =
            (∑ r ∈ Finset.range d_span, c (k_min + r) * p ^ r * q ^ (d_span - r)) +
              c (k_min + d_span) * p ^ d_span * q ^ (d_span - d_span) :=
          Finset.sum_range_succ _ d_span
        rw [hsplit, Nat.sub_self, pow_zero, mul_one] at hpoly_eq
        have hk_add : k_min + d_span = k_max := Nat.add_sub_of_le hk_le
        rw [hk_add] at hpoly_eq
        have hsum_dvd : q ∣ ∑ r ∈ Finset.range d_span, c (k_min + r) * p ^ r * q ^ (d_span - r) := by
          apply Finset.dvd_sum
          intro r hr
          rw [Finset.mem_range] at hr
          have hpos : 1 ≤ d_span - r := by omega
          exact dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
        have hq_dvd_prod : q ∣ c k_max * p ^ d_span := by
          have heq : c k_max * p ^ d_span =
              -(∑ r ∈ Finset.range d_span, c (k_min + r) * p ^ r * q ^ (d_span - r)) :=
            eq_neg_of_add_eq_zero_right hpoly_eq
          rw [heq]; exact dvd_neg.mpr hsum_dvd
        exact (hcop.symm.pow_right (n := d_span)).dvd_of_dvd_mul_right hq_dvd_prod
      -- (2) Modulo `p`: `p ∣ c k_min * q^d_span`, hence `p ∣ c k_min`, so `p.natDegree < M`.
      have hp_dvd_min : p ∣ c k_min := by
        have hsplit : ∑ r ∈ Finset.range (d_span + 1), c (k_min + r) * p ^ r * q ^ (d_span - r) =
            (∑ r ∈ Finset.range d_span, c (k_min + (r + 1)) * p ^ (r + 1) * q ^ (d_span - (r + 1))) +
              c (k_min + 0) * p ^ 0 * q ^ (d_span - 0) :=
          Finset.sum_range_succ' (fun r => c (k_min + r) * p ^ r * q ^ (d_span - r)) d_span
        rw [hsplit, add_zero, pow_zero, mul_one, Nat.sub_zero] at hpoly_eq
        have hsum_dvd : p ∣ ∑ r ∈ Finset.range d_span,
            c (k_min + (r + 1)) * p ^ (r + 1) * q ^ (d_span - (r + 1)) := by
          apply Finset.dvd_sum
          intro r _
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p (Nat.succ_ne_zero r)) _) _
        have hp_dvd_prod : p ∣ c k_min * q ^ d_span := by
          have heq : c k_min * q ^ d_span =
              -(∑ r ∈ Finset.range d_span,
                c (k_min + (r + 1)) * p ^ (r + 1) * q ^ (d_span - (r + 1))) :=
            eq_neg_of_add_eq_zero_right hpoly_eq
          rw [heq]; exact dvd_neg.mpr hsum_dvd
        exact (hcop.pow_right (n := d_span)).dvd_of_dvd_mul_right hp_dvd_prod
      have hq_lt : q.natDegree < M :=
        lt_of_le_of_lt (Polynomial.natDegree_le_of_dvd hq_dvd_max hk_max_ne) (hc_deg k_max)
      have hp_lt : p.natDegree < M :=
        lt_of_le_of_lt (Polynomial.natDegree_le_of_dvd hp_dvd_min hk_min_ne) (hc_deg k_min)
      have : max p.natDegree q.natDegree < M := max_lt hp_lt hq_lt
      omega
  simpa using hli.fintype_card_le_finrank

/-- **Upper Bound on Field Extension Degree**:
If `g(x, y) = 0` with `1 ≤ g.degreeOf 1`, `Transcendental ℚ̄ x`, and `adjoin ℚ̄ {x, y} = ⊤`,
then `Module.finrank ℚ̄(x) (RatFunc ℚ̄) ≤ g.degreeOf 1`. -/
theorem finrank_le_degreeOf_one_of_adjoin_eq_top
    {g : IntBivPoly} (hdegY : 1 ≤ g.degreeOf 1)
    {x y : QbarFunP} (hx : Transcendental QbarP x)
    (hadj : IntermediateField.adjoin QbarP ({x, y} : Set QbarFunP) = ⊤)
    (hon : MvPolynomial.aeval ![x, y] (toAlgClosure g) = 0) :
    Module.Finite (IntermediateField.adjoin QbarP ({x} : Set QbarFunP)) QbarFunP ∧
    Module.finrank (IntermediateField.adjoin QbarP ({x} : Set QbarFunP)) QbarFunP ≤
      g.degreeOf 1 := by
  set Kx := IntermediateField.adjoin QbarP ({x} : Set QbarFunP)
  -- Define `P_Y ∈ Kx[Y]` by evaluating the `X`-variable of `toAlgClosure g` at `⟨x, _⟩ ∈ Kx`.
  let x_Kx : Kx := ⟨x, IntermediateField.subset_adjoin QbarP {x} (Set.mem_singleton x)⟩
  let P_Y : Polynomial Kx :=
    MvPolynomial.aeval ![Polynomial.C x_Kx, Polynomial.X] (toAlgClosure g)
  have hP_deg : P_Y.natDegree ≤ g.degreeOf 1 := by
    have hsum : P_Y = ∑ e ∈ (toAlgClosure g).support,
        Polynomial.C (algebraMap QbarP Kx ((toAlgClosure g).coeff e) * x_Kx ^ e 0) *
          Polynomial.X ^ e 1 := by
      unfold P_Y
      conv_lhs => rw [MvPolynomial.as_sum (toAlgClosure g)]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [IsScalarTower.algebraMap_apply QbarP Kx (Polynomial Kx), Polynomial.algebraMap_eq,
        ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]
    rw [hsum]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro e he
    have he1 : e 1 ≤ (toAlgClosure g).degreeOf 1 := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 1) he
    rw [degreeOf_toAlgClosure] at he1
    calc (Polynomial.C (algebraMap QbarP Kx ((toAlgClosure g).coeff e) * x_Kx ^ e 0) *
            Polynomial.X ^ e 1).natDegree
        ≤ (Polynomial.C _).natDegree + (Polynomial.X ^ e 1 : Polynomial Kx).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + e 1 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
      _ ≤ g.degreeOf 1 := by omega
  have hP_ne : P_Y ≠ 0 := by
    -- The `g.degreeOf 1`-th coefficient of `P_Y` is a nonzero polynomial in `x` over `QbarP`.
    intro h0
    have hcoeff0 := congrArg (fun P : Polynomial Kx => (P.coeff (g.degreeOf 1) : QbarFunP)) h0
    simp only [Polynomial.coeff_zero, ZeroMemClass.coe_zero] at hcoeff0
    -- Compute `(P_Y.coeff (g.degreeOf 1) : QbarFunP) = Polynomial.aeval x ((bivEquivYP (toAlgClosure g)).leadingCoeff)`.
    let gY : Polynomial (Polynomial QbarP) := bivEquivYP (toAlgClosure g)
    have hgY_deg : gY.natDegree = g.degreeOf 1 := by
      rw [natDegree_bivEquivYP, degreeOf_toAlgClosure]
    have hgY_ne : gY ≠ 0 := by
      intro hg0
      have hdeg0 : gY.natDegree = 0 := by rw [hg0]; simp
      omega
    have hlc_ne : gY.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hgY_ne
    have hcoeff_eq : (P_Y.coeff (g.degreeOf 1) : QbarFunP) = Polynomial.aeval x gY.leadingCoeff := by
      -- Map `P_Y` to `Polynomial QbarFunP` via `algebraMap Kx QbarFunP`.
      have hmap : P_Y.map (algebraMap Kx QbarFunP) =
          gY.map (Polynomial.aeval x).toRingHom := by
        have hcomp1 : (Polynomial.mapRingHom (algebraMap Kx QbarFunP)).comp
            (MvPolynomial.aeval ![Polynomial.C x_Kx, Polynomial.X] :
              MvPolynomial (Fin 2) QbarP →ₐ[QbarP] Polynomial Kx).toRingHom =
            (MvPolynomial.aeval ![Polynomial.C x, Polynomial.X] :
              MvPolynomial (Fin 2) QbarP →ₐ[QbarP] Polynomial QbarFunP).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp
          · intro i; fin_cases i <;> simp [x_Kx]
        have hcomp2 : (Polynomial.mapRingHom (Polynomial.aeval x).toRingHom).comp
            bivEquivYP.toRingHom =
            (MvPolynomial.aeval ![Polynomial.C x, Polynomial.X] :
              MvPolynomial (Fin 2) QbarP →ₐ[QbarP] Polynomial QbarFunP).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp [bivEquivYP_C]
          · intro i; fin_cases i
            · simp [bivEquivYP_X0]
            · simp [bivEquivYP_X1]
        have h1 := RingHom.congr_fun hcomp1 (toAlgClosure g)
        have h2 := RingHom.congr_fun hcomp2 (toAlgClosure g)
        exact h1.trans h2.symm
      have hc := congrArg (fun P : Polynomial QbarFunP => P.coeff (g.degreeOf 1)) hmap
      simp only [Polynomial.coeff_map] at hc
      change (P_Y.coeff (g.degreeOf 1) : QbarFunP) = _ at hc
      rw [hc, ← hgY_deg]
      rfl
    rw [hcoeff_eq] at hcoeff0
    exact hx ⟨gY.leadingCoeff, hlc_ne, hcoeff0⟩
  have hP_root : Polynomial.aeval y P_Y = 0 := by
    have hcomp : (Polynomial.aeval y).toRingHom.comp
        (MvPolynomial.aeval ![Polynomial.C x_Kx, Polynomial.X] :
          MvPolynomial (Fin 2) QbarP →ₐ[QbarP] Polynomial Kx).toRingHom =
        (MvPolynomial.aeval ![x, y] :
          MvPolynomial (Fin 2) QbarP →ₐ[QbarP] QbarFunP).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp
      · intro i; fin_cases i <;> simp [x_Kx]
    exact (RingHom.congr_fun hcomp (toAlgClosure g)).trans hon
  -- `y` is integral over `Kx`, and `Kx(y) = ⊤` in `QbarFunP`, so `finrank Kx QbarFunP = (minpoly Kx y).natDegree ≤ P_Y.natDegree`.
  have hy_int : IsIntegral Kx y := isAlgebraic_iff_isIntegral.mp ⟨P_Y, hP_ne, hP_root⟩
  have hmin_le : (minpoly Kx y).natDegree ≤ g.degreeOf 1 :=
    le_trans (Polynomial.natDegree_le_of_dvd (minpoly.dvd Kx y hP_root) hP_ne) hP_deg
  have htop : IntermediateField.adjoin Kx ({y} : Set QbarFunP) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin QbarP ({x, y} : Set QbarFunP) := by
      rw [hadj]; trivial
    have hsub : IntermediateField.adjoin QbarP ({x, y} : Set QbarFunP) ≤
        (IntermediateField.adjoin Kx ({y} : Set QbarFunP)).restrictScalars QbarP := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      change w ∈ IntermediateField.adjoin Kx ({y} : Set QbarFunP)
      rcases hw with hwx | hwy
      · rw [hwx]; exact IntermediateField.algebraMap_mem _ x_Kx
      · rw [hwy]; exact IntermediateField.subset_adjoin Kx ({y} : Set QbarFunP) (Set.mem_singleton y)
    exact hsub hz
  have hfd_adj : Module.Finite Kx (IntermediateField.adjoin Kx ({y} : Set QbarFunP)) :=
    IntermediateField.adjoin.finiteDimensional hy_int
  have htop_sub : (IntermediateField.adjoin Kx ({y} : Set QbarFunP)).toSubalgebra.toSubmodule = ⊤ := by
    rw [htop]; rfl
  have htop_equiv : (IntermediateField.adjoin Kx ({y} : Set QbarFunP)) ≃ₗ[Kx] QbarFunP :=
    (LinearEquiv.ofEq _ _ htop_sub).trans Submodule.topEquiv
  have hfd : Module.Finite Kx QbarFunP := Module.Finite.equiv htop_equiv
  have hfin := IntermediateField.adjoin.finrank hy_int
  have heq_rank : Module.finrank Kx QbarFunP =
      Module.finrank Kx (IntermediateField.adjoin Kx ({y} : Set QbarFunP)) :=
    (LinearEquiv.finrank_eq htop_equiv).symm
  refine ⟨hfd, ?_⟩
  rw [heq_rank, hfin]
  exact hmin_le

/-- **Coprime Polynomial Parametrization of Degree `≤ 2 * d`**:
Every nonhyperbolic absolutely irreducible curve `g` (`1 ≤ deg_X g`, `1 ≤ deg_Y g`, `d = g.totalDegree`)
admits coprime polynomials `A, B, C ∈ ℚ̄[t]` with `1 ≤ max(deg A, deg B, deg C) ≤ 2 * d`,
`C ≠ 0`, no common root in `ℚ̄`, `adjoin ℚ̄ {A/C, B/C} = ⊤`, and `g(A/C, B/C) = 0`. -/
theorem nonhyperbolic_exists_coprime_poly_param
    {g : IntBivPoly} (hg : IsAbsIrreducible g)
    (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hnh : IsNonhyperbolic g) :
    ∃ (A B C : Polynomial QbarP),
      1 ≤ max A.natDegree (max B.natDegree C.natDegree) ∧
      max A.natDegree (max B.natDegree C.natDegree) ≤ 2 * g.totalDegree ∧
      C ≠ 0 ∧
      (∀ t : QbarP, ¬(A.eval t = 0 ∧ B.eval t = 0 ∧ C.eval t = 0)) ∧
      Transcendental QbarP
        (algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C) ∧
      Transcendental QbarP
        (algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C) ∧
      IntermediateField.adjoin QbarP
        ({algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C,
          algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C} :
          Set QbarFunP) = ⊤ ∧
      MvPolynomial.aeval
        ![algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C,
          algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C]
        (toAlgClosure g) = 0 := by
  classical
  obtain ⟨r, x, y, _, htrans, hadj, hon, _⟩ := nonhyperbolic_exists_ratFunc_param hdegX hdegY hnh
  obtain ⟨hx_tr, hy_tr⟩ := transcendental_both_of_isAbsIrreducible hg hdegX hdegY htrans hon
  obtain ⟨p₁, q₁, hq₁_ne, hcop₁, hx_eq⟩ := exists_coprime_rep_ratFunc x
  obtain ⟨p₂, q₂, hq₂_ne, hcop₂, hy_eq⟩ := exists_coprime_rep_ratFunc y
  have hdeg1 : max p₁.natDegree q₁.natDegree ≤ g.totalDegree := by
    obtain ⟨hfd, h2⟩ := finrank_le_degreeOf_one_of_adjoin_eq_top hdegY hx_tr hadj hon
    have : Module.Finite
        (IntermediateField.adjoin QbarP
          ({algebraMap (Polynomial QbarP) QbarFunP p₁ / algebraMap (Polynomial QbarP) QbarFunP q₁} :
            Set QbarFunP)) QbarFunP := hx_eq ▸ hfd
    have h1 := max_natDegree_le_finrank_of_isCoprime hq₁_ne hcop₁ (hx_eq ▸ hx_tr)
    have h3 : g.degreeOf 1 ≤ g.totalDegree := MvPolynomial.degreeOf_le_totalDegree g 1
    rw [← hx_eq] at h1
    omega
  have hdeg2 : max p₂.natDegree q₂.natDegree ≤ g.totalDegree := by
    -- Symmetrically, swap `X ↔ Y` to bound `max p₂.natDegree q₂.natDegree ≤ g.degreeOf 0 ≤ g.totalDegree`.
    let g' := swapIntBivP g
    have hto : toAlgClosure g' = swapEquivQbarP (toAlgClosure g) := by
      unfold toAlgClosure g' swapIntBivP swapEquivQbarP
      rw [MvPolynomial.renameEquiv_apply]
      exact MvPolynomial.map_rename (Int.castRingHom QbarP) (Equiv.swap (0 : Fin 2) 1) g
    have hdegY' : g'.degreeOf 1 = g.degreeOf 0 := by
      rw [← degreeOf_toAlgClosure, hto, ← degreeOf_toAlgClosure]
      exact degreeOf_swapEquivQbarP_one (toAlgClosure g)
    have hon' : MvPolynomial.aeval ![y, x] (toAlgClosure g') = 0 := by
      rw [hto]
      have hcomp : (MvPolynomial.aeval ![y, x]).comp swapEquivQbarP.toAlgHom =
          MvPolynomial.aeval ![x, y] := by
        apply MvPolynomial.algHom_ext
        intro i; fin_cases i <;> simp [swapEquivQbarP]
      exact (AlgHom.congr_fun hcomp (toAlgClosure g)).trans hon
    have hadj' : IntermediateField.adjoin QbarP ({y, x} : Set QbarFunP) = ⊤ := by
      rw [Set.pair_comm]; exact hadj
    obtain ⟨hfd, h2⟩ := finrank_le_degreeOf_one_of_adjoin_eq_top (hdegY'.symm ▸ hdegX) hy_tr hadj' hon'
    have : Module.Finite
        (IntermediateField.adjoin QbarP
          ({algebraMap (Polynomial QbarP) QbarFunP p₂ / algebraMap (Polynomial QbarP) QbarFunP q₂} :
            Set QbarFunP)) QbarFunP := hy_eq ▸ hfd
    have h1 := max_natDegree_le_finrank_of_isCoprime hq₂_ne hcop₂ (hy_eq ▸ hy_tr)
    have h3 : g.degreeOf 0 ≤ g.totalDegree := MvPolynomial.degreeOf_le_totalDegree g 0
    rw [← hy_eq] at h1
    omega
  -- Common denominator `(A₀, B₀, C₀) = (p₁ * q₂, p₂ * q₁, q₁ * q₂)`, then divide out `gcd`.
  let A₀ := p₁ * q₂
  let B₀ := p₂ * q₁
  let C₀ := q₁ * q₂
  have hC₀_ne : C₀ ≠ 0 := mul_ne_zero hq₁_ne hq₂_ne
  let G := EuclideanDomain.gcd A₀ (EuclideanDomain.gcd B₀ C₀)
  have hG_ne : G ≠ 0 := fun h0 => hC₀_ne (by
    have hd1 := EuclideanDomain.gcd_dvd_right A₀ (EuclideanDomain.gcd B₀ C₀)
    have hd2 := EuclideanDomain.gcd_dvd_right B₀ C₀
    have hd : G ∣ C₀ := dvd_trans hd1 hd2
    rw [h0, zero_dvd_iff] at hd; exact hd)
  obtain ⟨A, hA⟩ := EuclideanDomain.gcd_dvd_left A₀ (EuclideanDomain.gcd B₀ C₀)
  obtain ⟨B, hB⟩ := dvd_trans (EuclideanDomain.gcd_dvd_right A₀ (EuclideanDomain.gcd B₀ C₀))
    (EuclideanDomain.gcd_dvd_left B₀ C₀)
  obtain ⟨C, hC⟩ := dvd_trans (EuclideanDomain.gcd_dvd_right A₀ (EuclideanDomain.gcd B₀ C₀))
    (EuclideanDomain.gcd_dvd_right B₀ C₀)
  have hC_ne : C ≠ 0 := fun h0 => hC₀_ne (by rw [hC, h0, mul_zero])
  have hG_rf_ne : algebraMap (Polynomial QbarP) QbarFunP G ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarP)).mpr hG_ne
  have hq₁_rf_ne : algebraMap (Polynomial QbarP) QbarFunP q₁ ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarP)).mpr hq₁_ne
  have hq₂_rf_ne : algebraMap (Polynomial QbarP) QbarFunP q₂ ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarP)).mpr hq₂_ne
  have hx_AC : algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C = x := by
    rw [← mul_div_mul_left _ _ hG_rf_ne, ← map_mul, ← map_mul, ← hA, ← hC]
    simp only [A₀, C₀, map_mul]
    rw [mul_div_mul_right _ _ hq₂_rf_ne, ← hx_eq]
  have hy_BC : algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C = y := by
    rw [← mul_div_mul_left _ _ hG_rf_ne, ← map_mul, ← map_mul, ← hB, ← hC]
    simp only [B₀, C₀, map_mul, mul_comm (algebraMap _ _ q₁)]
    rw [mul_div_mul_right _ _ hq₁_rf_ne, ← hy_eq]
  have hdeg_A : A.natDegree ≤ 2 * g.totalDegree := by
    by_cases hA0 : A = 0
    · simp [hA0]
    · have hle : A.natDegree ≤ A₀.natDegree := by
        rw [hA, Polynomial.natDegree_mul hG_ne hA0]; omega
      have hmul : A₀.natDegree ≤ p₁.natDegree + q₂.natDegree := Polynomial.natDegree_mul_le
      omega
  have hdeg_B : B.natDegree ≤ 2 * g.totalDegree := by
    by_cases hB0 : B = 0
    · simp [hB0]
    · have hle : B.natDegree ≤ B₀.natDegree := by
        rw [hB, Polynomial.natDegree_mul hG_ne hB0]; omega
      have hmul : B₀.natDegree ≤ p₂.natDegree + q₁.natDegree := Polynomial.natDegree_mul_le
      omega
  have hdeg_C : C.natDegree ≤ 2 * g.totalDegree := by
    have hle : C.natDegree ≤ C₀.natDegree := by
      rw [hC, Polynomial.natDegree_mul hG_ne hC_ne]; omega
    have hmul : C₀.natDegree ≤ q₁.natDegree + q₂.natDegree := Polynomial.natDegree_mul_le
    omega
  have hmax_pos : 1 ≤ max A.natDegree (max B.natDegree C.natDegree) := by
    by_contra h0
    have hA0 : A.natDegree = 0 := by omega
    have hC0 : C.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hA0, Polynomial.eq_C_of_natDegree_eq_zero hC0] at hx_AC
    have hx_const : x = algebraMap QbarP QbarFunP (A.coeff 0 / C.coeff 0) := by
      rw [← hx_AC, map_div₀]
      simp only [IsScalarTower.algebraMap_apply QbarP (Polynomial QbarP) QbarFunP,
        Polynomial.algebraMap_eq]
    exact hx_tr ⟨Polynomial.X - Polynomial.C (A.coeff 0 / C.coeff 0),
      Polynomial.X_sub_C_ne_zero _, by simp [hx_const]⟩
  have hbp : ∀ t : QbarP, ¬(A.eval t = 0 ∧ B.eval t = 0 ∧ C.eval t = 0) := by
    intro t ⟨hAt, hBt, hCt⟩
    have hX_A : (Polynomial.X - Polynomial.C t) ∣ A := Polynomial.dvd_iff_isRoot.mpr hAt
    have hX_B : (Polynomial.X - Polynomial.C t) ∣ B := Polynomial.dvd_iff_isRoot.mpr hBt
    have hX_C : (Polynomial.X - Polynomial.C t) ∣ C := Polynomial.dvd_iff_isRoot.mpr hCt
    have hGX_A₀ : G * (Polynomial.X - Polynomial.C t) ∣ A₀ := by
      rw [hA]; exact mul_dvd_mul_left G hX_A
    have hGX_B₀ : G * (Polynomial.X - Polynomial.C t) ∣ B₀ := by
      rw [hB]; exact mul_dvd_mul_left G hX_B
    have hGX_C₀ : G * (Polynomial.X - Polynomial.C t) ∣ C₀ := by
      rw [hC]; exact mul_dvd_mul_left G hX_C
    have hGX_dvd : G * (Polynomial.X - Polynomial.C t) ∣ G :=
      EuclideanDomain.dvd_gcd hGX_A₀ (EuclideanDomain.dvd_gcd hGX_B₀ hGX_C₀)
    have hdeg_le := Polynomial.natDegree_le_of_dvd hGX_dvd hG_ne
    rw [Polynomial.natDegree_mul hG_ne (Polynomial.X_sub_C_ne_zero t),
      Polynomial.natDegree_X_sub_C] at hdeg_le
    omega
  refine ⟨A, B, C, hmax_pos, max_le hdeg_A (max_le hdeg_B hdeg_C), hC_ne, hbp,
    hx_AC.symm ▸ hx_tr, hy_BC.symm ▸ hy_tr, ?_, ?_⟩
  · rw [hx_AC, hy_BC]; exact hadj
  · rw [hx_AC, hy_BC]; exact hon

/-! ### 3. Möbius Shift and Finite Nonsingular Point Lifting -/

/-- Degree-`m` Möbius shift `p(c + 1/s) * s^m = ∑_{j ≤ m} p_j (c s + 1)^j s^{m - j}`. -/
noncomputable def mobiusShiftPoly (p : Polynomial QbarP) (m : ℕ) (c : QbarP) : Polynomial QbarP :=
  ∑ j ∈ Finset.range (m + 1),
    Polynomial.C (p.coeff j) * (Polynomial.C c * Polynomial.X + 1) ^ j * Polynomial.X ^ (m - j)

lemma natDegree_mobiusShiftPoly_le (p : Polynomial QbarP) (m : ℕ) (c : QbarP) :
    (mobiusShiftPoly p m c).natDegree ≤ m := by
  unfold mobiusShiftPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hlin : (Polynomial.C c * Polynomial.X + 1 : Polynomial QbarP).natDegree ≤ 1 := by
    have h1 : (Polynomial.C c * Polynomial.X : Polynomial QbarP).natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_C_mul_le c Polynomial.X) (by simp)
    have h2 := Polynomial.natDegree_add_le (Polynomial.C c * Polynomial.X) (1 : Polynomial QbarP)
    simp only [Polynomial.natDegree_one] at h2
    omega
  calc (Polynomial.C (p.coeff j) * (Polynomial.C c * Polynomial.X + 1) ^ j * Polynomial.X ^ (m - j)).natDegree
      ≤ (Polynomial.C (p.coeff j) * (Polynomial.C c * Polynomial.X + 1) ^ j).natDegree +
          (Polynomial.X ^ (m - j) : Polynomial QbarP).natDegree := Polynomial.natDegree_mul_le
    _ ≤ (Polynomial.C (p.coeff j)).natDegree + ((Polynomial.C c * Polynomial.X + 1) ^ j).natDegree + (m - j) := by
        have hmul : (Polynomial.C (p.coeff j) * (Polynomial.C c * Polynomial.X + 1) ^ j).natDegree ≤
            (Polynomial.C (p.coeff j)).natDegree + ((Polynomial.C c * Polynomial.X + 1) ^ j).natDegree :=
          Polynomial.natDegree_mul_le
        rw [Polynomial.natDegree_X_pow]
        omega
    _ ≤ 0 + j * (Polynomial.C c * Polynomial.X + 1 : Polynomial QbarP).natDegree + (m - j) := by
        have hpow : ((Polynomial.C c * Polynomial.X + 1 : Polynomial QbarP) ^ j).natDegree ≤
            j * (Polynomial.C c * Polynomial.X + 1 : Polynomial QbarP).natDegree :=
          Polynomial.natDegree_pow_le
        have hC : (Polynomial.C (p.coeff j)).natDegree = 0 := Polynomial.natDegree_C _
        omega
    _ ≤ j * 1 + (m - j) := by
        have := Nat.mul_le_mul_left j hlin; omega
    _ = m := by omega

lemma coeff_m_mobiusShiftPoly {p : Polynomial QbarP} {m : ℕ} (hp : p.natDegree ≤ m) (c : QbarP) :
    (mobiusShiftPoly p m c).coeff m = p.eval c := by
  unfold mobiusShiftPoly
  rw [Polynomial.finsetSum_coeff, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
  have hge : m - j ≤ m := Nat.sub_le m j
  rw [ite_eq_left_iff.mpr (fun h => absurd hge h)]
  have hsub : m - (m - j) = j := Nat.sub_sub_self hjm
  rw [hsub]
  -- `((C c * X + 1) ^ j).coeff j = c ^ j`.
  have hpow : ∀ n : ℕ, ((Polynomial.C c * Polynomial.X + 1 : Polynomial QbarP) ^ n).coeff n = c ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_add, mul_one, Polynomial.coeff_add, ← mul_assoc,
        Polynomial.coeff_mul_X, mul_comm _ (Polynomial.C c), Polynomial.coeff_C_mul, ih]
      have hdeg_le : ((Polynomial.C c * Polynomial.X + 1 : Polynomial QbarP) ^ n).natDegree ≤ n := by
        have hlin : (Polynomial.C c * Polynomial.X + 1 : Polynomial QbarP).natDegree ≤ 1 := by
          have h1 : (Polynomial.C c * Polynomial.X : Polynomial QbarP).natDegree ≤ 1 :=
            le_trans (Polynomial.natDegree_C_mul_le c Polynomial.X) (by simp)
          have h2 := Polynomial.natDegree_add_le (Polynomial.C c * Polynomial.X) (1 : Polynomial QbarP)
          simp only [Polynomial.natDegree_one] at h2
          omega
        calc ((Polynomial.C c * Polynomial.X + 1) ^ n).natDegree
            ≤ n * (Polynomial.C c * Polynomial.X + 1).natDegree := Polynomial.natDegree_pow_le
          _ ≤ n * 1 := Nat.mul_le_mul_left n hlin
          _ = n := mul_one n
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdeg_le), add_zero, pow_succ']
  rw [hpow j]

lemma eval_mobiusShiftPoly_zero (p : Polynomial QbarP) (m : ℕ) (c : QbarP) :
    (mobiusShiftPoly p m c).eval 0 = p.coeff m := by
  unfold mobiusShiftPoly
  rw [Polynomial.eval_finsetSum, Finset.sum_eq_single m]
  · simp
  · intro j hj hne
    have hjm : j < m := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega
    simp [zero_pow (Nat.sub_ne_zero_of_lt hjm)]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hnot

lemma eval_mobiusShiftPoly_of_ne_zero {p : Polynomial QbarP} {m : ℕ}
    (hp : p.natDegree ≤ m) (c s : QbarP) (hs : s ≠ 0) :
    (mobiusShiftPoly p m c).eval s = s ^ m * p.eval (c + s⁻¹) := by
  unfold mobiusShiftPoly
  rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  have hcs : c * s + 1 = s * (c + s⁻¹) := by field_simp [hs]
  rw [hcs, mul_pow]
  have hpow : s ^ j * s ^ (m - j) = s ^ m := by rw [← pow_add, Nat.add_sub_of_le hjm]
  calc p.coeff j * (s ^ j * (c + s⁻¹) ^ j) * s ^ (m - j)
      = (s ^ j * s ^ (m - j)) * (p.coeff j * (c + s⁻¹) ^ j) := by ring
    _ = s ^ m * (p.coeff j * (c + s⁻¹) ^ j) := by rw [hpow]

/-- The `ℚ̄`-algebra automorphism `RatFunc ℚ̄ ≃ₐ[ℚ̄] RatFunc ℚ̄` sending `X ↦ c + 1 / X`. -/
noncomputable def mobiusShiftAlgEquiv (c : QbarP) : QbarFunP ≃ₐ[QbarP] QbarFunP := by
  let t₁ : QbarFunP := algebraMap QbarP QbarFunP c + rfX⁻¹
  let t₂ : QbarFunP := (rfX - algebraMap QbarP QbarFunP c)⁻¹
  have hX_ne : rfX ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarP)).mpr Polynomial.X_ne_zero
  have hXc_ne : rfX - algebraMap QbarP QbarFunP c ≠ 0 := by
    have h : rfX - algebraMap QbarP QbarFunP c =
        algebraMap (Polynomial QbarP) QbarFunP (Polynomial.X - Polynomial.C c) := by
      rw [map_sub]
      congr 1
    rw [h]
    exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarP)).mpr (Polynomial.X_sub_C_ne_zero c)
  have ht₁_tr : Transcendental QbarP t₁ := by
    intro ⟨q, hq0, hqev⟩
    -- Multiply by `X^(q.natDegree)` to get `mobiusShiftPoly q q.natDegree c` vanishing at `rfX`.
    have hmob0 : algebraMap (Polynomial QbarP) QbarFunP (mobiusShiftPoly q q.natDegree c) = 0 := by
      have heq : algebraMap (Polynomial QbarP) QbarFunP (mobiusShiftPoly q q.natDegree c) =
          rfX ^ q.natDegree * Polynomial.aeval t₁ q := by
        unfold mobiusShiftPoly
        rw [map_sum, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self q.natDegree), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hjm : j ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp only [map_mul, map_pow, map_add, map_one, Algebra.smul_def]
        have hC : ∀ a : QbarP, algebraMap (Polynomial QbarP) QbarFunP (Polynomial.C a) =
            algebraMap QbarP QbarFunP a :=
          fun a => (IsScalarTower.algebraMap_apply QbarP (Polynomial QbarP) QbarFunP a).symm
        have hX : algebraMap (Polynomial QbarP) QbarFunP Polynomial.X = rfX := rfl
        rw [hC, hC, hX]
        have hcs : algebraMap QbarP QbarFunP c * rfX + 1 = rfX * t₁ := by
          dsimp only [t₁]; field_simp [hX_ne]
        rw [hcs, mul_pow]
        have hpow : rfX ^ j * rfX ^ (q.natDegree - j) =
            rfX ^ q.natDegree := by
          rw [← pow_add, Nat.add_sub_of_le hjm]
        calc algebraMap QbarP QbarFunP (q.coeff j) * (rfX ^ j * t₁ ^ j) * rfX ^ (q.natDegree - j)
            = (rfX ^ j * rfX ^ (q.natDegree - j)) *
                (algebraMap QbarP QbarFunP (q.coeff j) * t₁ ^ j) := by ring
          _ = rfX ^ q.natDegree * (algebraMap QbarP QbarFunP (q.coeff j) * t₁ ^ j) := by rw [hpow]
      rw [heq, hqev, mul_zero]
    have hmob_zero : mobiusShiftPoly q q.natDegree c = 0 :=
      RatFunc.algebraMap_injective QbarP (by simpa using hmob0)
    have hlc := eval_mobiusShiftPoly_zero q q.natDegree c
    rw [hmob_zero, Polynomial.eval_zero] at hlc
    exact Polynomial.leadingCoeff_ne_zero.mpr hq0 hlc.symm
  have ht₂_tr : Transcendental QbarP t₂ := by
    intro ⟨q, hq0, hqev⟩
    -- `q(1/(X - c)) = 0` implies `X - c` is algebraic over `QbarP`, hence `X` is algebraic.
    let q_rev : Polynomial QbarP := ∑ j ∈ Finset.range (q.natDegree + 1),
      Polynomial.C (q.coeff j) * (Polynomial.X - Polynomial.C c) ^ (q.natDegree - j)
    have hrev_ev : Polynomial.aeval rfX q_rev = 0 := by
      have heq : Polynomial.aeval rfX q_rev =
          (rfX - algebraMap QbarP QbarFunP c) ^ q.natDegree * Polynomial.aeval t₂ q := by
        unfold q_rev
        rw [map_sum, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self q.natDegree), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hjm : j ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp only [map_mul, map_pow, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.smul_def]
        dsimp only [t₂]
        rw [inv_pow]
        have hpow : (rfX - algebraMap QbarP QbarFunP c) ^ q.natDegree =
            (rfX - algebraMap QbarP QbarFunP c) ^ j *
              (rfX - algebraMap QbarP QbarFunP c) ^ (q.natDegree - j) := by
          rw [← pow_add, Nat.add_sub_of_le hjm]
        rw [hpow]
        have hpow_ne : (rfX - algebraMap QbarP QbarFunP c) ^ j ≠ 0 :=
          pow_ne_zero j hXc_ne
        field_simp [hpow_ne]
      rw [heq, hqev, mul_zero]
    have hrev_zero : q_rev = 0 := by
      apply RatFunc.algebraMap_injective QbarP
      rw [map_zero]
      have haev : Polynomial.aeval rfX q_rev =
          algebraMap (Polynomial QbarP) QbarFunP q_rev := by
        induction q_rev using Polynomial.induction_on with
        | C a =>
          rw [Polynomial.aeval_C]
          exact (IsScalarTower.algebraMap_apply QbarP (Polynomial QbarP) QbarFunP a).symm
        | add a b ha hb => simp [map_add, ha, hb]
        | monomial n a _ =>
          rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_mul, map_pow,
            IsScalarTower.algebraMap_apply QbarP (Polynomial QbarP) QbarFunP a, Polynomial.algebraMap_eq]
      rw [← haev, hrev_ev]
    have hev_c : q_rev.eval c = q.coeff q.natDegree := by
      unfold q_rev
      rw [Polynomial.eval_finsetSum, Finset.sum_eq_single q.natDegree]
      · simp
      · intro j hj hne
        have hjm : j < q.natDegree := by
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega
        simp [zero_pow (Nat.sub_ne_zero_of_lt hjm)]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self q.natDegree)) hnot
    rw [hrev_zero, Polynomial.eval_zero] at hev_c
    exact Polynomial.leadingCoeff_ne_zero.mpr hq0 hev_c.symm
  let φ₁ : Polynomial QbarP →ₐ[QbarP] QbarFunP := Polynomial.aeval t₁
  let φ₂ : Polynomial QbarP →ₐ[QbarP] QbarFunP := Polynomial.aeval t₂
  have hφ₁_nzd : nonZeroDivisors (Polynomial QbarP) ≤ Submonoid.comap φ₁ (nonZeroDivisors QbarFunP) := by
    intro p hp
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact fun h0 => ht₁_tr ⟨p, mem_nonZeroDivisors_iff_ne_zero.mp hp, h0⟩
  have hφ₂_nzd : nonZeroDivisors (Polynomial QbarP) ≤ Submonoid.comap φ₂ (nonZeroDivisors QbarFunP) := by
    intro p hp
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact fun h0 => ht₂_tr ⟨p, mem_nonZeroDivisors_iff_ne_zero.mp hp, h0⟩
  let ψ₁ : QbarFunP →ₐ[QbarP] QbarFunP := RatFunc.liftAlgHom φ₁ hφ₁_nzd
  let ψ₂ : QbarFunP →ₐ[QbarP] QbarFunP := RatFunc.liftAlgHom φ₂ hφ₂_nzd
  have hψ₁_X : ψ₁ rfX = t₁ := by simp [ψ₁, RatFunc.liftAlgHom, φ₁, rfX]
  have hψ₂_X : ψ₂ rfX = t₂ := by simp [ψ₂, RatFunc.liftAlgHom, φ₂, rfX]
  have hcomp_id : ∀ (f g : QbarFunP →ₐ[QbarP] QbarFunP),
      f (g rfX) = rfX → ∀ z : QbarFunP, f (g z) = z := by
    intro f g hX z
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial QbarP) z
    have hfg_poly : ∀ P : Polynomial QbarP,
        f (g (algebraMap (Polynomial QbarP) QbarFunP P)) =
          algebraMap (Polynomial QbarP) QbarFunP P := by
      intro P
      induction P using Polynomial.induction_on with
      | C a =>
        have hC : algebraMap (Polynomial QbarP) QbarFunP (Polynomial.C a) =
            algebraMap QbarP QbarFunP a :=
          (IsScalarTower.algebraMap_apply QbarP (Polynomial QbarP) QbarFunP a).symm
        rw [hC, AlgHom.commutes, AlgHom.commutes]
      | add a b ha hb => simp [map_add, ha, hb]
      | monomial n a _ =>
        have hC : algebraMap (Polynomial QbarP) QbarFunP (Polynomial.C a) =
            algebraMap QbarP QbarFunP a :=
          (IsScalarTower.algebraMap_apply QbarP (Polynomial QbarP) QbarFunP a).symm
        have hX' : algebraMap (Polynomial QbarP) QbarFunP Polynomial.X = rfX := rfl
        rw [map_mul, map_pow, hC, hX', map_mul, map_pow, AlgHom.commutes,
          map_mul, map_pow, AlgHom.commutes, hX]
    rw [map_div₀, map_div₀, hfg_poly p, hfg_poly q]
  refine AlgEquiv.ofAlgHom ψ₁ ψ₂ ?_ ?_
  · apply AlgHom.ext; intro z
    exact hcomp_id ψ₁ ψ₂ (by
      rw [hψ₂_X]; dsimp only [t₂]
      rw [map_inv₀, map_sub, hψ₁_X, AlgHom.commutes]
      dsimp only [t₁]
      rw [add_sub_cancel_left, inv_inv]) z
  · apply AlgHom.ext; intro z
    exact hcomp_id ψ₂ ψ₁ (by
      rw [hψ₁_X]; dsimp only [t₁]
      rw [map_add, map_inv₀, hψ₂_X, AlgHom.commutes]
      dsimp only [t₂]
      rw [inv_inv, add_sub_cancel]) z

lemma algebraMap_mobiusShiftPoly {p : Polynomial QbarP} {m : ℕ}
    (hp : p.natDegree ≤ m) (c : QbarP) :
    algebraMap (Polynomial QbarP) QbarFunP (mobiusShiftPoly p m c) =
      rfX ^ m * mobiusShiftAlgEquiv c (algebraMap (Polynomial QbarP) QbarFunP p) := by
  have hX_ne : rfX ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarP)).mpr Polynomial.X_ne_zero
  have hσ_X : mobiusShiftAlgEquiv c rfX =
      algebraMap QbarP QbarFunP c + rfX⁻¹ := by
    simp [mobiusShiftAlgEquiv, RatFunc.liftAlgHom, rfX]
  have hσ_poly : ∀ P : Polynomial QbarP,
      mobiusShiftAlgEquiv c (algebraMap (Polynomial QbarP) QbarFunP P) =
        Polynomial.aeval (algebraMap QbarP QbarFunP c + rfX⁻¹) P := by
    intro P
    induction P using Polynomial.induction_on with
    | C a =>
      have hC : algebraMap (Polynomial QbarP) QbarFunP (Polynomial.C a) =
          algebraMap QbarP QbarFunP a :=
        (IsScalarTower.algebraMap_apply QbarP (Polynomial QbarP) QbarFunP a).symm
      rw [hC, AlgEquiv.commutes, Polynomial.aeval_C]
    | add a b ha hb => simp [map_add, ha, hb]
    | monomial n a _ =>
      have hC : algebraMap (Polynomial QbarP) QbarFunP (Polynomial.C a) =
          algebraMap QbarP QbarFunP a :=
        (IsScalarTower.algebraMap_apply QbarP (Polynomial QbarP) QbarFunP a).symm
      have hX' : algebraMap (Polynomial QbarP) QbarFunP Polynomial.X = rfX := rfl
      rw [map_mul, map_pow, hC, hX', map_mul, map_pow, AlgEquiv.commutes, hσ_X,
        map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  rw [hσ_poly p]
  unfold mobiusShiftPoly
  rw [map_sum, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [map_mul, map_pow, map_add, map_one, Algebra.smul_def]
  have hC : ∀ a : QbarP, algebraMap (Polynomial QbarP) QbarFunP (Polynomial.C a) =
      algebraMap QbarP QbarFunP a :=
    fun a => (IsScalarTower.algebraMap_apply QbarP (Polynomial QbarP) QbarFunP a).symm
  have hX' : algebraMap (Polynomial QbarP) QbarFunP Polynomial.X = rfX := rfl
  rw [hC, hC, hX']
  have hcs : algebraMap QbarP QbarFunP c * rfX + 1 =
      rfX * (algebraMap QbarP QbarFunP c + rfX⁻¹) := by
    field_simp [hX_ne]
  rw [hcs, mul_pow]
  have hpow : rfX ^ j * rfX ^ (m - j) =
      rfX ^ m := by
    rw [← pow_add, Nat.add_sub_of_le hjm]
  calc algebraMap QbarP QbarFunP (p.coeff j) *
        (rfX ^ j * (algebraMap QbarP QbarFunP c + rfX⁻¹) ^ j) *
        rfX ^ (m - j)
      = (rfX ^ j * rfX ^ (m - j)) *
          (algebraMap QbarP QbarFunP (p.coeff j) *
            (algebraMap QbarP QbarFunP c + rfX⁻¹) ^ j) := by ring
    _ = rfX ^ m *
          (algebraMap QbarP QbarFunP (p.coeff j) *
            (algebraMap QbarP QbarFunP c + rfX⁻¹) ^ j) := by rw [hpow]

/-- Homogenized evaluation of a univariate polynomial `p` of degree `≤ m` at `(u, v)` in `ℚ̄[T]`. -/
private noncomputable def homogPolyEval (p : Polynomial QbarP) (m : ℕ)
    (u v : Polynomial QbarP) : Polynomial QbarP :=
  ∑ j ∈ Finset.range (m + 1), Polynomial.C (p.coeff j) * u ^ j * v ^ (m - j)

private lemma eval_zero_homogPolyEval {p : Polynomial QbarP} {m : ℕ} (hp : p.natDegree ≤ m)
    (u v : Polynomial QbarP) (hv0 : v.eval 0 ≠ 0) :
    (homogPolyEval p m u v).eval 0 = (v.eval 0) ^ m * p.eval (u.eval 0 / v.eval 0) := by
  unfold homogPolyEval
  rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, div_pow]
  have hpow : (v.eval 0) ^ m = (v.eval 0) ^ j * (v.eval 0) ^ (m - j) := by
    rw [← pow_add, Nat.add_sub_of_le hjm]
  rw [hpow]
  have hvj : (v.eval 0) ^ j ≠ 0 := pow_ne_zero j hv0
  field_simp [hvj]

private lemma eval_zero_homogPolyEval_v0 (p : Polynomial QbarP) (m : ℕ)
    (u v : Polynomial QbarP) (hv0 : v.eval 0 = 0) :
    (homogPolyEval p m u v).eval 0 = p.coeff m * (u.eval 0) ^ m := by
  unfold homogPolyEval
  rw [Polynomial.eval_finsetSum, Finset.sum_eq_single m]
  · simp
  · intro j hj hne
    have hjm : j < m := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega
    simp [hv0, zero_pow (Nat.sub_ne_zero_of_lt hjm)]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hnot

/-- Helper: Lifting a nonsingular point `(x₀, y₀)` with `∂_Y g(x₀, y₀) ≠ 0` to a finite
`t₀ ∈ ℚ̄` under a basepoint-free birational parametrization `(A, B, C)` that avoids `(x₀, y₀)`
at `∞` (meaning `A.coeff m ≠ x₀ * C.coeff m`). -/
private theorem exists_finite_param_root_of_dY_ne_zero
    {g : IntBivPoly} {m : ℕ}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    {A B C : Polynomial QbarP}
    (hA_deg : A.natDegree ≤ m) (hB_deg : B.natDegree ≤ m) (hC_deg : C.natDegree ≤ m)
    (hC_ne : C ≠ 0)
    (hbp : ∀ t : QbarP, ¬(A.eval t = 0 ∧ B.eval t = 0 ∧ C.eval t = 0))
    (htrans : Transcendental QbarP
      (algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C) ∨
      Transcendental QbarP
      (algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C))
    (hadj : IntermediateField.adjoin QbarP
      ({algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C,
        algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C} :
        Set QbarFunP) = ⊤)
    (hon : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C,
        algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C]
      (toAlgClosure g) = 0)
    {x₀ y₀ : QbarP}
    (hg0 : MvPolynomial.eval ![x₀, y₀] (toAlgClosure g) = 0)
    (hdY : MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 1 (toAlgClosure g)) ≠ 0)
    (hinf_avoid : A.coeff m ≠ x₀ * C.coeff m) :
    ∃ t₀ : QbarP,
      C.eval t₀ ≠ 0 ∧ A.eval t₀ = x₀ * C.eval t₀ ∧ B.eval t₀ = y₀ * C.eval t₀ := by
  let alg := algebraMap (Polynomial QbarP) QbarFunP
  let x : QbarFunP := alg A / alg C
  let y : QbarFunP := alg B / alg C
  obtain ⟨R₁, R₂, hR₂_ne, hR_eq⟩ := exists_ratFunc_X_eq_div_mvPoly hadj
  have hker := ker_aeval_eq_span_of_isAbsIrreducible hg hdegX hdegY htrans hon
  have hR₂_ndvd : ¬ (toAlgClosure g ∣ R₂) := by
    intro hdvd
    have hmem : R₂ ∈ Ideal.span {toAlgClosure g} := Ideal.mem_span_singleton.mpr hdvd
    rw [← hker, RingHom.mem_ker] at hmem
    exact hR₂_ne hmem
  obtain ⟨U_e, V_e, D_e, hD_ne, hUV_eq⟩ := exists_elim_Y_of_not_dvd hg hdegY hR₂_ndvd
  -- Construct the homogeneous bivariate relations `H_A = A*(R₁, R₂) - X * C*(R₁, R₂)` and `H_B = B*(R₁, R₂) - Y * C*(R₁, R₂)`.
  let homogMv : Polynomial QbarP → MvPolynomial (Fin 2) QbarP := fun p =>
    ∑ j ∈ Finset.range (m + 1), MvPolynomial.C (p.coeff j) * R₁ ^ j * R₂ ^ (m - j)
  let H_A : MvPolynomial (Fin 2) QbarP := homogMv A - MvPolynomial.X 0 * homogMv C
  let H_B : MvPolynomial (Fin 2) QbarP := homogMv B - MvPolynomial.X 1 * homogMv C
  have haev_homogMv : ∀ {p : Polynomial QbarP}, p.natDegree ≤ m →
      MvPolynomial.aeval ![x, y] (homogMv p) = (MvPolynomial.aeval ![x, y] R₂) ^ m * alg p := by
    intro p hp
    unfold homogMv
    have haev_X : ∀ P : Polynomial QbarP, Polynomial.aeval rfX P = alg P := by
      intro P
      induction P using Polynomial.induction_on with
      | C a =>
        rw [Polynomial.aeval_C]
        exact (IsScalarTower.algebraMap_apply QbarP (Polynomial QbarP) QbarFunP a).symm
      | add a b ha hb => simp [map_add, ha, hb]
      | monomial n a _ =>
        rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_mul, map_pow,
          IsScalarTower.algebraMap_apply QbarP (Polynomial QbarP) QbarFunP a, Polynomial.algebraMap_eq]
    rw [← haev_X p, map_sum, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [map_mul, map_pow, MvPolynomial.aeval_C, Algebra.smul_def]
    have hR_div : MvPolynomial.aeval ![x, y] R₁ = rfX * MvPolynomial.aeval ![x, y] R₂ :=
      hR_eq.symm
    rw [hR_div, mul_pow]
    have hpow : (MvPolynomial.aeval ![x, y] R₂) ^ j * (MvPolynomial.aeval ![x, y] R₂) ^ (m - j) =
        (MvPolynomial.aeval ![x, y] R₂) ^ m := by
      rw [← pow_add, Nat.add_sub_of_le hjm]
    calc algebraMap QbarP QbarFunP (p.coeff j) *
          (rfX ^ j * (MvPolynomial.aeval ![x, y] R₂) ^ j) *
          (MvPolynomial.aeval ![x, y] R₂) ^ (m - j)
        = (MvPolynomial.aeval ![x, y] R₂) ^ j * (MvPolynomial.aeval ![x, y] R₂) ^ (m - j) *
            (algebraMap QbarP QbarFunP (p.coeff j) * rfX ^ j) := by ring
      _ = (MvPolynomial.aeval ![x, y] R₂) ^ m *
            (algebraMap QbarP QbarFunP (p.coeff j) * rfX ^ j) := by rw [hpow]
  have hC_rf_ne : alg C ≠ 0 := (map_ne_zero_iff alg (RatFunc.algebraMap_injective QbarP)).mpr hC_ne
  have hHA_dvd : toAlgClosure g ∣ H_A := by
    apply Ideal.mem_span_singleton.mp
    rw [← hker, RingHom.mem_ker]
    change MvPolynomial.aeval ![x, y] H_A = 0
    simp only [H_A, map_sub, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      haev_homogMv hA_deg, haev_homogMv hC_deg]
    rw [mul_left_comm x, show x * alg C = alg A from div_mul_cancel₀ _ hC_rf_ne]
    ring
  have hHB_dvd : toAlgClosure g ∣ H_B := by
    apply Ideal.mem_span_singleton.mp
    rw [← hker, RingHom.mem_ker]
    change MvPolynomial.aeval ![x, y] H_B = 0
    simp only [H_B, map_sub, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
      haev_homogMv hB_deg, haev_homogMv hC_deg]
    rw [mul_left_comm y, show y * alg C = alg B from div_mul_cancel₀ _ hC_rf_ne]
    ring
  -- Choose `n` strictly larger than the vanishing order of `D_e(x₀ + T)` at `T = 0`, multiplied by `m + 1`.
  let D_shift : Polynomial QbarP := D_e.comp (Polynomial.C x₀ + Polynomial.X)
  have hD_shift_ne : D_shift ≠ 0 := by
    intro h0
    have hcomp : D_shift.comp (Polynomial.X - Polynomial.C x₀) = D_e := by
      dsimp only [D_shift]
      rw [Polynomial.comp_assoc]
      have hlin : (Polynomial.C x₀ + Polynomial.X).comp (Polynomial.X - Polynomial.C x₀) = Polynomial.X := by
        simp [Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp]
      rw [hlin, Polynomial.comp_X]
    rw [h0, Polynomial.zero_comp] at hcomp
    exact hD_ne hcomp.symm
  let r₀ : ℕ := D_shift.rootMultiplicity 0
  let n : ℕ := (m + 1) * (r₀ + 1) + 1
  obtain ⟨S, hS0, hS_dvd⟩ := exists_taylor_poly (toAlgClosure g) x₀ y₀ hg0 hdY n
  let evalT : MvPolynomial (Fin 2) QbarP →+* Polynomial QbarP :=
    (MvPolynomial.aeval ![Polynomial.C x₀ + Polynomial.X, Polynomial.C y₀ + S]).toRingHom
  let u_T : Polynomial QbarP := evalT R₁
  let v_T : Polynomial QbarP := evalT R₂
  have hg_T_dvd : Polynomial.X ^ n ∣ evalT (toAlgClosure g) := hS_dvd
  -- Show `X^(r₀ + 1) ∤ v_T` using `U_e * g + V_e * R₂ = D_e(X)`.
  have hv_ndvd : ¬ (Polynomial.X ^ (r₀ + 1) ∣ v_T) := by
    intro hdvd_v
    have hev_UV := congrArg evalT hUV_eq
    simp only [map_add, map_mul] at hev_UV
    have hD_eq : evalT (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) D_e) = D_shift := by
      have hgen : ∀ P : Polynomial QbarP,
          evalT (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) P) =
            P.comp (Polynomial.C x₀ + Polynomial.X) := by
        intro P
        induction P using Polynomial.induction_on with
        | C a => simp [evalT]
        | add a b ha hb => simp [map_add, Polynomial.add_comp, ha, hb]
        | monomial k a _ =>
          simp [evalT, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.C_comp, Polynomial.X_comp]
      exact hgen D_e
    rw [hD_eq] at hev_UV
    have hr_le_n : r₀ + 1 ≤ n := by
      have h1 : 1 * (r₀ + 1) ≤ (m + 1) * (r₀ + 1) := Nat.mul_le_mul_right _ (Nat.succ_pos m)
      dsimp only [n]; omega
    have hX_g : Polynomial.X ^ (r₀ + 1) ∣ evalT (toAlgClosure g) :=
      dvd_trans (pow_dvd_pow Polynomial.X hr_le_n) hg_T_dvd
    have hX_D : Polynomial.X ^ (r₀ + 1) ∣ D_shift := by
      rw [← hev_UV]
      exact dvd_add (dvd_mul_of_dvd_right hX_g _) (dvd_mul_of_dvd_right hdvd_v _)
    have hmul_le : r₀ + 1 ≤ D_shift.rootMultiplicity 0 :=
      (Polynomial.le_rootMultiplicity_iff hD_shift_ne).mpr (by simpa only [map_zero, sub_zero] using hX_D)
    omega
  have hv_ne : v_T ≠ 0 := fun h0 => hv_ndvd (h0 ▸ dvd_zero _)
  let b : ℕ := v_T.rootMultiplicity 0
  have hb_le : b ≤ r₀ := by
    by_contra hgt
    have hle : r₀ + 1 ≤ b := by omega
    have hdvd_b : Polynomial.X ^ b ∣ v_T := by
      simpa only [map_zero, sub_zero] using (Polynomial.le_rootMultiplicity_iff hv_ne).mp (le_refl b)
    exact hv_ndvd (dvd_trans (pow_dvd_pow Polynomial.X hle) hdvd_b)
  classical
  let a : ℕ := u_T.rootMultiplicity 0
  let k : ℕ := if u_T = 0 then b else min a b
  have hk_le_b : k ≤ b := by
    dsimp only [k]; split_ifs
    · exact le_refl b
    · exact min_le_right a b
  have hk_le : k ≤ r₀ := le_trans hk_le_b hb_le
  -- Factor out `X^k` from both `u_T` and `v_T`: `u_T = X^k * u₁`, `v_T = X^k * v₁`.
  have hu_dvd_k : Polynomial.X ^ k ∣ u_T := by
    by_cases hu0 : u_T = 0
    · rw [hu0]; exact dvd_zero _
    · have hk_a : k ≤ u_T.rootMultiplicity 0 := by
        dsimp only [k]; simp only [hu0, ↓reduceIte]; exact min_le_left a b
      simpa only [map_zero, sub_zero] using (Polynomial.le_rootMultiplicity_iff hu0).mp hk_a
  have hv_dvd_k : Polynomial.X ^ k ∣ v_T := by
    simpa only [map_zero, sub_zero] using (Polynomial.le_rootMultiplicity_iff hv_ne).mp hk_le_b
  obtain ⟨u₁, hu₁⟩ := hu_dvd_k
  obtain ⟨v₁, hv₁⟩ := hv_dvd_k
  have huv_not_both : ¬ (u₁.eval 0 = 0 ∧ v₁.eval 0 = 0) := by
    intro ⟨hu0, hv0⟩
    have hX_u : Polynomial.X ∣ u₁ := by
      simpa only [map_zero, sub_zero] using Polynomial.dvd_iff_isRoot.mpr hu0
    have hX_v : Polynomial.X ∣ v₁ := by
      simpa only [map_zero, sub_zero] using Polynomial.dvd_iff_isRoot.mpr hv0
    have hXk1_u : Polynomial.X ^ (k + 1) ∣ u_T := by
      rw [hu₁, pow_succ]; exact mul_dvd_mul_left _ hX_u
    have hXk1_v : Polynomial.X ^ (k + 1) ∣ v_T := by
      rw [hv₁, pow_succ]; exact mul_dvd_mul_left _ hX_v
    have hkb : k + 1 ≤ b :=
      (Polynomial.le_rootMultiplicity_iff hv_ne).mpr (by simpa only [map_zero, sub_zero] using hXk1_v)
    by_cases hu_zero : u_T = 0
    · have hkeq : k = b := by dsimp only [k]; simp only [hu_zero, ↓reduceIte]
      omega
    · have hkeq : k = min a b := by dsimp only [k]; simp only [hu_zero, ↓reduceIte]
      have hka : k + 1 ≤ a :=
        (Polynomial.le_rootMultiplicity_iff hu_zero).mpr (by simpa only [map_zero, sub_zero] using hXk1_u)
      omega
  -- Evaluate `H_A` and `H_B` via `evalT`: both are divisible by `X^n`, and `X^(m*k)` factors out.
  have hevalT_homog : ∀ p : Polynomial QbarP,
      evalT (homogMv p) = Polynomial.X ^ (m * k) * homogPolyEval p m u₁ v₁ := by
    intro p
    unfold homogMv homogPolyEval
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [map_mul, map_pow]
    have hC_ev : evalT (MvPolynomial.C (p.coeff j)) = Polynomial.C (p.coeff j) := by
      simp [evalT]
    rw [hC_ev]
    change Polynomial.C (p.coeff j) * u_T ^ j * v_T ^ (m - j) = _
    rw [hu₁, hv₁, mul_pow, mul_pow]
    have hpow : (Polynomial.X : Polynomial QbarP) ^ (k * j) * Polynomial.X ^ (k * (m - j)) =
        Polynomial.X ^ (m * k) := by
      rw [← pow_add]; congr 1
      calc k * j + k * (m - j) = k * (j + (m - j)) := by ring
        _ = k * m := by rw [Nat.add_sub_of_le hjm]
        _ = m * k := mul_comm k m
    rw [← pow_mul, ← pow_mul]
    calc Polynomial.C (p.coeff j) * (Polynomial.X ^ (k * j) * u₁ ^ j) *
          (Polynomial.X ^ (k * (m - j)) * v₁ ^ (m - j))
        = (Polynomial.X ^ (k * j) * Polynomial.X ^ (k * (m - j))) *
            (Polynomial.C (p.coeff j) * u₁ ^ j * v₁ ^ (m - j)) := by ring
      _ = Polynomial.X ^ (m * k) * (Polynomial.C (p.coeff j) * u₁ ^ j * v₁ ^ (m - j)) := by
          rw [hpow]
  have hmk_lt_n : m * k + 1 ≤ n := by
    have h1 : m * k ≤ (m + 1) * (r₀ + 1) := Nat.mul_le_mul (Nat.le_succ m) (Nat.le_succ_of_le hk_le)
    dsimp only [n]; omega
  have hA_eval0 : (homogPolyEval A m u₁ v₁).eval 0 = x₀ * (homogPolyEval C m u₁ v₁).eval 0 := by
    have hHA_T : Polynomial.X ^ n ∣ evalT H_A :=
      dvd_trans hg_T_dvd (map_dvd evalT hHA_dvd)
    have hHA_fac : evalT H_A = Polynomial.X ^ (m * k) *
        (homogPolyEval A m u₁ v₁ - (Polynomial.C x₀ + Polynomial.X) * homogPolyEval C m u₁ v₁) := by
      simp only [H_A, map_sub, map_mul, hevalT_homog]
      have hX0 : evalT (MvPolynomial.X (0 : Fin 2)) = Polynomial.C x₀ + Polynomial.X := by
        simp [evalT]
      rw [hX0]; ring
    rw [hHA_fac] at hHA_T
    have hX_dvd : Polynomial.X ^ (m * k + 1) ∣
        Polynomial.X ^ (m * k) *
          (homogPolyEval A m u₁ v₁ - (Polynomial.C x₀ + Polynomial.X) * homogPolyEval C m u₁ v₁) :=
      dvd_trans (pow_dvd_pow Polynomial.X hmk_lt_n) hHA_T
    rw [pow_succ] at hX_dvd
    have hX1 : Polynomial.X ∣
        homogPolyEval A m u₁ v₁ - (Polynomial.C x₀ + Polynomial.X) * homogPolyEval C m u₁ v₁ :=
      (mul_dvd_mul_iff_left (pow_ne_zero (m * k) Polynomial.X_ne_zero)).mp hX_dvd
    have h0 : (homogPolyEval A m u₁ v₁ - (Polynomial.C x₀ + Polynomial.X) * homogPolyEval C m u₁ v₁).IsRoot 0 :=
      Polynomial.dvd_iff_isRoot.mp (by simpa only [map_zero, sub_zero] using hX1)
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, add_zero] at h0
    exact sub_eq_zero.mp h0
  have hB_eval0 : (homogPolyEval B m u₁ v₁).eval 0 = y₀ * (homogPolyEval C m u₁ v₁).eval 0 := by
    have hHB_T : Polynomial.X ^ n ∣ evalT H_B :=
      dvd_trans hg_T_dvd (map_dvd evalT hHB_dvd)
    have hHB_fac : evalT H_B = Polynomial.X ^ (m * k) *
        (homogPolyEval B m u₁ v₁ - (Polynomial.C y₀ + S) * homogPolyEval C m u₁ v₁) := by
      simp only [H_B, map_sub, map_mul, hevalT_homog]
      have hX1 : evalT (MvPolynomial.X (1 : Fin 2)) = Polynomial.C y₀ + S := by
        simp [evalT]
      rw [hX1]; ring
    rw [hHB_fac] at hHB_T
    have hX_dvd : Polynomial.X ^ (m * k + 1) ∣
        Polynomial.X ^ (m * k) *
          (homogPolyEval B m u₁ v₁ - (Polynomial.C y₀ + S) * homogPolyEval C m u₁ v₁) :=
      dvd_trans (pow_dvd_pow Polynomial.X hmk_lt_n) hHB_T
    rw [pow_succ] at hX_dvd
    have hX1 : Polynomial.X ∣
        homogPolyEval B m u₁ v₁ - (Polynomial.C y₀ + S) * homogPolyEval C m u₁ v₁ :=
      (mul_dvd_mul_iff_left (pow_ne_zero (m * k) Polynomial.X_ne_zero)).mp hX_dvd
    have h0 : (homogPolyEval B m u₁ v₁ - (Polynomial.C y₀ + S) * homogPolyEval C m u₁ v₁).IsRoot 0 :=
      Polynomial.dvd_iff_isRoot.mp (by simpa only [map_zero, sub_zero] using hX1)
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, hS0, add_zero] at h0
    exact sub_eq_zero.mp h0
  -- Rule out `v₁.eval 0 = 0` using `hinf_avoid : A.coeff m ≠ x₀ * C.coeff m`.
  have hv₁_ne : v₁.eval 0 ≠ 0 := by
    intro hv0
    have hu0_ne : u₁.eval 0 ≠ 0 := fun hu0 => huv_not_both ⟨hu0, hv0⟩
    rw [eval_zero_homogPolyEval_v0 A m u₁ v₁ hv0, eval_zero_homogPolyEval_v0 C m u₁ v₁ hv0] at hA_eval0
    have hmul_eq : A.coeff m * (u₁.eval 0) ^ m = (x₀ * C.coeff m) * (u₁.eval 0) ^ m := by
      rw [hA_eval0]; ring
    exact hinf_avoid (mul_right_cancel₀ (pow_ne_zero m hu0_ne) hmul_eq)
  -- Therefore `t₀ := u₁.eval 0 / v₁.eval 0` is a finite root in `ℚ̄`.
  let t₀ : QbarP := u₁.eval 0 / v₁.eval 0
  rw [eval_zero_homogPolyEval hA_deg u₁ v₁ hv₁_ne, eval_zero_homogPolyEval hC_deg u₁ v₁ hv₁_ne] at hA_eval0
  rw [eval_zero_homogPolyEval hB_deg u₁ v₁ hv₁_ne, eval_zero_homogPolyEval hC_deg u₁ v₁ hv₁_ne] at hB_eval0
  have hvpow_ne : (v₁.eval 0) ^ m ≠ 0 := pow_ne_zero m hv₁_ne
  have hAt₀ : A.eval t₀ = x₀ * C.eval t₀ := by
    apply mul_left_cancel₀ hvpow_ne
    calc (v₁.eval 0) ^ m * A.eval t₀ = x₀ * ((v₁.eval 0) ^ m * C.eval t₀) := hA_eval0
      _ = (v₁.eval 0) ^ m * (x₀ * C.eval t₀) := by ring
  have hBt₀ : B.eval t₀ = y₀ * C.eval t₀ := by
    apply mul_left_cancel₀ hvpow_ne
    calc (v₁.eval 0) ^ m * B.eval t₀ = y₀ * ((v₁.eval 0) ^ m * C.eval t₀) := hB_eval0
      _ = (v₁.eval 0) ^ m * (y₀ * C.eval t₀) := by ring
  have hCt₀ : C.eval t₀ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hAt₀ hBt₀
    exact hbp t₀ ⟨hAt₀, hBt₀, h0⟩
  exact ⟨t₀, hCt₀, hAt₀, hBt₀⟩

/-- **Polynomial Parametrization with Finite Nonsingular Point Lift**:
Given an absolutely irreducible nonhyperbolic curve `g` (`1 ≤ deg_X g`, `1 ≤ deg_Y g`,
`d = g.totalDegree`) and a nonsingular integer zero `(x₀, y₀)` of `g`, unconditionally
constructs a basepoint-free birational polynomial parametrization `(A, B, C)` of degree
`1 ≤ m ≤ 2 * d` over `ℚ̄` together with a **finite** parameter `t₀ ∈ ℚ̄` such that
`C.eval t₀ ≠ 0`, `A.eval t₀ / C.eval t₀ = x₀`, and `B.eval t₀ / C.eval t₀ = y₀`. -/
theorem nonhyperbolic_exists_poly_param_with_point
    {g : IntBivPoly} (hg : IsAbsIrreducible g)
    (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hnh : IsNonhyperbolic g)
    {x₀ y₀ : ℤ} (hns : IsNonsingularIntZero g x₀ y₀) :
    ∃ (m : ℕ) (A B C : Polynomial QbarP) (t₀ : QbarP),
      1 ≤ m ∧ m ≤ 2 * g.totalDegree ∧
      A.natDegree ≤ m ∧ B.natDegree ≤ m ∧ C.natDegree ≤ m ∧
      C ≠ 0 ∧
      (∀ t : QbarP, ¬(A.eval t = 0 ∧ B.eval t = 0 ∧ C.eval t = 0)) ∧
      (Transcendental QbarP
        (algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C) ∨
       Transcendental QbarP
        (algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C)) ∧
      IntermediateField.adjoin QbarP
        ({algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C,
          algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C} :
          Set QbarFunP) = ⊤ ∧
      MvPolynomial.aeval
        ![algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C,
          algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C]
        (toAlgClosure g) = 0 ∧
      C.eval t₀ ≠ 0 ∧
      A.eval t₀ / C.eval t₀ = (x₀ : QbarP) ∧
      B.eval t₀ / C.eval t₀ = (y₀ : QbarP) := by
  classical
  obtain ⟨A₀, B₀, C₀, hm_pos, hm_le, hC₀_ne, hbp₀, hx₀_tr, hy₀_tr, hadj₀, hon₀⟩ :=
    nonhyperbolic_exists_coprime_poly_param hg hdegX hdegY hnh
  set m : ℕ := max A₀.natDegree (max B₀.natDegree C₀.natDegree)
  have hA₀_deg : A₀.natDegree ≤ m := le_max_left _ _
  have hB₀_deg : B₀.natDegree ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC₀_deg : C₀.natDegree ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  -- Pick `c ∈ QbarP` such that `C₀(c) ≠ 0`, `A₀(c) ≠ x₀ * C₀(c)`, and `B₀(c) ≠ y₀ * C₀(c)`.
  have hAC_ne : A₀ - Polynomial.C (x₀ : QbarP) * C₀ ≠ 0 := by
    intro h0
    have hsub : A₀ = Polynomial.C (x₀ : QbarP) * C₀ := sub_eq_zero.mp h0
    have hx_const : algebraMap (Polynomial QbarP) QbarFunP A₀ / algebraMap (Polynomial QbarP) QbarFunP C₀ =
        algebraMap QbarP QbarFunP (x₀ : QbarP) := by
      rw [hsub, map_mul]
      have hC_rf_ne : algebraMap (Polynomial QbarP) QbarFunP C₀ ≠ 0 :=
        (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarP)).mpr hC₀_ne
      rw [mul_div_cancel_right₀ _ hC_rf_ne]
      exact (IsScalarTower.algebraMap_apply QbarP (Polynomial QbarP) QbarFunP _).symm
    exact hx₀_tr ⟨Polynomial.X - Polynomial.C (x₀ : QbarP), Polynomial.X_sub_C_ne_zero _,
      by simp [hx_const]⟩
  have hBC_ne : B₀ - Polynomial.C (y₀ : QbarP) * C₀ ≠ 0 := by
    intro h0
    have hsub : B₀ = Polynomial.C (y₀ : QbarP) * C₀ := sub_eq_zero.mp h0
    have hy_const : algebraMap (Polynomial QbarP) QbarFunP B₀ / algebraMap (Polynomial QbarP) QbarFunP C₀ =
        algebraMap QbarP QbarFunP (y₀ : QbarP) := by
      rw [hsub, map_mul]
      have hC_rf_ne : algebraMap (Polynomial QbarP) QbarFunP C₀ ≠ 0 :=
        (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarP)).mpr hC₀_ne
      rw [mul_div_cancel_right₀ _ hC_rf_ne]
      exact (IsScalarTower.algebraMap_apply QbarP (Polynomial QbarP) QbarFunP _).symm
    exact hy₀_tr ⟨Polynomial.X - Polynomial.C (y₀ : QbarP), Polynomial.X_sub_C_ne_zero _,
      by simp [hy_const]⟩
  let P_avoid : Polynomial QbarP :=
    C₀ * (A₀ - Polynomial.C (x₀ : QbarP) * C₀) * (B₀ - Polynomial.C (y₀ : QbarP) * C₀)
  have hP_avoid_ne : P_avoid ≠ 0 := mul_ne_zero (mul_ne_zero hC₀_ne hAC_ne) hBC_ne
  obtain ⟨c, hc_ne⟩ : ∃ c : QbarP, P_avoid.eval c ≠ 0 := by
    by_contra hall; push Not at hall
    -- Since `QbarP` is infinite, a nonzero polynomial cannot vanish everywhere.
    have hinf : Set.Infinite (Set.univ : Set QbarP) := Set.infinite_univ
    have hsub : (Set.univ : Set QbarP) ⊆ (P_avoid.roots.toFinset : Set QbarP) := by
      intro a _
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_avoid_ne,
        Polynomial.IsRoot]
      exact hall a
    exact hinf (Set.Finite.subset (Finset.finite_toSet _) hsub)
  simp only [P_avoid, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C] at hc_ne
  have hCc_ne : C₀.eval c ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hc_ne)
  have hACc_ne : A₀.eval c ≠ (x₀ : QbarP) * C₀.eval c :=
    sub_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hc_ne))
  have hBCc_ne : B₀.eval c ≠ (y₀ : QbarP) * C₀.eval c :=
    sub_ne_zero.mp (right_ne_zero_of_mul hc_ne)
  -- Apply the degree-`m` Möbius shift at `c`.
  let A := mobiusShiftPoly A₀ m c
  let B := mobiusShiftPoly B₀ m c
  let C := mobiusShiftPoly C₀ m c
  have hA_deg : A.natDegree ≤ m := natDegree_mobiusShiftPoly_le A₀ m c
  have hB_deg : B.natDegree ≤ m := natDegree_mobiusShiftPoly_le B₀ m c
  have hC_deg : C.natDegree ≤ m := natDegree_mobiusShiftPoly_le C₀ m c
  have hC_coeff_m : C.coeff m = C₀.eval c := coeff_m_mobiusShiftPoly hC₀_deg c
  have hA_coeff_m : A.coeff m = A₀.eval c := coeff_m_mobiusShiftPoly hA₀_deg c
  have hB_coeff_m : B.coeff m = B₀.eval c := coeff_m_mobiusShiftPoly hB₀_deg c
  have hC_ne : C ≠ 0 := fun h0 => hCc_ne (by rw [← hC_coeff_m, h0, Polynomial.coeff_zero])
  have hbp : ∀ t : QbarP, ¬(A.eval t = 0 ∧ B.eval t = 0 ∧ C.eval t = 0) := by
    intro t ⟨hAt, hBt, hCt⟩
    by_cases ht0 : t = 0
    · subst ht0
      rw [eval_mobiusShiftPoly_zero] at hAt hBt hCt
      -- Since `m = max A₀.natDegree (max B₀.natDegree C₀.natDegree)` and `m ≥ 1`,
      -- one of `A₀, B₀, C₀` has `natDegree = m`, hence nonzero `m`-th coefficient.
      rcases le_or_gt A₀.natDegree (max B₀.natDegree C₀.natDegree) with h1 | h1
      · rcases le_or_gt B₀.natDegree C₀.natDegree with h2 | h2
        · have hmC : C₀.natDegree = m := by dsimp only [m]; omega
          exact Polynomial.leadingCoeff_ne_zero.mpr hC₀_ne (by rw [Polynomial.leadingCoeff, hmC]; exact hCt)
        · have hmB : B₀.natDegree = m := by dsimp only [m]; omega
          have hB₀_ne : B₀ ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hmB; omega
          exact Polynomial.leadingCoeff_ne_zero.mpr hB₀_ne (by rw [Polynomial.leadingCoeff, hmB]; exact hBt)
      · have hmA : A₀.natDegree = m := by dsimp only [m]; omega
        have hA₀_ne : A₀ ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hmA; omega
        exact Polynomial.leadingCoeff_ne_zero.mpr hA₀_ne (by rw [Polynomial.leadingCoeff, hmA]; exact hAt)
    · rw [eval_mobiusShiftPoly_of_ne_zero hA₀_deg c t ht0] at hAt
      rw [eval_mobiusShiftPoly_of_ne_zero hB₀_deg c t ht0] at hBt
      rw [eval_mobiusShiftPoly_of_ne_zero hC₀_deg c t ht0] at hCt
      have htm : t ^ m ≠ 0 := pow_ne_zero m ht0
      exact hbp₀ (c + t⁻¹) ⟨(mul_eq_zero.mp hAt).resolve_left htm,
        (mul_eq_zero.mp hBt).resolve_left htm, (mul_eq_zero.mp hCt).resolve_left htm⟩
  -- Express `(A/C, B/C) = (σ(A₀/C₀), σ(B₀/C₀))` via `σ = mobiusShiftAlgEquiv c`.
  let σ := mobiusShiftAlgEquiv c
  have hX_rf_ne : rfX ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarP)).mpr Polynomial.X_ne_zero
  have hx_σ : algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C =
      σ (algebraMap (Polynomial QbarP) QbarFunP A₀ / algebraMap (Polynomial QbarP) QbarFunP C₀) := by
    rw [algebraMap_mobiusShiftPoly hA₀_deg c, algebraMap_mobiusShiftPoly hC₀_deg c,
      mul_div_mul_left _ _ (pow_ne_zero m hX_rf_ne), map_div₀]
  have hy_σ : algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C =
      σ (algebraMap (Polynomial QbarP) QbarFunP B₀ / algebraMap (Polynomial QbarP) QbarFunP C₀) := by
    rw [algebraMap_mobiusShiftPoly hB₀_deg c, algebraMap_mobiusShiftPoly hC₀_deg c,
      mul_div_mul_left _ _ (pow_ne_zero m hX_rf_ne), map_div₀]
  have htr_σ : Transcendental QbarP
      (algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C) := by
    rw [hx_σ]
    intro ⟨q, hq0, hqev⟩
    apply hx₀_tr
    refine ⟨q, hq0, ?_⟩
    apply σ.injective
    rw [map_zero, ← hqev]
    exact (Polynomial.aeval_algHom_apply σ.toAlgHom _ q).symm
  have hadj_σ : IntermediateField.adjoin QbarP
      ({algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C,
        algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C} :
        Set QbarFunP) = ⊤ := by
    rw [hx_σ, hy_σ, eq_top_iff]
    intro z _
    set K_new := IntermediateField.adjoin QbarP
      ({σ (algebraMap (Polynomial QbarP) QbarFunP A₀ / algebraMap (Polynomial QbarP) QbarFunP C₀),
        σ (algebraMap (Polynomial QbarP) QbarFunP B₀ / algebraMap (Polynomial QbarP) QbarFunP C₀)} :
        Set QbarFunP)
    let K_pre : IntermediateField QbarP QbarFunP :=
      { carrier := {w | σ w ∈ K_new}
        add_mem' := fun ha hb => by change σ (_ + _) ∈ K_new; rw [map_add]; exact K_new.add_mem ha hb
        zero_mem' := by change σ 0 ∈ K_new; rw [map_zero]; exact K_new.zero_mem
        mul_mem' := fun ha hb => by change σ (_ * _) ∈ K_new; rw [map_mul]; exact K_new.mul_mem ha hb
        one_mem' := by change σ 1 ∈ K_new; rw [map_one]; exact K_new.one_mem
        inv_mem' := fun _ ha => by show σ (_⁻¹) ∈ K_new; rw [map_inv₀]; exact K_new.inv_mem ha
        algebraMap_mem' := fun a => by
          show σ (algebraMap QbarP QbarFunP a) ∈ K_new
          rw [AlgEquiv.commutes]; exact K_new.algebraMap_mem a }
    have hsub : IntermediateField.adjoin QbarP
        ({algebraMap (Polynomial QbarP) QbarFunP A₀ / algebraMap (Polynomial QbarP) QbarFunP C₀,
          algebraMap (Polynomial QbarP) QbarFunP B₀ / algebraMap (Polynomial QbarP) QbarFunP C₀} :
          Set QbarFunP) ≤ K_pre := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      rcases hw with rfl | rfl
      · exact IntermediateField.subset_adjoin QbarP _ (Set.mem_insert _ _)
      · exact IntermediateField.subset_adjoin QbarP _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hpre : σ.symm z ∈ K_pre := hsub (by rw [hadj₀]; trivial)
    change σ (σ.symm z) ∈ K_new at hpre
    simpa only [AlgEquiv.apply_symm_apply] using hpre
  have hon_σ : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C,
        algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C]
      (toAlgClosure g) = 0 := by
    rw [hx_σ, hy_σ]
    have hcomp : σ.toAlgHom.comp (MvPolynomial.aeval
        ![algebraMap (Polynomial QbarP) QbarFunP A₀ / algebraMap (Polynomial QbarP) QbarFunP C₀,
          algebraMap (Polynomial QbarP) QbarFunP B₀ / algebraMap (Polynomial QbarP) QbarFunP C₀]) =
        MvPolynomial.aeval
          ![σ (algebraMap (Polynomial QbarP) QbarFunP A₀ / algebraMap (Polynomial QbarP) QbarFunP C₀),
            σ (algebraMap (Polynomial QbarP) QbarFunP B₀ / algebraMap (Polynomial QbarP) QbarFunP C₀)] := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp
    rw [← AlgHom.congr_fun hcomp (toAlgClosure g), AlgHom.comp_apply, hon₀, map_zero]
  -- Translate `IsNonsingularIntZero g x₀ y₀` to `QbarP`.
  have hg0_qbar : MvPolynomial.eval ![(x₀ : QbarP), (y₀ : QbarP)] (toAlgClosure g) = 0 := by
    unfold toAlgClosure
    have h := congrArg (Int.castRingHom QbarP) hns.1
    rw [map_zero] at h
    unfold evalInt at h
    change (Int.castRingHom QbarP) (MvPolynomial.eval₂ (RingHom.id ℤ) ![x₀, y₀] g) = 0 at h
    rw [MvPolynomial.hom_eval₂] at h
    rw [MvPolynomial.eval_map]
    convert h using 1
    simp only [RingHom.comp_id]
    congr 1; ext i; fin_cases i <;> simp
  have hpderiv_cast : ∀ idx : Fin 2,
      MvPolynomial.eval ![(x₀ : QbarP), (y₀ : QbarP)] (MvPolynomial.pderiv idx (toAlgClosure g)) =
        (evalInt (MvPolynomial.pderiv idx g) x₀ y₀ : QbarP) := by
    intro idx
    unfold toAlgClosure evalInt
    rw [MvPolynomial.pderiv_map]
    change MvPolynomial.eval ![(x₀ : QbarP), (y₀ : QbarP)]
        ((MvPolynomial.pderiv idx g).map (Int.castRingHom QbarP)) =
      (Int.castRingHom QbarP) (MvPolynomial.eval₂ (RingHom.id ℤ) ![x₀, y₀] (MvPolynomial.pderiv idx g))
    rw [MvPolynomial.hom_eval₂]
    simp only [RingHom.comp_id, MvPolynomial.eval_map]
    congr 1; ext i; fin_cases i <;> simp
  -- Split on `∂_X g(x₀, y₀) ≠ 0 ∨ ∂_Y g(x₀, y₀) ≠ 0`.
  have hex_t₀ : ∃ t₀ : QbarP, C.eval t₀ ≠ 0 ∧ A.eval t₀ = (x₀ : QbarP) * C.eval t₀ ∧
      B.eval t₀ = (y₀ : QbarP) * C.eval t₀ := by
    rcases hns.2 with hdX | hdY
    · -- Swap `X ↔ Y`, `A ↔ B`, `x₀ ↔ y₀`.
      let g' := swapIntBivP g
      have hto : toAlgClosure g' = swapEquivQbarP (toAlgClosure g) := by
        unfold toAlgClosure g' swapIntBivP swapEquivQbarP
        rw [MvPolynomial.renameEquiv_apply]
        exact MvPolynomial.map_rename (Int.castRingHom QbarP) (Equiv.swap (0 : Fin 2) 1) g
      have hg' : IsAbsIrreducible g' := by
        unfold IsAbsIrreducible; rw [hto]
        exact (MulEquiv.irreducible_iff swapEquivQbarP.toMulEquiv).mpr hg
      have hdegX' : 1 ≤ g'.degreeOf 0 := by
        rw [← degreeOf_toAlgClosure, hto, degreeOf_swapEquivQbarP_zero, degreeOf_toAlgClosure]
        exact hdegY
      have hdegY' : 1 ≤ g'.degreeOf 1 := by
        rw [← degreeOf_toAlgClosure, hto, degreeOf_swapEquivQbarP_one, degreeOf_toAlgClosure]
        exact hdegX
      have hadj' : IntermediateField.adjoin QbarP
          ({algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C,
            algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C} :
            Set QbarFunP) = ⊤ := by rw [Set.pair_comm]; exact hadj_σ
      have hon' : MvPolynomial.aeval
          ![algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C,
            algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C]
          (toAlgClosure g') = 0 := by
        rw [hto]
        have hcomp : (MvPolynomial.aeval
            ![algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C,
              algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C]).comp
              swapEquivQbarP.toAlgHom =
            MvPolynomial.aeval
              ![algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C,
                algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C] := by
          apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [swapEquivQbarP]
        exact (AlgHom.congr_fun hcomp (toAlgClosure g)).trans hon_σ
      have hg0' : MvPolynomial.eval ![(y₀ : QbarP), (x₀ : QbarP)] (toAlgClosure g') = 0 := by
        rw [hto]
        have hcomp : (MvPolynomial.aeval ![(y₀ : QbarP), (x₀ : QbarP)]).comp swapEquivQbarP.toAlgHom =
            MvPolynomial.aeval ![(x₀ : QbarP), (y₀ : QbarP)] := by
          apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [swapEquivQbarP]
        exact (AlgHom.congr_fun hcomp (toAlgClosure g)).trans hg0_qbar
      have hdY' : MvPolynomial.eval ![(y₀ : QbarP), (x₀ : QbarP)] (MvPolynomial.pderiv 1 (toAlgClosure g')) ≠ 0 := by
        have hp_sw : MvPolynomial.pderiv 1 (toAlgClosure g') =
            swapEquivQbarP (MvPolynomial.pderiv 0 (toAlgClosure g)) := by
          rw [hto]
          unfold swapEquivQbarP
          rw [MvPolynomial.renameEquiv_apply, MvPolynomial.renameEquiv_apply]
          have h := MvPolynomial.pderiv_rename (Equiv.swap (0 : Fin 2) 1).injective
            (0 : Fin 2) (toAlgClosure g)
          simpa [Equiv.swap_apply_left] using h
        rw [hp_sw]
        have hcomp : (MvPolynomial.aeval ![(y₀ : QbarP), (x₀ : QbarP)]).comp swapEquivQbarP.toAlgHom =
            MvPolynomial.aeval ![(x₀ : QbarP), (y₀ : QbarP)] := by
          apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [swapEquivQbarP]
        change ((MvPolynomial.aeval ![(y₀ : QbarP), (x₀ : QbarP)]).comp swapEquivQbarP.toAlgHom) _ ≠ 0
        rw [hcomp]
        change MvPolynomial.eval ![(x₀ : QbarP), (y₀ : QbarP)] (MvPolynomial.pderiv 0 (toAlgClosure g)) ≠ 0
        rw [hpderiv_cast 0]
        exact Int.cast_ne_zero.mpr hdX
      have hbp' : ∀ t : QbarP, ¬(B.eval t = 0 ∧ A.eval t = 0 ∧ C.eval t = 0) :=
        fun t ⟨h1, h2, h3⟩ => hbp t ⟨h2, h1, h3⟩
      obtain ⟨t₀, hCt₀, hBt₀, hAt₀⟩ := exists_finite_param_root_of_dY_ne_zero
        hg' hdegX' hdegY' hB_deg hA_deg hC_deg hC_ne hbp' (Or.inr htr_σ) hadj' hon' hg0' hdY'
        (by rw [hB_coeff_m, hC_coeff_m]; exact hBCc_ne)
      exact ⟨t₀, hCt₀, hAt₀, hBt₀⟩
    · have hdY_q : MvPolynomial.eval ![(x₀ : QbarP), (y₀ : QbarP)] (MvPolynomial.pderiv 1 (toAlgClosure g)) ≠ 0 := by
        rw [hpderiv_cast 1]; exact Int.cast_ne_zero.mpr hdY
      exact exists_finite_param_root_of_dY_ne_zero
        hg hdegX hdegY hA_deg hB_deg hC_deg hC_ne hbp (Or.inl htr_σ) hadj_σ hon_σ hg0_qbar hdY_q
        (by rw [hA_coeff_m, hC_coeff_m]; exact hACc_ne)
  rcases hex_t₀ with ⟨t₀, hCt₀, hAt₀, hBt₀⟩
  exact ⟨m, A, B, C, t₀, hm_pos, hm_le, hA_deg, hB_deg, hC_deg, hC_ne, hbp, Or.inl htr_σ,
    hadj_σ, hon_σ, hCt₀, (div_eq_iff hCt₀).mpr hAt₀, (div_eq_iff hCt₀).mpr hBt₀⟩

end Smale5
