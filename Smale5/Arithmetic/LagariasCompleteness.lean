import Smale5.Arithmetic.LagariasCompose

/-! # Completeness of the Lagarias certificates

From a solution of the quadratic equation, construct a graph of form and residue
calculations. The bounds on the number of nodes and the widths of their entries control
the certificate length.
-/

namespace Smale5

/-! ### 1. Small-Coefficient Bézout and Algebra Helpers -/

/-- Bézout identity with coefficients bounded by `|b| + 1` and `|a| + 1`. -/
theorem exists_small_bezout (a b : ℤ) (ha : a ≠ 0) :
    ∃ x y : ℤ, x * a + y * b = (Int.gcd a b : ℤ) ∧ |x| ≤ |b| + 1 ∧ |y| ≤ |a| + 1 := by
  set g : ℤ := (Int.gcd a b : ℤ)
  have hg_pos : 0 < g := Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_left b ha)
  by_cases hb : b = 0
  · subst hb
    have hga : g = |a| := by
      dsimp only [g]; rw [Int.gcd_zero_right]; exact Int.natCast_natAbs a
    refine ⟨if 0 < a then 1 else -1, 0, ?_, ?_, ?_⟩
    · split_ifs with h
      · rw [one_mul, zero_mul, add_zero, hga, abs_of_pos h]
      · rw [neg_one_mul, zero_mul, add_zero, hga, abs_of_neg (by omega)]
    · split_ifs <;> simp
    · simp; linarith [abs_nonneg a]
  · have hda : g ∣ a := Int.gcd_dvd_left a b
    have hdb : g ∣ b := Int.gcd_dvd_right a b
    set a' := a / g
    set b' := b / g
    have ha' : g * a' = a := Int.mul_ediv_cancel' hda
    have hb' : g * b' = b := Int.mul_ediv_cancel' hdb
    have hb'_ne : b' ≠ 0 := by intro h; rw [h, mul_zero] at hb'; exact hb hb'.symm
    have hb'_pos : 0 < |b'| := abs_pos.mpr hb'_ne
    set x0 := Int.gcdA a b
    set y0 := Int.gcdB a b
    have h0 : x0 * a + y0 * b = g := by
      have := Int.gcd_eq_gcd_ab a b; linarith
    -- Reduce `x0` modulo `|b'|`
    set x := x0 % |b'|
    set q := x0 / |b'|
    have hx_lo : 0 ≤ x := Int.emod_nonneg x0 (ne_of_gt hb'_pos)
    have hx_hi : x < |b'| := Int.emod_lt_of_pos x0 hb'_pos
    have hx_eq : |b'| * q + x = x0 := Int.mul_ediv_add_emod x0 |b'|
    set sgn : ℤ := if 0 < b' then 1 else -1
    have hsgn : sgn * b' = |b'| := by
      dsimp only [sgn]; split_ifs with h
      · rw [one_mul, abs_of_pos h]
      · rw [neg_one_mul, abs_of_neg (by omega)]
    set y := y0 + sgn * q * a'
    have hxy : x * a + y * b = g := by
      have h1 : (x0 - x) * a = (sgn * q * a') * b := by
        have hx0x : x0 - x = sgn * q * b' := by linear_combination -hx_eq - q * hsgn
        rw [hx0x, ← ha', ← hb']; ring
      dsimp only [y]; linarith
    have hb'_le : |b'| ≤ |b| := by
      have : |g * b'| = |b| := by rw [hb']
      rw [abs_mul, abs_of_pos hg_pos] at this
      nlinarith [abs_nonneg b']
    have ha'_le : |a'| ≤ |a| := by
      have : |g * a'| = |a| := by rw [ha']
      rw [abs_mul, abs_of_pos hg_pos] at this
      nlinarith [abs_nonneg a']
    have hx_bd : |x| ≤ |b| + 1 := by rw [abs_of_nonneg hx_lo]; omega
    have hy_bd : |y| ≤ |a| + 1 := by
      have hmul : |y| * |b| = |g - x * a| := by
        rw [← abs_mul]; congr 1; linarith
      have htri : |g - x * a| ≤ g + x * |a| := by
        have h1 := abs_sub g (x * a)
        rw [abs_of_pos hg_pos, abs_mul, abs_of_nonneg hx_lo] at h1
        exact h1
      have hg_le : g ≤ |b| := by
        obtain ⟨k, hk⟩ := hdb
        have hk_ne : k ≠ 0 := by intro h; rw [h, mul_zero] at hk; exact hb hk
        have hbk : |b| = g * |k| := by rw [hk, abs_mul, abs_of_pos hg_pos]
        have hk1 : 1 ≤ |k| := by have := abs_pos.mpr hk_ne; omega
        nlinarith
      have hxa : x * |a| ≤ |b'| * |a| := mul_le_mul_of_nonneg_right (le_of_lt hx_hi) (abs_nonneg a)
      have hba : |b'| * |a| = |b| * |a'| := by
        have h1 : g * (|b'| * |a|) = g * (|b| * |a'|) := by
          have ha_eq : |a| = g * |a'| := by rw [← ha', abs_mul, abs_of_pos hg_pos]
          have hb_eq : |b| = g * |b'| := by rw [← hb', abs_mul, abs_of_pos hg_pos]
          rw [ha_eq, hb_eq]; ring
        exact mul_left_cancel₀ (ne_of_gt hg_pos) h1
      have hle : |y| * |b| ≤ (|a'| + 1) * |b| := by linarith
      have hb_pos : 0 < |b| := abs_pos.mpr hb
      have : |y| ≤ |a'| + 1 := by nlinarith
      omega
    exact ⟨x, y, hxy, hx_bd, hy_bd⟩

/-- For `R : FormRep D` with `D` non-square, `R.f.a ≠ 0`. -/
theorem FormRep.a_ne_zero {D : ℤ} (hns : ¬ IsSquare D) (R : FormRep D) : R.f.a ≠ 0 := by
  intro ha0
  have hd := R.disc
  rw [ha0, zero_mul, sub_zero] at hd
  exact hns ⟨R.f.beta, by rw [← sq, hd]⟩

/-- For `R : FormRep D` with `D > 0` non-square, `quadVal D R.u R.v ≠ 0`. -/
theorem FormRep.quadVal_ne_zero {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D) (R : FormRep D) :
    quadVal D R.u R.v ≠ 0 := by
  intro h0
  have hmul := quadVal_mul_conj (le_of_lt hD) R.u R.v
  rw [h0, zero_mul, R.ha] at hmul
  have ha0 : (R.f.a : ℝ) = 0 := hmul.symm
  exact R.a_ne_zero hns (Int.cast_eq_zero.mp ha0)

/-- Applying `SL2Step.shift k` leaves `quadVal` unchanged. -/
theorem FormRep.applyStep_shift_quadVal {D : ℤ} (R : FormRep D) (k : ℤ) :
    quadVal D (R.applyStep (SL2Step.shift k)).u (R.applyStep (SL2Step.shift k)).v =
      quadVal D R.u R.v := by
  unfold FormRep.applyStep FormRep.act SL2Step.shift quadVal
  dsimp only
  simp only [mul_one, mul_zero, add_zero]

/-- Applying `SL2Step.negStep` negates `quadVal`. -/
theorem FormRep.applyStep_neg_quadVal {D : ℤ} (R : FormRep D) :
    quadVal D (R.applyStep SL2Step.negStep).u (R.applyStep SL2Step.negStep).v =
      -quadVal D R.u R.v := by
  unfold FormRep.applyStep FormRep.act SL2Step.negStep quadVal
  dsimp only
  push_cast; ring

/-- Applying any `SL2Step` `T` scales `quadVal` by `(a * t11 + (β + √D) * t21) / a`. -/
theorem FormRep.applyStep_quadVal_mul {D : ℤ} (hD : 0 ≤ D) (R : FormRep D) (T : SL2Step) :
    (R.f.a : ℝ) * quadVal D (R.applyStep T).u (R.applyStep T).v =
      ((R.f.a : ℝ) * (T.t11 : ℝ) + ((R.f.beta : ℝ) + Real.sqrt (D : ℝ)) * (T.t21 : ℝ)) *
        quadVal D R.u R.v := by
  have h1 : quadVal D (R.applyStep T).u (R.applyStep T).v =
      (T.t11 : ℝ) * quadVal D R.u R.v + (T.t21 : ℝ) * quadVal D R.r R.s := by
    unfold FormRep.applyStep FormRep.act quadVal; dsimp only; push_cast; ring
  rw [h1, mul_add]
  have h2 := R.mul_r_s hD
  calc (R.f.a : ℝ) * ((T.t11 : ℝ) * quadVal D R.u R.v) +
        (R.f.a : ℝ) * ((T.t21 : ℝ) * quadVal D R.r R.s)
      = (R.f.a : ℝ) * (T.t11 : ℝ) * quadVal D R.u R.v +
        (T.t21 : ℝ) * ((R.f.a : ℝ) * quadVal D R.r R.s) := by ring
    _ = (R.f.a : ℝ) * (T.t11 : ℝ) * quadVal D R.u R.v +
        (T.t21 : ℝ) * (((R.f.beta : ℝ) + Real.sqrt (D : ℝ)) * quadVal D R.u R.v) := by rw [h2]
    _ = ((R.f.a : ℝ) * (T.t11 : ℝ) + ((R.f.beta : ℝ) + Real.sqrt (D : ℝ)) * (T.t21 : ℝ)) *
        quadVal D R.u R.v := by ring

/-- Algebraic norm identity for the twist multiplier `a * t11 + (β ± √D) * t21`. -/
theorem twist_multiplier_norm {D : ℤ} (hD : 0 ≤ D) (R : FormRep D) (T : SL2Step) :
    ((R.f.a : ℝ) * (T.t11 : ℝ) + ((R.f.beta : ℝ) + Real.sqrt (D : ℝ)) * (T.t21 : ℝ)) *
    ((R.f.a : ℝ) * (T.t11 : ℝ) + ((R.f.beta : ℝ) - Real.sqrt (D : ℝ)) * (T.t21 : ℝ)) =
      (R.f.a : ℝ) * ((R.applyStep T).f.a : ℝ) := by
  have hsq : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (by exact_mod_cast hD)
  have hdisc : (R.f.beta : ℝ) ^ 2 - (R.f.a : ℝ) * (R.f.c : ℝ) = (D : ℝ) := by exact_mod_cast R.disc
  have ha' : ((R.applyStep T).f.a : ℝ) =
      (R.f.a : ℝ) * (T.t11 : ℝ) ^ 2 + 2 * (R.f.beta : ℝ) * (T.t11 : ℝ) * (T.t21 : ℝ) +
      (R.f.c : ℝ) * (T.t21 : ℝ) ^ 2 := by
    unfold FormRep.applyStep FormRep.act actForm; dsimp only; push_cast; ring
  rw [ha']
  nlinarith

/-! ### 2. `quadVal` Bounds Under Twists and Fast Reduction -/

/-- Bounds on `|quadVal(R.applyStep T)| / |quadVal(R)|` when `R` is reduced and `T.maxAbs ≤ B`. -/
theorem quadVal_twist_bounds {D B : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D) (hB : 1 ≤ B)
    (R : FormRep D) (hr : IsReduced D R.f) (T : SL2Step) (hT : T.maxAbs ≤ B) :
    |quadVal D R.u R.v| / (3 * (B : ℝ) * Real.sqrt (D : ℝ)) ≤
      |quadVal D (R.applyStep T).u (R.applyStep T).v| ∧
    |quadVal D (R.applyStep T).u (R.applyStep T).v| ≤
      4 * (B : ℝ) * Real.sqrt (D : ℝ) * |quadVal D R.u R.v| := by
  have hsqD_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hD)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hsD_lt : (isqrtZ D : ℝ) < Real.sqrt (D : ℝ) := isqrtZ_lt_sqrt hD hns
  have ha_ne : R.f.a ≠ 0 := R.a_ne_zero hns
  have ha_ge1 : (1 : ℝ) ≤ |(R.f.a : ℝ)| := by
    have : (1 : ℤ) ≤ |R.f.a| := by have := abs_pos.mpr ha_ne; omega
    exact_mod_cast this
  have ha_le : |(R.f.a : ℝ)| ≤ 2 * Real.sqrt (D : ℝ) := by
    have h1 : |R.f.a| ≤ 2 * isqrtZ D := by
      have := hr.2.2.2.2; have := hr.2.2.1; omega
    have h1R : |(R.f.a : ℝ)| ≤ 2 * (isqrtZ D : ℝ) := by exact_mod_cast h1
    linarith
  have hb_pos : (0 : ℝ) < (R.f.beta : ℝ) := by exact_mod_cast hr.2.1
  have hb_lt : (R.f.beta : ℝ) < Real.sqrt (D : ℝ) := by
    have : (R.f.beta : ℝ) ≤ (isqrtZ D : ℝ) := by exact_mod_cast hr.2.2.1
    linarith
  have ht11 : |(T.t11 : ℝ)| ≤ (B : ℝ) := by
    have : |T.t11| ≤ B := le_trans (le_max_left _ _) hT
    exact_mod_cast this
  have ht21 : |(T.t21 : ℝ)| ≤ (B : ℝ) := by
    have : |T.t21| ≤ B :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT))
    exact_mod_cast this
  set α : ℝ := (R.f.a : ℝ) * (T.t11 : ℝ) + ((R.f.beta : ℝ) + Real.sqrt (D : ℝ)) * (T.t21 : ℝ)
  set αbar : ℝ := (R.f.a : ℝ) * (T.t11 : ℝ) + ((R.f.beta : ℝ) - Real.sqrt (D : ℝ)) * (T.t21 : ℝ)
  have hmul := R.applyStep_quadVal_mul (le_of_lt hD) T
  have hnorm := twist_multiplier_norm (le_of_lt hD) R T
  have hα_abs : |α| ≤ 4 * (B : ℝ) * Real.sqrt (D : ℝ) := by
    have h1 : |α| ≤ |(R.f.a : ℝ) * (T.t11 : ℝ)| + |((R.f.beta : ℝ) + Real.sqrt (D : ℝ)) * (T.t21 : ℝ)| :=
      abs_add_le _ _
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < (R.f.beta : ℝ) + Real.sqrt (D : ℝ))] at h1
    have h2 : |(R.f.a : ℝ)| * |(T.t11 : ℝ)| ≤ 2 * Real.sqrt (D : ℝ) * (B : ℝ) :=
      mul_le_mul ha_le ht11 (abs_nonneg _) (by positivity)
    have h3 : ((R.f.beta : ℝ) + Real.sqrt (D : ℝ)) * |(T.t21 : ℝ)| ≤ 2 * Real.sqrt (D : ℝ) * (B : ℝ) :=
      mul_le_mul (by linarith) ht21 (abs_nonneg _) (by positivity)
    linarith
  have hαbar_abs : |αbar| ≤ 3 * (B : ℝ) * Real.sqrt (D : ℝ) := by
    have h1 : |αbar| ≤ |(R.f.a : ℝ) * (T.t11 : ℝ)| + |((R.f.beta : ℝ) - Real.sqrt (D : ℝ)) * (T.t21 : ℝ)| :=
      abs_add_le _ _
    rw [abs_mul, abs_mul] at h1
    have hdiff : |(R.f.beta : ℝ) - Real.sqrt (D : ℝ)| ≤ Real.sqrt (D : ℝ) := by
      rw [abs_le]; constructor <;> linarith
    have h2 : |(R.f.a : ℝ)| * |(T.t11 : ℝ)| ≤ 2 * Real.sqrt (D : ℝ) * (B : ℝ) :=
      mul_le_mul ha_le ht11 (abs_nonneg _) (by positivity)
    have h3 : |(R.f.beta : ℝ) - Real.sqrt (D : ℝ)| * |(T.t21 : ℝ)| ≤ Real.sqrt (D : ℝ) * (B : ℝ) :=
      mul_le_mul hdiff ht21 (abs_nonneg _) (by positivity)
    linarith
  have ha'_ge1 : (1 : ℝ) ≤ |((R.applyStep T).f.a : ℝ)| := by
    have hne : (R.applyStep T).f.a ≠ 0 := (R.applyStep T).a_ne_zero hns
    have : (1 : ℤ) ≤ |(R.applyStep T).f.a| := by have := abs_pos.mpr hne; omega
    exact_mod_cast this
  have hprod_abs : |α| * |αbar| = |(R.f.a : ℝ)| * |((R.applyStep T).f.a : ℝ)| := by
    rw [← abs_mul, hnorm, abs_mul]
  have hα_lo : |(R.f.a : ℝ)| ≤ |α| * (3 * (B : ℝ) * Real.sqrt (D : ℝ)) := by
    calc |(R.f.a : ℝ)| = |(R.f.a : ℝ)| * 1 := (mul_one _).symm
      _ ≤ |(R.f.a : ℝ)| * |((R.applyStep T).f.a : ℝ)| :=
          mul_le_mul_of_nonneg_left ha'_ge1 (abs_nonneg _)
      _ = |α| * |αbar| := hprod_abs.symm
      _ ≤ |α| * (3 * (B : ℝ) * Real.sqrt (D : ℝ)) :=
          mul_le_mul_of_nonneg_left hαbar_abs (abs_nonneg _)
  have hmul_abs : |(R.f.a : ℝ)| * |quadVal D (R.applyStep T).u (R.applyStep T).v| =
      |α| * |quadVal D R.u R.v| := by
    rw [← abs_mul, hmul, abs_mul]
  constructor
  · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (B : ℝ) * Real.sqrt (D : ℝ))]
    have h1 : |(R.f.a : ℝ)| * |quadVal D R.u R.v| ≤
        |(R.f.a : ℝ)| * (|quadVal D (R.applyStep T).u (R.applyStep T).v| *
          (3 * (B : ℝ) * Real.sqrt (D : ℝ))) := by
      calc |(R.f.a : ℝ)| * |quadVal D R.u R.v|
          ≤ (|α| * (3 * (B : ℝ) * Real.sqrt (D : ℝ))) * |quadVal D R.u R.v| :=
            mul_le_mul_of_nonneg_right hα_lo (abs_nonneg _)
        _ = (|α| * |quadVal D R.u R.v|) * (3 * (B : ℝ) * Real.sqrt (D : ℝ)) := by ring
        _ = (|(R.f.a : ℝ)| * |quadVal D (R.applyStep T).u (R.applyStep T).v|) *
            (3 * (B : ℝ) * Real.sqrt (D : ℝ)) := by rw [hmul_abs]
        _ = |(R.f.a : ℝ)| * (|quadVal D (R.applyStep T).u (R.applyStep T).v| *
            (3 * (B : ℝ) * Real.sqrt (D : ℝ))) := by ring
    exact le_of_mul_le_mul_left h1 (by linarith)
  · calc |quadVal D (R.applyStep T).u (R.applyStep T).v|
        ≤ |(R.f.a : ℝ)| * |quadVal D (R.applyStep T).u (R.applyStep T).v| :=
          le_mul_of_one_le_left (abs_nonneg _) ha_ge1
      _ = |α| * |quadVal D R.u R.v| := hmul_abs
      _ ≤ (4 * (B : ℝ) * Real.sqrt (D : ℝ)) * |quadVal D R.u R.v| :=
          mul_le_mul_of_nonneg_right hα_abs (abs_nonneg _)

/-- Phase 2 reduction with explicit `quadVal` bounds: when `|R.f.a| ≤ 2 * isqrtZ D + 1`,
at most 2 steps reach a reduced form with `quadVal` within factor `2 * √D`. -/
theorem exists_phase2_reduce_quadVal {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D)
    (R : FormRep D) (ha_ne : R.f.a ≠ 0) (ha_le : |R.f.a| ≤ 2 * isqrtZ D + 1) :
    ∃ ts : List SL2Step, ts.length ≤ 2 ∧
      IsReduced D (R.applySteps ts).f ∧
      (∀ T ∈ ts, T.maxAbs ≤ |R.f.beta| + 4 * D + 4) ∧
      |quadVal D R.u R.v| / (2 * Real.sqrt (D : ℝ)) ≤
        |quadVal D (R.applySteps ts).u (R.applySteps ts).v| ∧
      |quadVal D (R.applySteps ts).u (R.applySteps ts).v| ≤
        2 * Real.sqrt (D : ℝ) * |quadVal D R.u R.v| := by
  have hsD_pos : 1 ≤ isqrtZ D := isqrtZ_pos hD
  have hsqD_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hD)
  have hsqD_ge1 : (1 : ℝ) ≤ Real.sqrt (D : ℝ) := by
    have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
    exact Real.one_le_sqrt.mpr this
  have hsD_lt : (isqrtZ D : ℝ) < Real.sqrt (D : ℝ) := isqrtZ_lt_sqrt hD hns
  have ha_pos : 0 < |R.f.a| := abs_pos.mpr ha_ne
  set aAbs := |R.f.a|
  set m := (isqrtZ D - R.f.beta) / aAbs
  set k := if 0 < R.f.a then m else -m
  set R1 := R.applyStep (SL2Step.shift k)
  have ha1 : R1.f.a = R.f.a := by
    unfold R1 FormRep.applyStep FormRep.act SL2Step.shift actForm; dsimp only; ring
  have hqv1 : quadVal D R1.u R1.v = quadVal D R.u R.v := R.applyStep_shift_quadVal k
  have hb1 : R1.f.beta = R.f.beta + aAbs * m := by
    have hak : R.f.a * k = aAbs * m := by
      dsimp only [k, aAbs]
      split_ifs with hap
      · rw [abs_of_pos hap]
      · rw [abs_of_neg (by omega)]; ring
    unfold R1 FormRep.applyStep FormRep.act SL2Step.shift actForm; dsimp only; linarith
  have hrem := Int.mul_ediv_add_emod (isqrtZ D - R.f.beta) aAbs
  have hmod_lo := Int.emod_nonneg (isqrtZ D - R.f.beta) (ne_of_gt ha_pos)
  have hmod_hi := Int.emod_lt_of_pos (isqrtZ D - R.f.beta) ha_pos
  have hb1_le : R1.f.beta ≤ isqrtZ D := by dsimp only [m] at hb1; linarith
  have hb1_lo : isqrtZ D - aAbs < R1.f.beta := by dsimp only [m] at hb1; linarith
  have hk_bd : (SL2Step.shift k).maxAbs ≤ |R.f.beta| + 4 * D + 4 := by
    unfold SL2Step.maxAbs SL2Step.shift; dsimp only; simp only [abs_one, abs_zero]
    have hk_abs : |k| = |m| := by dsimp only [k]; split_ifs <;> simp [abs_neg]
    have hm_le : |m| ≤ |R.f.beta| + isqrtZ D + 1 := by
      have h1 : aAbs * |m| ≤ |isqrtZ D - R.f.beta| + aAbs := by
        have heq : aAbs * m = (isqrtZ D - R.f.beta) - (isqrtZ D - R.f.beta) % aAbs := by
          dsimp only [m]; linarith
        have htri : |aAbs * m| ≤ |isqrtZ D - R.f.beta| + |(isqrtZ D - R.f.beta) % aAbs| := by
          rw [heq]; exact abs_sub _ _
        rw [abs_mul, abs_of_pos ha_pos, abs_of_nonneg hmod_lo] at htri
        omega
      have htri2 : |isqrtZ D - R.f.beta| ≤ isqrtZ D + |R.f.beta| := by
        have := abs_sub (isqrtZ D) R.f.beta
        rwa [abs_of_pos (by omega : 0 < isqrtZ D)] at this
      have ha1_ge : 1 ≤ aAbs := by omega
      by_cases hm0 : |m| = 0
      · linarith [abs_nonneg R.f.beta]
      · have hmul : 1 * (|m| - 1) ≤ aAbs * (|m| - 1) :=
          mul_le_mul_of_nonneg_right ha1_ge (by have := abs_nonneg m; omega)
        linarith
    have hs_le_D : isqrtZ D ≤ D := by have := isqrtZ_sq_lt hD hns; nlinarith
    have hbn : 0 ≤ |R.f.beta| := abs_nonneg _
    change max 1 (max |k| (max 0 1)) ≤ |R.f.beta| + 4 * D + 4
    omega
  by_cases hred1 : 0 < R1.f.beta ∧ aAbs ≤ isqrtZ D + R1.f.beta
  · refine ⟨[SL2Step.shift k], by simp, ?_, ?_, ?_, ?_⟩
    · simp only [FormRep.applySteps]
      exact ⟨R1.disc, hred1.1, hb1_le, by change isqrtZ D - R1.f.beta < |R1.f.a|; rw [ha1]; omega,
        by change |R1.f.a| ≤ isqrtZ D + R1.f.beta; rw [ha1]; exact hred1.2⟩
    · intro T hT; simp only [List.mem_singleton] at hT; subst hT; exact hk_bd
    · simp only [FormRep.applySteps]; rw [hqv1]
      exact div_le_self (abs_nonneg _) (by linarith)
    · simp only [FormRep.applySteps]; rw [hqv1]
      exact le_mul_of_one_le_left (abs_nonneg _) (by linarith)
  · have ha_gt : isqrtZ D < aAbs := by
      by_contra hle; exact hred1 ⟨by omega, by omega⟩
    have hb1_lo2 : -isqrtZ D ≤ R1.f.beta := by omega
    have hb1_sq_lt : R1.f.beta ^ 2 < D := by
      have hsq : R1.f.beta ^ 2 ≤ (isqrtZ D) ^ 2 := by nlinarith
      linarith [isqrtZ_sq_lt hD hns]
    have hc1_ne : R1.f.c ≠ 0 := by
      intro hc0; have := R1.disc; rw [hc0, mul_zero, sub_zero] at this; linarith
    have hac1_neg : R1.f.a * R1.f.c < 0 := by linarith [R1.disc]
    have hc1_le : |R1.f.c| ≤ isqrtZ D := by
      have hprod : aAbs * |R1.f.c| = D - R1.f.beta ^ 2 := by
        rw [show aAbs = |R.f.a| from rfl, ← ha1, ← abs_mul, abs_of_neg hac1_neg]; linarith [R1.disc]
      have hD_hi := lt_isqrtZ_succ_sq hD
      have h1 : (isqrtZ D + 1) * |R1.f.c| ≤ aAbs * |R1.f.c| :=
        mul_le_mul_of_nonneg_right (by omega) (abs_nonneg _)
      have h2 : D - R1.f.beta ^ 2 < (isqrtZ D + 1) ^ 2 := by nlinarith [sq_nonneg R1.f.beta]
      nlinarith
    set R2 := R1.applyStep (SL2Step.rhoOf D R1.f)
    have ha2 : R2.f.a = R1.f.c := by
      unfold R2 FormRep.applyStep FormRep.act SL2Step.rhoOf actForm; dsimp only; ring
    have hc1_pos : 0 < |R1.f.c| := abs_pos.mpr hc1_ne
    set k2 := (isqrtZ D + R1.f.beta) / |R1.f.c|
    have hcq2 : R1.f.c * rhoQ D R1.f = |R1.f.c| * k2 := by
      unfold rhoQ; dsimp only [k2]
      split_ifs with hcp
      · rw [abs_of_pos hcp]
      · rw [abs_of_neg (by omega)]; ring
    have hb2 : R2.f.beta = |R1.f.c| * k2 - R1.f.beta := by
      unfold R2 FormRep.applyStep FormRep.act SL2Step.rhoOf actForm; dsimp only; linarith
    have hrem2 := Int.mul_ediv_add_emod (isqrtZ D + R1.f.beta) |R1.f.c|
    have hmod2_lo := Int.emod_nonneg (isqrtZ D + R1.f.beta) (ne_of_gt hc1_pos)
    have hmod2_hi := Int.emod_lt_of_pos (isqrtZ D + R1.f.beta) hc1_pos
    have hb2_le : R2.f.beta ≤ isqrtZ D := by dsimp only [k2] at hb2; linarith
    have hb2_lo : isqrtZ D - |R1.f.c| < R2.f.beta := by dsimp only [k2] at hb2; linarith
    have hb2_pos : 0 < R2.f.beta := by omega
    have hred2 : IsReduced D R2.f :=
      ⟨R2.disc, hb2_pos, hb2_le, by rw [ha2]; omega, by rw [ha2]; omega⟩
    have hrho_bd : (SL2Step.rhoOf D R1.f).maxAbs ≤ |R.f.beta| + 4 * D + 4 := by
      unfold SL2Step.maxAbs SL2Step.rhoOf; dsimp only; simp only [abs_zero, abs_neg, abs_one]
      have hq_abs : |rhoQ D R1.f| = |k2| := by
        unfold rhoQ; dsimp only [k2]; split_ifs <;> simp [abs_neg]
      have hk2_le : |k2| ≤ 2 * isqrtZ D := by
        have h1 : 0 ≤ isqrtZ D + R1.f.beta := by omega
        have hk2_nn : 0 ≤ k2 := Int.ediv_nonneg h1 (le_of_lt hc1_pos)
        rw [abs_of_nonneg hk2_nn]
        have h2 : |R1.f.c| * k2 ≤ 2 * isqrtZ D := by dsimp only [k2]; linarith
        have h3 : 1 ≤ |R1.f.c| := by omega
        nlinarith
      have hs_le_D : isqrtZ D ≤ D := by have := isqrtZ_sq_lt hD hns; nlinarith
      have hbn : 0 ≤ |R.f.beta| := abs_nonneg _
      change max 0 (max 1 (max 1 |rhoQ D R1.f|)) ≤ |R.f.beta| + 4 * D + 4
      omega
    -- `quadVal` of `R2`: `R2.u = R1.r`, `R2.v = R1.s`, so `a1 * quadVal(R2) = (β1 + √D) * quadVal(R1)`
    have hqv2_mul : (R1.f.a : ℝ) * quadVal D R2.u R2.v =
        ((R1.f.beta : ℝ) + Real.sqrt (D : ℝ)) * quadVal D R.u R.v := by
      have hu2 : R2.u = R1.r := by unfold R2 FormRep.applyStep FormRep.act SL2Step.rhoOf; dsimp only; ring
      have hv2 : R2.v = R1.s := by unfold R2 FormRep.applyStep FormRep.act SL2Step.rhoOf; dsimp only; ring
      rw [hu2, hv2, ← hqv1]
      exact R1.mul_r_s (le_of_lt hD)
    have hqv2_abs : |(R1.f.a : ℝ)| * |quadVal D R2.u R2.v| =
        |(R1.f.beta : ℝ) + Real.sqrt (D : ℝ)| * |quadVal D R.u R.v| := by
      rw [← abs_mul, hqv2_mul, abs_mul]
    have hb1_abs_lt : |(R1.f.beta : ℝ)| < Real.sqrt (D : ℝ) := by
      have : |R1.f.beta| ≤ isqrtZ D := abs_le.mpr ⟨hb1_lo2, hb1_le⟩
      have hR : |(R1.f.beta : ℝ)| ≤ (isqrtZ D : ℝ) := by exact_mod_cast this
      linarith
    have hbp_le : |(R1.f.beta : ℝ) + Real.sqrt (D : ℝ)| ≤ 2 * Real.sqrt (D : ℝ) := by
      have := abs_add_le (R1.f.beta : ℝ) (Real.sqrt (D : ℝ))
      rw [abs_of_pos hsqD_pos] at this; linarith
    have hbm_le : |(R1.f.beta : ℝ) - Real.sqrt (D : ℝ)| ≤ 2 * Real.sqrt (D : ℝ) := by
      have := abs_sub (R1.f.beta : ℝ) (Real.sqrt (D : ℝ))
      rw [abs_of_pos hsqD_pos] at this; linarith
    have ha1_ge1 : (1 : ℝ) ≤ |(R1.f.a : ℝ)| := by
      have : (1 : ℤ) ≤ |R1.f.a| := by rw [ha1]; omega
      exact_mod_cast this
    have hc1_ge1 : (1 : ℝ) ≤ |(R1.f.c : ℝ)| := by
      have : (1 : ℤ) ≤ |R1.f.c| := by omega
      exact_mod_cast this
    have hprod_b : |(R1.f.beta : ℝ) + Real.sqrt (D : ℝ)| * |(R1.f.beta : ℝ) - Real.sqrt (D : ℝ)| =
        |(R1.f.a : ℝ)| * |(R1.f.c : ℝ)| := by
      rw [← abs_mul, ← abs_mul]
      congr 1
      have hsq : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (by exact_mod_cast (le_of_lt hD))
      have hdisc : (R1.f.beta : ℝ) ^ 2 - (R1.f.a : ℝ) * (R1.f.c : ℝ) = (D : ℝ) := by exact_mod_cast R1.disc
      calc ((R1.f.beta : ℝ) + Real.sqrt (D : ℝ)) * ((R1.f.beta : ℝ) - Real.sqrt (D : ℝ))
          = (R1.f.beta : ℝ) ^ 2 - Real.sqrt (D : ℝ) ^ 2 := by ring
        _ = (R1.f.beta : ℝ) ^ 2 - (D : ℝ) := by rw [hsq]
        _ = (R1.f.a : ℝ) * (R1.f.c : ℝ) := by linarith
    refine ⟨[SL2Step.shift k, SL2Step.rhoOf D R1.f], by simp,
      by simpa only [FormRep.applySteps] using hred2, ?_, ?_, ?_⟩
    · intro T hT
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl
      · exact hk_bd
      · exact hrho_bd
    · simp only [FormRep.applySteps]
      change |quadVal D R.u R.v| / (2 * Real.sqrt (D : ℝ)) ≤ |quadVal D R2.u R2.v|
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt (D : ℝ))]
      have hbp_lo : |(R1.f.a : ℝ)| ≤ |(R1.f.beta : ℝ) + Real.sqrt (D : ℝ)| * (2 * Real.sqrt (D : ℝ)) := by
        calc |(R1.f.a : ℝ)| = |(R1.f.a : ℝ)| * 1 := (mul_one _).symm
          _ ≤ |(R1.f.a : ℝ)| * |(R1.f.c : ℝ)| := mul_le_mul_of_nonneg_left hc1_ge1 (abs_nonneg _)
          _ = |(R1.f.beta : ℝ) + Real.sqrt (D : ℝ)| * |(R1.f.beta : ℝ) - Real.sqrt (D : ℝ)| := hprod_b.symm
          _ ≤ |(R1.f.beta : ℝ) + Real.sqrt (D : ℝ)| * (2 * Real.sqrt (D : ℝ)) :=
              mul_le_mul_of_nonneg_left hbm_le (abs_nonneg _)
      have h1 : |(R1.f.a : ℝ)| * |quadVal D R.u R.v| ≤
          |(R1.f.a : ℝ)| * (|quadVal D R2.u R2.v| * (2 * Real.sqrt (D : ℝ))) := by
        calc |(R1.f.a : ℝ)| * |quadVal D R.u R.v|
            ≤ (|(R1.f.beta : ℝ) + Real.sqrt (D : ℝ)| * (2 * Real.sqrt (D : ℝ))) * |quadVal D R.u R.v| :=
              mul_le_mul_of_nonneg_right hbp_lo (abs_nonneg _)
          _ = (|(R1.f.beta : ℝ) + Real.sqrt (D : ℝ)| * |quadVal D R.u R.v|) * (2 * Real.sqrt (D : ℝ)) := by ring
          _ = (|(R1.f.a : ℝ)| * |quadVal D R2.u R2.v|) * (2 * Real.sqrt (D : ℝ)) := by rw [hqv2_abs]
          _ = |(R1.f.a : ℝ)| * (|quadVal D R2.u R2.v| * (2 * Real.sqrt (D : ℝ))) := by ring
      exact le_of_mul_le_mul_left h1 (by linarith)
    · simp only [FormRep.applySteps]
      change |quadVal D R2.u R2.v| ≤ 2 * Real.sqrt (D : ℝ) * |quadVal D R.u R.v|
      calc |quadVal D R2.u R2.v|
          ≤ |(R1.f.a : ℝ)| * |quadVal D R2.u R2.v| := le_mul_of_one_le_left (abs_nonneg _) ha1_ge1
        _ = |(R1.f.beta : ℝ) + Real.sqrt (D : ℝ)| * |quadVal D R.u R.v| := hqv2_abs
        _ ≤ 2 * Real.sqrt (D : ℝ) * |quadVal D R.u R.v| :=
            mul_le_mul_of_nonneg_right hbp_le (abs_nonneg _)

/-- Fast Euclidean reduction with telescoping `quadVal` bounds. -/
theorem exists_fast_reduce_quadVal {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D) (R : FormRep D)
    (ha_ne : R.f.a ≠ 0) :
    ∃ ts : List SL2Step,
      ts.length ≤ 2 * Nat.log 2 R.f.a.natAbs + 4 ∧
      IsReduced D (R.applySteps ts).f ∧
      (∀ T ∈ ts, T.maxAbs ≤ |R.f.a| + |R.f.beta| + 4 * D + 6) ∧
      |quadVal D R.u R.v| / (2 * Real.sqrt (D : ℝ) * |(R.f.a : ℝ)|) ≤
        |quadVal D (R.applySteps ts).u (R.applySteps ts).v| ∧
      |quadVal D (R.applySteps ts).u (R.applySteps ts).v| ≤
        2 * Real.sqrt (D : ℝ) * |quadVal D R.u R.v| := by
  have hsqD_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hD)
  suffices haux : ∀ n : ℕ, ∀ R : FormRep D, R.f.a ≠ 0 → R.f.a.natAbs ≤ n →
      ∃ ts : List SL2Step,
        ts.length ≤ 2 * Nat.log 2 R.f.a.natAbs + 4 ∧
        IsReduced D (R.applySteps ts).f ∧
        (∀ T ∈ ts, T.maxAbs ≤ |R.f.a| + |R.f.beta| + 4 * D + 6) ∧
        |quadVal D R.u R.v| / (2 * Real.sqrt (D : ℝ) * |(R.f.a : ℝ)|) ≤
          |quadVal D (R.applySteps ts).u (R.applySteps ts).v| ∧
        |quadVal D (R.applySteps ts).u (R.applySteps ts).v| ≤
          2 * Real.sqrt (D : ℝ) * |quadVal D R.u R.v| by
    exact haux R.f.a.natAbs R ha_ne (le_refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro R ha_ne hle
    by_cases hbig : 2 * isqrtZ D + 1 < |R.f.a|
    · have ⟨ha_half, hsteps_bd⟩ := euclidHalfSteps_abs_a_lt hD hns R hbig
      set R1 := R.applySteps (euclidHalfSteps R.f)
      have ha1_ne : R1.f.a ≠ 0 := R1.a_ne_zero hns
      set aAbs := |R.f.a|
      set m := (R.f.beta + aAbs / 2) / aAbs
      set k := if 0 < R.f.a then -m else m
      set Rs := R.applyStep (SL2Step.shift k)
      have hRs_a : Rs.f.a = R.f.a := by
        unfold Rs FormRep.applyStep FormRep.act SL2Step.shift actForm; dsimp only; ring
      have hR1_eq : R1 = Rs.applyStep SL2Step.swap := rfl
      have hRs_qv : quadVal D Rs.u Rs.v = quadVal D R.u R.v := R.applyStep_shift_quadVal k
      have hRs_b_le : |Rs.f.beta| ≤ aAbs / 2 := by
        have hshift_b : Rs.f.beta = R.f.beta + R.f.a * k := by
          unfold Rs FormRep.applyStep FormRep.act SL2Step.shift actForm; dsimp only; ring
        have hak : R.f.a * k = -(aAbs * m) := by
          dsimp only [k, aAbs]
          split_ifs with hap
          · rw [abs_of_pos hap]; ring
          · rw [abs_of_neg (by omega)]; ring
        have ha_pos : 0 < aAbs := abs_pos.mpr ha_ne
        have hrem := Int.mul_ediv_add_emod (R.f.beta + aAbs / 2) aAbs
        have hmod_lo := Int.emod_nonneg (R.f.beta + aAbs / 2) (ne_of_gt ha_pos)
        have hmod_hi := Int.emod_lt_of_pos (R.f.beta + aAbs / 2) ha_pos
        rw [hshift_b, hak]
        have hval : R.f.beta + -(aAbs * m) = (R.f.beta + aAbs / 2) % aAbs - aAbs / 2 := by
          dsimp only [m]; linarith
        rw [hval]
        exact abs_le.mpr ⟨by omega, by omega⟩
      have hb1_le : |R1.f.beta| ≤ |R.f.a| / 2 := by
        have hswap_b : R1.f.beta = -Rs.f.beta := by
          rw [hR1_eq]; unfold FormRep.applyStep FormRep.act SL2Step.swap actForm; dsimp only; ring
        rw [hswap_b, abs_neg]; exact hRs_b_le
      have hR1_a_eq : R1.f.a = Rs.f.c := by
        rw [hR1_eq]; unfold FormRep.applyStep FormRep.act SL2Step.swap actForm; dsimp only; ring
      -- `quadVal` step bounds for `R → R1`: `|a1| / |a| ≤ |qv(R1)| / |qv(R)| ≤ 1`
      have hqv1_mul : (R.f.a : ℝ) * quadVal D R1.u R1.v =
          ((Rs.f.beta : ℝ) + Real.sqrt (D : ℝ)) * quadVal D R.u R.v := by
        have hu1 : R1.u = Rs.r := by rw [hR1_eq]; unfold FormRep.applyStep FormRep.act SL2Step.swap; dsimp only; ring
        have hv1 : R1.v = Rs.s := by rw [hR1_eq]; unfold FormRep.applyStep FormRep.act SL2Step.swap; dsimp only; ring
        rw [hu1, hv1, ← hRs_a, ← hRs_qv]
        exact Rs.mul_r_s (le_of_lt hD)
      have hqv1_abs : |(R.f.a : ℝ)| * |quadVal D R1.u R1.v| =
          |(Rs.f.beta : ℝ) + Real.sqrt (D : ℝ)| * |quadVal D R.u R.v| := by
        rw [← abs_mul, hqv1_mul, abs_mul]
      have hsqD_half : Real.sqrt (D : ℝ) ≤ |(R.f.a : ℝ)| / 2 := by
        have h1 : Real.sqrt (D : ℝ) < (isqrtZ D : ℝ) + 1 := sqrt_lt_isqrtZ_succ hD
        have h2 : 2 * (isqrtZ D + 1) ≤ |R.f.a| := by omega
        have h2R : 2 * ((isqrtZ D : ℝ) + 1) ≤ |(R.f.a : ℝ)| := by exact_mod_cast h2
        linarith
      have hRs_b_half : |(Rs.f.beta : ℝ)| ≤ |(R.f.a : ℝ)| / 2 := by
        have h1 : 2 * |Rs.f.beta| ≤ |R.f.a| := by omega
        have h1R : 2 * |(Rs.f.beta : ℝ)| ≤ |(R.f.a : ℝ)| := by exact_mod_cast h1
        linarith
      have hbp_le_a : |(Rs.f.beta : ℝ) + Real.sqrt (D : ℝ)| ≤ |(R.f.a : ℝ)| := by
        have := abs_add_le (Rs.f.beta : ℝ) (Real.sqrt (D : ℝ))
        rw [abs_of_pos hsqD_pos] at this; linarith
      have hbm_le_a : |(Rs.f.beta : ℝ) - Real.sqrt (D : ℝ)| ≤ |(R.f.a : ℝ)| := by
        have := abs_sub (Rs.f.beta : ℝ) (Real.sqrt (D : ℝ))
        rw [abs_of_pos hsqD_pos] at this; linarith
      have ha_posR : (0 : ℝ) < |(R.f.a : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr ha_ne)
      have ha1_posR : (0 : ℝ) < |(R1.f.a : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr ha1_ne)
      have hqv1_le : |quadVal D R1.u R1.v| ≤ |quadVal D R.u R.v| := by
        have h1 : |(R.f.a : ℝ)| * |quadVal D R1.u R1.v| ≤ |(R.f.a : ℝ)| * |quadVal D R.u R.v| := by
          rw [hqv1_abs]; exact mul_le_mul_of_nonneg_right hbp_le_a (abs_nonneg _)
        exact le_of_mul_le_mul_left h1 ha_posR
      have hprod_bs : |(Rs.f.beta : ℝ) + Real.sqrt (D : ℝ)| * |(Rs.f.beta : ℝ) - Real.sqrt (D : ℝ)| =
          |(R.f.a : ℝ)| * |(R1.f.a : ℝ)| := by
        rw [← abs_mul, ← abs_mul, hR1_a_eq, ← hRs_a]
        congr 1
        have hsq : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (by exact_mod_cast (le_of_lt hD))
        have hdisc : (Rs.f.beta : ℝ) ^ 2 - (Rs.f.a : ℝ) * (Rs.f.c : ℝ) = (D : ℝ) := by exact_mod_cast Rs.disc
        nlinarith
      have hqv1_lo : |quadVal D R.u R.v| / |(R.f.a : ℝ)| ≤ |quadVal D R1.u R1.v| / |(R1.f.a : ℝ)| := by
        rw [div_le_div_iff₀ ha_posR ha1_posR]
        have hbp_ge : |(R1.f.a : ℝ)| ≤ |(Rs.f.beta : ℝ) + Real.sqrt (D : ℝ)| := by
          have h1 : |(R.f.a : ℝ)| * |(R1.f.a : ℝ)| ≤
              |(R.f.a : ℝ)| * |(Rs.f.beta : ℝ) + Real.sqrt (D : ℝ)| := by
            calc |(R.f.a : ℝ)| * |(R1.f.a : ℝ)|
                = |(Rs.f.beta : ℝ) + Real.sqrt (D : ℝ)| * |(Rs.f.beta : ℝ) - Real.sqrt (D : ℝ)| :=
                  hprod_bs.symm
              _ ≤ |(Rs.f.beta : ℝ) + Real.sqrt (D : ℝ)| * |(R.f.a : ℝ)| :=
                  mul_le_mul_of_nonneg_left hbm_le_a (abs_nonneg _)
              _ = |(R.f.a : ℝ)| * |(Rs.f.beta : ℝ) + Real.sqrt (D : ℝ)| := mul_comm _ _
          exact le_of_mul_le_mul_left h1 ha_posR
        calc |quadVal D R.u R.v| * |(R1.f.a : ℝ)|
            ≤ |quadVal D R.u R.v| * |(Rs.f.beta : ℝ) + Real.sqrt (D : ℝ)| :=
              mul_le_mul_of_nonneg_left hbp_ge (abs_nonneg _)
          _ = |(Rs.f.beta : ℝ) + Real.sqrt (D : ℝ)| * |quadVal D R.u R.v| := mul_comm _ _
          _ = |(R.f.a : ℝ)| * |quadVal D R1.u R1.v| := hqv1_abs.symm
          _ = |quadVal D R1.u R1.v| * |(R.f.a : ℝ)| := mul_comm _ _
      have ha1_lt : R1.f.a.natAbs < R.f.a.natAbs := by
        have h1 : (R1.f.a.natAbs : ℤ) = |R1.f.a| := Int.natCast_natAbs _
        have h2 : (R.f.a.natAbs : ℤ) = |R.f.a| := Int.natCast_natAbs _
        have hpos : 0 < |R.f.a| := abs_pos.mpr ha_ne
        omega
      obtain ⟨ts2, hlen2, hred2, hbd2, hlo2, hhi2⟩ := ih R1.f.a.natAbs (by omega) R1 ha1_ne (le_refl _)
      refine ⟨euclidHalfSteps R.f ++ ts2, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.length_append]
        have hlen1 : (euclidHalfSteps R.f).length = 2 := rfl
        have hlog : Nat.log 2 R1.f.a.natAbs + 1 ≤ Nat.log 2 R.f.a.natAbs := by
          have h1 : (R1.f.a.natAbs : ℤ) = |R1.f.a| := Int.natCast_natAbs _
          have h2 : (R.f.a.natAbs : ℤ) = |R.f.a| := Int.natCast_natAbs _
          have h2le : 2 * R1.f.a.natAbs ≤ R.f.a.natAbs := by omega
          have h1pos : 0 < R1.f.a.natAbs := Int.natAbs_pos.mpr ha1_ne
          have hpow := Nat.pow_log_le_self 2 (ne_of_gt h1pos)
          have hpow2 : 2 ^ (Nat.log 2 R1.f.a.natAbs + 1) ≤ R.f.a.natAbs := by
            rw [pow_succ']; omega
          exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hpow2
        omega
      · rw [FormRep.applySteps_append]; exact hred2
      · intro T hT
        rcases List.mem_append.mp hT with h1 | h2
        · have hb := hsteps_bd T h1
          have ha_pos : 0 < |R.f.a| := abs_pos.mpr ha_ne
          have hbn : 0 ≤ |R.f.beta| := abs_nonneg _
          have hdiv_le : (|R.f.beta| + aAbs) / aAbs ≤ |R.f.beta| + aAbs :=
            Int.ediv_le_self aAbs (by omega)
          omega
        · have hb := hbd2 T h2
          have hbn : 0 ≤ |R.f.beta| := abs_nonneg _
          have ha_pos : 0 < |R.f.a| := abs_pos.mpr ha_ne
          omega
      · rw [FormRep.applySteps_append]
        calc |quadVal D R.u R.v| / (2 * Real.sqrt (D : ℝ) * |(R.f.a : ℝ)|)
            = (|quadVal D R.u R.v| / |(R.f.a : ℝ)|) / (2 * Real.sqrt (D : ℝ)) := by ring
          _ ≤ (|quadVal D R1.u R1.v| / |(R1.f.a : ℝ)|) / (2 * Real.sqrt (D : ℝ)) :=
              div_le_div_of_nonneg_right hqv1_lo (by positivity)
          _ = |quadVal D R1.u R1.v| / (2 * Real.sqrt (D : ℝ) * |(R1.f.a : ℝ)|) := by ring
          _ ≤ |quadVal D (R1.applySteps ts2).u (R1.applySteps ts2).v| := hlo2
      · rw [FormRep.applySteps_append]
        calc |quadVal D (R1.applySteps ts2).u (R1.applySteps ts2).v|
            ≤ 2 * Real.sqrt (D : ℝ) * |quadVal D R1.u R1.v| := hhi2
          _ ≤ 2 * Real.sqrt (D : ℝ) * |quadVal D R.u R.v| :=
              mul_le_mul_of_nonneg_left hqv1_le (by positivity)
    · push Not at hbig
      obtain ⟨ts, hlen, hred, hbd, hlo, hhi⟩ := exists_phase2_reduce_quadVal hD hns R ha_ne hbig
      have ha_ge1 : (1 : ℝ) ≤ |(R.f.a : ℝ)| := by
        have : (1 : ℤ) ≤ |R.f.a| := by have := abs_pos.mpr ha_ne; omega
        exact_mod_cast this
      refine ⟨ts, by omega, hred, ?_, ?_, hhi⟩
      · intro T hT; have := hbd T hT; have := abs_nonneg R.f.a; omega
      · calc |quadVal D R.u R.v| / (2 * Real.sqrt (D : ℝ) * |(R.f.a : ℝ)|)
            ≤ |quadVal D R.u R.v| / (2 * Real.sqrt (D : ℝ)) := by
              apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
              exact le_mul_of_one_le_right (by positivity) ha_ge1
          _ ≤ |quadVal D (R.applySteps ts).u (R.applySteps ts).v| := hlo

/-! ### 3. Walking `rho` / `rhoInv` and Halving-by-Squaring Orbit Construction -/

/-- Helper: walking `k` steps of `rho` from any reduced `R` inside `P`. -/
theorem exists_walk_rho {D M : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D) (hM : 0 < M)
    (P : DagPrefix D M) (idx : ℕ) (hidx : idx < P.reps.length)
    (hr : IsReduced D (P.reps[idx]'hidx).f) (k : ℕ) :
    ∃ (P' : DagPrefix D M) (idx' : ℕ) (hidx' : idx' < P'.reps.length)
      (hlen : P'.reps.length = P.reps.length + k),
      P'.maxAbs ≤ max P.maxAbs (12 * (D + M + 2) ^ 2 + 20) ∧
      P'.reps[idx']'hidx' = (P.reps[idx]'hidx).rhoIter k ∧
      (∀ j (hj : j < P.reps.length), P'.reps[j]'(by omega) = P.reps[j]'hj) := by
  induction k with
  | zero =>
    exact ⟨P, idx, hidx, by omega, le_max_left _ _, rfl, fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨P1, idx1, hidx1, hlen1, hmax1, hrep1, hpres1⟩ := ih
    set R1 := P1.reps[idx1]'hidx1
    have hr1 : IsReduced D R1.f := by
      rw [show R1 = (P.reps[idx]'hidx).rhoIter k from hrep1]
      exact FormRep.rhoIter_isReduced hD hns _ hr k
    set T := SL2Step.rhoOf D R1.f
    set P2 := P1.pushUnim hM idx1 hidx1 T
    have hT_bd : T.maxAbs ≤ 2 * isqrtZ D + 1 := by
      unfold T SL2Step.maxAbs SL2Step.rhoOf; dsimp only; simp only [abs_zero, abs_neg, abs_one]
      have hq : |rhoQ D R1.f| ≤ 2 * isqrtZ D := by
        unfold rhoQ
        have hc_ne := isReduced_c_ne_zero hD hns hr1
        have hc_pos : 0 < |R1.f.c| := abs_pos.mpr hc_ne
        have hb_pos := hr1.2.1
        have hb_le := hr1.2.2.1
        set q := (isqrtZ D + R1.f.beta) / |R1.f.c|
        have hq_nn : 0 ≤ q := Int.ediv_nonneg (by omega) (le_of_lt hc_pos)
        have hq_le : q ≤ 2 * isqrtZ D := by
          have hrem := Int.mul_ediv_add_emod (isqrtZ D + R1.f.beta) |R1.f.c|
          have hmlo := Int.emod_nonneg (isqrtZ D + R1.f.beta) (ne_of_gt hc_pos)
          have h1 : |R1.f.c| * q ≤ 2 * isqrtZ D := by dsimp only [q]; linarith
          nlinarith
        have h1 : |(if 0 < R1.f.c then q else -q)| = |q| := by split_ifs <;> simp [abs_neg]
        rw [h1, abs_of_nonneg hq_nn]; exact hq_le
      have hs_pos := isqrtZ_pos hD
      change max 0 (max 1 (max 1 |rhoQ D R1.f|)) ≤ 2 * isqrtZ D + 1
      omega
    have hR2_eq : R1.applyStep T = R1.rho := rfl
    have hr2 : IsReduced D (R1.applyStep T).f := by
      rw [hR2_eq]; exact rhoStep_isReduced hD hns hr1
    have hs_le_D : isqrtZ D ≤ D := by have := isqrtZ_sq_lt hD hns; nlinarith
    have hmax2 : P2.maxAbs ≤ max P.maxAbs (12 * (D + M + 2) ^ 2 + 20) := by
      have ha2 : |(R1.applyStep T).f.a| ≤ 2 * D := by
        have := hr2.2.2.2.2; have := hr2.2.2.1; omega
      have hb2 : |(R1.applyStep T).f.beta| ≤ D := by
        have := hr2.2.1; have := hr2.2.2.1; rw [abs_of_pos (by omega)]; omega
      have hc2 : |(R1.applyStep T).f.c| ≤ 2 * D := by
        have := isReduced_abs_c_bounds hD hns hr2
        have := hr2.2.2.1; omega
      have hpu := P1.pushUnim_maxAbs_le hM idx1 hidx1 T
      have hpoly : max (max (max |(R1.applyStep T).f.a| |(R1.applyStep T).f.beta|)
          (max |(R1.applyStep T).f.c| M)) (3 * T.maxAbs + 2) ≤ 12 * (D + M + 2) ^ 2 + 20 := by
        have hT_le : T.maxAbs ≤ 2 * D + 1 := by omega
        have hsq : 2 * D + M + 10 ≤ 12 * (D + M + 2) ^ 2 + 20 := by nlinarith
        have h3 : 3 * T.maxAbs + 2 ≤ 12 * (D + M + 2) ^ 2 + 20 := by nlinarith
        exact max_le (max_le (max_le (by omega) (by omega)) (max_le (by omega) (by omega))) h3
      exact le_trans hpu (max_le hmax1 (le_trans hpoly (le_max_right _ _)))
    have hlen2 : P2.reps.length = P1.reps.length + 1 := P1.pushUnim_length hM idx1 hidx1 T
    have hlast2 : P2.reps[P2.lastIdx]'P2.lastIdx_lt = R1.applyStep T := P1.pushUnim_last hM idx1 hidx1 T
    refine ⟨P2, P2.lastIdx, P2.lastIdx_lt, by omega, hmax2, ?_, ?_⟩
    · rw [hlast2, hR2_eq, show R1 = (P.reps[idx]'hidx).rhoIter k from hrep1]; rfl
    · intro j hj
      have h1 : P2.reps[j]'(by omega) = P1.reps[j]'(by omega) := List.getElem_append_left (by omega)
      rw [h1, hpres1 j hj]

/-- Helper: walking `k` steps of `rhoInv` from any reduced `R` inside `P`. -/
theorem exists_walk_rhoInv {D M : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D) (hM : 0 < M)
    (P : DagPrefix D M) (idx : ℕ) (hidx : idx < P.reps.length)
    (hr : IsReduced D (P.reps[idx]'hidx).f) (k : ℕ) :
    ∃ (P' : DagPrefix D M) (idx' : ℕ) (hidx' : idx' < P'.reps.length)
      (hlen : P'.reps.length = P.reps.length + k),
      P'.maxAbs ≤ max P.maxAbs (12 * (D + M + 2) ^ 2 + 20) ∧
      IsReduced D (P'.reps[idx']'hidx').f ∧
      (P'.reps[idx']'hidx').rhoIter k = P.reps[idx]'hidx ∧
      (∀ j (hj : j < P.reps.length), P'.reps[j]'(by omega) = P.reps[j]'hj) := by
  induction k with
  | zero =>
    exact ⟨P, idx, hidx, by omega, le_max_left _ _, hr, rfl, fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨P1, idx1, hidx1, hlen1, hmax1, hr1, hiter1, hpres1⟩ := ih
    set R1 := P1.reps[idx1]'hidx1
    set T := SL2Step.rhoInvOf D R1.f
    set P2 := P1.pushUnim hM idx1 hidx1 T
    have hT_bd : T.maxAbs ≤ 2 * isqrtZ D + 1 := by
      unfold T SL2Step.maxAbs SL2Step.rhoInvOf; dsimp only; simp only [abs_zero, abs_neg, abs_one]
      have hq : |rhoInvQ D R1.f| ≤ 2 * isqrtZ D := by
        unfold rhoInvQ
        have ha_ne := isReduced_a_ne_zero hD hr1
        have ha_pos : 0 < |R1.f.a| := abs_pos.mpr ha_ne
        have hb_pos := hr1.2.1
        have hb_le := hr1.2.2.1
        set q := (isqrtZ D + R1.f.beta) / |R1.f.a|
        have hq_nn : 0 ≤ q := Int.ediv_nonneg (by omega) (le_of_lt ha_pos)
        have hq_le : q ≤ 2 * isqrtZ D := by
          have hrem := Int.mul_ediv_add_emod (isqrtZ D + R1.f.beta) |R1.f.a|
          have hmlo := Int.emod_nonneg (isqrtZ D + R1.f.beta) (ne_of_gt ha_pos)
          have h1 : |R1.f.a| * q ≤ 2 * isqrtZ D := by dsimp only [q]; linarith
          nlinarith
        have h1 : |(if 0 < R1.f.a then q else -q)| = |q| := by split_ifs <;> simp [abs_neg]
        rw [h1, abs_of_nonneg hq_nn]; exact hq_le
      have hs_pos := isqrtZ_pos hD
      change max |rhoInvQ D R1.f| (max 1 (max 1 0)) ≤ 2 * isqrtZ D + 1
      omega
    have hR2_eq : R1.applyStep T = R1.rhoInv := rfl
    have hr2 : IsReduced D (R1.applyStep T).f := by
      rw [hR2_eq]; exact rhoInv_isReduced hD hns hr1
    have hs_le_D : isqrtZ D ≤ D := by have := isqrtZ_sq_lt hD hns; nlinarith
    have hmax2 : P2.maxAbs ≤ max P.maxAbs (12 * (D + M + 2) ^ 2 + 20) := by
      have ha2 : |(R1.applyStep T).f.a| ≤ 2 * D := by
        have := hr2.2.2.2.2; have := hr2.2.2.1; omega
      have hb2 : |(R1.applyStep T).f.beta| ≤ D := by
        have := hr2.2.1; have := hr2.2.2.1; rw [abs_of_pos (by omega)]; omega
      have hc2 : |(R1.applyStep T).f.c| ≤ 2 * D := by
        have := isReduced_abs_c_bounds hD hns hr2
        have := hr2.2.2.1; omega
      have hpu := P1.pushUnim_maxAbs_le hM idx1 hidx1 T
      have hpoly : max (max (max |(R1.applyStep T).f.a| |(R1.applyStep T).f.beta|)
          (max |(R1.applyStep T).f.c| M)) (3 * T.maxAbs + 2) ≤ 12 * (D + M + 2) ^ 2 + 20 := by
        have hT_le : T.maxAbs ≤ 2 * D + 1 := by omega
        have hsq : 2 * D + M + 10 ≤ 12 * (D + M + 2) ^ 2 + 20 := by nlinarith
        have h3 : 3 * T.maxAbs + 2 ≤ 12 * (D + M + 2) ^ 2 + 20 := by nlinarith
        exact max_le (max_le (max_le (by omega) (by omega)) (max_le (by omega) (by omega))) h3
      exact le_trans hpu (max_le hmax1 (le_trans hpoly (le_max_right _ _)))
    have hlen2 : P2.reps.length = P1.reps.length + 1 := P1.pushUnim_length hM idx1 hidx1 T
    have hlast2 : P2.reps[P2.lastIdx]'P2.lastIdx_lt = R1.applyStep T := P1.pushUnim_last hM idx1 hidx1 T
    refine ⟨P2, P2.lastIdx, P2.lastIdx_lt, by omega, hmax2, by rw [hlast2]; exact hr2, ?_, ?_⟩
    · rw [hlast2, hR2_eq]
      -- `(R1.rhoInv).rhoIter (k + 1) = (R1.rhoInv.rho).rhoIter k = R1.rhoIter k`
      have hshift_iter : ∀ m (X : FormRep D), X.rhoIter (m + 1) = X.rho.rhoIter m := by
        intro m; induction m with
        | zero => intro X; rfl
        | succ m ihm => intro X; exact congrArg FormRep.rho (ihm X)
      rw [hshift_iter, FormRep.rho_rhoInv hD hns R1 hr1, hiter1]
    · intro j hj
      have h1 : P2.reps[j]'(by omega) = P1.reps[j]'(by omega) := List.getElem_append_left (by omega)
      rw [h1, hpres1 j hj]

/-- Helper: `|quadVal|` of `R.rhoIter n` grows by at least `(4/3)^(n/2)` from `R`. -/
theorem rhoIter_growth {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D)
    (R : FormRep D) (hr : IsReduced D R.f) (n : ℕ) :
    ((4 : ℝ) / 3) ^ (n / 2) * |quadVal D R.u R.v| ≤
      |quadVal D (R.rhoIter n).u (R.rhoIter n).v| := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [FormRep.rhoIter]
    | 1 =>
      simp only [show (1 : ℕ) / 2 = 0 by omega, pow_zero, one_mul]
      have h1 := FormRep.rho_abs_quadVal_ratio hD hns R hr
      have h2 := (rho_factor_bounds hD hns hr).1
      rw [show R.rhoIter 1 = R.rho from rfl, h1]
      exact le_mul_of_one_le_left (abs_nonneg _) (le_of_lt h2)
    | m + 2 =>
      have hdiv : (m + 2) / 2 = m / 2 + 1 := by omega
      rw [hdiv, pow_succ]
      have hm_red : IsReduced D (R.rhoIter m).f := FormRep.rhoIter_isReduced hD hns R hr m
      have h2 := FormRep.rho_two_abs_quadVal hD hns (R.rhoIter m) hm_red
      have hih := ih m (by omega)
      change ((4 : ℝ) / 3) ^ (m / 2) * ((4 : ℝ) / 3) * |quadVal D R.u R.v| ≤
        |quadVal D (R.rhoIter m).rho.rho.u (R.rhoIter m).rho.rho.v|
      calc ((4 : ℝ) / 3) ^ (m / 2) * ((4 : ℝ) / 3) * |quadVal D R.u R.v|
          = ((4 : ℝ) / 3) * (((4 : ℝ) / 3) ^ (m / 2) * |quadVal D R.u R.v|) := by ring
        _ ≤ ((4 : ℝ) / 3) * |quadVal D (R.rhoIter m).u (R.rhoIter m).v| :=
            mul_le_mul_of_nonneg_left hih (by norm_num)
        _ ≤ |quadVal D (R.rhoIter m).rho.rho.u (R.rhoIter m).rho.rho.v| := h2

/-- Since `(4/3)^3 = 64/27 ≥ 2`, `|quadVal|` grows by at least `2^(n/6)` along `rhoIter`. -/
theorem rhoIter_two_growth {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D)
    (R : FormRep D) (hr : IsReduced D R.f) (n : ℕ) :
    (2 : ℝ) ^ (n / 6) * |quadVal D R.u R.v| ≤
      |quadVal D (R.rhoIter n).u (R.rhoIter n).v| := by
  have h1 := rhoIter_growth hD hns R hr n
  have hpow : (2 : ℝ) ^ (n / 6) ≤ ((4 : ℝ) / 3) ^ (n / 2) := by
    calc (2 : ℝ) ^ (n / 6)
        ≤ (((4 : ℝ) / 3) ^ 3) ^ (n / 6) := by
          gcongr; norm_num
      _ = ((4 : ℝ) / 3) ^ (3 * (n / 6)) := by rw [← pow_mul]
      _ ≤ ((4 : ℝ) / 3) ^ (n / 2) := by
          apply pow_le_pow_right₀ (by norm_num) (by omega)
  exact le_trans (mul_le_mul_of_nonneg_right hpow (abs_nonneg _)) h1

/-- Helper: `R.rhoIter (a + b) = (R.rhoIter a).rhoIter b`. -/
theorem FormRep.rhoIter_add {D : ℤ} (R : FormRep D) (a b : ℕ) :
    R.rhoIter (a + b) = (R.rhoIter a).rhoIter b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg FormRep.rho ih

/-- Helper: `|quadVal((initFormRep D).rhoIter (m + 1))| ≤ 2 * √D * |quadVal((initFormRep D).rhoIter m)|`. -/
theorem rhoIter_succ_le {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D)
    (R : FormRep D) (hr : IsReduced D R.f) :
    |quadVal D R.rho.u R.rho.v| ≤ 2 * Real.sqrt (D : ℝ) * |quadVal D R.u R.v| := by
  rw [FormRep.rho_abs_quadVal_ratio hD hns R hr]
  have h1 := (rho_factor_bounds hD hns hr).2
  exact mul_le_mul_of_nonneg_right (le_of_lt h1) (abs_nonneg _)

/-- Helper: `|quadVal((initFormRep D).rhoIter 0)| = 1`. -/
theorem initFormRep_abs_quadVal (D : ℤ) :
    |quadVal D (initFormRep D).u (initFormRep D).v| = 1 := by
  unfold initFormRep quadVal; simp

/-- Helper: if `2^(k/6) ≤ C` (for natural `C ≥ 1`), then `k ≤ 6 * Nat.log 2 C + 5`. -/
theorem nat_le_six_log_of_pow_sixth_le (k C : ℕ) (hC : 1 ≤ C)
    (hle : (2 : ℝ) ^ (k / 6) ≤ (C : ℝ)) : k ≤ 6 * Nat.log 2 C + 5 := by
  have hnat : 2 ^ (k / 6) ≤ C := by exact_mod_cast hle
  have hlog : k / 6 ≤ Nat.log 2 C := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hnat
  omega

/-- Helper: `1 ≤ |quadVal((initFormRep D).rhoIter n)|`. -/
theorem initFormRep_rhoIter_abs_quadVal_ge_one {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D) (n : ℕ) :
    1 ≤ |quadVal D ((initFormRep D).rhoIter n).u ((initFormRep D).rhoIter n).v| := by
  have h := rhoIter_two_growth hD hns (initFormRep D) (initReducedForm_isReduced hD) n
  rw [initFormRep_abs_quadVal, mul_one] at h
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (n / 6) := one_le_pow₀ (by norm_num)
  linarith

/-- Helper: strictly increasing `|quadVal|` along `(initFormRep D).rhoIter`. -/
theorem initFormRep_rhoIter_strictMono {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D) :
    StrictMono (fun n => |quadVal D ((initFormRep D).rhoIter n).u ((initFormRep D).rhoIter n).v|) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hr := FormRep.rhoIter_isReduced hD hns (initFormRep D) (initReducedForm_isReduced hD) n
  have hpos : 0 < |quadVal D ((initFormRep D).rhoIter n).u ((initFormRep D).rhoIter n).v| :=
    lt_of_lt_of_le zero_lt_one (initFormRep_rhoIter_abs_quadVal_ge_one hD hns n)
  have hrat := FormRep.rho_abs_quadVal_ratio hD hns ((initFormRep D).rhoIter n) hr
  have hgt := (rho_factor_bounds hD hns hr).1
  change |quadVal D ((initFormRep D).rhoIter n).u ((initFormRep D).rhoIter n).v| <
    |quadVal D ((initFormRep D).rhoIter n).rho.u ((initFormRep D).rhoIter n).rho.v|
  rw [hrat]
  exact lt_mul_of_one_lt_left hpos hgt


/-- General `maxAbs` bound after `DagPrefix.pushCompose`: if all compose parameters are `≤ K`
and the resulting form coefficients are `≤ F`, then `maxAbs` grows by at most
`max F (4 * K * (D + 2) * (M + 1) + 4)`. -/
theorem DagPrefix.pushCompose_maxAbs_le {D M : ℤ} (hD : 0 < D) (hM : 0 < M)
    (P : DagPrefix D M) (idx1 idx2 : ℕ) (h1 : idx1 < P.reps.length) (h2 : idx2 < P.reps.length)
    (W : ComposeWitness (P.reps[idx1]'h1) (P.reps[idx2]'h2))
    (gInv qgInv : ℤ) (hginv : M * qgInv = W.g * gInv - 1)
    (ha3_ne : (FormRep.compose W).f.a ≠ 0)
    (F K : ℤ) (hF : 0 ≤ F) (hK : 1 ≤ K)
    (ha3 : |(FormRep.compose W).f.a| ≤ F)
    (hb3 : |(FormRep.compose W).f.beta| ≤ F)
    (hc3 : |(FormRep.compose W).f.c| ≤ F)
    (hg : |W.g| ≤ K) (hgInv : |gInv| ≤ K) (hqgInv : |qgInv| ≤ K)
    (hw1 : |W.w1| ≤ K) (hw2 : |W.w2| ≤ K) (hw3 : |W.w3| ≤ K)
    (hqa1 : |W.qa1| ≤ K) (hqa2 : |W.qa2| ≤ K) (hqb12 : |W.qb12| ≤ K) :
    (P.pushCompose hM idx1 idx2 h1 h2 W gInv qgInv hginv ha3_ne).maxAbs ≤
      max P.maxAbs (max F (4 * K * (D + 2) * (M + 1) + 4)) := by
  unfold DagPrefix.pushCompose; dsimp only
  let R1 := P.reps[idx1]'h1
  let R2 := P.reps[idx2]'h2
  let R3 := FormRep.compose W
  set B : ℤ := max F (4 * K * (D + 2) * (M + 1) + 4)
  have hF_le : F ≤ B := le_max_left _ _
  have hK_poly : 4 * K * (D + 2) * (M + 1) + 4 ≤ B := le_max_right _ _
  have hDM_ge : (6 : ℤ) ≤ (D + 2) * (M + 1) := by
    have h1' : (3 : ℤ) ≤ D + 2 := by omega
    have h2' : (2 : ℤ) ≤ M + 1 := by omega
    exact le_trans (by decide : (6 : ℤ) ≤ 3 * 2) (mul_le_mul h1' h2' (by decide) (by omega))
  have hKDM_eq : 4 * K * (D + 2) * (M + 1) = 4 * K * ((D + 2) * (M + 1)) := by ring
  have hKDM_ge_K : K ≤ 4 * K * ((D + 2) * (M + 1)) := by
    have : 1 * K ≤ 4 * K := by omega
    have : (4 * K) * 1 ≤ (4 * K) * ((D + 2) * (M + 1)) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    linarith
  have hK_le : K ≤ B := by linarith
  have hM_le : M ≤ B := by
    have h1' : 1 * (M + 1) ≤ (D + 2) * (M + 1) := mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h2' : 1 * ((D + 2) * (M + 1)) ≤ (4 * K) * ((D + 2) * (M + 1)) :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    linarith
  have h2_le : (2 : ℤ) ≤ B := by linarith
  have hB_nn : 0 ≤ B := le_trans hF hF_le
  have hmod_le : ∀ x : ℤ, |x % M| ≤ M := fun x => by
    have hlo := Int.emod_nonneg x (ne_of_gt hM)
    have hhi := Int.emod_lt_of_pos x hM
    rw [abs_of_nonneg hlo]; omega
  have hdiv_bound : ∀ num C : ℤ, 0 ≤ C → |num| ≤ C * M → |num / M| ≤ C + 1 := by
    intro num C hC hnum
    have hrem := Int.mul_ediv_add_emod num M
    have hlo := Int.emod_nonneg num (ne_of_gt hM)
    have hhi := Int.emod_lt_of_pos num hM
    have hmul_abs : M * |num / M| = |num - num % M| := by
      have h1' : M * |num / M| = |M * (num / M)| := by rw [abs_mul, abs_of_pos hM]
      rw [h1']; congr 1; linarith
    have htri : |num - num % M| ≤ |num| + |num % M| := abs_sub _ _
    rw [abs_of_nonneg hlo] at htri
    have h3 : M * |num / M| ≤ (C + 1) * M := by linarith
    nlinarith
  have hfold_bound : ∀ (l : List ℤ), (∀ x ∈ l, |x| ≤ B) → (l.map (fun x => |x|)).foldr max 0 ≤ B := by
    intro l hl
    induction l with
    | nil => simp [hB_nn]
    | cons a t ih =>
      simp only [List.map_cons, List.foldr_cons]
      exact max_le (hl a (List.mem_cons_self ..)) (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)))
  have hstMax : (List.map (fun x => |x|) (Smale5.Machine.formResStateToWords (R3.toResState M))).foldr max 0 ≤ B := by
    apply hfold_bound
    intro x hx
    simp only [Smale5.Machine.formResStateToWords, FormRep.toResState, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact le_trans ha3 hF_le
    · exact le_trans hb3 hF_le
    · exact le_trans hc3 hF_le
    · exact le_trans (hmod_le _) hM_le
    · exact le_trans (hmod_le _) hM_le
    · exact le_trans (hmod_le _) hM_le
    · exact le_trans (hmod_le _) hM_le
  have hprod_le : ∀ x y : ℤ, |x % M * (y % M)| ≤ M * M := fun x y => by
    rw [abs_mul]; exact mul_le_mul (hmod_le x) (hmod_le y) (abs_nonneg _) (le_of_lt hM)
  have hKDM_pos : 0 ≤ K * (D + 1) * M :=
    mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have hKDM_le : K * (D + 1) * M ≤ K * ((D + 2) * (M + 1)) := by
    have h1' : (D + 1) * M ≤ (D + 2) * (M + 1) :=
      mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have h2' : K * ((D + 1) * M) ≤ K * ((D + 2) * (M + 1)) := mul_le_mul_of_nonneg_left h1' (by omega)
    linarith
  have hKM_le : K * M ≤ K * ((D + 2) * (M + 1)) := by
    have h1' : 1 * M ≤ (D + 2) * (M + 1) :=
      mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have h2' : K * M ≤ K * ((D + 2) * (M + 1)) := mul_le_mul_of_nonneg_left (by linarith) (by omega)
    linarith
  have hqu3 : |(gInv * (R1.u % M * (R2.u % M) +
      D * (R1.v % M * (R2.v % M))) -
      R3.u % M) / M| ≤ B := by
    have hnum : |gInv * (R1.u % M * (R2.u % M) +
        D * (R1.v % M * (R2.v % M))) -
        R3.u % M| ≤ (K * (D + 1) * M + 1) * M := by
      have hs1 := abs_sub (gInv * (R1.u % M * (R2.u % M) +
        D * (R1.v % M * (R2.v % M)))) (R3.u % M)
      have hs2 : |gInv * (R1.u % M * (R2.u % M) +
          D * (R1.v % M * (R2.v % M)))| ≤ K * ((1 + D) * (M * M)) := by
        rw [abs_mul]
        have hinner : |R1.u % M * (R2.u % M) +
            D * (R1.v % M * (R2.v % M))| ≤ (1 + D) * (M * M) := by
          have ha := abs_add_le (R1.u % M * (R2.u % M))
            (D * (R1.v % M * (R2.v % M)))
          rw [abs_mul D, abs_of_pos hD] at ha
          have hp1 := hprod_le R1.u R2.u
          have hp2 := hprod_le R1.v R2.v
          have hDp : D * |R1.v % M * (R2.v % M)| ≤ D * (M * M) := mul_le_mul_of_nonneg_left hp2 (by omega)
          linarith
        exact mul_le_mul hgInv hinner (abs_nonneg _) (by omega)
      have hm := hmod_le R3.u
      have hsum : K * ((1 + D) * (M * M)) + M = (K * (D + 1) * M + 1) * M := by ring
      linarith
    have hq := hdiv_bound _ (K * (D + 1) * M + 1) (by linarith) hnum
    have hle : K * (D + 1) * M + 1 + 1 ≤ 4 * K * (D + 2) * (M + 1) + 4 := by linarith
    exact le_trans hq (le_trans hle hK_poly)
  have hqv3 : |(gInv * (R1.u % M * (R2.v % M) +
      R1.v % M * (R2.u % M)) -
      R3.v % M) / M| ≤ B := by
    have hnum : |gInv * (R1.u % M * (R2.v % M) +
        R1.v % M * (R2.u % M)) -
        R3.v % M| ≤ (2 * K * M + 1) * M := by
      have hs1 := abs_sub (gInv * (R1.u % M * (R2.v % M) +
        R1.v % M * (R2.u % M))) (R3.v % M)
      have hs2 : |gInv * (R1.u % M * (R2.v % M) +
          R1.v % M * (R2.u % M))| ≤ K * (2 * (M * M)) := by
        rw [abs_mul]
        have hinner : |R1.u % M * (R2.v % M) +
            R1.v % M * (R2.u % M)| ≤ 2 * (M * M) := by
          have ha := abs_add_le (R1.u % M * (R2.v % M))
            (R1.v % M * (R2.u % M))
          have hp1 := hprod_le R1.u R2.v
          have hp2 := hprod_le R1.v R2.u
          linarith
        exact mul_le_mul hgInv hinner (abs_nonneg _) (by omega)
      have hm := hmod_le R3.v
      have hsum : K * (2 * (M * M)) + M = (2 * K * M + 1) * M := by ring
      linarith
    have hq := hdiv_bound _ (2 * K * M + 1) (by have := mul_nonneg (by omega : 0 ≤ K) (by omega : 0 ≤ M); linarith) hnum
    have hle : 2 * K * M + 1 + 1 ≤ 4 * K * (D + 2) * (M + 1) + 4 := by linarith
    exact le_trans hq (le_trans hle hK_poly)
  have hqr3 : |((W.w1 * (R1.u % M * (R2.r % M) +
      D * (R1.v % M * (R2.s % M))) +
      W.w2 * (R1.r % M * (R2.u % M) +
      D * (R1.s % M * (R2.v % M))) +
      W.w3 * (R1.r % M * (R2.r % M) +
      D * (R1.s % M * (R2.s % M)))) -
      R3.r % M) / M| ≤ B := by
    have hterm : ∀ w a1 b1 a2 b2 : ℤ, |w| ≤ K →
        |w * (a1 % M * (b1 % M) + D * (a2 % M * (b2 % M)))| ≤ K * ((1 + D) * (M * M)) := by
      intro w a1 b1 a2 b2 hw
      rw [abs_mul]
      have hinner : |a1 % M * (b1 % M) + D * (a2 % M * (b2 % M))| ≤ (1 + D) * (M * M) := by
        have ha := abs_add_le (a1 % M * (b1 % M)) (D * (a2 % M * (b2 % M)))
        rw [abs_mul D, abs_of_pos hD] at ha
        have hp1 := hprod_le a1 b1; have hp2 := hprod_le a2 b2
        have hDp : D * |a2 % M * (b2 % M)| ≤ D * (M * M) := mul_le_mul_of_nonneg_left hp2 (by omega)
        linarith
      exact mul_le_mul hw hinner (abs_nonneg _) (by omega)
    have hnum : |((W.w1 * (R1.u % M * (R2.r % M) +
        D * (R1.v % M * (R2.s % M))) +
        W.w2 * (R1.r % M * (R2.u % M) +
        D * (R1.s % M * (R2.v % M))) +
        W.w3 * (R1.r % M * (R2.r % M) +
        D * (R1.s % M * (R2.s % M)))) -
        R3.r % M)| ≤ (3 * K * (1 + D) * M + 1) * M := by
      have hsub := abs_sub (W.w1 * (R1.u % M * (R2.r % M) + D * (R1.v % M * (R2.s % M))) + W.w2 * (R1.r % M * (R2.u % M) + D * (R1.s % M * (R2.v % M))) + W.w3 * (R1.r % M * (R2.r % M) + D * (R1.s % M * (R2.s % M)))) (R3.r % M)
      have ha12 := abs_add_le
        (W.w1 * (R1.u % M * (R2.r % M) +
          D * (R1.v % M * (R2.s % M))) +
         W.w2 * (R1.r % M * (R2.u % M) +
          D * (R1.s % M * (R2.v % M))))
        (W.w3 * (R1.r % M * (R2.r % M) +
          D * (R1.s % M * (R2.s % M))))
      have ha1 := abs_add_le
        (W.w1 * (R1.u % M * (R2.r % M) +
          D * (R1.v % M * (R2.s % M))))
        (W.w2 * (R1.r % M * (R2.u % M) +
          D * (R1.s % M * (R2.v % M))))
      have ht1 := hterm W.w1 R1.u R2.r R1.v R2.s hw1
      have ht2 := hterm W.w2 R1.r R2.u R1.s R2.v hw2
      have ht3 := hterm W.w3 R1.r R2.r R1.s R2.s hw3
      have hm := hmod_le R3.r
      have hsum : 3 * (K * ((1 + D) * (M * M))) + M = (3 * K * (1 + D) * M + 1) * M := by ring
      linarith
    have hq := hdiv_bound _ (3 * K * (1 + D) * M + 1) (by linarith) hnum
    have hle : 3 * K * (1 + D) * M + 1 + 1 ≤ 4 * K * (D + 2) * (M + 1) + 4 := by linarith
    exact le_trans hq (le_trans hle hK_poly)
  have hqs3 : |((W.w1 * (R1.u % M * (R2.s % M) +
      R1.v % M * (R2.r % M)) +
      W.w2 * (R1.r % M * (R2.v % M) +
      R1.s % M * (R2.u % M)) +
      W.w3 * (R1.r % M * (R2.s % M) +
      R1.s % M * (R2.r % M))) -
      R3.s % M) / M| ≤ B := by
    have hterm : ∀ w a1 b1 a2 b2 : ℤ, |w| ≤ K →
        |w * (a1 % M * (b1 % M) + a2 % M * (b2 % M))| ≤ K * (2 * (M * M)) := by
      intro w a1 b1 a2 b2 hw
      rw [abs_mul]
      have hinner : |a1 % M * (b1 % M) + a2 % M * (b2 % M)| ≤ 2 * (M * M) := by
        have ha := abs_add_le (a1 % M * (b1 % M)) (a2 % M * (b2 % M))
        have hp1 := hprod_le a1 b1; have hp2 := hprod_le a2 b2; linarith
      exact mul_le_mul hw hinner (abs_nonneg _) (by omega)
    have hnum : |((W.w1 * (R1.u % M * (R2.s % M) +
        R1.v % M * (R2.r % M)) +
        W.w2 * (R1.r % M * (R2.v % M) +
        R1.s % M * (R2.u % M)) +
        W.w3 * (R1.r % M * (R2.s % M) +
        R1.s % M * (R2.r % M))) -
        R3.s % M)| ≤ (6 * K * M + 1) * M := by
      have hsub := abs_sub (W.w1 * (R1.u % M * (R2.s % M) + R1.v % M * (R2.r % M)) + W.w2 * (R1.r % M * (R2.v % M) + R1.s % M * (R2.u % M)) + W.w3 * (R1.r % M * (R2.s % M) + R1.s % M * (R2.r % M))) (R3.s % M)
      have ha12 := abs_add_le
        (W.w1 * (R1.u % M * (R2.s % M) +
          R1.v % M * (R2.r % M)) +
         W.w2 * (R1.r % M * (R2.v % M) +
          R1.s % M * (R2.u % M)))
        (W.w3 * (R1.r % M * (R2.s % M) +
          R1.s % M * (R2.r % M)))
      have ha1 := abs_add_le
        (W.w1 * (R1.u % M * (R2.s % M) +
          R1.v % M * (R2.r % M)))
        (W.w2 * (R1.r % M * (R2.v % M) +
          R1.s % M * (R2.u % M)))
      have ht1 := hterm W.w1 R1.u R2.s R1.v R2.r hw1
      have ht2 := hterm W.w2 R1.r R2.v R1.s R2.u hw2
      have ht3 := hterm W.w3 R1.r R2.s R1.s R2.r hw3
      have hm := hmod_le R3.s
      have hsum : 3 * (K * (2 * (M * M))) + M = (6 * K * M + 1) * M := by ring
      linarith
    have hq := hdiv_bound _ (6 * K * M + 1) (by have := mul_nonneg (by omega : 0 ≤ K) (by omega : 0 ≤ M); linarith) hnum
    have hle : 6 * K * M + 1 + 1 ≤ 4 * K * (D + 2) * (M + 1) + 4 := by
      have h1' : 6 * (K * M) ≤ 4 * K * ((D + 2) * (M + 1)) := by
        have : 6 * M ≤ 4 * ((D + 2) * (M + 1)) := by
          have : 3 * M ≤ (D + 2) * (M + 1) := mul_le_mul (by omega) (by omega) (by omega) (by omega)
          linarith
        have : K * (6 * M) ≤ K * (4 * ((D + 2) * (M + 1))) := mul_le_mul_of_nonneg_left this (by omega)
        linarith
      linarith
    exact le_trans hq (le_trans hle hK_poly)
  let st1 := R1.toResState M
  let st2 := R2.toResState M
  let st3 := R3.toResState M
  have hstepMax : (List.map (fun x => |x|) (Smale5.Machine.LagariasStepData.toWords
      ⟨2, idx1, idx2, W.g, gInv, qgInv, W.w1, W.w2, W.w3, W.qa1, W.qa2, W.qb12,
       (gInv * (st1.uBar * st2.uBar + D * (st1.vBar * st2.vBar)) - st3.uBar) / M,
       (gInv * (st1.uBar * st2.vBar + st1.vBar * st2.uBar) - st3.vBar) / M,
       ((W.w1 * (st1.uBar * st2.rBar + D * (st1.vBar * st2.sBar)) +
         W.w2 * (st1.rBar * st2.uBar + D * (st1.sBar * st2.vBar)) +
         W.w3 * (st1.rBar * st2.rBar + D * (st1.sBar * st2.sBar))) - st3.rBar) / M,
       ((W.w1 * (st1.uBar * st2.sBar + st1.vBar * st2.rBar) +
         W.w2 * (st1.rBar * st2.vBar + st1.sBar * st2.uBar) +
         W.w3 * (st1.rBar * st2.sBar + st1.sBar * st2.rBar)) - st3.sBar) / M⟩)).foldr max 0 ≤ B := by
    apply hfold_bound
    intro x hx
    simp only [Smale5.Machine.LagariasStepData.toWords, st1, st2, st3, FormRep.toResState, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa using h2_le
    · exact le_trans hg hK_le
    · exact le_trans hgInv hK_le
    · exact le_trans hqgInv hK_le
    · exact le_trans hw1 hK_le
    · exact le_trans hw2 hK_le
    · exact le_trans hw3 hK_le
    · exact le_trans hqa1 hK_le
    · exact le_trans hqa2 hK_le
    · exact le_trans hqb12 hK_le
    · exact hqu3
    · exact hqv3
    · exact hqr3
    · exact hqs3
  exact max_le (le_max_left _ _) (le_trans (max_le hstMax hstepMax) (le_max_right _ _))

/-- Phase 2 of pushing fast reduction onto a `DagPrefix`: when `|R.f.a| ≤ 2 * isqrtZ D + 1`,
at most 2 unimodular steps produce a reduced form with controlled `maxAbs` and `quadVal`. -/
private lemma pushUnim_maxAbs_le_of_eq {D M : ℤ} (hM : 0 < M)
    (P : DagPrefix D M) (idx : ℕ) (hidx : idx < P.reps.length) (T : SL2Step)
    (R' : FormRep D) (hR : (P.reps[idx]'hidx).applyStep T = R') :
    (P.pushUnim hM idx hidx T).maxAbs ≤
      max P.maxAbs (max (max (max |R'.f.a| |R'.f.beta|) (max |R'.f.c| M)) (3 * T.maxAbs + 2)) := by
  rw [← hR]; exact P.pushUnim_maxAbs_le hM idx hidx T

set_option maxHeartbeats 400000 in
private theorem exists_push_phase2_reduce {D M : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D) (hM : 0 < M)
    (P : DagPrefix D M) (idx : ℕ) (hidx : idx < P.reps.length)
    (hsmall : |(P.reps[idx]'hidx).f.a| ≤ 2 * isqrtZ D + 1) :
    let R := P.reps[idx]'hidx
    ∃ (P' : DagPrefix D M) (idx' : ℕ) (hidx' : idx' < P'.reps.length)
      (hge : P.reps.length ≤ P'.reps.length),
      P'.reps.length ≤ P.reps.length + 2 ∧
      P'.maxAbs ≤ max P.maxAbs (4 * (|R.f.a| + |R.f.beta| + 4 * D + M + 6)) ∧
      IsReduced D (P'.reps[idx']'hidx').f ∧
      |quadVal D R.u R.v| / (2 * Real.sqrt (D : ℝ) * |(R.f.a : ℝ)|) ≤
        |quadVal D (P'.reps[idx']'hidx').u (P'.reps[idx']'hidx').v| ∧
      |quadVal D (P'.reps[idx']'hidx').u (P'.reps[idx']'hidx').v| ≤
        2 * Real.sqrt (D : ℝ) * |quadVal D R.u R.v| ∧
      (∀ j (hj : j < P.reps.length), P'.reps[j]'(by omega) = P.reps[j]'hj) := by
  set R := P.reps[idx]'hidx
  have ha_ne : R.f.a ≠ 0 := R.a_ne_zero hns
  have ha_pos : 0 < |R.f.a| := abs_pos.mpr ha_ne
  have hbn : 0 ≤ |R.f.beta| := abs_nonneg _
  have hsD_pos : 1 ≤ isqrtZ D := isqrtZ_pos hD
  have hs_le_D : isqrtZ D ≤ D := by have := isqrtZ_sq_lt hD hns; nlinarith
  have hsqD_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hD)
  have hsqD_ge1 : (1 : ℝ) ≤ Real.sqrt (D : ℝ) := by
    have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
    exact Real.one_le_sqrt.mpr this
  set aAbs := |R.f.a|
  set m := (isqrtZ D - R.f.beta) / aAbs
  set k := if 0 < R.f.a then m else -m
  set T1 := SL2Step.shift k
  set P1 := P.pushUnim hM idx hidx T1
  have hlen1 : P1.reps.length = P.reps.length + 1 := P.pushUnim_length hM idx hidx T1
  set R1 := R.applyStep T1
  have hlast1 : P1.reps[P1.lastIdx]'P1.lastIdx_lt = R1 := P.pushUnim_last hM idx hidx T1
  have ha1 : R1.f.a = R.f.a := by
    unfold R1 FormRep.applyStep FormRep.act T1 SL2Step.shift actForm; dsimp only; ring
  have hqv1 : quadVal D R1.u R1.v = quadVal D R.u R.v := R.applyStep_shift_quadVal k
  have hb1 : R1.f.beta = R.f.beta + aAbs * m := by
    have hak : R.f.a * k = aAbs * m := by
      dsimp only [k, aAbs]; split_ifs with hap
      · rw [abs_of_pos hap]
      · rw [abs_of_neg (by omega)]; ring
    unfold R1 FormRep.applyStep FormRep.act T1 SL2Step.shift actForm; dsimp only; linarith
  have hrem := Int.mul_ediv_add_emod (isqrtZ D - R.f.beta) aAbs
  have hmod_lo := Int.emod_nonneg (isqrtZ D - R.f.beta) (ne_of_gt ha_pos)
  have hmod_hi := Int.emod_lt_of_pos (isqrtZ D - R.f.beta) ha_pos
  have hb1_le : R1.f.beta ≤ isqrtZ D := by dsimp only [m] at hb1; linarith
  have hb1_lo : isqrtZ D - aAbs < R1.f.beta := by dsimp only [m] at hb1; linarith
  have hb1_abs : |R1.f.beta| ≤ isqrtZ D + 1 := abs_le.mpr ⟨by omega, by omega⟩
  have hc1_abs : |R1.f.c| ≤ 4 * D + 4 := by
    have hd := R1.disc
    have h1 : |R1.f.a| * |R1.f.c| = |R1.f.beta ^ 2 - D| := by
      rw [← abs_mul]; congr 1; linarith
    have h2 : |R1.f.beta ^ 2 - D| ≤ R1.f.beta ^ 2 + D := by
      have htri := abs_sub (R1.f.beta ^ 2) D
      rw [abs_of_nonneg (sq_nonneg R1.f.beta), abs_of_pos hD] at htri; exact htri
    have h3 : R1.f.beta ^ 2 ≤ (isqrtZ D + 1) ^ 2 := by
      have := abs_le.mp hb1_abs; nlinarith
    have h4 : (isqrtZ D + 1) ^ 2 ≤ 3 * D + 4 := by
      have := isqrtZ_sq_lt hD hns; nlinarith
    have ha1_ge : 1 ≤ |R1.f.a| := by rw [ha1]; omega
    nlinarith [abs_nonneg R1.f.c]
  have hT1_bd : T1.maxAbs ≤ |R.f.beta| + 4 * D + 4 := by
    unfold T1 SL2Step.maxAbs SL2Step.shift; dsimp only; simp only [abs_one, abs_zero]
    have hk_abs : |k| = |m| := by dsimp only [k]; split_ifs <;> simp [abs_neg]
    have hm_le : |m| ≤ |R.f.beta| + isqrtZ D + 1 := by
      have h1 : aAbs * |m| ≤ |isqrtZ D - R.f.beta| + aAbs := by
        have heq : aAbs * m = (isqrtZ D - R.f.beta) - (isqrtZ D - R.f.beta) % aAbs := by
          dsimp only [m]; linarith
        have htri : |aAbs * m| ≤ |isqrtZ D - R.f.beta| + |(isqrtZ D - R.f.beta) % aAbs| := by
          rw [heq]; exact abs_sub _ _
        rw [abs_mul, abs_of_pos ha_pos, abs_of_nonneg hmod_lo] at htri; omega
      have htri2 : |isqrtZ D - R.f.beta| ≤ isqrtZ D + |R.f.beta| := by
        have := abs_sub (isqrtZ D) R.f.beta
        rwa [abs_of_pos (by omega : 0 < isqrtZ D)] at this
      by_cases hm0 : |m| = 0
      · linarith
      · have hmul : 1 * (|m| - 1) ≤ aAbs * (|m| - 1) :=
          mul_le_mul_of_nonneg_right (by omega) (by have := abs_nonneg m; omega)
        linarith
    change max 1 (max |k| (max 0 1)) ≤ |R.f.beta| + 4 * D + 4; omega
  have hmax1 : P1.maxAbs ≤ max P.maxAbs (4 * (|R.f.a| + |R.f.beta| + 4 * D + M + 6)) := by
    have hpu : P1.maxAbs ≤ max P.maxAbs (max (max (max |R1.f.a| |R1.f.beta|) (max |R1.f.c| M)) (3 * T1.maxAbs + 2)) := P.pushUnim_maxAbs_le hM idx hidx T1
    refine le_trans hpu (max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _)))
    rw [ha1]
    exact max_le (max_le (max_le (by omega) (by omega)) (max_le (by omega) (by omega))) (by omega)
  have ha_ge1R : (1 : ℝ) ≤ |(R.f.a : ℝ)| := by exact_mod_cast (by omega : (1 : ℤ) ≤ |R.f.a|)
  by_cases hred1 : 0 < R1.f.beta ∧ aAbs ≤ isqrtZ D + R1.f.beta
  · refine ⟨P1, P1.lastIdx, P1.lastIdx_lt, by omega, by omega, hmax1, ?_, ?_, ?_, ?_⟩
    · rw [hlast1]
      exact ⟨R1.disc, hred1.1, hb1_le, by rw [ha1]; omega, by rw [ha1]; exact hred1.2⟩
    · rw [hlast1, hqv1]
      exact div_le_self (abs_nonneg _) (by nlinarith)
    · rw [hlast1, hqv1]
      exact le_mul_of_one_le_left (abs_nonneg _) (by linarith)
    · intro j hj; exact List.getElem_append_left hj
  · have ha_gt : isqrtZ D < aAbs := by by_contra hle2; exact hred1 ⟨by omega, by omega⟩
    have hb1_lo2 : -isqrtZ D ≤ R1.f.beta := by omega
    have hb1_sq_lt : R1.f.beta ^ 2 < D := by
      have hsq : R1.f.beta ^ 2 ≤ (isqrtZ D) ^ 2 := by nlinarith
      linarith [isqrtZ_sq_lt hD hns]
    have hc1_ne : R1.f.c ≠ 0 := by
      intro hc0; have := R1.disc; rw [hc0, mul_zero, sub_zero] at this; linarith
    have hac1_neg : R1.f.a * R1.f.c < 0 := by linarith [R1.disc]
    have hc1_le : |R1.f.c| ≤ isqrtZ D := by
      have hprod : aAbs * |R1.f.c| = D - R1.f.beta ^ 2 := by
        rw [show aAbs = |R.f.a| from rfl, ← ha1, ← abs_mul, abs_of_neg hac1_neg]; linarith [R1.disc]
      have hD_hi := lt_isqrtZ_succ_sq hD
      have h1 : (isqrtZ D + 1) * |R1.f.c| ≤ aAbs * |R1.f.c| :=
        mul_le_mul_of_nonneg_right (by omega) (abs_nonneg _)
      have h2 : D - R1.f.beta ^ 2 < (isqrtZ D + 1) ^ 2 := by nlinarith [sq_nonneg R1.f.beta]
      nlinarith
    set T2 := SL2Step.rhoOf D R1.f
    set P2 := P1.pushUnim hM P1.lastIdx P1.lastIdx_lt T2
    have hlen2 : P2.reps.length = P1.reps.length + 1 := P1.pushUnim_length hM P1.lastIdx P1.lastIdx_lt T2
    set R2 := R1.applyStep T2
    have hlast2 : P2.reps[P2.lastIdx]'P2.lastIdx_lt = R2 := by
      rw [P1.pushUnim_last hM P1.lastIdx P1.lastIdx_lt T2, hlast1]
    have ha2 : R2.f.a = R1.f.c := by
      unfold R2 FormRep.applyStep FormRep.act T2 SL2Step.rhoOf actForm; dsimp only; ring
    have hc1_pos : 0 < |R1.f.c| := abs_pos.mpr hc1_ne
    set k2 := (isqrtZ D + R1.f.beta) / |R1.f.c|
    have hcq2 : R1.f.c * rhoQ D R1.f = |R1.f.c| * k2 := by
      unfold rhoQ; dsimp only [k2]; split_ifs with hcp
      · rw [abs_of_pos hcp]
      · rw [abs_of_neg (by omega)]; ring
    have hb2 : R2.f.beta = |R1.f.c| * k2 - R1.f.beta := by
      unfold R2 FormRep.applyStep FormRep.act T2 SL2Step.rhoOf actForm; dsimp only; linarith
    have hrem2 := Int.mul_ediv_add_emod (isqrtZ D + R1.f.beta) |R1.f.c|
    have hmod2_lo := Int.emod_nonneg (isqrtZ D + R1.f.beta) (ne_of_gt hc1_pos)
    have hmod2_hi := Int.emod_lt_of_pos (isqrtZ D + R1.f.beta) hc1_pos
    have hb2_le : R2.f.beta ≤ isqrtZ D := by dsimp only [k2] at hb2; linarith
    have hb2_lo : isqrtZ D - |R1.f.c| < R2.f.beta := by dsimp only [k2] at hb2; linarith
    have hb2_pos : 0 < R2.f.beta := by omega
    have hred2 : IsReduced D R2.f :=
      ⟨R2.disc, hb2_pos, hb2_le, by rw [ha2]; omega, by rw [ha2]; omega⟩
    have hT2_bd : T2.maxAbs ≤ 2 * D + 1 := by
      unfold T2 SL2Step.maxAbs SL2Step.rhoOf; dsimp only; simp only [abs_zero, abs_neg, abs_one]
      have hq_abs : |rhoQ D R1.f| = |k2| := by
        unfold rhoQ; dsimp only [k2]; split_ifs <;> simp [abs_neg]
      have hk2_le : |k2| ≤ 2 * isqrtZ D := by
        have hk2_nn : 0 ≤ k2 := Int.ediv_nonneg (by omega) (le_of_lt hc1_pos)
        rw [abs_of_nonneg hk2_nn]
        have h2 : |R1.f.c| * k2 ≤ 2 * isqrtZ D := by dsimp only [k2]; linarith
        have h3 : 1 * k2 ≤ |R1.f.c| * k2 := mul_le_mul_of_nonneg_right (by omega) hk2_nn
        linarith
      change max 0 (max 1 (max 1 |rhoQ D R1.f|)) ≤ 2 * D + 1; omega
    have hmax2 : P2.maxAbs ≤ max P.maxAbs (4 * (|R.f.a| + |R.f.beta| + 4 * D + M + 6)) := by
      have hpu := pushUnim_maxAbs_le_of_eq hM P1 P1.lastIdx P1.lastIdx_lt T2 R2 (by rw [hlast1])
      have ha2_bd : |R2.f.a| ≤ 2 * D := by rw [ha2]; omega
      have hb2_bd : |R2.f.beta| ≤ D := by rw [abs_of_pos hb2_pos]; omega
      have hc2_bd : |R2.f.c| ≤ 2 * D := by have := isReduced_abs_c_bounds hD hns hred2; omega
      refine le_trans hpu (max_le hmax1 (le_trans ?_ (le_max_right _ _)))
      exact max_le (max_le (max_le (by omega) (by omega)) (max_le (by omega) (by omega))) (by omega)
    -- `quadVal` bounds for `R2`
    have hsD_lt : (isqrtZ D : ℝ) < Real.sqrt (D : ℝ) := isqrtZ_lt_sqrt hD hns
    have hqv2_mul : (R1.f.a : ℝ) * quadVal D R2.u R2.v =
        ((R1.f.beta : ℝ) + Real.sqrt (D : ℝ)) * quadVal D R.u R.v := by
      have hu2 : R2.u = R1.r := by unfold R2 FormRep.applyStep FormRep.act T2 SL2Step.rhoOf; dsimp only; ring
      have hv2 : R2.v = R1.s := by unfold R2 FormRep.applyStep FormRep.act T2 SL2Step.rhoOf; dsimp only; ring
      rw [hu2, hv2, ← hqv1]; exact R1.mul_r_s (le_of_lt hD)
    have hqv2_abs : |(R1.f.a : ℝ)| * |quadVal D R2.u R2.v| =
        |(R1.f.beta : ℝ) + Real.sqrt (D : ℝ)| * |quadVal D R.u R.v| := by
      rw [← abs_mul, hqv2_mul, abs_mul]
    have hb1_abs_lt : |(R1.f.beta : ℝ)| < Real.sqrt (D : ℝ) := by
      have : |R1.f.beta| ≤ isqrtZ D := abs_le.mpr ⟨hb1_lo2, hb1_le⟩
      have hR : |(R1.f.beta : ℝ)| ≤ (isqrtZ D : ℝ) := by exact_mod_cast this
      linarith
    have hbp_le : |(R1.f.beta : ℝ) + Real.sqrt (D : ℝ)| ≤ 2 * Real.sqrt (D : ℝ) := by
      have := abs_add_le (R1.f.beta : ℝ) (Real.sqrt (D : ℝ))
      rw [abs_of_pos hsqD_pos] at this; linarith
    have hbm_le : |(R1.f.beta : ℝ) - Real.sqrt (D : ℝ)| ≤ 2 * Real.sqrt (D : ℝ) := by
      have := abs_sub (R1.f.beta : ℝ) (Real.sqrt (D : ℝ))
      rw [abs_of_pos hsqD_pos] at this; linarith
    have hc1_ge1 : (1 : ℝ) ≤ |(R1.f.c : ℝ)| := by exact_mod_cast (by omega : (1 : ℤ) ≤ |R1.f.c|)
    have hprod_b : |(R1.f.beta : ℝ) + Real.sqrt (D : ℝ)| * |(R1.f.beta : ℝ) - Real.sqrt (D : ℝ)| =
        |(R1.f.a : ℝ)| * |(R1.f.c : ℝ)| := by
      rw [← abs_mul, ← abs_mul]; congr 1
      have hsq : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (by exact_mod_cast (le_of_lt hD))
      have hdisc : (R1.f.beta : ℝ) ^ 2 - (R1.f.a : ℝ) * (R1.f.c : ℝ) = (D : ℝ) := by exact_mod_cast R1.disc
      calc ((R1.f.beta : ℝ) + Real.sqrt (D : ℝ)) * ((R1.f.beta : ℝ) - Real.sqrt (D : ℝ))
          = (R1.f.beta : ℝ) ^ 2 - Real.sqrt (D : ℝ) ^ 2 := by ring
        _ = (R1.f.beta : ℝ) ^ 2 - (D : ℝ) := by rw [hsq]
        _ = (R1.f.a : ℝ) * (R1.f.c : ℝ) := by linarith
    have hge2 : P.reps.length ≤ P2.reps.length := by rw [hlen2, hlen1]; omega
    have hle2 : P2.reps.length ≤ P.reps.length + 2 := by rw [hlen2, hlen1]
    have hred2' : IsReduced D (P2.reps[P2.lastIdx]'P2.lastIdx_lt).f := by rw [hlast2]; exact hred2
    refine ⟨P2, P2.lastIdx, P2.lastIdx_lt, hge2, hle2, hmax2, hred2', ?_, ?_, ?_⟩
    · rw [hlast2]
      have h1 : |quadVal D R.u R.v| / (2 * Real.sqrt (D : ℝ)) ≤ |quadVal D R2.u R2.v| := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt (D : ℝ))]
        have hbp_lo : |(R1.f.a : ℝ)| ≤ |(R1.f.beta : ℝ) + Real.sqrt (D : ℝ)| * (2 * Real.sqrt (D : ℝ)) := by
          calc |(R1.f.a : ℝ)| = |(R1.f.a : ℝ)| * 1 := (mul_one _).symm
            _ ≤ |(R1.f.a : ℝ)| * |(R1.f.c : ℝ)| := mul_le_mul_of_nonneg_left hc1_ge1 (abs_nonneg _)
            _ = |(R1.f.beta : ℝ) + Real.sqrt (D : ℝ)| * |(R1.f.beta : ℝ) - Real.sqrt (D : ℝ)| := hprod_b.symm
            _ ≤ |(R1.f.beta : ℝ) + Real.sqrt (D : ℝ)| * (2 * Real.sqrt (D : ℝ)) :=
                mul_le_mul_of_nonneg_left hbm_le (abs_nonneg _)
        have h2 : |(R1.f.a : ℝ)| * |quadVal D R.u R.v| ≤
            |(R1.f.a : ℝ)| * (|quadVal D R2.u R2.v| * (2 * Real.sqrt (D : ℝ))) := by
          calc |(R1.f.a : ℝ)| * |quadVal D R.u R.v|
              ≤ (|(R1.f.beta : ℝ) + Real.sqrt (D : ℝ)| * (2 * Real.sqrt (D : ℝ))) * |quadVal D R.u R.v| :=
                mul_le_mul_of_nonneg_right hbp_lo (abs_nonneg _)
            _ = (|(R1.f.beta : ℝ) + Real.sqrt (D : ℝ)| * |quadVal D R.u R.v|) * (2 * Real.sqrt (D : ℝ)) := by ring
            _ = (|(R1.f.a : ℝ)| * |quadVal D R2.u R2.v|) * (2 * Real.sqrt (D : ℝ)) := by rw [hqv2_abs]
            _ = |(R1.f.a : ℝ)| * (|quadVal D R2.u R2.v| * (2 * Real.sqrt (D : ℝ))) := by ring
        have ha1_posR : (0 : ℝ) < |(R1.f.a : ℝ)| := by rw [ha1]; linarith
        exact le_of_mul_le_mul_left h2 ha1_posR
      calc |quadVal D R.u R.v| / (2 * Real.sqrt (D : ℝ) * |(R.f.a : ℝ)|)
          ≤ |quadVal D R.u R.v| / (2 * Real.sqrt (D : ℝ)) := by
            apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
            exact le_mul_of_one_le_right (by positivity) ha_ge1R
        _ ≤ |quadVal D R2.u R2.v| := h1
    · rw [hlast2]
      have ha1_ge1 : (1 : ℝ) ≤ |(R1.f.a : ℝ)| := by rw [ha1]; exact ha_ge1R
      calc |quadVal D R2.u R2.v|
          ≤ |(R1.f.a : ℝ)| * |quadVal D R2.u R2.v| := le_mul_of_one_le_left (abs_nonneg _) ha1_ge1
        _ = |(R1.f.beta : ℝ) + Real.sqrt (D : ℝ)| * |quadVal D R.u R.v| := hqv2_abs
        _ ≤ 2 * Real.sqrt (D : ℝ) * |quadVal D R.u R.v| :=
            mul_le_mul_of_nonneg_right hbp_le (abs_nonneg _)
    · intro j hj
      have h2 : P2.reps[j]'(by omega) = P1.reps[j]'(by omega) := List.getElem_append_left (by omega)
      have h1 : P1.reps[j]'(by omega) = P.reps[j]'hj := List.getElem_append_left hj
      rw [h2, h1]

/-- Push fast Euclidean reduction onto a `DagPrefix`, keeping every intermediate form
and step bounded by `4 * (|R.f.a| + |R.f.beta| + 4 * D + M + 6)` and tracking `quadVal` bounds. -/
theorem exists_push_fast_reduce {D M : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D) (hM : 0 < M)
    (P : DagPrefix D M) (idx : ℕ) (hidx : idx < P.reps.length) :
    let R := P.reps[idx]'hidx
    ∃ (P' : DagPrefix D M) (idx' : ℕ) (hidx' : idx' < P'.reps.length)
      (hge : P.reps.length ≤ P'.reps.length),
      P'.reps.length ≤ P.reps.length + (2 * Nat.log 2 R.f.a.natAbs + 4) ∧
      P'.maxAbs ≤ max P.maxAbs (4 * (|R.f.a| + |R.f.beta| + 4 * D + M + 6)) ∧
      IsReduced D (P'.reps[idx']'hidx').f ∧
      |quadVal D R.u R.v| / (2 * Real.sqrt (D : ℝ) * |(R.f.a : ℝ)|) ≤
        |quadVal D (P'.reps[idx']'hidx').u (P'.reps[idx']'hidx').v| ∧
      |quadVal D (P'.reps[idx']'hidx').u (P'.reps[idx']'hidx').v| ≤
        2 * Real.sqrt (D : ℝ) * |quadVal D R.u R.v| ∧
      (∀ j (hj : j < P.reps.length), P'.reps[j]'(by omega) = P.reps[j]'hj) := by
  have hsqD_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hD)
  suffices haux : ∀ n : ℕ, ∀ (P : DagPrefix D M) (idx : ℕ) (hidx : idx < P.reps.length),
      (P.reps[idx]'hidx).f.a.natAbs ≤ n →
      let R := P.reps[idx]'hidx
      ∃ (P' : DagPrefix D M) (idx' : ℕ) (hidx' : idx' < P'.reps.length)
        (hge : P.reps.length ≤ P'.reps.length),
        P'.reps.length ≤ P.reps.length + (2 * Nat.log 2 R.f.a.natAbs + 4) ∧
        P'.maxAbs ≤ max P.maxAbs (4 * (|R.f.a| + |R.f.beta| + 4 * D + M + 6)) ∧
        IsReduced D (P'.reps[idx']'hidx').f ∧
        |quadVal D R.u R.v| / (2 * Real.sqrt (D : ℝ) * |(R.f.a : ℝ)|) ≤
          |quadVal D (P'.reps[idx']'hidx').u (P'.reps[idx']'hidx').v| ∧
        |quadVal D (P'.reps[idx']'hidx').u (P'.reps[idx']'hidx').v| ≤
          2 * Real.sqrt (D : ℝ) * |quadVal D R.u R.v| ∧
        (∀ j (hj : j < P.reps.length), P'.reps[j]'(by omega) = P.reps[j]'hj) by
    exact haux (P.reps[idx]'hidx).f.a.natAbs P idx hidx (le_refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro P idx hidx hle
    set R := P.reps[idx]'hidx
    have ha_ne : R.f.a ≠ 0 := R.a_ne_zero hns
    have ha_pos : 0 < |R.f.a| := abs_pos.mpr ha_ne
    have hbn : 0 ≤ |R.f.beta| := abs_nonneg _
    by_cases hbig : 2 * isqrtZ D + 1 < |R.f.a|
    · -- Phase 1: push `SL2Step.shift k` then `SL2Step.swap`
      set aAbs := |R.f.a|
      set m := (R.f.beta + aAbs / 2) / aAbs
      set k := if 0 < R.f.a then -m else m
      set T1 := SL2Step.shift k
      set T2 := SL2Step.swap
      have hE_eq : euclidHalfSteps R.f = [T1, T2] := rfl
      have ⟨ha_half, hsteps_bd⟩ := euclidHalfSteps_abs_a_lt hD hns R hbig
      set P1 := P.pushUnim hM idx hidx T1
      have hlen1 : P1.reps.length = P.reps.length + 1 := P.pushUnim_length hM idx hidx T1
      set Rs := R.applyStep T1
      have hlast1 : P1.reps[P1.lastIdx]'P1.lastIdx_lt = Rs := P.pushUnim_last hM idx hidx T1
      set P2 := P1.pushUnim hM P1.lastIdx P1.lastIdx_lt T2
      have hlen2 : P2.reps.length = P1.reps.length + 1 := P1.pushUnim_length hM P1.lastIdx P1.lastIdx_lt T2
      set R1 := Rs.applyStep T2
      have hlast2 : P2.reps[P2.lastIdx]'P2.lastIdx_lt = R1 := by
        rw [P1.pushUnim_last hM P1.lastIdx P1.lastIdx_lt T2, hlast1]
      have hR1_euclid : R1 = R.applySteps (euclidHalfSteps R.f) := rfl
      rw [← hR1_euclid] at ha_half
      have hRs_a : Rs.f.a = R.f.a := by
        unfold Rs FormRep.applyStep FormRep.act T1 SL2Step.shift actForm; dsimp only; ring
      have hRs_b_le : |Rs.f.beta| ≤ aAbs / 2 := by
        have hshift_b : Rs.f.beta = R.f.beta + R.f.a * k := by
          unfold Rs FormRep.applyStep FormRep.act T1 SL2Step.shift actForm; dsimp only; ring
        have hak : R.f.a * k = -(aAbs * m) := by
          dsimp only [k, aAbs]; split_ifs with hap
          · rw [abs_of_pos hap]; ring
          · rw [abs_of_neg (by omega)]; ring
        have hrem := Int.mul_ediv_add_emod (R.f.beta + aAbs / 2) aAbs
        have hmod_lo := Int.emod_nonneg (R.f.beta + aAbs / 2) (ne_of_gt ha_pos)
        have hmod_hi := Int.emod_lt_of_pos (R.f.beta + aAbs / 2) ha_pos
        rw [hshift_b, hak]
        have hval : R.f.beta + -(aAbs * m) = (R.f.beta + aAbs / 2) % aAbs - aAbs / 2 := by
          dsimp only [m]; linarith
        rw [hval]; exact abs_le.mpr ⟨by omega, by omega⟩
      have hR1_a_eq : R1.f.a = Rs.f.c := by
        unfold R1 FormRep.applyStep FormRep.act T2 SL2Step.swap actForm; dsimp only; ring
      have hR1_b_eq : R1.f.beta = -Rs.f.beta := by
        unfold R1 FormRep.applyStep FormRep.act T2 SL2Step.swap actForm; dsimp only; ring
      have hR1_c_eq : R1.f.c = R.f.a := by
        rw [← hRs_a]; unfold R1 FormRep.applyStep FormRep.act T2 SL2Step.swap actForm; dsimp only; ring
      have hRs_c_le : |Rs.f.c| ≤ aAbs / 2 := by rw [← hR1_a_eq]; exact ha_half
      have hT1_bd : T1.maxAbs ≤ |R.f.a| + |R.f.beta| + 2 := by
        have hb := hsteps_bd T1 (by rw [hE_eq]; exact List.mem_cons_self ..)
        have hdiv : (|R.f.beta| + |R.f.a|) / |R.f.a| ≤ |R.f.beta| + |R.f.a| := by
          exact Int.ediv_le_self |R.f.a| (by positivity)
        omega
      have hT2_bd : T2.maxAbs ≤ 1 := by
        unfold T2 SL2Step.maxAbs SL2Step.swap; dsimp only; simp
      have hmax1 : P1.maxAbs ≤ max P.maxAbs (4 * (|R.f.a| + |R.f.beta| + 4 * D + M + 6)) := by
        have hpu := P.pushUnim_maxAbs_le hM idx hidx T1
        change P1.maxAbs ≤ max P.maxAbs (max (max (max |Rs.f.a| |Rs.f.beta|) (max |Rs.f.c| M)) (3 * T1.maxAbs + 2)) at hpu
        refine le_trans hpu (max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _)))
        rw [hRs_a]
        exact max_le (max_le (max_le (by omega) (by omega)) (max_le (by omega) (by omega))) (by omega)
      have hmax2 : P2.maxAbs ≤ max P.maxAbs (4 * (|R.f.a| + |R.f.beta| + 4 * D + M + 6)) := by
        have hpu := P1.pushUnim_maxAbs_le hM P1.lastIdx P1.lastIdx_lt T2
        rw [hlast1] at hpu
        change P2.maxAbs ≤ max P1.maxAbs (max (max (max |R1.f.a| |R1.f.beta|) (max |R1.f.c| M)) (3 * T2.maxAbs + 2)) at hpu
        refine le_trans hpu (max_le hmax1 (le_trans ?_ (le_max_right _ _)))
        rw [hR1_b_eq, abs_neg, hR1_c_eq]
        exact max_le (max_le (max_le (by omega) (by omega)) (max_le (by omega) (by omega))) (by omega)
      have ha1_ne : R1.f.a ≠ 0 := R1.a_ne_zero hns
      have hRs_qv : quadVal D Rs.u Rs.v = quadVal D R.u R.v := R.applyStep_shift_quadVal k
      have hqv1_mul : (R.f.a : ℝ) * quadVal D R1.u R1.v =
          ((Rs.f.beta : ℝ) + Real.sqrt (D : ℝ)) * quadVal D R.u R.v := by
        have hu1 : R1.u = Rs.r := by unfold R1 FormRep.applyStep FormRep.act T2 SL2Step.swap; dsimp only; ring
        have hv1 : R1.v = Rs.s := by unfold R1 FormRep.applyStep FormRep.act T2 SL2Step.swap; dsimp only; ring
        rw [hu1, hv1, ← hRs_a, ← hRs_qv]
        exact Rs.mul_r_s (le_of_lt hD)
      have hqv1_abs : |(R.f.a : ℝ)| * |quadVal D R1.u R1.v| =
          |(Rs.f.beta : ℝ) + Real.sqrt (D : ℝ)| * |quadVal D R.u R.v| := by
        rw [← abs_mul, hqv1_mul, abs_mul]
      have hsqD_half : Real.sqrt (D : ℝ) ≤ |(R.f.a : ℝ)| / 2 := by
        have h1 : Real.sqrt (D : ℝ) < (isqrtZ D : ℝ) + 1 := sqrt_lt_isqrtZ_succ hD
        have h2 : 2 * (isqrtZ D + 1) ≤ |R.f.a| := by omega
        have h2R : 2 * ((isqrtZ D : ℝ) + 1) ≤ |(R.f.a : ℝ)| := by exact_mod_cast h2
        linarith
      have hRs_b_half : |(Rs.f.beta : ℝ)| ≤ |(R.f.a : ℝ)| / 2 := by
        have h1 : 2 * |Rs.f.beta| ≤ |R.f.a| := by omega
        have h1R : 2 * |(Rs.f.beta : ℝ)| ≤ |(R.f.a : ℝ)| := by exact_mod_cast h1
        linarith
      have hbp_le_a : |(Rs.f.beta : ℝ) + Real.sqrt (D : ℝ)| ≤ |(R.f.a : ℝ)| := by
        have := abs_add_le (Rs.f.beta : ℝ) (Real.sqrt (D : ℝ))
        rw [abs_of_pos hsqD_pos] at this; linarith
      have hbm_le_a : |(Rs.f.beta : ℝ) - Real.sqrt (D : ℝ)| ≤ |(R.f.a : ℝ)| := by
        have := abs_sub (Rs.f.beta : ℝ) (Real.sqrt (D : ℝ))
        rw [abs_of_pos hsqD_pos] at this; linarith
      have ha_posR : (0 : ℝ) < |(R.f.a : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr ha_ne)
      have ha1_posR : (0 : ℝ) < |(R1.f.a : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr ha1_ne)
      have hqv1_le : |quadVal D R1.u R1.v| ≤ |quadVal D R.u R.v| := by
        have h1 : |(R.f.a : ℝ)| * |quadVal D R1.u R1.v| ≤ |(R.f.a : ℝ)| * |quadVal D R.u R.v| := by
          rw [hqv1_abs]; exact mul_le_mul_of_nonneg_right hbp_le_a (abs_nonneg _)
        exact le_of_mul_le_mul_left h1 ha_posR
      have hprod_bs : |(Rs.f.beta : ℝ) + Real.sqrt (D : ℝ)| * |(Rs.f.beta : ℝ) - Real.sqrt (D : ℝ)| =
          |(R.f.a : ℝ)| * |(R1.f.a : ℝ)| := by
        rw [← abs_mul, ← abs_mul, hR1_a_eq, ← hRs_a]
        congr 1
        have hsq : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (by exact_mod_cast (le_of_lt hD))
        have hdisc : (Rs.f.beta : ℝ) ^ 2 - (Rs.f.a : ℝ) * (Rs.f.c : ℝ) = (D : ℝ) := by exact_mod_cast Rs.disc
        nlinarith
      have hqv1_lo : |quadVal D R.u R.v| / |(R.f.a : ℝ)| ≤ |quadVal D R1.u R1.v| / |(R1.f.a : ℝ)| := by
        rw [div_le_div_iff₀ ha_posR ha1_posR]
        have hbp_ge : |(R1.f.a : ℝ)| ≤ |(Rs.f.beta : ℝ) + Real.sqrt (D : ℝ)| := by
          have h1 : |(R.f.a : ℝ)| * |(R1.f.a : ℝ)| ≤
              |(R.f.a : ℝ)| * |(Rs.f.beta : ℝ) + Real.sqrt (D : ℝ)| := by
            calc |(R.f.a : ℝ)| * |(R1.f.a : ℝ)|
                = |(Rs.f.beta : ℝ) + Real.sqrt (D : ℝ)| * |(Rs.f.beta : ℝ) - Real.sqrt (D : ℝ)| :=
                  hprod_bs.symm
              _ ≤ |(Rs.f.beta : ℝ) + Real.sqrt (D : ℝ)| * |(R.f.a : ℝ)| :=
                  mul_le_mul_of_nonneg_left hbm_le_a (abs_nonneg _)
              _ = |(R.f.a : ℝ)| * |(Rs.f.beta : ℝ) + Real.sqrt (D : ℝ)| := mul_comm _ _
          exact le_of_mul_le_mul_left h1 ha_posR
        calc |quadVal D R.u R.v| * |(R1.f.a : ℝ)|
            ≤ |quadVal D R.u R.v| * |(Rs.f.beta : ℝ) + Real.sqrt (D : ℝ)| :=
              mul_le_mul_of_nonneg_left hbp_ge (abs_nonneg _)
          _ = |(Rs.f.beta : ℝ) + Real.sqrt (D : ℝ)| * |quadVal D R.u R.v| := mul_comm _ _
          _ = |(R.f.a : ℝ)| * |quadVal D R1.u R1.v| := hqv1_abs.symm
          _ = |quadVal D R1.u R1.v| * |(R.f.a : ℝ)| := mul_comm _ _
      have ha1_lt : R1.f.a.natAbs < R.f.a.natAbs := by
        have h1 : (R1.f.a.natAbs : ℤ) = |R1.f.a| := Int.natCast_natAbs _
        have h2 : (R.f.a.natAbs : ℤ) = |R.f.a| := Int.natCast_natAbs _
        omega
      have hlog : Nat.log 2 R1.f.a.natAbs + 1 ≤ Nat.log 2 R.f.a.natAbs := by
        have h1 : (R1.f.a.natAbs : ℤ) = |R1.f.a| := Int.natCast_natAbs _
        have h2 : (R.f.a.natAbs : ℤ) = |R.f.a| := Int.natCast_natAbs _
        have h2le : 2 * R1.f.a.natAbs ≤ R.f.a.natAbs := by omega
        have h1pos : 0 < R1.f.a.natAbs := Int.natAbs_pos.mpr ha1_ne
        have hpow := Nat.pow_log_le_self 2 (ne_of_gt h1pos)
        have hpow2 : 2 ^ (Nat.log 2 R1.f.a.natAbs + 1) ≤ R.f.a.natAbs := by rw [pow_succ']; omega
        exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hpow2
      obtain ⟨P3, idx3, hidx3, hge3, hlen3, hmax3, hred3, hlo3, hhi3, hpres3⟩ :=
        ih R1.f.a.natAbs (by omega) P2 P2.lastIdx P2.lastIdx_lt (by rw [hlast2])
      rw [hlast2] at hlen3 hmax3 hlo3 hhi3
      refine ⟨P3, idx3, hidx3, by omega, by omega, ?_, hred3, ?_, ?_, ?_⟩
      · have hR1_bd : 4 * (|R1.f.a| + |R1.f.beta| + 4 * D + M + 6) ≤
            4 * (|R.f.a| + |R.f.beta| + 4 * D + M + 6) := by
          have hba : |Rs.f.beta| ≤ |R.f.a| / 2 := hRs_b_le
          rw [hR1_b_eq, abs_neg]; omega
        exact le_trans hmax3 (max_le hmax2 (le_trans hR1_bd (le_max_right _ _)))
      · calc |quadVal D R.u R.v| / (2 * Real.sqrt (D : ℝ) * |(R.f.a : ℝ)|)
            = (|quadVal D R.u R.v| / |(R.f.a : ℝ)|) / (2 * Real.sqrt (D : ℝ)) := by ring
          _ ≤ (|quadVal D R1.u R1.v| / |(R1.f.a : ℝ)|) / (2 * Real.sqrt (D : ℝ)) :=
              div_le_div_of_nonneg_right hqv1_lo (by positivity)
          _ = |quadVal D R1.u R1.v| / (2 * Real.sqrt (D : ℝ) * |(R1.f.a : ℝ)|) := by ring
          _ ≤ |quadVal D (P3.reps[idx3]'hidx3).u (P3.reps[idx3]'hidx3).v| := hlo3
      · calc |quadVal D (P3.reps[idx3]'hidx3).u (P3.reps[idx3]'hidx3).v|
            ≤ 2 * Real.sqrt (D : ℝ) * |quadVal D R1.u R1.v| := hhi3
          _ ≤ 2 * Real.sqrt (D : ℝ) * |quadVal D R.u R.v| :=
              mul_le_mul_of_nonneg_left hqv1_le (by positivity)
      · intro j hj
        have h3 := hpres3 j (by omega)
        have h2 : P2.reps[j]'(by omega) = P1.reps[j]'(by omega) := List.getElem_append_left (by omega)
        have h1 : P1.reps[j]'(by omega) = P.reps[j]'hj := List.getElem_append_left hj
        rw [h3, h2, h1]
    · push Not at hbig
      obtain ⟨P', idx', hidx', hge, hlen, hmax, hred, hlo, hhi, hpres⟩ :=
        exists_push_phase2_reduce hD hns hM P idx hidx hbig
      exact ⟨P', idx', hidx', hge, by omega, hmax, hred, hlo, hhi, hpres⟩

/-! ### 4. Halving-by-Squaring Orbit Node Construction (`exists_buildOrbitNode`) -/

/-- Step threshold for halving-by-squaring in `exists_buildOrbitNode`. -/
def orbitStepThresh (D M : ℤ) : ℕ :=
  16000 * D.toNat ^ 6 * M.toNat ^ 8 + 16

/-- Uniform `maxAbs` ceiling for all nodes added by `exists_buildOrbitNode`. -/
def orbitMaxAbs (D M : ℤ) : ℤ :=
  1000000 * (D + 2) ^ 6 * (M + 2) ^ 12 + 1000

/-- Per-level node budget in `exists_buildOrbitNode`. -/
def orbitLevelBudget (D M : ℤ) : ℕ :=
  8 * Nat.log 2 (orbitStepThresh D M) + 20

/-- Helper: cancelling `rhoIter k` from two reduced forms with equal `k`-th iterates. -/
private theorem rhoIter_inj_of_isReduced {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D)
    (k : ℕ) (R1 R2 : FormRep D) (h1 : IsReduced D R1.f) (h2 : IsReduced D R2.f)
    (heq : R1.rhoIter k = R2.rhoIter k) : R1 = R2 := by
  induction k generalizing R1 R2 with
  | zero => exact heq
  | succ k ih =>
    have h1' : IsReduced D (R1.rhoIter k).f := FormRep.rhoIter_isReduced hD hns R1 h1 k
    have h2' : IsReduced D (R2.rhoIter k).f := FormRep.rhoIter_isReduced hD hns R2 h2 k
    have hstep : (R1.rhoIter k).rho = (R2.rhoIter k).rho := heq
    have hinv := congrArg FormRep.rhoInv hstep
    rw [FormRep.rhoInv_rho hD hns _ h1', FormRep.rhoInv_rho hD hns _ h2'] at hinv
    exact ih R1 R2 h1 h2 hinv

/-- Helper: applying `SL2Step.negStep` to `P` at a reduced node keeps `maxAbs` bounded. -/
private theorem pushNeg_maxAbs_le {D M : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D) (hM : 0 < M)
    (P : DagPrefix D M) (idx : ℕ) (hidx : idx < P.reps.length)
    (hr : IsReduced D (P.reps[idx]'hidx).f) :
    (P.pushUnim hM idx hidx SL2Step.negStep).maxAbs ≤
      max P.maxAbs (orbitMaxAbs D M) := by
  have hpu := P.pushUnim_maxAbs_le hM idx hidx SL2Step.negStep
  have hs_le : isqrtZ D ≤ D := by have := isqrtZ_sq_lt hD hns; nlinarith
  have hf_eq : ((P.reps[idx]'hidx).applyStep SL2Step.negStep).f = (P.reps[idx]'hidx).f :=
    (P.reps[idx]'hidx).neg_f
  have ha : |(P.reps[idx]'hidx).f.a| ≤ 2 * D := by
    have := hr.2.2.2.2; have := hr.2.2.1; omega
  have hb : |(P.reps[idx]'hidx).f.beta| ≤ D := by
    have := hr.2.1; have := hr.2.2.1; rw [abs_of_pos (by omega)]; omega
  have hc : |(P.reps[idx]'hidx).f.c| ≤ 2 * D := by
    have := isReduced_abs_c_bounds hD hns hr; have := hr.2.2.1; omega
  have hT : SL2Step.negStep.maxAbs = 1 := by
    unfold SL2Step.maxAbs SL2Step.negStep; decide
  have hDM : 2 * D + M + 10 ≤ orbitMaxAbs D M := by
    unfold orbitMaxAbs
    have h1 : (1 : ℤ) ≤ (D + 2) ^ 6 := one_le_pow₀ (by omega)
    have h2 : (1 : ℤ) ≤ (M + 2) ^ 12 := one_le_pow₀ (by omega)
    have h3 : D + 2 ≤ (D + 2) ^ 6 := le_self_pow₀ (by omega) (by decide)
    have h4 : M + 2 ≤ (M + 2) ^ 12 := le_self_pow₀ (by omega) (by decide)
    have h5 : (D + 2) * (M + 2) ≤ (D + 2) ^ 6 * (M + 2) ^ 12 :=
      mul_le_mul h3 h4 (by omega) (by positivity)
    have h6 : 2 * D + M + 4 ≤ 2 * ((D + 2) * (M + 2)) := by nlinarith
    linarith
  refine le_trans hpu (max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _)))
  rw [hf_eq, hT]
  exact max_le (max_le (max_le (by omega) (by omega)) (max_le (by omega) (by omega))) (by omega)

/-- Helper: given `V(n) > 1`, there exists `m < n` with `V(m) ≤ √(V(n))` and `V(n) / (4 * D) < V(m)^2`. -/
private theorem exists_half_orbit_index {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D)
    (n : ℕ) (hgt : 1 < |quadVal D ((initFormRep D).rhoIter n).u ((initFormRep D).rhoIter n).v|) :
    ∃ m : ℕ, m < n ∧
      |quadVal D ((initFormRep D).rhoIter m).u ((initFormRep D).rhoIter m).v| ≤
        Real.sqrt |quadVal D ((initFormRep D).rhoIter n).u ((initFormRep D).rhoIter n).v| ∧
      |quadVal D ((initFormRep D).rhoIter n).u ((initFormRep D).rhoIter n).v| / (4 * (D : ℝ)) ≤
        |quadVal D ((initFormRep D).rhoIter m).u ((initFormRep D).rhoIter m).v| ^ 2 := by
  let V : ℕ → ℝ := fun k => |quadVal D ((initFormRep D).rhoIter k).u ((initFormRep D).rhoIter k).v|
  have hV0 : V 0 = 1 := initFormRep_abs_quadVal D
  have hsq_ge1 : 1 ≤ Real.sqrt (V n) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (le_of_lt hgt)
  -- Find the largest `m < n` with `V m ≤ √(V n)`
  have haux : ∀ k : ℕ, k ≤ n → V k ≤ Real.sqrt (V n) →
      ∃ m : ℕ, k ≤ m ∧ m < n ∧ V m ≤ Real.sqrt (V n) ∧ Real.sqrt (V n) < V (m + 1) := by
    intro k
    induction hdiff : n - k generalizing k with
    | zero =>
      intro hk hVk
      have hkn : k = n := by omega
      subst hkn
      have hsq_lt : Real.sqrt (V k) < V k := by
        have hpos : 0 < Real.sqrt (V k) := Real.sqrt_pos.mpr (by linarith)
        have hsq : Real.sqrt (V k) ^ 2 = V k := Real.sq_sqrt (by linarith)
        nlinarith
      linarith
    | succ d ih =>
      intro hk hVk
      by_cases hnext : V (k + 1) ≤ Real.sqrt (V n)
      · obtain ⟨m, hkm, hmn, hm1, hm2⟩ := ih (k + 1) (by omega) (by omega) hnext
        exact ⟨m, by omega, hmn, hm1, hm2⟩
      · push Not at hnext
        exact ⟨k, le_refl _, by omega, hVk, hnext⟩
  obtain ⟨m, _, hmn, hm_le, hm_gt⟩ := haux 0 (Nat.zero_le n) (by rw [hV0]; exact hsq_ge1)
  refine ⟨m, hmn, hm_le, ?_⟩
  have hrm := FormRep.rhoIter_isReduced hD hns (initFormRep D) (initReducedForm_isReduced hD) m
  have hsucc : V (m + 1) ≤ 2 * Real.sqrt (D : ℝ) * V m := rhoIter_succ_le hD hns _ hrm
  have h1 : Real.sqrt (V n) ≤ 2 * Real.sqrt (D : ℝ) * V m := le_trans (le_of_lt hm_gt) hsucc
  have hsq1 : Real.sqrt (V n) ^ 2 ≤ (2 * Real.sqrt (D : ℝ) * V m) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rw [Real.sq_sqrt (by linarith)] at hsq1
  have hsqD : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (by exact_mod_cast le_of_lt hD)
  have h2 : (2 * Real.sqrt (D : ℝ) * V m) ^ 2 = 4 * (D : ℝ) * V m ^ 2 := by
    calc (2 * Real.sqrt (D : ℝ) * V m) ^ 2
        = 4 * Real.sqrt (D : ℝ) ^ 2 * V m ^ 2 := by ring
      _ = 4 * (D : ℝ) * V m ^ 2 := by rw [hsqD]
  rw [h2] at hsq1
  have h4D : (0 : ℝ) < 4 * (D : ℝ) := by positivity
  exact (div_le_iff₀ h4D).mpr (by linarith)

private theorem orbitMaxAbs_ge_K {D M : ℤ} (hD : 0 < D) (hM : 0 < M) :
    4 * (13 * D * M ^ 2 + M + 2) * (D + 2) * (M + 1) + 4 ≤ orbitMaxAbs D M := by
  unfold orbitMaxAbs
  have h1 : D * M ^ 2 ≤ (D + 2) * (M + 2) ^ 2 :=
    mul_le_mul (by omega) (pow_le_pow_left₀ (le_of_lt hM) (by omega) 2) (sq_nonneg M) (by omega)
  have h2 : M + 2 ≤ (D + 2) * (M + 2) ^ 2 := by
    have hM2 : M + 2 ≤ (M + 2) ^ 2 := le_self_pow₀ (by omega) (by decide)
    have : 1 * (M + 2) ≤ (D + 2) * (M + 2) ^ 2 := mul_le_mul (by omega) hM2 (by omega) (by omega)
    linarith
  have hK_bd : 13 * D * M ^ 2 + M + 2 ≤ 16 * (D + 2) * (M + 2) ^ 2 := by
    have ha1 : 16 * (D + 2) * (M + 2) ^ 2 = 16 * ((D + 2) * (M + 2) ^ 2) := by ring
    linarith
  have hprod : 4 * (13 * D * M ^ 2 + M + 2) * (D + 2) * (M + 1) ≤
      64 * (D + 2) ^ 2 * (M + 2) ^ 3 := by
    have ha : 4 * (13 * D * M ^ 2 + M + 2) ≤ 64 * (D + 2) * (M + 2) ^ 2 := by linarith
    have hb : 4 * (13 * D * M ^ 2 + M + 2) * (D + 2) ≤ 64 * (D + 2) ^ 2 * (M + 2) ^ 2 := by
      have := mul_le_mul_of_nonneg_right ha (by omega : 0 ≤ D + 2); linarith
    have hnn : 0 ≤ 4 * (13 * D * M ^ 2 + M + 2) * (D + 2) := by
      have : 0 ≤ D * M ^ 2 := mul_nonneg (le_of_lt hD) (sq_nonneg M)
      exact mul_nonneg (by linarith) (by omega)
    have hc : (4 * (13 * D * M ^ 2 + M + 2) * (D + 2)) * (M + 1) ≤
        (64 * (D + 2) ^ 2 * (M + 2) ^ 2) * (M + 2) :=
      mul_le_mul hb (by omega) (by omega) (by
        exact mul_nonneg (mul_nonneg (by omega) (sq_nonneg _)) (sq_nonneg _))
    linarith
  have hpow3 : (D + 2) ^ 2 * (M + 2) ^ 3 ≤ (D + 2) ^ 6 * (M + 2) ^ 12 :=
    mul_le_mul (pow_le_pow_right₀ (by omega) (by decide)) (pow_le_pow_right₀ (by omega) (by decide))
      (pow_nonneg (by omega) 3) (pow_nonneg (by omega) 6)
  have hpos : 0 ≤ (D + 2) ^ 6 * (M + 2) ^ 12 := mul_nonneg (pow_nonneg (by omega) 6) (pow_nonneg (by omega) 12)
  have ha1 : 64 * (D + 2) ^ 2 * (M + 2) ^ 3 = 64 * ((D + 2) ^ 2 * (M + 2) ^ 3) := by ring
  have ha2 : 1000000 * (D + 2) ^ 6 * (M + 2) ^ 12 = 1000000 * ((D + 2) ^ 6 * (M + 2) ^ 12) := by ring
  linarith

/-- Twist a reduced form node `Rm` so its leading coefficient is coprime to `M`, then square it
via `pushCompose`. Produces a node `Rsq` with controlled coefficient sizes and `quadVal` ratio. -/
private theorem exists_orbit_twist_square {D M : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D) (hM : 0 < M)
    (P1 : DagPrefix D M) (idxM : ℕ) (hidxM : idxM < P1.reps.length)
    (hRm_red : IsReduced D (P1.reps[idxM]'hidxM).f) :
    ∃ (P3 : DagPrefix D M) (hge3 : P1.reps.length ≤ P3.reps.length),
      P3.reps.length = P1.reps.length + 2 ∧
      P3.maxAbs ≤ max P1.maxAbs (orbitMaxAbs D M) ∧
      |(P3.reps[P3.lastIdx]'P3.lastIdx_lt).f.a| ≤ 36 * D ^ 2 * M ^ 4 ∧
      |(P3.reps[P3.lastIdx]'P3.lastIdx_lt).f.beta| ≤ 750 * D ^ 3 * M ^ 6 ∧
      |quadVal D (P1.reps[idxM]'hidxM).u (P1.reps[idxM]'hidxM).v| ^ 2 /
        (54 * (D : ℝ) ^ 2 * (M : ℝ) ^ 4) ≤
        |quadVal D (P3.reps[P3.lastIdx]'P3.lastIdx_lt).u (P3.reps[P3.lastIdx]'P3.lastIdx_lt).v| ∧
      |quadVal D (P3.reps[P3.lastIdx]'P3.lastIdx_lt).u (P3.reps[P3.lastIdx]'P3.lastIdx_lt).v| ≤
        16 * (M : ℝ) ^ 2 * (D : ℝ) *
        |quadVal D (P1.reps[idxM]'hidxM).u (P1.reps[idxM]'hidxM).v| ^ 2 ∧
      (∀ j (hj : j < P1.reps.length), P3.reps[j]'(by omega) = P1.reps[j]'hj) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  set Rm := P1.reps[idxM]'hidxM
  -- Step 1: Coprime twist `T` on `Rm`
  obtain ⟨t11, t12, t21, t22, hdetT, ht11, ht12, ht21, ht22, hgcdT⟩ :=
    exists_coprime_twist hM Rm
  set T : SL2Step := ⟨t11, t12, t21, t22, hdetT⟩
  have hT_bd : T.maxAbs ≤ M := by
    unfold T SL2Step.maxAbs; dsimp only
    exact max_le ht11 (max_le ht12 (max_le ht21 ht22))
  set P2 := P1.pushUnim hM idxM hidxM T
  have hlen2 : P2.reps.length = P1.reps.length + 1 := P1.pushUnim_length hM idxM hidxM T
  set Rt := Rm.applyStep T
  have hlast2 : P2.reps[P2.lastIdx]'P2.lastIdx_lt = Rt := P1.pushUnim_last hM idxM hidxM T
  have hRt_gcd : Int.gcd Rt.f.a M = 1 := hgcdT
  have hs_le_D : isqrtZ D ≤ D := by have := isqrtZ_sq_lt hD hns; nlinarith
  have hRm_a : |Rm.f.a| ≤ 2 * D := by have := hRm_red.2.2.2.2; have := hRm_red.2.2.1; omega
  have hRm_b : |Rm.f.beta| ≤ D := by
    have := hRm_red.2.1; have := hRm_red.2.2.1; rw [abs_of_pos (by omega)]; omega
  have hRm_c : |Rm.f.c| ≤ 2 * D := by
    have := isReduced_abs_c_bounds hD hns hRm_red; have := hRm_red.2.2.1; omega
  have hRt_a : |Rt.f.a| ≤ 6 * D * M ^ 2 := by
    have hmul1 : |Rm.f.a * t11 ^ 2| ≤ 2 * D * M ^ 2 := by
      rw [abs_mul, abs_pow]
      have : |t11| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht11 2
      exact le_trans (mul_le_mul hRm_a this (by positivity) (by omega)) (by ring_nf; exact le_refl _)
    have hmul2 : |2 * Rm.f.beta * t11 * t21| ≤ 2 * D * M ^ 2 := by
      have : 2 * Rm.f.beta * t11 * t21 = (2 * Rm.f.beta) * (t11 * t21) := by ring
      rw [this, abs_mul, abs_mul, abs_mul, show |(2 : ℤ)| = 2 by decide]
      have h1 : |t11| * |t21| ≤ M ^ 2 := by
        rw [sq]; exact mul_le_mul ht11 ht21 (abs_nonneg _) (le_of_lt hM)
      exact le_trans (mul_le_mul (by omega : 2 * |Rm.f.beta| ≤ 2 * D) h1 (by positivity) (by omega))
        (by ring_nf; exact le_refl _)
    have hmul3 : |Rm.f.c * t21 ^ 2| ≤ 2 * D * M ^ 2 := by
      rw [abs_mul, abs_pow]
      have : |t21| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht21 2
      exact le_trans (mul_le_mul hRm_c this (by positivity) (by omega)) (by ring_nf; exact le_refl _)
    have heq : Rt.f.a = Rm.f.a * t11 ^ 2 + 2 * Rm.f.beta * t11 * t21 + Rm.f.c * t21 ^ 2 := by
      unfold Rt FormRep.applyStep FormRep.act T actForm; rfl
    rw [heq]
    have h1 := abs_add_le (Rm.f.a * t11 ^ 2 + 2 * Rm.f.beta * t11 * t21) (Rm.f.c * t21 ^ 2)
    have h2 := abs_add_le (Rm.f.a * t11 ^ 2) (2 * Rm.f.beta * t11 * t21)
    linarith
  have hRt_b : |Rt.f.beta| ≤ 6 * D * M ^ 2 := by
    have hmul1 : |Rm.f.a * (t11 * t12)| ≤ 2 * D * M ^ 2 := by
      rw [abs_mul, abs_mul]
      have h1 : |t11| * |t12| ≤ M ^ 2 := by rw [sq]; exact mul_le_mul ht11 ht12 (abs_nonneg _) (le_of_lt hM)
      exact le_trans (mul_le_mul hRm_a h1 (by positivity) (by omega)) (by ring_nf; exact le_refl _)
    have hmul2 : |Rm.f.beta * (t11 * t22 + t12 * t21)| ≤ 2 * D * M ^ 2 := by
      rw [abs_mul]
      have h1 : |t11 * t22 + t12 * t21| ≤ 2 * M ^ 2 := by
        have ha := abs_add_le (t11 * t22) (t12 * t21)
        have h11 : |t11 * t22| ≤ M ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul ht11 ht22 (abs_nonneg _) (le_of_lt hM)
        have h12 : |t12 * t21| ≤ M ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul ht12 ht21 (abs_nonneg _) (le_of_lt hM)
        linarith
      exact le_trans (mul_le_mul hRm_b h1 (abs_nonneg _) (by omega)) (by ring_nf; exact le_refl _)
    have hmul3 : |Rm.f.c * (t21 * t22)| ≤ 2 * D * M ^ 2 := by
      rw [abs_mul, abs_mul]
      have h1 : |t21| * |t22| ≤ M ^ 2 := by rw [sq]; exact mul_le_mul ht21 ht22 (abs_nonneg _) (le_of_lt hM)
      exact le_trans (mul_le_mul hRm_c h1 (by positivity) (by omega)) (by ring_nf; exact le_refl _)
    have heq : Rt.f.beta = Rm.f.a * (t11 * t12) + Rm.f.beta * (t11 * t22 + t12 * t21) + Rm.f.c * (t21 * t22) := by
      unfold Rt FormRep.applyStep FormRep.act T actForm; dsimp only; ring
    rw [heq]
    have h1 := abs_add_le (Rm.f.a * (t11 * t12) + Rm.f.beta * (t11 * t22 + t12 * t21)) (Rm.f.c * (t21 * t22))
    have h2 := abs_add_le (Rm.f.a * (t11 * t12)) (Rm.f.beta * (t11 * t22 + t12 * t21))
    linarith
  have hRt_c : |Rt.f.c| ≤ 6 * D * M ^ 2 := by
    have hmul1 : |Rm.f.a * t12 ^ 2| ≤ 2 * D * M ^ 2 := by
      rw [abs_mul, abs_pow]
      have : |t12| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht12 2
      exact le_trans (mul_le_mul hRm_a this (by positivity) (by omega)) (by ring_nf; exact le_refl _)
    have hmul2 : |2 * Rm.f.beta * t12 * t22| ≤ 2 * D * M ^ 2 := by
      have : 2 * Rm.f.beta * t12 * t22 = (2 * Rm.f.beta) * (t12 * t22) := by ring
      rw [this, abs_mul, abs_mul, abs_mul, show |(2 : ℤ)| = 2 by decide]
      have h1 : |t12| * |t22| ≤ M ^ 2 := by
        rw [sq]; exact mul_le_mul ht12 ht22 (abs_nonneg _) (le_of_lt hM)
      exact le_trans (mul_le_mul (by omega : 2 * |Rm.f.beta| ≤ 2 * D) h1 (by positivity) (by omega))
        (by ring_nf; exact le_refl _)
    have hmul3 : |Rm.f.c * t22 ^ 2| ≤ 2 * D * M ^ 2 := by
      rw [abs_mul, abs_pow]
      have : |t22| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht22 2
      exact le_trans (mul_le_mul hRm_c this (by positivity) (by omega)) (by ring_nf; exact le_refl _)
    have heq : Rt.f.c = Rm.f.a * t12 ^ 2 + 2 * Rm.f.beta * t12 * t22 + Rm.f.c * t22 ^ 2 := by
      unfold Rt FormRep.applyStep FormRep.act T actForm; rfl
    rw [heq]
    have h1 := abs_add_le (Rm.f.a * t12 ^ 2 + 2 * Rm.f.beta * t12 * t22) (Rm.f.c * t22 ^ 2)
    have h2 := abs_add_le (Rm.f.a * t12 ^ 2) (2 * Rm.f.beta * t12 * t22)
    linarith
  have hDM_poly_le : ∀ x : ℤ, x ≤ 6 * ((D + 2) ^ 2 * (M + 2) ^ 2) + 10 → x ≤ orbitMaxAbs D M := by
    intro x hx; unfold orbitMaxAbs
    have h1 : (D + 2) ^ 2 ≤ (D + 2) ^ 6 := pow_le_pow_right₀ (by omega) (by decide)
    have h2 : (M + 2) ^ 2 ≤ (M + 2) ^ 12 := pow_le_pow_right₀ (by omega) (by decide)
    have h3 : (D + 2) ^ 2 * (M + 2) ^ 2 ≤ (D + 2) ^ 6 * (M + 2) ^ 12 :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : 0 ≤ (D + 2) ^ 6 * (M + 2) ^ 12 := by positivity
    have hassoc : 1000000 * (D + 2) ^ 6 * (M + 2) ^ 12 = 1000000 * ((D + 2) ^ 6 * (M + 2) ^ 12) := by ring
    linarith
  have hmax2 : P2.maxAbs ≤ max P1.maxAbs (orbitMaxAbs D M) := by
    have hpu := pushUnim_maxAbs_le_of_eq hM P1 idxM hidxM T Rt rfl
    have hD_sq : D ≤ (D + 2) ^ 2 := le_trans (by omega : D ≤ D + 2) (le_self_pow₀ (by omega) (by decide))
    have hM_sq : M ≤ (M + 2) ^ 2 := le_trans (by omega : M ≤ M + 2) (le_self_pow₀ (by omega) (by decide))
    have h6 : 6 * D * M ^ 2 ≤ 6 * ((D + 2) ^ 2 * (M + 2) ^ 2) + 10 := by
      have h2 : M ^ 2 ≤ (M + 2) ^ 2 := pow_le_pow_left₀ (le_of_lt hM) (by omega) 2
      have h3 : D * M ^ 2 ≤ (D + 2) ^ 2 * (M + 2) ^ 2 :=
        mul_le_mul hD_sq h2 (sq_nonneg M) (by positivity)
      linarith
    have hM_le1 : M ≤ (D + 2) ^ 2 * (M + 2) ^ 2 := by
      have h1 : (1 : ℤ) ≤ (D + 2) ^ 2 := one_le_pow₀ (by omega)
      have h2 : 1 * M ≤ (D + 2) ^ 2 * (M + 2) ^ 2 :=
        mul_le_mul h1 hM_sq (le_of_lt hM) (by positivity)
      linarith
    have hM_le2 : 3 * T.maxAbs + 2 ≤ 6 * ((D + 2) ^ 2 * (M + 2) ^ 2) + 10 := by linarith
    refine le_trans hpu (max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _)))
    exact max_le (max_le (max_le (hDM_poly_le _ (by linarith)) (hDM_poly_le _ (by linarith)))
      (max_le (hDM_poly_le _ (by linarith)) (hDM_poly_le _ (by linarith))))
      (hDM_poly_le _ hM_le2)
  -- Step 2: Square `Rt` via `pushCompose`
  have hRt_a_ne : Rt.f.a ≠ 0 := Rt.a_ne_zero hns
  obtain ⟨bx, by_, hbez, hbx, hby⟩ := exists_small_bezout Rt.f.a (2 * Rt.f.beta) hRt_a_ne
  set g : ℤ := (Int.gcd Rt.f.a (2 * Rt.f.beta) : ℤ)
  have hg_pos : 0 < g := Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_left _ hRt_a_ne)
  have hg_dvd_a : g ∣ Rt.f.a := Int.gcd_dvd_left _ _
  have hg_dvd_2b : g ∣ (2 * Rt.f.beta) := Int.gcd_dvd_right _ _
  have hg_le_a : g ≤ |Rt.f.a| := by
    obtain ⟨k, hk⟩ := hg_dvd_a
    have hk_ne : k ≠ 0 := by intro h; rw [h, mul_zero] at hk; exact hRt_a_ne hk
    have h1 : |Rt.f.a| = g * |k| := by rw [hk, abs_mul, abs_of_pos hg_pos]
    have hk1 : 1 ≤ |k| := by have := abs_pos.mpr hk_ne; omega
    calc g = g * 1 := (mul_one g).symm
      _ ≤ g * |k| := mul_le_mul_of_nonneg_left hk1 (le_of_lt hg_pos)
      _ = |Rt.f.a| := h1.symm
  set W : ComposeWitness (P2.reps[P2.lastIdx]'P2.lastIdx_lt) (P2.reps[P2.lastIdx]'P2.lastIdx_lt) := {
    g := g
    w1 := bx
    w2 := 0
    w3 := by_
    qa1 := Rt.f.a / g
    qa2 := Rt.f.a / g
    qb12 := (2 * Rt.f.beta) / g
    hg_ne := ne_of_gt hg_pos
    hbez := by rw [hlast2, zero_mul, add_zero, show Rt.f.beta + Rt.f.beta = 2 * Rt.f.beta by ring]; exact hbez
    hqa1 := by rw [hlast2]; exact Int.mul_ediv_cancel' hg_dvd_a
    hqa2 := by rw [hlast2]; exact Int.mul_ediv_cancel' hg_dvd_a
    hqb12 := by rw [hlast2, show Rt.f.beta + Rt.f.beta = 2 * Rt.f.beta by ring]; exact Int.mul_ediv_cancel' hg_dvd_2b
  }
  have hg_cop : Int.gcd g M = 1 := by
    have hdvd : Int.gcd g M ∣ Int.gcd Rt.f.a M := by
      have hg1 : (Int.gcd g M : ℤ) ∣ g := Int.gcd_dvd_left g M
      have hg2 : (Int.gcd g M : ℤ) ∣ M := Int.gcd_dvd_right g M
      exact Int.dvd_gcd (dvd_trans hg1 hg_dvd_a) hg2
    rw [hRt_gcd] at hdvd
    exact Nat.eq_one_of_dvd_one hdvd
  obtain ⟨gInv, qg0, hbezM, hgInv_bd, hqg0_bd⟩ := exists_small_bezout g M (ne_of_gt hg_pos)
  rw [hg_cop, Nat.cast_one] at hbezM
  set qgInv : ℤ := -qg0
  have hginv : M * qgInv = W.g * gInv - 1 := by dsimp only [W, qgInv]; linarith
  set Rsq := FormRep.compose W
  have hRsq_a_ne : Rsq.f.a ≠ 0 := Rsq.a_ne_zero hns
  set P3 := P2.pushCompose hM P2.lastIdx P2.lastIdx P2.lastIdx_lt P2.lastIdx_lt W gInv qgInv hginv hRsq_a_ne
  have hlen3 : P3.reps.length = P2.reps.length + 1 := P2.pushCompose_length ..
  have hlast3 : P3.reps[P3.lastIdx]'P3.lastIdx_lt = Rsq := P2.pushCompose_last ..
  have hdiv_le_self : ∀ x : ℤ, g ∣ x → |x / g| ≤ |x| := by
    intro x hdx
    calc |x / g| ≤ g * |x / g| := le_mul_of_one_le_left (abs_nonneg _) (by omega)
      _ = |g| * |x / g| := by rw [abs_of_pos hg_pos]
      _ = |g * (x / g)| := (abs_mul _ _).symm
      _ = |x| := by rw [Int.mul_ediv_cancel' hdx]
  have hRsq_a_bd : |Rsq.f.a| ≤ 36 * D ^ 2 * M ^ 4 := by
    have h1 : |W.qa1| ≤ |Rt.f.a| := hdiv_le_self Rt.f.a hg_dvd_a
    have ha_eq : Rsq.f.a = W.qa1 * W.qa1 := rfl
    rw [ha_eq, abs_mul]
    have h2 : |W.qa1| ≤ 6 * D * M ^ 2 := le_trans h1 hRt_a
    exact le_trans (mul_le_mul h2 h2 (abs_nonneg _) (by positivity)) (by ring_nf; exact le_refl _)
  have hRsq_b_bd : |Rsq.f.beta| ≤ 750 * D ^ 3 * M ^ 6 := by
    have hgb := FormRep.compose_g_mul_beta W
    have h1 : |Rsq.f.beta| ≤ |g * Rsq.f.beta| := by
      rw [abs_mul, abs_of_pos hg_pos]
      exact le_mul_of_one_le_left (abs_nonneg _) (by omega)
    have h2 : g * Rsq.f.beta = bx * Rt.f.a * Rt.f.beta + by_ * (Rt.f.beta ^ 2 + D) := by
      change W.g * (FormRep.compose W).f.beta = _
      rw [hgb]; dsimp only [W]; rw [hlast2]; ring
    have hbx_le : |bx| ≤ 13 * D * M ^ 2 := by
      have h1' : |2 * Rt.f.beta| = 2 * |Rt.f.beta| := by rw [abs_mul]; simp
      linarith
    have hby_le : |by_| ≤ 7 * D * M ^ 2 := by linarith
    have ht1 : |bx * Rt.f.a * Rt.f.beta| ≤ 468 * D ^ 3 * M ^ 6 := by
      rw [abs_mul, abs_mul]
      have h12 : |bx| * |Rt.f.a| ≤ (13 * D * M ^ 2) * (6 * D * M ^ 2) :=
        mul_le_mul hbx_le hRt_a (abs_nonneg _) (by positivity)
      have h123 : |bx| * |Rt.f.a| * |Rt.f.beta| ≤ ((13 * D * M ^ 2) * (6 * D * M ^ 2)) * (6 * D * M ^ 2) :=
        mul_le_mul h12 hRt_b (abs_nonneg _) (by positivity)
      exact le_trans h123 (by ring_nf; exact le_refl _)
    have ht2 : |by_ * (Rt.f.beta ^ 2 + D)| ≤ 259 * D ^ 3 * M ^ 6 := by
      rw [abs_mul]
      have hb2 : |Rt.f.beta ^ 2 + D| ≤ 37 * D ^ 2 * M ^ 4 := by
        rw [abs_of_nonneg (by positivity : 0 ≤ Rt.f.beta ^ 2 + D)]
        have hsq : Rt.f.beta ^ 2 ≤ (6 * D * M ^ 2) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hRt_b 2
        have hDle : D ≤ D ^ 2 * M ^ 4 := by
          have h1' : (1 : ℤ) ≤ D * M ^ 4 :=
            le_trans (by decide : (1 : ℤ) ≤ 1 * 1) (mul_le_mul (by omega) (one_le_pow₀ (by omega)) (by decide) (by omega))
          calc D = D * 1 := (mul_one D).symm
            _ ≤ D * (D * M ^ 4) := mul_le_mul_of_nonneg_left h1' (le_of_lt hD)
            _ = D ^ 2 * M ^ 4 := by ring
        have hassoc : (6 * D * M ^ 2) ^ 2 = 36 * (D ^ 2 * M ^ 4) := by ring
        have hassoc2 : 37 * D ^ 2 * M ^ 4 = 37 * (D ^ 2 * M ^ 4) := by ring
        linarith
      have hmul := mul_le_mul hby_le hb2 (abs_nonneg _) (by positivity)
      exact le_trans hmul (by ring_nf; exact le_refl _)
    rw [h2] at h1
    have htri := abs_add_le (bx * Rt.f.a * Rt.f.beta) (by_ * (Rt.f.beta ^ 2 + D))
    have hpos3 : 0 ≤ D ^ 3 * M ^ 6 := mul_nonneg (pow_nonneg (le_of_lt hD) 3) (pow_nonneg (le_of_lt hM) 6)
    have ha1 : 468 * D ^ 3 * M ^ 6 = 468 * (D ^ 3 * M ^ 6) := by ring
    have ha2 : 259 * D ^ 3 * M ^ 6 = 259 * (D ^ 3 * M ^ 6) := by ring
    have ha3 : 750 * D ^ 3 * M ^ 6 = 750 * (D ^ 3 * M ^ 6) := by ring
    linarith
  have hRsq_c_bd : |Rsq.f.c| ≤ 600000 * D ^ 6 * M ^ 12 := by
    have ha_ge1 : 1 ≤ |Rsq.f.a| := by have := abs_pos.mpr hRsq_a_ne; omega
    have hdisc : |Rsq.f.a| * |Rsq.f.c| = |Rsq.f.beta ^ 2 - D| := by
      rw [← abs_mul]; congr 1; linarith [Rsq.disc]
    have htri : |Rsq.f.beta ^ 2 - D| ≤ Rsq.f.beta ^ 2 + D := by
      have := abs_sub (Rsq.f.beta ^ 2) D
      rw [abs_of_nonneg (sq_nonneg Rsq.f.beta), abs_of_pos hD] at this; exact this
    have hsq : Rsq.f.beta ^ 2 ≤ (750 * D ^ 3 * M ^ 6) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hRsq_b_bd 2
    have hDle : D ≤ D ^ 6 * M ^ 12 := by
      have h1' : (1 : ℤ) ≤ D ^ 5 * M ^ 12 :=
        le_trans (by decide : (1 : ℤ) ≤ 1 * 1)
          (mul_le_mul (one_le_pow₀ (by omega)) (one_le_pow₀ (by omega)) (by decide) (pow_nonneg (le_of_lt hD) 5))
      calc D = D * 1 := (mul_one D).symm
        _ ≤ D * (D ^ 5 * M ^ 12) := mul_le_mul_of_nonneg_left h1' (le_of_lt hD)
        _ = D ^ 6 * M ^ 12 := by ring
    have h1 : |Rsq.f.c| ≤ |Rsq.f.a| * |Rsq.f.c| := le_mul_of_one_le_left (abs_nonneg _) ha_ge1
    have hpos6 : 0 ≤ D ^ 6 * M ^ 12 := mul_nonneg (pow_nonneg (le_of_lt hD) 6) (pow_nonneg (le_of_lt hM) 12)
    have ha1 : (750 * D ^ 3 * M ^ 6) ^ 2 = 562500 * (D ^ 6 * M ^ 12) := by ring
    have ha2 : 600000 * D ^ 6 * M ^ 12 = 600000 * (D ^ 6 * M ^ 12) := by ring
    linarith
  have hmax3 : P3.maxAbs ≤ max P1.maxAbs (orbitMaxAbs D M) := by
    set F : ℤ := 600000 * D ^ 6 * M ^ 12
    set K : ℤ := 13 * D * M ^ 2 + M + 2
    have hDM6_ge : D ^ 2 * M ^ 4 ≤ D ^ 6 * M ^ 12 :=
      mul_le_mul (pow_le_pow_right₀ (by omega) (by decide)) (pow_le_pow_right₀ (by omega) (by decide))
        (pow_nonneg (le_of_lt hM) 4) (pow_nonneg (le_of_lt hD) 6)
    have hDM3_ge : D ^ 3 * M ^ 6 ≤ D ^ 6 * M ^ 12 :=
      mul_le_mul (pow_le_pow_right₀ (by omega) (by decide)) (pow_le_pow_right₀ (by omega) (by decide))
        (pow_nonneg (le_of_lt hM) 6) (pow_nonneg (le_of_lt hD) 6)
    have hqa1_bd : |W.qa1| ≤ K := by
      have := hdiv_le_self Rt.f.a hg_dvd_a; dsimp only [W, K]; linarith
    have hqb12_bd : |W.qb12| ≤ K := by
      have h1 := hdiv_le_self (2 * Rt.f.beta) hg_dvd_2b
      have h2b : |2 * Rt.f.beta| = 2 * |Rt.f.beta| := by rw [abs_mul]; simp
      dsimp only [W, K]; linarith
    have hpos6 : 0 ≤ D ^ 6 * M ^ 12 := mul_nonneg (pow_nonneg (le_of_lt hD) 6) (pow_nonneg (le_of_lt hM) 12)
    have hRsq_a_F : |Rsq.f.a| ≤ F := by
      dsimp only [F]
      have h1 : 36 * D ^ 2 * M ^ 4 = 36 * (D ^ 2 * M ^ 4) := by ring
      have h2 : 600000 * D ^ 6 * M ^ 12 = 600000 * (D ^ 6 * M ^ 12) := by ring
      linarith
    have hRsq_b_F : |Rsq.f.beta| ≤ F := by
      dsimp only [F]
      have h1 : 750 * D ^ 3 * M ^ 6 = 750 * (D ^ 3 * M ^ 6) := by ring
      have h2 : 600000 * D ^ 6 * M ^ 12 = 600000 * (D ^ 6 * M ^ 12) := by ring
      linarith
    have hF_nonneg : 0 ≤ F := by dsimp only [F]; linarith [show 600000 * D ^ 6 * M ^ 12 = 600000 * (D ^ 6 * M ^ 12) by ring]
    have hK_ge1 : 1 ≤ K := by
      dsimp only [K]; have := mul_nonneg (le_of_lt hD) (sq_nonneg M); linarith
    have hbx_K : |W.w1| ≤ K := by
      dsimp only [W, K]
      have h2b : |2 * Rt.f.beta| = 2 * |Rt.f.beta| := by rw [abs_mul, show |(2 : ℤ)| = 2 by decide]
      linarith
    have hpc := P2.pushCompose_maxAbs_le hD hM P2.lastIdx P2.lastIdx P2.lastIdx_lt P2.lastIdx_lt
      W gInv qgInv hginv hRsq_a_ne F K hF_nonneg hK_ge1
      hRsq_a_F hRsq_b_F hRsq_c_bd
      (by dsimp only [W, K]; rw [abs_of_pos hg_pos]; linarith)
      (by dsimp only [K]; rw [abs_of_pos hM] at hgInv_bd; linarith)
      (by dsimp only [qgInv, K]; rw [abs_neg]; rw [abs_of_pos hg_pos] at hqg0_bd; linarith)
      hbx_K
      (by dsimp only [W, K]; rw [abs_zero]; linarith)
      (by dsimp only [W, K]; linarith)
      hqa1_bd hqa1_bd hqb12_bd
    have hF_le : F ≤ orbitMaxAbs D M := by
      dsimp only [F]; unfold orbitMaxAbs
      have h1 : D ^ 6 ≤ (D + 2) ^ 6 := pow_le_pow_left₀ (le_of_lt hD) (by omega) 6
      have h2 : M ^ 12 ≤ (M + 2) ^ 12 := pow_le_pow_left₀ (le_of_lt hM) (by omega) 12
      have h3 : D ^ 6 * M ^ 12 ≤ (D + 2) ^ 6 * (M + 2) ^ 12 :=
        mul_le_mul h1 h2 (pow_nonneg (le_of_lt hM) 12) (pow_nonneg (by omega) 6)
      have hpos : 0 ≤ (D + 2) ^ 6 * (M + 2) ^ 12 := mul_nonneg (pow_nonneg (by omega) 6) (pow_nonneg (by omega) 12)
      have ha1 : 600000 * D ^ 6 * M ^ 12 = 600000 * (D ^ 6 * M ^ 12) := by ring
      have ha2 : 1000000 * (D + 2) ^ 6 * (M + 2) ^ 12 = 1000000 * ((D + 2) ^ 6 * (M + 2) ^ 12) := by ring
      linarith
    have hK_le : 4 * K * (D + 2) * (M + 1) + 4 ≤ orbitMaxAbs D M := orbitMaxAbs_ge_K hD hM
    exact le_trans hpc (max_le hmax2 (le_trans (max_le hF_le hK_le) (le_max_right _ _)))
  -- Track `quadVal` bounds for `Rsq`
  have ⟨hRt_qv_lo, hRt_qv_hi⟩ := quadVal_twist_bounds hD hns (by omega : 1 ≤ M) Rm hRm_red T hT_bd
  have hRsq_qv : |quadVal D Rsq.u Rsq.v| = |quadVal D Rt.u Rt.v| ^ 2 / |(g : ℝ)| := by
    have h := FormRep.compose_abs_quadVal hD W
    change |quadVal D (FormRep.compose W).u (FormRep.compose W).v| = _
    rw [h]; dsimp only [W]; rw [hlast2, sq]
  have hg_ge1 : (1 : ℝ) ≤ |(g : ℝ)| := by
    rw [abs_of_pos (by exact_mod_cast hg_pos : (0 : ℝ) < (g : ℝ))]
    exact_mod_cast (by omega : (1 : ℤ) ≤ g)
  have hg_leR : |(g : ℝ)| ≤ 6 * (D : ℝ) * (M : ℝ) ^ 2 := by
    rw [abs_of_pos (by exact_mod_cast hg_pos : (0 : ℝ) < (g : ℝ))]
    exact_mod_cast (le_trans hg_le_a hRt_a)
  have hg_posR : (0 : ℝ) < |(g : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (ne_of_gt hg_pos))
  have hRsq_qv_hi : |quadVal D Rsq.u Rsq.v| ≤
      16 * (M : ℝ) ^ 2 * (D : ℝ) * |quadVal D Rm.u Rm.v| ^ 2 := by
    have hsq_le1 : |quadVal D Rsq.u Rsq.v| ≤ |quadVal D Rt.u Rt.v| ^ 2 := by
      rw [hRsq_qv]; exact div_le_self (sq_nonneg _) hg_ge1
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hRt_qv_hi 2
    have hsqD : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (le_of_lt hD_pos)
    have h2 : (4 * (M : ℝ) * Real.sqrt (D : ℝ) * |quadVal D Rm.u Rm.v|) ^ 2 =
        16 * (M : ℝ) ^ 2 * (D : ℝ) * |quadVal D Rm.u Rm.v| ^ 2 := by
      calc _ = 16 * (M : ℝ) ^ 2 * Real.sqrt (D : ℝ) ^ 2 * |quadVal D Rm.u Rm.v| ^ 2 := by ring
        _ = _ := by rw [hsqD]
    linarith
  have hRsq_qv_lo : |quadVal D Rm.u Rm.v| ^ 2 / (54 * (D : ℝ) ^ 2 * (M : ℝ) ^ 4) ≤
      |quadVal D Rsq.u Rsq.v| := by
    have h1 := pow_le_pow_left₀ (by positivity) hRt_qv_lo 2
    have hsqD : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (le_of_lt hD_pos)
    have h2 : (|quadVal D Rm.u Rm.v| / (3 * (M : ℝ) * Real.sqrt (D : ℝ))) ^ 2 =
        |quadVal D Rm.u Rm.v| ^ 2 / (9 * (M : ℝ) ^ 2 * (D : ℝ)) := by
      rw [div_pow]; congr 1
      calc (3 * (M : ℝ) * Real.sqrt (D : ℝ)) ^ 2 = 9 * (M : ℝ) ^ 2 * Real.sqrt (D : ℝ) ^ 2 := by ring
        _ = 9 * (M : ℝ) ^ 2 * (D : ℝ) := by rw [hsqD]
    have hRt_sq_lo : |quadVal D Rm.u Rm.v| ^ 2 / (9 * (M : ℝ) ^ 2 * (D : ℝ)) ≤ |quadVal D Rt.u Rt.v| ^ 2 := by
      linarith
    rw [hRsq_qv]
    have hden_le : (9 * (M : ℝ) ^ 2 * (D : ℝ)) * |(g : ℝ)| ≤ 54 * (D : ℝ) ^ 2 * (M : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_left hg_leR (by positivity : 0 ≤ 9 * (M : ℝ) ^ 2 * (D : ℝ))
      linarith
    calc |quadVal D Rm.u Rm.v| ^ 2 / (54 * (D : ℝ) ^ 2 * (M : ℝ) ^ 4)
        ≤ |quadVal D Rm.u Rm.v| ^ 2 / ((9 * (M : ℝ) ^ 2 * (D : ℝ)) * |(g : ℝ)|) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le
      _ = (|quadVal D Rm.u Rm.v| ^ 2 / (9 * (M : ℝ) ^ 2 * (D : ℝ))) / |(g : ℝ)| := by ring
      _ ≤ |quadVal D Rt.u Rt.v| ^ 2 / |(g : ℝ)| :=
          div_le_div_of_nonneg_right hRt_sq_lo (le_of_lt hg_posR)
  refine ⟨P3, by omega, by omega, hmax3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlast3]; exact hRsq_a_bd
  · rw [hlast3]; exact hRsq_b_bd
  · rw [hlast3]; exact hRsq_qv_lo
  · rw [hlast3]; exact hRsq_qv_hi
  · intro j hj
    have h3 : P3.reps[j]'(by omega) = P2.reps[j]'(by omega) := List.getElem_append_left (by omega)
    have h2 : P2.reps[j]'(by omega) = P1.reps[j]'hj := List.getElem_append_left hj
    rw [h3, h2]

/-- Double-and-reduce step: given a reduced node `Rm` whose `quadVal` is near `√Vtarget`,
twist, square, and fast-reduce to obtain a reduced node `Rred` whose `quadVal` lies within
a factor `orbitStepThresh D M` of `Vtarget`. -/
private theorem exists_orbit_double_step {D M : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D) (hM : 0 < M)
    (P1 : DagPrefix D M) (idxM : ℕ) (hidxM : idxM < P1.reps.length)
    (hRm_red : IsReduced D (P1.reps[idxM]'hidxM).f)
    (Vtarget : ℝ) (hVtarget_nn : 0 ≤ Vtarget)
    (hVm_le : |quadVal D (P1.reps[idxM]'hidxM).u (P1.reps[idxM]'hidxM).v| ≤ Real.sqrt Vtarget)
    (hVm_sq_lo : Vtarget / (4 * (D : ℝ)) ≤
      |quadVal D (P1.reps[idxM]'hidxM).u (P1.reps[idxM]'hidxM).v| ^ 2) :
    ∃ (P4 : DagPrefix D M) (idxRed : ℕ) (hidxRed : idxRed < P4.reps.length)
      (hge4 : P1.reps.length ≤ P4.reps.length),
      P4.reps.length ≤ P1.reps.length + 2 + (2 * Nat.log 2 (orbitStepThresh D M) + 4) ∧
      P4.maxAbs ≤ max P1.maxAbs (orbitMaxAbs D M) ∧
      IsReduced D (P4.reps[idxRed]'hidxRed).f ∧
      Vtarget / (orbitStepThresh D M : ℝ) ≤
        |quadVal D (P4.reps[idxRed]'hidxRed).u (P4.reps[idxRed]'hidxRed).v| ∧
      |quadVal D (P4.reps[idxRed]'hidxRed).u (P4.reps[idxRed]'hidxRed).v| ≤
        (orbitStepThresh D M : ℝ) * Vtarget ∧
      (∀ j (hj : j < P1.reps.length), P4.reps[j]'(by omega) = P1.reps[j]'hj) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hD_toNat : (D.toNat : ℤ) = D := Int.toNat_of_nonneg (le_of_lt hD)
  have hM_toNat : (M.toNat : ℤ) = M := Int.toNat_of_nonneg (le_of_lt hM)
  set C : ℕ := orbitStepThresh D M
  obtain ⟨P3, hge3, hlen3, hmax3, hRsq_a_bd, hRsq_b_bd, hRsq_qv_lo, hRsq_qv_hi, hpres3⟩ :=
    exists_orbit_twist_square hD hns hM P1 idxM hidxM hRm_red
  set Rsq := P3.reps[P3.lastIdx]'P3.lastIdx_lt
  obtain ⟨P4, idxRed, hidxRed, hge4, hlen4, hmax4, hred4, hlo4, hhi4, hpres4⟩ :=
    exists_push_fast_reduce hD hns hM P3 P3.lastIdx P3.lastIdx_lt
  set Rred := P4.reps[idxRed]'hidxRed
  have hRsq_log : Nat.log 2 Rsq.f.a.natAbs ≤ Nat.log 2 C := by
    apply Nat.log_mono_right
    have h1 : (Rsq.f.a.natAbs : ℤ) = |Rsq.f.a| := Int.natCast_natAbs _
    have h2 : 36 * D ^ 2 * M ^ 4 ≤ (C : ℤ) := by
      dsimp only [C]; unfold orbitStepThresh
      have hD1 : D ^ 2 ≤ D ^ 6 := pow_le_pow_right₀ (by omega) (by decide)
      have hM1 : M ^ 4 ≤ M ^ 8 := pow_le_pow_right₀ (by omega) (by decide)
      have hDM1 : D ^ 2 * M ^ 4 ≤ D ^ 6 * M ^ 8 :=
        mul_le_mul hD1 hM1 (pow_nonneg (le_of_lt hM) 4) (pow_nonneg (le_of_lt hD) 6)
      push_cast; rw [hD_toNat, hM_toNat]; linarith
    omega
  have hmax4_bd : P4.maxAbs ≤ max P1.maxAbs (orbitMaxAbs D M) := by
    have h4_le : 4 * (|Rsq.f.a| + |Rsq.f.beta| + 4 * D + M + 6) ≤ orbitMaxAbs D M := by
      unfold orbitMaxAbs
      have h1 : D ^ 2 * M ^ 4 ≤ (D + 2) ^ 6 * (M + 2) ^ 12 :=
        mul_le_mul (le_trans (pow_le_pow_left₀ (le_of_lt hD) (by omega) 2) (pow_le_pow_right₀ (by omega) (by decide)))
          (le_trans (pow_le_pow_left₀ (le_of_lt hM) (by omega) 4) (pow_le_pow_right₀ (by omega) (by decide)))
          (pow_nonneg (le_of_lt hM) 4) (pow_nonneg (by omega) 6)
      have h2 : D ^ 3 * M ^ 6 ≤ (D + 2) ^ 6 * (M + 2) ^ 12 :=
        mul_le_mul (le_trans (pow_le_pow_left₀ (le_of_lt hD) (by omega) 3) (pow_le_pow_right₀ (by omega) (by decide)))
          (le_trans (pow_le_pow_left₀ (le_of_lt hM) (by omega) 6) (pow_le_pow_right₀ (by omega) (by decide)))
          (pow_nonneg (le_of_lt hM) 6) (pow_nonneg (by omega) 6)
      have h3 : 4 * D + M ≤ 4 * ((D + 2) ^ 6 * (M + 2) ^ 12) := by
        have hD1 : D + 2 ≤ (D + 2) ^ 6 := le_self_pow₀ (by omega) (by decide)
        have hM1 : M + 2 ≤ (M + 2) ^ 12 := le_self_pow₀ (by omega) (by decide)
        have hDM1 : (D + 2) * (M + 2) ≤ (D + 2) ^ 6 * (M + 2) ^ 12 :=
          mul_le_mul hD1 hM1 (by omega) (pow_nonneg (by omega) 6)
        have hlin : 4 * D + M ≤ 4 * ((D + 2) * (M + 2)) := by
          have h1' : (D + 2) * 3 ≤ (D + 2) * (M + 2) := mul_le_mul_of_nonneg_left (by omega) (by omega)
          have h2' : 3 * (M + 2) ≤ (D + 2) * (M + 2) := mul_le_mul_of_nonneg_right (by omega) (by omega)
          linarith
        linarith
      have ha1 : 36 * D ^ 2 * M ^ 4 = 36 * (D ^ 2 * M ^ 4) := by ring
      have ha2 : 750 * D ^ 3 * M ^ 6 = 750 * (D ^ 3 * M ^ 6) := by ring
      have ha3 : 1000000 * (D + 2) ^ 6 * (M + 2) ^ 12 = 1000000 * ((D + 2) ^ 6 * (M + 2) ^ 12) := by ring
      have hpos : 0 ≤ (D + 2) ^ 6 * (M + 2) ^ 12 := mul_nonneg (pow_nonneg (by omega) 6) (pow_nonneg (by omega) 12)
      linarith
    exact le_trans hmax4 (max_le hmax3 (le_trans h4_le (le_max_right _ _)))
  have hsqD_le_D : Real.sqrt (D : ℝ) ≤ (D : ℝ) := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ D)
    calc Real.sqrt (D : ℝ) ≤ Real.sqrt ((D : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (D : ℝ) := Real.sqrt_sq (le_of_lt hD_pos)
  have hRred_hi : |quadVal D Rred.u Rred.v| ≤ (C : ℝ) * Vtarget := by
    have hVm_sq_hi : |quadVal D (P1.reps[idxM]'hidxM).u (P1.reps[idxM]'hidxM).v| ^ 2 ≤ Vtarget := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hVm_le 2
      rwa [Real.sq_sqrt hVtarget_nn] at h1
    have h32_le_C : 32 * (D : ℝ) ^ 2 * (M : ℝ) ^ 2 ≤ (C : ℝ) := by
      have h1 : 32 * D ^ 2 * M ^ 2 ≤ (C : ℤ) := by
        dsimp only [C]; unfold orbitStepThresh
        have hD1 : D ^ 2 ≤ D ^ 6 := pow_le_pow_right₀ (by omega) (by decide)
        have hM1 : M ^ 2 ≤ M ^ 8 := pow_le_pow_right₀ (by omega) (by decide)
        have hDM1 : D ^ 2 * M ^ 2 ≤ D ^ 6 * M ^ 8 :=
          mul_le_mul hD1 hM1 (sq_nonneg M) (pow_nonneg (le_of_lt hD) 6)
        have hpos6 : 0 ≤ D ^ 6 * M ^ 8 := mul_nonneg (pow_nonneg (le_of_lt hD) 6) (pow_nonneg (le_of_lt hM) 8)
        have ha1 : 32 * D ^ 2 * M ^ 2 = 32 * (D ^ 2 * M ^ 2) := by ring
        have ha2 : 16000 * D ^ 6 * M ^ 8 = 16000 * (D ^ 6 * M ^ 8) := by ring
        push_cast; rw [hD_toNat, hM_toNat]; linarith
      exact_mod_cast h1
    calc |quadVal D Rred.u Rred.v|
        ≤ 2 * Real.sqrt (D : ℝ) * |quadVal D Rsq.u Rsq.v| := hhi4
      _ ≤ 2 * (D : ℝ) * |quadVal D Rsq.u Rsq.v| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ 2 * (D : ℝ) * (16 * (M : ℝ) ^ 2 * (D : ℝ) *
          |quadVal D (P1.reps[idxM]'hidxM).u (P1.reps[idxM]'hidxM).v| ^ 2) :=
          mul_le_mul_of_nonneg_left hRsq_qv_hi (by positivity)
      _ = 32 * (D : ℝ) ^ 2 * (M : ℝ) ^ 2 *
          |quadVal D (P1.reps[idxM]'hidxM).u (P1.reps[idxM]'hidxM).v| ^ 2 := by ring
      _ ≤ 32 * (D : ℝ) ^ 2 * (M : ℝ) ^ 2 * Vtarget :=
          mul_le_mul_of_nonneg_left hVm_sq_hi (by positivity)
      _ ≤ (C : ℝ) * Vtarget :=
          mul_le_mul_of_nonneg_right h32_le_C hVtarget_nn
  have hRred_lo : Vtarget / (C : ℝ) ≤ |quadVal D Rred.u Rred.v| := by
    have hRsq_aR : |(Rsq.f.a : ℝ)| ≤ 36 * (D : ℝ) ^ 2 * (M : ℝ) ^ 4 := by exact_mod_cast hRsq_a_bd
    have hRsq_a_pos : (0 : ℝ) < |(Rsq.f.a : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (Rsq.a_ne_zero hns))
    have hden_le : 4 * (D : ℝ) * (54 * (D : ℝ) ^ 2 * (M : ℝ) ^ 4) *
        (2 * Real.sqrt (D : ℝ) * |(Rsq.f.a : ℝ)|) ≤ (C : ℝ) := by
      have h1 : 2 * Real.sqrt (D : ℝ) * |(Rsq.f.a : ℝ)| ≤ 72 * (D : ℝ) ^ 3 * (M : ℝ) ^ 4 := by
        have := mul_le_mul (by linarith : 2 * Real.sqrt (D : ℝ) ≤ 2 * (D : ℝ)) hRsq_aR (abs_nonneg _) (by positivity)
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * (D : ℝ) * (54 * (D : ℝ) ^ 2 * (M : ℝ) ^ 4))
      have hC_ge : 15552 * (D : ℝ) ^ 6 * (M : ℝ) ^ 8 ≤ (C : ℝ) := by
        have hZ : 15552 * D ^ 6 * M ^ 8 ≤ (C : ℤ) := by
          dsimp only [C]; unfold orbitStepThresh
          push_cast; rw [hD_toNat, hM_toNat]
          linarith [mul_nonneg (pow_nonneg (le_of_lt hD) 6) (pow_nonneg (le_of_lt hM) 8)]
        exact_mod_cast hZ
      linarith
    have hA : Vtarget / (4 * (D : ℝ) * (54 * (D : ℝ) ^ 2 * (M : ℝ) ^ 4)) ≤ |quadVal D Rsq.u Rsq.v| := by
      calc Vtarget / (4 * (D : ℝ) * (54 * (D : ℝ) ^ 2 * (M : ℝ) ^ 4))
          = (Vtarget / (4 * (D : ℝ))) / (54 * (D : ℝ) ^ 2 * (M : ℝ) ^ 4) := by ring
        _ ≤ |quadVal D (P1.reps[idxM]'hidxM).u (P1.reps[idxM]'hidxM).v| ^ 2 /
            (54 * (D : ℝ) ^ 2 * (M : ℝ) ^ 4) :=
            div_le_div_of_nonneg_right hVm_sq_lo (by positivity)
        _ ≤ |quadVal D Rsq.u Rsq.v| := hRsq_qv_lo
    calc Vtarget / (C : ℝ)
        ≤ Vtarget / (4 * (D : ℝ) * (54 * (D : ℝ) ^ 2 * (M : ℝ) ^ 4) *
            (2 * Real.sqrt (D : ℝ) * |(Rsq.f.a : ℝ)|)) :=
          div_le_div_of_nonneg_left hVtarget_nn (by positivity) hden_le
      _ = (Vtarget / (4 * (D : ℝ) * (54 * (D : ℝ) ^ 2 * (M : ℝ) ^ 4))) /
          (2 * Real.sqrt (D : ℝ) * |(Rsq.f.a : ℝ)|) := by ring
      _ ≤ |quadVal D Rsq.u Rsq.v| / (2 * Real.sqrt (D : ℝ) * |(Rsq.f.a : ℝ)|) :=
          div_le_div_of_nonneg_right hA (by positivity)
      _ ≤ |quadVal D Rred.u Rred.v| := hlo4
  refine ⟨P4, idxRed, hidxRed, by omega, by dsimp only [Rsq] at hRsq_log; omega, hmax4_bd, hred4, hRred_lo, hRred_hi, ?_⟩
  intro j hj
  rw [hpres4 j (by omega), hpres3 j hj]

/-- Core halving-by-squaring orbit construction: given a `DagPrefix` containing `initFormRep D`
at `idx0`, constructs `(initFormRep D).rhoIter n` for any `n` with `|quadVal(R_n)| ≤ 2^(2^t)`
in at most `(t + 1) * orbitLevelBudget D M` additional DAG nodes with `maxAbs ≤ max P.maxAbs (orbitMaxAbs D M)`. -/
theorem exists_buildOrbitNode {D M : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D) (hM : 0 < M)
    (P : DagPrefix D M) (idx0 : ℕ) (hidx0 : idx0 < P.reps.length)
    (hR0 : P.reps[idx0]'hidx0 = initFormRep D)
    (t n : ℕ)
    (hV : |quadVal D ((initFormRep D).rhoIter n).u ((initFormRep D).rhoIter n).v| ≤ (2 : ℝ) ^ (2 ^ t)) :
    ∃ (P' : DagPrefix D M) (idx' : ℕ) (hidx' : idx' < P'.reps.length)
      (hge : P.reps.length ≤ P'.reps.length),
      P'.reps.length ≤ P.reps.length + (t + 1) * orbitLevelBudget D M ∧
      P'.maxAbs ≤ max P.maxAbs (orbitMaxAbs D M) ∧
      P'.reps[idx']'hidx' = (initFormRep D).rhoIter n ∧
      (∀ j (hj : j < P.reps.length), P'.reps[j]'(by omega) = P.reps[j]'hj) := by
  have hwalk_max : 12 * (D + M + 2) ^ 2 + 20 ≤ orbitMaxAbs D M := by
    unfold orbitMaxAbs
    have h1 : (D + 2) ^ 2 ≤ (D + 2) ^ 6 := pow_le_pow_right₀ (by omega) (by decide)
    have h2 : (M + 2) ^ 2 ≤ (M + 2) ^ 12 := pow_le_pow_right₀ (by omega) (by decide)
    have h3 : (D + M + 2) ^ 2 ≤ ((D + 2) * (M + 2)) ^ 2 := by
      have hdm : D + M + 2 ≤ (D + 2) * (M + 2) := by nlinarith
      exact pow_le_pow_left₀ (by omega) hdm 2
    have h4 : ((D + 2) * (M + 2)) ^ 2 = (D + 2) ^ 2 * (M + 2) ^ 2 := by ring
    have h5 : (D + 2) ^ 2 * (M + 2) ^ 2 ≤ (D + 2) ^ 6 * (M + 2) ^ 12 :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h6 : 0 ≤ (D + 2) ^ 6 * (M + 2) ^ 12 := by positivity
    have hassoc : 1000000 * (D + 2) ^ 6 * (M + 2) ^ 12 = 1000000 * ((D + 2) ^ 6 * (M + 2) ^ 12) := by ring
    linarith
  induction t generalizing P idx0 n with
  | zero =>
    have hC1 : 1 ≤ orbitStepThresh D M := by unfold orbitStepThresh; omega
    have h2n : (2 : ℝ) ^ (n / 6) ≤ (orbitStepThresh D M : ℝ) := by
      have h1 := rhoIter_two_growth hD hns (initFormRep D) (initReducedForm_isReduced hD) n
      rw [initFormRep_abs_quadVal, mul_one] at h1
      have h2 : (2 : ℝ) ^ (2 ^ 0) = 2 := by norm_num
      have h3 : (2 : ℝ) ≤ (orbitStepThresh D M : ℝ) := by
        exact_mod_cast (by unfold orbitStepThresh; omega : 2 ≤ orbitStepThresh D M)
      linarith
    have hn_le : n ≤ 6 * Nat.log 2 (orbitStepThresh D M) + 5 :=
      nat_le_six_log_of_pow_sixth_le n (orbitStepThresh D M) hC1 h2n
    have hr0 : IsReduced D (P.reps[idx0]'hidx0).f := by
      rw [hR0]; exact initReducedForm_isReduced hD
    obtain ⟨P', idx', hidx', hlen', hmax', hrep', hpres'⟩ :=
      exists_walk_rho hD hns hM P idx0 hidx0 hr0 n
    refine ⟨P', idx', hidx', by omega, ?_, ?_, ?_, hpres'⟩
    · unfold orbitLevelBudget; omega
    · exact le_trans hmax' (max_le (le_max_left _ _) (le_trans hwalk_max (le_max_right _ _)))
    · rw [hrep', hR0]
  | succ t ih =>
    set C : ℕ := orbitStepThresh D M
    have hC1 : 1 ≤ C := by dsimp only [C]; unfold orbitStepThresh; omega
    by_cases hsmall : |quadVal D ((initFormRep D).rhoIter n).u ((initFormRep D).rhoIter n).v| ≤ (C : ℝ)
    · have h2n : (2 : ℝ) ^ (n / 6) ≤ (C : ℝ) := by
        have h1 := rhoIter_two_growth hD hns (initFormRep D) (initReducedForm_isReduced hD) n
        rw [initFormRep_abs_quadVal, mul_one] at h1
        linarith
      have hn_le : n ≤ 6 * Nat.log 2 C + 5 := nat_le_six_log_of_pow_sixth_le n C hC1 h2n
      have hr0 : IsReduced D (P.reps[idx0]'hidx0).f := by
        rw [hR0]; exact initReducedForm_isReduced hD
      obtain ⟨P', idx', hidx', hlen', hmax', hrep', hpres'⟩ :=
        exists_walk_rho hD hns hM P idx0 hidx0 hr0 n
      refine ⟨P', idx', hidx', by omega, ?_, ?_, ?_, hpres'⟩
      · have h1 : 6 * Nat.log 2 C + 5 ≤ orbitLevelBudget D M := by
          dsimp only [C]; unfold orbitLevelBudget; omega
        have h2 : orbitLevelBudget D M ≤ (t + 1 + 1) * orbitLevelBudget D M :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
      · exact le_trans hmax' (max_le (le_max_left _ _) (le_trans hwalk_max (le_max_right _ _)))
      · rw [hrep', hR0]
    · push Not at hsmall
      have hC_ge16 : (16 : ℝ) ≤ (C : ℝ) := by
        exact_mod_cast (by dsimp only [C]; unfold orbitStepThresh; omega : 16 ≤ C)
      have hVn_gt1 : 1 < |quadVal D ((initFormRep D).rhoIter n).u ((initFormRep D).rhoIter n).v| := by
        linarith
      obtain ⟨m, hmn, hVm_le, hVm_sq_lo⟩ := exists_half_orbit_index hD hns n hVn_gt1
      have hVm_ih : |quadVal D ((initFormRep D).rhoIter m).u ((initFormRep D).rhoIter m).v| ≤
          (2 : ℝ) ^ (2 ^ t) := by
        have hpow : (2 : ℝ) ^ (2 ^ (t + 1)) = ((2 : ℝ) ^ (2 ^ t)) ^ 2 := by
          rw [pow_succ, pow_mul]
        have hle2 : |quadVal D ((initFormRep D).rhoIter n).u ((initFormRep D).rhoIter n).v| ≤
            ((2 : ℝ) ^ (2 ^ t)) ^ 2 := by rwa [← hpow]
        calc |quadVal D ((initFormRep D).rhoIter m).u ((initFormRep D).rhoIter m).v|
            ≤ Real.sqrt |quadVal D ((initFormRep D).rhoIter n).u ((initFormRep D).rhoIter n).v| := hVm_le
          _ ≤ Real.sqrt (((2 : ℝ) ^ (2 ^ t)) ^ 2) := Real.sqrt_le_sqrt hle2
          _ = (2 : ℝ) ^ (2 ^ t) := Real.sqrt_sq (by positivity)
      -- Step 1: Recursively build `R_m`
      obtain ⟨P1, idxM, hidxM, hge1, hlen1, hmax1, hrepM, hpres1⟩ :=
        ih P idx0 hidx0 hR0 m hVm_ih
      have hRm_red : IsReduced D (P1.reps[idxM]'hidxM).f := by
        rw [hrepM]; exact FormRep.rhoIter_isReduced hD hns (initFormRep D) (initReducedForm_isReduced hD) m
      -- Step 2: Twist + square + fast-reduce `R_m`
      obtain ⟨P4, idxRed, hidxRed, hge4, hlen4, hmax4, hred4, hRred_lo, hRred_hi, hpres4⟩ :=
        exists_orbit_double_step hD hns hM P1 idxM hidxM hRm_red
          |quadVal D ((initFormRep D).rhoIter n).u ((initFormRep D).rhoIter n).v|
          (abs_nonneg _) (by rw [hrepM]; exact hVm_le) (by rw [hrepM]; exact hVm_sq_lo)
      have hmax4_bd : P4.maxAbs ≤ max P.maxAbs (orbitMaxAbs D M) :=
        le_trans hmax4 (max_le hmax1 (le_max_right _ _))
      set Rred := P4.reps[idxRed]'hidxRed
      have hRred_ge1 : 1 ≤ |quadVal D Rred.u Rred.v| := by
        have h1 : (1 : ℝ) < |quadVal D ((initFormRep D).rhoIter n).u ((initFormRep D).rhoIter n).v| / (C : ℝ) :=
          (one_lt_div (by positivity : (0 : ℝ) < (C : ℝ))).mpr hsmall
        linarith
      -- Step 3: Locate `Rred` on the orbit of `initFormRep D` (up to sign) and normalize sign
      obtain ⟨k, hk_eq⟩ := exists_rhoIter_of_isReduced hD hns Rred hred4 hRred_ge1
      have hVk_eq : |quadVal D ((initFormRep D).rhoIter k).u ((initFormRep D).rhoIter k).v| =
          |quadVal D Rred.u Rred.v| := by
        rcases hk_eq with h1 | h2
        · rw [h1]
        · rw [h2, FormRep.neg_rhoIter, FormRep.neg, FormRep.applyStep_neg_quadVal, abs_neg]
      obtain ⟨P5, idxK, hidxK, hge5, hlen5, hmax5, hrepK, hpres5⟩ :
          ∃ (P5 : DagPrefix D M) (idxK : ℕ) (hidxK : idxK < P5.reps.length)
            (_ : P4.reps.length ≤ P5.reps.length),
            P5.reps.length ≤ P4.reps.length + 1 ∧
            P5.maxAbs ≤ max P.maxAbs (orbitMaxAbs D M) ∧
            P5.reps[idxK]'hidxK = (initFormRep D).rhoIter k ∧
            (∀ j (hj : j < P4.reps.length), P5.reps[j]'(by omega) = P4.reps[j]'hj) := by
        rcases hk_eq with h1 | h2
        · exact ⟨P4, idxRed, hidxRed, le_refl _, by omega, hmax4_bd, h1, fun _ _ => rfl⟩
        · set P5 := P4.pushUnim hM idxRed hidxRed SL2Step.negStep
          have hlen5 : P5.reps.length = P4.reps.length + 1 := P4.pushUnim_length ..
          have hlast5 : P5.reps[P5.lastIdx]'P5.lastIdx_lt = Rred.applyStep SL2Step.negStep :=
            P4.pushUnim_last ..
          have hmax5 := le_trans (pushNeg_maxAbs_le hD hns hM P4 idxRed hidxRed hred4)
            (max_le hmax4_bd (le_max_right _ _))
          have hrep5 : Rred.applyStep SL2Step.negStep = (initFormRep D).rhoIter k := by
            rw [h2, FormRep.neg_rhoIter, FormRep.neg]
            exact FormRep.applyStep_inv ((initFormRep D).rhoIter k) SL2Step.negStep
          exact ⟨P5, P5.lastIdx, P5.lastIdx_lt, by omega, by omega, hmax5,
            by rw [hlast5, hrep5], fun j hj => List.getElem_append_left hj⟩
      -- Step 4: Walk `|k - n|` steps (`rho` or `rhoInv`) from `R_k` to `R_n`
      have hrK : IsReduced D (P5.reps[idxK]'hidxK).f := by
        rw [hrepK]; exact FormRep.rhoIter_isReduced hD hns (initFormRep D) (initReducedForm_isReduced hD) k
      have hpres_all : ∀ (P6 : DagPrefix D M) (hge6 : P5.reps.length ≤ P6.reps.length),
          (∀ j (hj : j < P5.reps.length), P6.reps[j]'(by omega) = P5.reps[j]'hj) →
          ∀ j (hj : j < P.reps.length), P6.reps[j]'(by omega) = P.reps[j]'hj := by
        intro P6 hge6 hpres6 j hj
        rw [hpres6 j (by omega), hpres5 j (by omega), hpres4 j (by omega), hpres1 j hj]
      by_cases hkn : k ≤ n
      · have h2diff : (2 : ℝ) ^ ((n - k) / 6) ≤ (C : ℝ) := by
          have hrk := FormRep.rhoIter_isReduced hD hns (initFormRep D) (initReducedForm_isReduced hD) k
          have hg := rhoIter_two_growth hD hns ((initFormRep D).rhoIter k) hrk (n - k)
          rw [← FormRep.rhoIter_add, show k + (n - k) = n by omega] at hg
          have hVk_pos : 0 < |quadVal D ((initFormRep D).rhoIter k).u ((initFormRep D).rhoIter k).v| :=
            lt_of_lt_of_le zero_lt_one (initFormRep_rhoIter_abs_quadVal_ge_one hD hns k)
          have hVn_le : |quadVal D ((initFormRep D).rhoIter n).u ((initFormRep D).rhoIter n).v| ≤
              (C : ℝ) * |quadVal D ((initFormRep D).rhoIter k).u ((initFormRep D).rhoIter k).v| := by
            rw [hVk_eq]; exact (div_le_iff₀ (by positivity : (0 : ℝ) < (C : ℝ))).mp hRred_lo |>.trans (by rw [mul_comm])
          exact le_of_mul_le_mul_right (le_trans hg hVn_le) hVk_pos
        have hdiff_le : n - k ≤ 6 * Nat.log 2 C + 5 :=
          nat_le_six_log_of_pow_sixth_le (n - k) C hC1 h2diff
        obtain ⟨P6, idx6, hidx6, hlen6, hmax6, hrep6, hpres6⟩ :=
          exists_walk_rho hD hns hM P5 idxK hidxK hrK (n - k)
        refine ⟨P6, idx6, hidx6, by omega, ?_, ?_, ?_, hpres_all P6 (by omega) hpres6⟩
        · have hstep_tot : P6.reps.length ≤ P1.reps.length + orbitLevelBudget D M := by
            unfold orbitLevelBudget; dsimp only [C] at hdiff_le; omega
          have hmul_eq : (t + 1 + 1) * orbitLevelBudget D M =
              (t + 1) * orbitLevelBudget D M + orbitLevelBudget D M := by ring
          omega
        · exact le_trans hmax6 (max_le hmax5 (le_trans hwalk_max (le_max_right _ _)))
        · rw [hrep6, hrepK, ← FormRep.rhoIter_add, show k + (n - k) = n by omega]
      · have hnk : n < k := by omega
        have h2diff : (2 : ℝ) ^ ((k - n) / 6) ≤ (C : ℝ) := by
          have hrn := FormRep.rhoIter_isReduced hD hns (initFormRep D) (initReducedForm_isReduced hD) n
          have hg := rhoIter_two_growth hD hns ((initFormRep D).rhoIter n) hrn (k - n)
          rw [← FormRep.rhoIter_add, show n + (k - n) = k by omega] at hg
          have hVn_pos : 0 < |quadVal D ((initFormRep D).rhoIter n).u ((initFormRep D).rhoIter n).v| :=
            lt_of_lt_of_le zero_lt_one (initFormRep_rhoIter_abs_quadVal_ge_one hD hns n)
          have hVk_le : |quadVal D ((initFormRep D).rhoIter k).u ((initFormRep D).rhoIter k).v| ≤
              (C : ℝ) * |quadVal D ((initFormRep D).rhoIter n).u ((initFormRep D).rhoIter n).v| := by
            rw [hVk_eq]; exact hRred_hi
          exact le_of_mul_le_mul_right (le_trans hg hVk_le) hVn_pos
        have hdiff_le : k - n ≤ 6 * Nat.log 2 C + 5 :=
          nat_le_six_log_of_pow_sixth_le (k - n) C hC1 h2diff
        obtain ⟨P6, idx6, hidx6, hlen6, hmax6, hred6, hiter6, hpres6⟩ :=
          exists_walk_rhoInv hD hns hM P5 idxK hidxK hrK (k - n)
        have hrep6 : P6.reps[idx6]'hidx6 = (initFormRep D).rhoIter n := by
          have hrn := FormRep.rhoIter_isReduced hD hns (initFormRep D) (initReducedForm_isReduced hD) n
          have heq : (P6.reps[idx6]'hidx6).rhoIter (k - n) = ((initFormRep D).rhoIter n).rhoIter (k - n) := by
            rw [hiter6, hrepK, ← FormRep.rhoIter_add, show n + (k - n) = k by omega]
          exact rhoIter_inj_of_isReduced hD hns (k - n) _ _ hred6 hrn heq
        refine ⟨P6, idx6, hidx6, by omega, ?_, ?_, hrep6, hpres_all P6 (by omega) hpres6⟩
        · have hstep_tot : P6.reps.length ≤ P1.reps.length + orbitLevelBudget D M := by
            unfold orbitLevelBudget; dsimp only [C] at hdiff_le; omega
          have hmul_eq : (t + 1 + 1) * orbitLevelBudget D M =
              (t + 1) * orbitLevelBudget D M + orbitLevelBudget D M := by ring
          omega
        · exact le_trans hmax6 (max_le hmax5 (le_trans hwalk_max (le_max_right _ _)))

/-! ### 5. Modular Period of a Pell Unit (`exists_pell_mod_period`) -/

/-- Norm of `pellPow D U V n` stays `1` when `U^2 - D * V^2 = 1`. -/
theorem pellPow_norm (D U V : ℤ) (h : U ^ 2 - D * V ^ 2 = 1) (n : ℕ) :
    (pellPow D U V n).1 ^ 2 - D * (pellPow D U V n).2 ^ 2 = 1 := by
  induction n with
  | zero => simp [pellPow]
  | succ n ih =>
    simp only [pellPow]
    linear_combination (U ^ 2 - D * V ^ 2) * ih + h

/-- Pigeonhole principle: any Pell unit `(U, V)` with `U^2 - D * V^2 = 1` has a modular period
`1 ≤ ord ≤ M.toNat ^ 2` modulo `M > 0` such that `pellPow D U V ord ≡ (1, 0) (mod M)`. -/
theorem exists_pell_mod_period {D M U V : ℤ} (hM : 0 < M) (h : U ^ 2 - D * V ^ 2 = 1) :
    ∃ ord : ℕ, 1 ≤ ord ∧ ord ≤ M.toNat ^ 2 ∧
      M ∣ ((pellPow D U V ord).1 - 1) ∧ M ∣ (pellPow D U V ord).2 := by
  have hMpos : 0 < M.toNat := by omega
  let f : Fin (M.toNat ^ 2 + 1) → Fin M.toNat × Fin M.toNat := fun k =>
    (⟨((pellPow D U V k.1).1 % M).toNat, by
        have h1 := Int.emod_nonneg (pellPow D U V k.1).1 (ne_of_gt hM)
        have h2 := Int.emod_lt_of_pos (pellPow D U V k.1).1 hM
        omega⟩,
     ⟨((pellPow D U V k.1).2 % M).toNat, by
        have h1 := Int.emod_nonneg (pellPow D U V k.1).2 (ne_of_gt hM)
        have h2 := Int.emod_lt_of_pos (pellPow D U V k.1).2 hM
        omega⟩)
  have hcard : Fintype.card (Fin M.toNat × Fin M.toNat) < Fintype.card (Fin (M.toNat ^ 2 + 1)) := by
    simp [sq]
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hmod_eq : ∀ x y : ℤ, (x % M).toNat = (y % M).toNat → M ∣ (x - y) := by
    intro x y hxy
    have h1 := Int.emod_nonneg x (ne_of_gt hM)
    have h2 := Int.emod_nonneg y (ne_of_gt hM)
    have h3 : x % M = y % M := by omega
    have h4 : (x - y) % M = 0 := by rw [Int.sub_emod, h3, sub_self, Int.zero_emod]
    exact Int.dvd_of_emod_eq_zero h4
  have hres : ∀ i j : ℕ, i < j →
      M ∣ ((pellPow D U V j).1 - (pellPow D U V i).1) →
      M ∣ ((pellPow D U V j).2 - (pellPow D U V i).2) →
      M ∣ ((pellPow D U V (j - i)).1 - 1) ∧ M ∣ (pellPow D U V (j - i)).2 := by
    intro i j hij h1 h2
    obtain ⟨k1, hk1⟩ := h1
    obtain ⟨k2, hk2⟩ := h2
    have hadd := pellPow_add D U V i (j - i)
    rw [show i + (j - i) = j by omega] at hadd
    have huj : (pellPow D U V j).1 = (pellPow D U V i).1 * (pellPow D U V (j - i)).1 +
        D * (pellPow D U V i).2 * (pellPow D U V (j - i)).2 := congrArg Prod.fst hadd
    have hvj : (pellPow D U V j).2 = (pellPow D U V i).1 * (pellPow D U V (j - i)).2 +
        (pellPow D U V i).2 * (pellPow D U V (j - i)).1 := congrArg Prod.snd hadd
    have hnorm := pellPow_norm D U V h i
    refine ⟨⟨(pellPow D U V i).1 * k1 - D * (pellPow D U V i).2 * k2, ?_⟩,
            ⟨(pellPow D U V i).1 * k2 - (pellPow D U V i).2 * k1, ?_⟩⟩
    · linear_combination (pellPow D U V i).1 * hk1 - D * (pellPow D U V i).2 * hk2
        - (pellPow D U V i).1 * huj + D * (pellPow D U V i).2 * hvj
        - ((pellPow D U V (j - i)).1 - 1) * hnorm
    · linear_combination (pellPow D U V i).1 * hk2 - (pellPow D U V i).2 * hk1
        - (pellPow D U V i).1 * hvj + (pellPow D U V i).2 * huj
        - (pellPow D U V (j - i)).2 * hnorm
  have h1 : (f a).1.1 = (f b).1.1 := congrArg (fun p => p.1.1) hfab
  have h2 : (f a).2.1 = (f b).2.1 := congrArg (fun p => p.2.1) hfab
  have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have ⟨hd1, hd2⟩ := hres a.1 b.1 hlt (hmod_eq _ _ h1.symm) (hmod_eq _ _ h2.symm)
    exact ⟨b.1 - a.1, by omega, by omega, hd1, hd2⟩
  · have ⟨hd1, hd2⟩ := hres b.1 a.1 hgt (hmod_eq _ _ h1) (hmod_eq _ _ h2)
    exact ⟨a.1 - b.1, by omega, by omega, hd1, hd2⟩

end Smale5
