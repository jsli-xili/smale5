import Smale5.Arithmetic.LagariasCompleteness

/-! # Existence of short Lagarias certificates

A solution in the prescribed residue classes gives a valid certificate with polynomial
bounds on its length and entry widths.
-/

namespace Smale5

open Machine

/-! ### 1. Bounded Unreduction via `pushUnimList` -/

private theorem SL2Step.invList_append (ts₁ ts₂ : List SL2Step) :
    SL2Step.invList (ts₁ ++ ts₂) = SL2Step.invList ts₂ ++ SL2Step.invList ts₁ := by
  unfold SL2Step.invList
  rw [List.map_append, List.reverse_append]

private theorem SL2Step.invList_length (ts : List SL2Step) :
    (SL2Step.invList ts).length = ts.length := by
  unfold SL2Step.invList
  simp

private theorem FormRep.applyStep_f_eq {D : ℤ} {R1 R2 : FormRep D} (hf : R1.f = R2.f) (T : SL2Step) :
    (R1.applyStep T).f = (R2.applyStep T).f := by
  unfold FormRep.applyStep FormRep.act
  dsimp only
  rw [hf]

private theorem FormRep.applySteps_f_eq {D : ℤ} {R1 R2 : FormRep D} (hf : R1.f = R2.f) (ts : List SL2Step) :
    (R1.applySteps ts).f = (R2.applySteps ts).f := by
  induction ts generalizing R1 R2 with
  | nil => exact hf
  | cons T ts ih => exact ih (FormRep.applyStep_f_eq hf T)

private theorem DagPrefix.pushUnimList_append {D M : ℤ} (hM : 0 < M)
    (P : DagPrefix D M) (idx : ℕ) (hidx : idx < P.reps.length) (ts₁ ts₂ : List SL2Step) :
    let P1 := P.pushUnimList hM idx hidx ts₁
    P.pushUnimList hM idx hidx (ts₁ ++ ts₂) =
      P1.pushUnimList hM (if ts₁ = [] then idx else P1.lastIdx)
        (by split_ifs; exact lt_of_lt_of_le hidx (by rw [DagPrefix.pushUnimList_length]; omega); exact P1.lastIdx_lt) ts₂ := by
  induction ts₁ generalizing P idx with
  | nil => rfl
  | cons T ts₁ ih =>
    dsimp only [List.cons_append, DagPrefix.pushUnimList]
    have h := ih (P.pushUnim hM idx hidx T) (P.pushUnim hM idx hidx T).lastIdx
      (P.pushUnim hM idx hidx T).lastIdx_lt
    cases ts₁ with
    | nil =>
      simpa only [List.nil_append, DagPrefix.pushUnimList, List.cons_ne_nil, ↓reduceIte] using h
    | cons T' ts₁' =>
      simpa only [List.cons_ne_nil, ↓reduceIte] using h

private theorem FormRep.abs_c_le_beta_sq_add_D {D : ℤ} (hD : 0 < D) (R : FormRep D) (ha : R.f.a ≠ 0) :
    |R.f.c| ≤ R.f.beta ^ 2 + D := by
  have ha1 : 1 ≤ |R.f.a| := by have := abs_pos.mpr ha; omega
  have h1 : |R.f.c| ≤ |R.f.a| * |R.f.c| := le_mul_of_one_le_left (abs_nonneg _) ha1
  have h2 : |R.f.a| * |R.f.c| = |R.f.beta ^ 2 - D| := by
    rw [← abs_mul]; congr 1; linarith [R.disc]
  have h3 : |R.f.beta ^ 2 - D| ≤ R.f.beta ^ 2 + D := by
    have := abs_sub (R.f.beta ^ 2) D
    rw [abs_of_nonneg (sq_nonneg R.f.beta), abs_of_pos hD] at this
    exact this
  linarith

/-- Bound `actForm` coefficients when `|f.a|, |f.beta|, |f.c| ≤ A` and `T.maxAbs ≤ B`. -/
private theorem actForm_abs_le (f : BinForm) (T : SL2Step) (A B : ℤ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : |f.a| ≤ A) (hb : |f.beta| ≤ A) (hc : |f.c| ≤ A) (hT : T.maxAbs ≤ B) :
    |(actForm T.t11 T.t12 T.t21 T.t22 f).a| ≤ 4 * A * B ^ 2 ∧
    |(actForm T.t11 T.t12 T.t21 T.t22 f).beta| ≤ 4 * A * B ^ 2 ∧
    |(actForm T.t11 T.t12 T.t21 T.t22 f).c| ≤ 4 * A * B ^ 2 := by
  have ht11 : |T.t11| ≤ B := le_trans (le_max_left _ _) hT
  have ht12 : |T.t12| ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have ht21 : |T.t21| ≤ B := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hT
  have ht22 : |T.t22| ≤ B := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hT
  have hprod : ∀ x y : ℤ, |x| ≤ B → |y| ≤ B → |x * y| ≤ B ^ 2 := by
    intro x y hx hy; rw [abs_mul, sq]; exact mul_le_mul hx hy (abs_nonneg _) hB
  have hterm : ∀ c x y : ℤ, |c| ≤ A → |x| ≤ B → |y| ≤ B → |c * (x * y)| ≤ A * B ^ 2 := by
    intro c x y hca hx hy
    rw [abs_mul]; exact mul_le_mul hca (hprod x y hx hy) (abs_nonneg _) hA
  refine ⟨?_, ?_, ?_⟩
  · have heq : (actForm T.t11 T.t12 T.t21 T.t22 f).a =
        f.a * (T.t11 * T.t11) + 2 * (f.beta * (T.t11 * T.t21)) + f.c * (T.t21 * T.t21) := by
      unfold actForm; dsimp only; ring
    rw [heq]
    have h1 := hterm f.a T.t11 T.t11 ha ht11 ht11
    have h2 := hterm f.beta T.t11 T.t21 hb ht11 ht21
    have h3 := hterm f.c T.t21 T.t21 hc ht21 ht21
    have h2' : |2 * (f.beta * (T.t11 * T.t21))| ≤ 2 * (A * B ^ 2) := by
      rw [abs_mul, show |(2 : ℤ)| = 2 by decide]; linarith
    have htA := abs_add_le (f.a * (T.t11 * T.t11) + 2 * (f.beta * (T.t11 * T.t21))) (f.c * (T.t21 * T.t21))
    have htB := abs_add_le (f.a * (T.t11 * T.t11)) (2 * (f.beta * (T.t11 * T.t21)))
    have hassoc : 4 * A * B ^ 2 = 4 * (A * B ^ 2) := by ring
    linarith
  · have heq : (actForm T.t11 T.t12 T.t21 T.t22 f).beta =
        f.a * (T.t11 * T.t12) + f.beta * (T.t11 * T.t22) + f.beta * (T.t12 * T.t21) + f.c * (T.t21 * T.t22) := by
      unfold actForm; dsimp only; ring
    rw [heq]
    have h1 := hterm f.a T.t11 T.t12 ha ht11 ht12
    have h2 := hterm f.beta T.t11 T.t22 hb ht11 ht22
    have h3 := hterm f.beta T.t12 T.t21 hb ht12 ht21
    have h4 := hterm f.c T.t21 T.t22 hc ht21 ht22
    have htA := abs_add_le (f.a * (T.t11 * T.t12) + f.beta * (T.t11 * T.t22) + f.beta * (T.t12 * T.t21)) (f.c * (T.t21 * T.t22))
    have htB := abs_add_le (f.a * (T.t11 * T.t12) + f.beta * (T.t11 * T.t22)) (f.beta * (T.t12 * T.t21))
    have htC := abs_add_le (f.a * (T.t11 * T.t12)) (f.beta * (T.t11 * T.t22))
    have hassoc : 4 * A * B ^ 2 = 4 * (A * B ^ 2) := by ring
    linarith
  · have heq : (actForm T.t11 T.t12 T.t21 T.t22 f).c =
        f.a * (T.t12 * T.t12) + 2 * (f.beta * (T.t12 * T.t22)) + f.c * (T.t22 * T.t22) := by
      unfold actForm; dsimp only; ring
    rw [heq]
    have h1 := hterm f.a T.t12 T.t12 ha ht12 ht12
    have h2 := hterm f.beta T.t12 T.t22 hb ht12 ht22
    have h3 := hterm f.c T.t22 T.t22 hc ht22 ht22
    have h2' : |2 * (f.beta * (T.t12 * T.t22))| ≤ 2 * (A * B ^ 2) := by
      rw [abs_mul, show |(2 : ℤ)| = 2 by decide]; linarith
    have htA := abs_add_le (f.a * (T.t12 * T.t12) + 2 * (f.beta * (T.t12 * T.t22))) (f.c * (T.t22 * T.t22))
    have htB := abs_add_le (f.a * (T.t12 * T.t12)) (2 * (f.beta * (T.t12 * T.t22)))
    have hassoc : 4 * A * B ^ 2 = 4 * (A * B ^ 2) := by ring
    linarith

private theorem pushUnim_maxAbs_le_of_ab {D M : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D) (hM : 0 < M)
    (P : DagPrefix D M) (idx : ℕ) (hidx : idx < P.reps.length) (T : SL2Step)
    (B : ℤ) (hB : 0 ≤ B)
    (ha : |((P.reps[idx]'hidx).applyStep T).f.a| ≤ B)
    (hb : |((P.reps[idx]'hidx).applyStep T).f.beta| ≤ B)
    (hT : T.maxAbs ≤ B) :
    (P.pushUnim hM idx hidx T).maxAbs ≤ max P.maxAbs (B ^ 2 + 3 * B + D + M + 2) := by
  set R' := (P.reps[idx]'hidx).applyStep T
  have hc : |R'.f.c| ≤ B ^ 2 + D := by
    have h1 := R'.abs_c_le_beta_sq_add_D hD (R'.a_ne_zero hns)
    have h2 : R'.f.beta ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    linarith
  have hpu := P.pushUnim_maxAbs_le hM idx hidx T
  have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
  refine le_trans hpu (max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _)))
  exact max_le (max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))) (by linarith)

/-- Fast Euclidean reduction with bounded reverse `pushUnimList`. -/
theorem exists_unreduce_dag {D M : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D) (hM : 0 < M)
    (R : FormRep D) (ha_ne : R.f.a ≠ 0) :
    ∃ ts : List SL2Step,
      ts.length ≤ 2 * Nat.log 2 R.f.a.natAbs + 4 ∧
      IsReduced D (R.applySteps ts).f ∧
      ∀ (P : DagPrefix D M) (idx : ℕ) (hidx : idx < P.reps.length),
        (P.reps[idx]'hidx).f = (R.applySteps ts).f →
        (P.pushUnimList hM idx hidx (SL2Step.invList ts)).maxAbs ≤
          max P.maxAbs (8 * (|R.f.a| + |R.f.beta| + 4 * D + M + 6) ^ 3 + 20) := by
  suffices haux : ∀ n : ℕ, ∀ R : FormRep D, R.f.a ≠ 0 → R.f.a.natAbs ≤ n →
      ∃ ts : List SL2Step,
        ts.length ≤ 2 * Nat.log 2 R.f.a.natAbs + 4 ∧
        IsReduced D (R.applySteps ts).f ∧
        ∀ (P : DagPrefix D M) (idx : ℕ) (hidx : idx < P.reps.length),
          (P.reps[idx]'hidx).f = (R.applySteps ts).f →
          (P.pushUnimList hM idx hidx (SL2Step.invList ts)).maxAbs ≤
            max P.maxAbs (8 * (|R.f.a| + |R.f.beta| + 4 * D + M + 6) ^ 3 + 20) by
    exact haux R.f.a.natAbs R ha_ne (le_refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro R ha_ne hle
    set B : ℤ := |R.f.a| + |R.f.beta| + 4 * D + M + 6
    have hB_pos : 0 < B := by dsimp only [B]; linarith [abs_nonneg R.f.a, abs_nonneg R.f.beta]
    have hB_ge1 : 1 ≤ B := by omega
    have hB_bound : B ^ 2 + 3 * B + D + M + 2 ≤ 8 * B ^ 3 + 20 := by
      have hB2 : B ≤ B ^ 2 := le_self_pow₀ hB_ge1 (by decide)
      have hB3 : B ^ 2 ≤ B ^ 3 := pow_le_pow_right₀ hB_ge1 (by decide)
      have hDM : D + M ≤ B := by dsimp only [B]; linarith [abs_nonneg R.f.a, abs_nonneg R.f.beta]
      linarith
    by_cases hbig : 2 * isqrtZ D + 1 < |R.f.a|
    · have ⟨ha_half, hsteps_bd⟩ := euclidHalfSteps_abs_a_lt hD hns R hbig
      set ts1 := euclidHalfSteps R.f
      set R1 := R.applySteps ts1
      have ha1_ne : R1.f.a ≠ 0 := R1.a_ne_zero hns
      have ha1_lt : R1.f.a.natAbs < R.f.a.natAbs := by
        have h1 : (R1.f.a.natAbs : ℤ) = |R1.f.a| := Int.natCast_natAbs _
        have h2 : (R.f.a.natAbs : ℤ) = |R.f.a| := Int.natCast_natAbs _
        have hpos : 0 < |R.f.a| := abs_pos.mpr ha_ne
        omega
      set aAbs := |R.f.a|
      set m := (R.f.beta + aAbs / 2) / aAbs
      set k := if 0 < R.f.a then -m else m
      set Rshift := R.applyStep (SL2Step.shift k)
      have hR1_eq : R1 = Rshift.applyStep SL2Step.swap := rfl
      have hshift_a : Rshift.f.a = R.f.a := by
        unfold Rshift FormRep.applyStep FormRep.act SL2Step.shift actForm; dsimp only; ring
      have hshift_b_bd : |Rshift.f.beta| ≤ aAbs / 2 := by
        have hshift_b : Rshift.f.beta = R.f.beta + R.f.a * k := by
          unfold Rshift FormRep.applyStep FormRep.act SL2Step.shift actForm; dsimp only; ring
        have hak : R.f.a * k = -(aAbs * m) := by
          dsimp only [k, aAbs]
          by_cases hap : 0 < R.f.a
          · rw [ite_eq_left hap, abs_of_pos hap]; ring
          · rw [ite_eq_right hap, abs_of_neg (by omega)]; ring
        have ha_pos : 0 < aAbs := abs_pos.mpr ha_ne
        have hrem := Int.mul_ediv_add_emod (R.f.beta + aAbs / 2) aAbs
        have hmod_lo := Int.emod_nonneg (R.f.beta + aAbs / 2) (ne_of_gt ha_pos)
        have hmod_hi := Int.emod_lt_of_pos (R.f.beta + aAbs / 2) ha_pos
        rw [hshift_b, hak]
        have hval : R.f.beta + -(aAbs * m) = (R.f.beta + aAbs / 2) % aAbs - aAbs / 2 := by
          dsimp only [m]; linarith
        rw [hval]; exact abs_le.mpr ⟨by omega, by omega⟩
      have hb1_le : |R1.f.beta| ≤ aAbs / 2 := by
        have hswap_b : R1.f.beta = -Rshift.f.beta := by
          rw [hR1_eq]; unfold FormRep.applyStep FormRep.act SL2Step.swap actForm; dsimp only; ring
        rw [hswap_b, abs_neg]; exact hshift_b_bd
      obtain ⟨ts2, hlen2, hred2, hmax2⟩ := ih R1.f.a.natAbs (by omega) R1 ha1_ne (le_refl _)
      refine ⟨ts1 ++ ts2, ?_, ?_, ?_⟩
      · rw [List.length_append]
        have hlen1 : ts1.length = 2 := rfl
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
      · intro P idx hidx hf_eq
        rw [FormRep.applySteps_append] at hf_eq
        rw [SL2Step.invList_append, DagPrefix.pushUnimList_append]
        set P1 := P.pushUnimList hM idx hidx (SL2Step.invList ts2)
        have hB1_le_B : |R1.f.a| + |R1.f.beta| + 4 * D + M + 6 ≤ B := by
          have h1 := ha_half; have h2 := hb1_le; have h3 := abs_nonneg R.f.beta
          dsimp only [B, aAbs] at *; omega
        have hP1_max : P1.maxAbs ≤ max P.maxAbs (8 * B ^ 3 + 20) := by
          have hm := hmax2 P idx hidx hf_eq
          have hcub : (|R1.f.a| + |R1.f.beta| + 4 * D + M + 6) ^ 3 ≤ B ^ 3 :=
            pow_le_pow_left₀ (by linarith [abs_nonneg R1.f.a, abs_nonneg R1.f.beta]) hB1_le_B 3
          exact le_trans hm (max_le (le_max_left _ _) (le_trans (by linarith) (le_max_right _ _)))
        set idx1 : ℕ := if SL2Step.invList ts2 = [] then idx else P1.lastIdx
        have hidx1 : idx1 < P1.reps.length := by
          dsimp only [idx1]; split_ifs; exact lt_of_lt_of_le hidx (by rw [DagPrefix.pushUnimList_length]; omega); exact P1.lastIdx_lt
        have hf1 : (P1.reps[idx1]'hidx1).f = R1.f := by
          dsimp only [idx1]
          split_ifs with hempty
          · have hts2_nil : ts2 = [] := by
              have := SL2Step.invList_length ts2; rw [hempty] at this; exact List.eq_nil_of_length_eq_zero this.symm
            subst hts2_nil; exact hf_eq
          · have hlast := DagPrefix.pushUnimList_last hM P idx hidx (SL2Step.invList ts2) hempty
            rw [hlast, FormRep.applySteps_f_eq hf_eq, FormRep.applySteps_invList]
        have hinv1 : SL2Step.invList ts1 = [SL2Step.swap.inv, (SL2Step.shift k).inv] := rfl
        rw [hinv1]
        dsimp only [DagPrefix.pushUnimList]
        set P2 := P1.pushUnim hM idx1 hidx1 SL2Step.swap.inv
        have hP2_f : (P2.reps[P2.lastIdx]'P2.lastIdx_lt).f = Rshift.f := by
          rw [P1.pushUnim_last, FormRep.applyStep_f_eq hf1, hR1_eq, FormRep.applyStep_inv]
        have hswap_bd : SL2Step.swap.inv.maxAbs ≤ B := by
          rw [SL2Step.inv_maxAbs]; unfold SL2Step.swap SL2Step.maxAbs; simp; omega
        have hP2_max : P2.maxAbs ≤ max P.maxAbs (8 * B ^ 3 + 20) := by
          have h := pushUnim_maxAbs_le_of_ab hD hns hM P1 idx1 hidx1 SL2Step.swap.inv B (le_of_lt hB_pos)
            (by rw [FormRep.applyStep_f_eq hf1, hR1_eq, FormRep.applyStep_inv, hshift_a]; dsimp only [B]; linarith [abs_nonneg R.f.beta])
            (by rw [FormRep.applyStep_f_eq hf1, hR1_eq, FormRep.applyStep_inv]; have := hshift_b_bd; have := abs_nonneg R.f.beta; dsimp only [B, aAbs] at *; omega)
            hswap_bd
          exact le_trans h (max_le hP1_max (le_trans hB_bound (le_max_right _ _)))
        have hk_bd : (SL2Step.shift k).inv.maxAbs ≤ B := by
          rw [SL2Step.inv_maxAbs]
          have hmem : SL2Step.shift k ∈ euclidHalfSteps R.f := by
            unfold euclidHalfSteps; simp only [k, m, aAbs, List.mem_cons, true_or]
          have h1 := hsteps_bd (SL2Step.shift k) hmem
          have ha_pos : 0 < |R.f.a| := abs_pos.mpr ha_ne
          have hdiv_le : (|R.f.beta| + |R.f.a|) / |R.f.a| ≤ |R.f.beta| + 1 := by
            rw [Int.add_ediv_of_dvd_right (dvd_refl |R.f.a|), Int.ediv_self (ne_of_gt ha_pos)]
            have : |R.f.beta| / |R.f.a| ≤ |R.f.beta| := Int.ediv_le_self |R.f.a| (abs_nonneg _)
            omega
          dsimp only [B, aAbs] at *; omega
        have hP3_max : (P2.pushUnim hM P2.lastIdx P2.lastIdx_lt (SL2Step.shift k).inv).maxAbs ≤
            max P.maxAbs (8 * B ^ 3 + 20) := by
          have h := pushUnim_maxAbs_le_of_ab hD hns hM P2 P2.lastIdx P2.lastIdx_lt (SL2Step.shift k).inv B (le_of_lt hB_pos)
            (by rw [FormRep.applyStep_f_eq hP2_f]; unfold Rshift; rw [FormRep.applyStep_inv]; dsimp only [B]; linarith [abs_nonneg R.f.beta])
            (by rw [FormRep.applyStep_f_eq hP2_f]; unfold Rshift; rw [FormRep.applyStep_inv]; dsimp only [B]; linarith [abs_nonneg R.f.a])
            hk_bd
          exact le_trans h (max_le hP2_max (le_trans hB_bound (le_max_right _ _)))
        exact hP3_max
    · obtain ⟨ts, hlen, hred, hbd⟩ := exists_phase2_reduce hD hns R ha_ne (by omega)
      refine ⟨ts, by omega, hred, ?_⟩
      intro P idx hidx hf_eq
      match hts : ts with
      | [] =>
        simp only [SL2Step.invList, List.reverse_nil, List.map_nil, DagPrefix.pushUnimList]
        exact le_max_left _ _
      | [T1] =>
        simp only [SL2Step.invList, List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons,
          List.map_nil, DagPrefix.pushUnimList]
        have hf1 : ((P.reps[idx]'hidx).applyStep T1.inv).f = R.f := by
          rw [FormRep.applyStep_f_eq hf_eq]; exact congrArg FormRep.f (FormRep.applyStep_inv R T1)
        have hT1 : T1.inv.maxAbs ≤ B := by
          rw [SL2Step.inv_maxAbs]; have := hbd T1 (by simp); dsimp only [B]; linarith [abs_nonneg R.f.a]
        have h := pushUnim_maxAbs_le_of_ab hD hns hM P idx hidx T1.inv B (le_of_lt hB_pos)
          (by rw [hf1]; dsimp only [B]; linarith [abs_nonneg R.f.beta])
          (by rw [hf1]; dsimp only [B]; linarith [abs_nonneg R.f.a])
          hT1
        exact le_trans h (max_le (le_max_left _ _) (le_trans hB_bound (le_max_right _ _)))
      | [T1, T2] =>
        simp only [SL2Step.invList, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, List.map_cons, List.map_nil, DagPrefix.pushUnimList]
        set P1 := P.pushUnim hM idx hidx T2.inv
        have hmid_f : (P1.reps[P1.lastIdx]'P1.lastIdx_lt).f = (R.applyStep T1).f := by
          rw [P.pushUnim_last, FormRep.applyStep_f_eq hf_eq]
          exact congrArg FormRep.f (FormRep.applyStep_inv (R.applyStep T1) T2)
        have hT1i : T1.inv.maxAbs ≤ B := by
          rw [SL2Step.inv_maxAbs]; have := hbd T1 (by simp); dsimp only [B]; linarith [abs_nonneg R.f.a]
        have hT2i : T2.inv.maxAbs ≤ B := by
          rw [SL2Step.inv_maxAbs]; have := hbd T2 (by simp); dsimp only [B]; linarith [abs_nonneg R.f.a]
        have hs : isqrtZ D ≤ D := by have := isqrtZ_sq_lt hD hns; nlinarith
        have hred_a : |(P.reps[idx]'hidx).f.a| ≤ 2 * D := by
          rw [hf_eq]; have := hred.2.2.2.2; have := hred.2.2.1; omega
        have hred_b : |(P.reps[idx]'hidx).f.beta| ≤ 2 * D := by
          rw [hf_eq]; have := hred.2.1; have := hred.2.2.1; rw [abs_of_pos (by omega)]; omega
        have hred_c : |(P.reps[idx]'hidx).f.c| ≤ 2 * D := by
          rw [hf_eq]; have := isReduced_abs_c_bounds hD hns hred; have := hred.2.2.1; omega
        have ⟨h1a, h1b, h1c⟩ := actForm_abs_le (P.reps[idx]'hidx).f T2.inv (2 * D) B
          (by omega) (le_of_lt hB_pos) hred_a hred_b hred_c hT2i
        have h2DB_le : 4 * (2 * D) * B ^ 2 ≤ 8 * B ^ 3 + 20 := by
          have hDB : D ≤ B := by dsimp only [B]; linarith [abs_nonneg R.f.a, abs_nonneg R.f.beta]
          have h1 : D * B ^ 2 ≤ B * B ^ 2 := mul_le_mul_of_nonneg_right hDB (sq_nonneg B)
          have h2 : B * B ^ 2 = B ^ 3 := by ring
          linarith
        have hP1_max : P1.maxAbs ≤ max P.maxAbs (8 * B ^ 3 + 20) := by
          have hpu := P.pushUnim_maxAbs_le hM idx hidx T2.inv
          have h3B : 3 * T2.inv.maxAbs + 2 ≤ 8 * B ^ 3 + 20 := by
            have hB2 : B ≤ B ^ 3 := le_self_pow₀ hB_ge1 (by decide)
            linarith
          have hM_le : M ≤ 8 * B ^ 3 + 20 := by
            have hMB : M ≤ B := by dsimp only [B]; linarith [abs_nonneg R.f.a, abs_nonneg R.f.beta]
            have hB3 : B ≤ B ^ 3 := le_self_pow₀ hB_ge1 (by decide)
            linarith
          refine le_trans hpu (max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _)))
          exact max_le (max_le (max_le (by exact le_trans h1a h2DB_le) (by exact le_trans h1b h2DB_le))
            (max_le (by exact le_trans h1c h2DB_le) hM_le)) h3B
        have hP2_max : (P1.pushUnim hM P1.lastIdx P1.lastIdx_lt T1.inv).maxAbs ≤
            max P.maxAbs (8 * B ^ 3 + 20) := by
          have hf2 : ((P1.reps[P1.lastIdx]'P1.lastIdx_lt).applyStep T1.inv).f = R.f := by
            rw [FormRep.applyStep_f_eq hmid_f]; exact congrArg FormRep.f (FormRep.applyStep_inv R T1)
          have h := pushUnim_maxAbs_le_of_ab hD hns hM P1 P1.lastIdx P1.lastIdx_lt T1.inv B (le_of_lt hB_pos)
            (by rw [hf2]; dsimp only [B]; linarith [abs_nonneg R.f.beta])
            (by rw [hf2]; dsimp only [B]; linarith [abs_nonneg R.f.a])
            hT1i
          exact le_trans h (max_le hP1_max (le_trans hB_bound (le_max_right _ _)))
        exact hP2_max
      | _ :: _ :: _ :: _ =>
        simp at hlen

/-! ### 2. Constructing `Rsol` from an Integer Solution `(x0, y0)` -/

/-- Given `x0^2 - D * y0^2 = lam ≠ 0`, factor out `g0 = gcd(x0, y0) > 0` and construct a
`FormRep D` `Rsol` with `g0 * Rsol.u = x0`, `g0 * Rsol.v = y0`, `g0^2 * Rsol.f.a = lam`,
`0 < g0 ≤ |lam|`, `|Rsol.f.a| ≤ |lam|`, and `|Rsol.f.beta| ≤ |lam|`. -/
theorem exists_sol_formRep {D lam x0 y0 : ℤ} (hlam : lam ≠ 0)
    (hsol : x0 ^ 2 - D * y0 ^ 2 = lam) :
    ∃ (g0 : ℤ) (Rsol : FormRep D),
      0 < g0 ∧ g0 ≤ |lam| ∧
      g0 * Rsol.u = x0 ∧ g0 * Rsol.v = y0 ∧
      g0 * g0 * Rsol.f.a = lam ∧
      Rsol.f.a ≠ 0 ∧ |Rsol.f.a| ≤ |lam| ∧ |Rsol.f.beta| ≤ |lam| := by
  have hxy_ne : x0 ≠ 0 ∨ y0 ≠ 0 := by
    by_contra h
    push Not at h
    rw [h.1, h.2] at hsol; simp at hsol; exact hlam hsol.symm
  set g0 : ℤ := (Int.gcd x0 y0 : ℤ)
  have hg0_pos : 0 < g0 := by
    dsimp only [g0]
    rcases hxy_ne with hx | hy
    · exact Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_left _ hx)
    · exact Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_right _ hy)
  have hgx : g0 ∣ x0 := Int.gcd_dvd_left x0 y0
  have hgy : g0 ∣ y0 := Int.gcd_dvd_right x0 y0
  set u0 : ℤ := x0 / g0
  set v0 : ℤ := y0 / g0
  have hu0 : g0 * u0 = x0 := Int.mul_ediv_cancel' hgx
  have hv0 : g0 * v0 = y0 := Int.mul_ediv_cancel' hgy
  have hcop : Int.gcd u0 v0 = 1 := by
    have h1 : Int.gcd (g0 * u0) (g0 * v0) = g0.natAbs * Int.gcd u0 v0 := by
      rw [Int.gcd_mul_left]
    rw [hu0, hv0] at h1
    have hg0_nat : g0.natAbs = Int.gcd x0 y0 := by dsimp only [g0]; exact Int.natAbs_natCast _
    rw [hg0_nat] at h1
    have hpos : 0 < Int.gcd x0 y0 := by dsimp only [g0] at hg0_pos; exact Int.natCast_pos.mp hg0_pos
    exact Nat.eq_of_mul_eq_mul_left hpos (by omega : Int.gcd x0 y0 * Int.gcd u0 v0 = Int.gcd x0 y0 * 1)
  -- Bezout: `q * u0 + (-p) * v0 = 1`, i.e., `u0 * q - v0 * p = 1`
  have hbez := Int.gcd_eq_gcd_ab u0 v0
  rw [hcop, Nat.cast_one] at hbez
  set q : ℤ := Int.gcdA u0 v0
  set p : ℤ := -Int.gcdB u0 v0
  have hdet : u0 * q - v0 * p = 1 := by dsimp only [q, p]; linarith
  set a0 : ℤ := u0 ^ 2 - D * v0 ^ 2
  have hlam_eq : g0 * g0 * a0 = lam := by
    dsimp only [a0]
    have : g0 * g0 * (u0 ^ 2 - D * v0 ^ 2) = (g0 * u0) ^ 2 - D * (g0 * v0) ^ 2 := by ring
    rw [this, hu0, hv0, hsol]
  have ha0_ne : a0 ≠ 0 := by intro h; rw [h, mul_zero] at hlam_eq; exact hlam hlam_eq.symm
  have ha0_le : |a0| ≤ |lam| := by
    rw [← hlam_eq, abs_mul, abs_mul, abs_of_pos hg0_pos]
    have h1 : 1 ≤ g0 * g0 := by nlinarith
    exact le_mul_of_one_le_left (abs_nonneg _) h1
  have hg0_le : g0 ≤ |lam| := by
    rw [← hlam_eq, abs_mul, abs_mul, abs_of_pos hg0_pos]
    have ha1 : 1 ≤ |a0| := by have := abs_pos.mpr ha0_ne; omega
    have h1 : g0 ≤ g0 * g0 := by nlinarith
    calc g0 ≤ g0 * g0 := h1
      _ = (g0 * g0) * 1 := (mul_one _).symm
      _ ≤ (g0 * g0) * |a0| := mul_le_mul_of_nonneg_left ha1 (by nlinarith)
  set R0 : FormRep D := {
    f := ⟨a0, u0 * p - D * v0 * q, p ^ 2 - D * q ^ 2⟩
    u := u0
    v := v0
    r := p
    s := q
    hdet := hdet
    ha := rfl
    hb := rfl
    hc := rfl
  }
  -- Shift `R0` so `|beta| ≤ |a0| ≤ |lam|` while keeping `u, v, a` unchanged
  set k : ℤ := -(R0.f.beta / a0)
  set Rsol := R0.applyStep (SL2Step.shift k)
  have hRsol_u : Rsol.u = u0 := by unfold Rsol FormRep.applyStep FormRep.act SL2Step.shift; simp [R0]
  have hRsol_v : Rsol.v = v0 := by unfold Rsol FormRep.applyStep FormRep.act SL2Step.shift; simp [R0]
  have hRsol_a : Rsol.f.a = a0 := by unfold Rsol FormRep.applyStep FormRep.act SL2Step.shift actForm; simp [R0]
  have hRsol_b : |Rsol.f.beta| ≤ |a0| := by
    have hb_eq : Rsol.f.beta = R0.f.beta % a0 := by
      have h1 : Rsol.f.beta = R0.f.beta + a0 * k := by
        unfold Rsol FormRep.applyStep FormRep.act SL2Step.shift actForm; dsimp only [R0]; ring
      have h2 := Int.mul_ediv_add_emod R0.f.beta a0
      dsimp only [k] at h1; linarith
    rw [hb_eq]
    have hnn := Int.emod_nonneg R0.f.beta ha0_ne
    have hlt := Int.emod_lt R0.f.beta ha0_ne
    rw [abs_of_nonneg hnn]
    exact le_of_lt (by rwa [Int.natCast_natAbs] at hlt)
  refine ⟨g0, Rsol, hg0_pos, hg0_le, by rw [hRsol_u, hu0], by rw [hRsol_v, hv0],
    by rw [hRsol_a, hlam_eq], by rw [hRsol_a]; exact ha0_ne, by rw [hRsol_a]; exact ha0_le,
    le_trans hRsol_b ha0_le⟩

/-! ### 3. Pell Unit Action on `FormRep D` and Congruence Preservation -/

/-- Multiply a `FormRep D` by a Pell unit `(U, V)` satisfying `U^2 - D * V^2 = 1`.
Preserves `.f` and scales `quadVal` by `quadVal D U V`. -/
def FormRep.mulUnit {D : ℤ} (R : FormRep D) (U V : ℤ) (hU : U ^ 2 - D * V ^ 2 = 1) : FormRep D where
  f := R.f
  u := U * R.u + D * V * R.v
  v := U * R.v + V * R.u
  r := U * R.r + D * V * R.s
  s := U * R.s + V * R.r
  hdet := by linear_combination (U ^ 2 - D * V ^ 2) * R.hdet + hU
  ha := by linear_combination (U ^ 2 - D * V ^ 2) * R.ha + R.f.a * hU
  hb := by linear_combination (U ^ 2 - D * V ^ 2) * R.hb + R.f.beta * hU
  hc := by linear_combination (U ^ 2 - D * V ^ 2) * R.hc + R.f.c * hU

private theorem FormRep.mulUnit_quadVal {D : ℤ} (hD : 0 < D) (R : FormRep D) (U V : ℤ)
    (hU : U ^ 2 - D * V ^ 2 = 1) :
    quadVal D (R.mulUnit U V hU).u (R.mulUnit U V hU).v =
      quadVal D U V * quadVal D R.u R.v := by
  unfold quadVal FormRep.mulUnit; dsimp only
  push_cast
  have hsq : Real.sqrt (D : ℝ) * Real.sqrt (D : ℝ) = (D : ℝ) := Real.mul_self_sqrt (by exact_mod_cast le_of_lt hD)
  linear_combination -(V : ℝ) * (R.v : ℝ) * hsq

/-- `quadVal D U (-V) * quadVal D U V = 1` when `U^2 - D * V^2 = 1`. -/
private theorem quadVal_conj_mul {D U V : ℤ} (hD : 0 < D) (hU : U ^ 2 - D * V ^ 2 = 1) :
    quadVal D U (-V) * quadVal D U V = 1 := by
  unfold quadVal; push_cast
  have hsq : Real.sqrt (D : ℝ) * Real.sqrt (D : ℝ) = (D : ℝ) := Real.mul_self_sqrt (by exact_mod_cast le_of_lt hD)
  have hUR : (U : ℝ) ^ 2 - (D : ℝ) * (V : ℝ) ^ 2 = 1 := by exact_mod_cast hU
  linear_combination -(V : ℝ) ^ 2 * hsq + hUR

/-- Integer power of a Pell unit `(U, V)` with `U^2 - D * V^2 = 1`. -/
def pellZPow (D U V : ℤ) (k : ℤ) : ℤ × ℤ :=
  if 0 ≤ k then pellPow D U V k.toNat else pellPow D U (-V) (-k).toNat

private theorem pellZPow_norm {D U V : ℤ} (hU : U ^ 2 - D * V ^ 2 = 1) (k : ℤ) :
    (pellZPow D U V k).1 ^ 2 - D * (pellZPow D U V k).2 ^ 2 = 1 := by
  unfold pellZPow
  split_ifs
  · exact pellPow_norm D U V hU _
  · exact pellPow_norm D U (-V) (by linear_combination hU) _

private theorem pellPow_quadVal {D U V : ℤ} (hD : 0 < D) (n : ℕ) :
    quadVal D (pellPow D U V n).1 (pellPow D U V n).2 = (quadVal D U V) ^ n := by
  induction n with
  | zero => simp [pellPow, quadVal]
  | succ n ih =>
    simp only [pellPow, pow_succ', ← ih]
    unfold quadVal; push_cast
    have hsq : Real.sqrt (D : ℝ) * Real.sqrt (D : ℝ) = (D : ℝ) := Real.mul_self_sqrt (by exact_mod_cast le_of_lt hD)
    linear_combination -(V : ℝ) * ((pellPow D U V n).2 : ℝ) * hsq

private theorem pellZPow_quadVal {D U V : ℤ} (hD : 0 < D) (hU : U ^ 2 - D * V ^ 2 = 1) (k : ℤ) :
    quadVal D (pellZPow D U V k).1 (pellZPow D U V k).2 = (quadVal D U V) ^ k := by
  have hne : quadVal D U V ≠ 0 := by
    intro h0; have := quadVal_conj_mul hD hU; rw [h0, mul_zero] at this; norm_num at this
  have hinv : quadVal D U (-V) = (quadVal D U V)⁻¹ :=
    eq_inv_of_mul_eq_one_left (quadVal_conj_mul hD hU)
  unfold pellZPow
  split_ifs with hk
  · rw [pellPow_quadVal hD, ← zpow_natCast, Int.toNat_of_nonneg hk]
  · rw [pellPow_quadVal hD, hinv, inv_pow, ← zpow_natCast, ← zpow_neg,
      Int.toNat_of_nonneg (by omega), neg_neg]

/-- Product of two Pell units in `ℤ[√D]`. -/
private theorem pellZPow_mul_nat {D U V : ℤ} (hU : U ^ 2 - D * V ^ 2 = 1) (k : ℤ) (e : ℕ) :
    let p1 := pellPow D U V e
    let p2 := pellZPow D U V k
    let p3 := pellZPow D U V (k + (e : ℤ))
    p1.1 * p2.1 + D * p1.2 * p2.2 = p3.1 ∧ p1.1 * p2.2 + p1.2 * p2.1 = p3.2 := by
  -- Prove by induction on `e : ℕ`, using step `e + 1`
  induction e generalizing k with
  | zero =>
    simp [pellPow]
  | succ e ih =>

    have hstep : ∀ m : ℤ,
        U * (pellZPow D U V m).1 + D * V * (pellZPow D U V m).2 = (pellZPow D U V (m + 1)).1 ∧
        U * (pellZPow D U V m).2 + V * (pellZPow D U V m).1 = (pellZPow D U V (m + 1)).2 := by
      intro m
      unfold pellZPow
      by_cases hm : 0 ≤ m
      · have hm1 : 0 ≤ m + 1 := by omega
        rw [ite_eq_left hm, ite_eq_left hm1, show (m + 1).toNat = m.toNat + 1 by omega]
        simp only [pellPow]; exact ⟨by ring, by ring⟩
      · by_cases hm1 : 0 ≤ m + 1
        · have hm_eq : m = -1 := by omega
          subst hm_eq
          simp only [show ¬ (0 : ℤ) ≤ -1 by omega, ↓reduceIte, show (-1 + 1 : ℤ) = 0 by omega,
            le_refl, Int.toNat_zero, show (-(-1 : ℤ)).toNat = 1 by decide, pellPow]
          exact ⟨by linear_combination hU, by ring⟩
        · rw [ite_eq_right hm, ite_eq_right hm1, show (-m).toNat = (-(m + 1)).toNat + 1 by omega]
          simp only [pellPow]
          exact ⟨by linear_combination (pellPow D U (-V) (-(m + 1)).toNat).1 * hU,
                 by linear_combination (pellPow D U (-V) (-(m + 1)).toNat).2 * hU⟩
    have ⟨ih1, ih2⟩ := ih (k + 1)
    have ⟨s1, s2⟩ := hstep k
    simp only [pellPow, Nat.cast_succ]
    rw [show k + ((e : ℤ) + 1) = (k + 1) + (e : ℤ) by ring]
    constructor
    · linear_combination (pellPow D U V e).1 * s1 + D * (pellPow D U V e).2 * s2 + ih1
    · linear_combination (pellPow D U V e).1 * s2 + (pellPow D U V e).2 * s1 + ih2

/-- If `pellPow D U V ord ≡ (1, 0) (mod M)` and `ord ∣ m` (as integers), then
`pellZPow D U V m ≡ (1, 0) (mod M)`. -/
private theorem pellZPow_mod_one_of_dvd {D M U V : ℤ} {ord : ℕ}
    (hU : U ^ 2 - D * V ^ 2 = 1)
    (h1 : M ∣ ((pellPow D U V ord).1 - 1)) (h2 : M ∣ (pellPow D U V ord).2)
    (m : ℤ) (hdvd : (ord : ℤ) ∣ m) :
    M ∣ ((pellZPow D U V m).1 - 1) ∧ M ∣ (pellZPow D U V m).2 := by
  have hpow_nat : ∀ t : ℕ, M ∣ ((pellPow D U V (ord * t)).1 - 1) ∧ M ∣ (pellPow D U V (ord * t)).2 := by
    intro t
    induction t with
    | zero => simp [pellPow]
    | succ t ih =>
      rw [Nat.mul_succ, pellPow_add]
      obtain ⟨a1, ha1⟩ := ih.1; obtain ⟨a2, ha2⟩ := ih.2
      obtain ⟨b1, hb1⟩ := h1; obtain ⟨b2, hb2⟩ := h2
      refine ⟨⟨(pellPow D U V (ord * t)).1 * b1 + a1 + D * (pellPow D U V (ord * t)).2 * b2, ?_⟩,
              ⟨(pellPow D U V (ord * t)).1 * b2 + a2 * (pellPow D U V ord).1, ?_⟩⟩
      · linear_combination (pellPow D U V (ord * t)).1 * hb1 + ha1 + D * (pellPow D U V (ord * t)).2 * hb2
      · linear_combination (pellPow D U V (ord * t)).1 * hb2 + (pellPow D U V ord).1 * ha2
  obtain ⟨q, rfl⟩ := hdvd
  unfold pellZPow
  by_cases hq : 0 ≤ (ord : ℤ) * q
  · rw [ite_eq_left hq]
    have hq_nn : 0 ≤ q ∨ ord = 0 := by
      rcases eq_or_ne ord 0 with rfl | hne
      · right; rfl
      · left; exact nonneg_of_mul_nonneg_right hq (by omega)
    rcases hq_nn with hq0 | rfl
    · have hto : ((ord : ℤ) * q).toNat = ord * q.toNat := by
        zify; rw [Int.toNat_of_nonneg hq, Int.toNat_of_nonneg hq0]
      rw [hto]
      exact hpow_nat q.toNat
    · simp [pellPow]
  · rw [ite_eq_right hq]
    have hord_pos : 0 < ord := by
      rcases Nat.eq_zero_or_pos ord with rfl | hp
      · simp at hq
      · exact hp
    have hq_neg : q < 0 := by nlinarith
    have hto : (-((ord : ℤ) * q)).toNat = ord * (-q).toNat := by
      zify; rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; ring
    rw [hto]
    -- Note `pellPow D U (-V) n = ((pellPow D U V n).1, -(pellPow D U V n).2)`
    have hneg_pow : ∀ n : ℕ, (pellPow D U (-V) n).1 = (pellPow D U V n).1 ∧
        (pellPow D U (-V) n).2 = -(pellPow D U V n).2 := by
      intro n; induction n with
      | zero => simp [pellPow]
      | succ n ih =>
        simp only [pellPow, ih.1, ih.2]; constructor <;> ring
    have ⟨hn1, hn2⟩ := hneg_pow (ord * (-q).toNat)
    have ⟨hm1, hm2⟩ := hpow_nat (-q).toNat
    rw [hn1, hn2]
    exact ⟨hm1, dvd_neg.mpr hm2⟩

/-- Congruence modulo `M` on `(u, v, r, s)` is preserved by `FormRep.applySteps`. -/
private theorem FormRep.applySteps_congr_mod {D M : ℤ} {R1 R2 : FormRep D}
    (hu : M ∣ (R1.u - R2.u)) (hv : M ∣ (R1.v - R2.v))
    (hr : M ∣ (R1.r - R2.r)) (hs : M ∣ (R1.s - R2.s))
    (ts : List SL2Step) :
    M ∣ ((R1.applySteps ts).u - (R2.applySteps ts).u) ∧
    M ∣ ((R1.applySteps ts).v - (R2.applySteps ts).v) ∧
    M ∣ ((R1.applySteps ts).r - (R2.applySteps ts).r) ∧
    M ∣ ((R1.applySteps ts).s - (R2.applySteps ts).s) := by
  induction ts generalizing R1 R2 with
  | nil => exact ⟨hu, hv, hr, hs⟩
  | cons T ts ih =>
    apply ih
    · unfold FormRep.applyStep FormRep.act; dsimp only
      have heq : (R1.u * T.t11 + R1.r * T.t21) - (R2.u * T.t11 + R2.r * T.t21) =
          T.t11 * (R1.u - R2.u) + T.t21 * (R1.r - R2.r) := by ring
      rw [heq]; exact dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hr _)
    · unfold FormRep.applyStep FormRep.act; dsimp only
      have heq : (R1.v * T.t11 + R1.s * T.t21) - (R2.v * T.t11 + R2.s * T.t21) =
          T.t11 * (R1.v - R2.v) + T.t21 * (R1.s - R2.s) := by ring
      rw [heq]; exact dvd_add (dvd_mul_of_dvd_right hv _) (dvd_mul_of_dvd_right hs _)
    · unfold FormRep.applyStep FormRep.act; dsimp only
      have heq : (R1.u * T.t12 + R1.r * T.t22) - (R2.u * T.t12 + R2.r * T.t22) =
          T.t12 * (R1.u - R2.u) + T.t22 * (R1.r - R2.r) := by ring
      rw [heq]; exact dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hr _)
    · unfold FormRep.applyStep FormRep.act; dsimp only
      have heq : (R1.v * T.t12 + R1.s * T.t22) - (R2.v * T.t12 + R2.s * T.t22) =
          T.t12 * (R1.v - R2.v) + T.t22 * (R1.s - R2.s) := by ring
      rw [heq]; exact dvd_add (dvd_mul_of_dvd_right hv _) (dvd_mul_of_dvd_right hs _)

/-! ### 4. Archimedean Unit-Scaling and `rhoIter` Upper Bound -/

private theorem real_exists_pow_gt {eps X : ℝ} (heps : 1 < eps) : ∃ n : ℕ, X < eps ^ n := by
  have hbernoulli : ∀ n : ℕ, 1 + (n : ℝ) * (eps - 1) ≤ eps ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      have h1 : 0 < eps - 1 := by linarith
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hdiff : (1 + (n : ℝ) * (eps - 1)) * eps - (1 + ((n : ℝ) + 1) * (eps - 1)) = (n : ℝ) * (eps - 1) ^ 2 := by ring
      have hsq : 0 ≤ (n : ℝ) * (eps - 1) ^ 2 := by positivity
      calc 1 + ((n : ℝ) + 1) * (eps - 1) ≤ (1 + (n : ℝ) * (eps - 1)) * eps := by linarith
        _ ≤ eps ^ n * eps := mul_le_mul_of_nonneg_right ih (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt ((X - 1) / (eps - 1))
  refine ⟨n, ?_⟩
  have h1 : X - 1 < (n : ℝ) * (eps - 1) := (div_lt_iff₀ (by linarith : 0 < eps - 1)).mp hn
  linarith [h1, hbernoulli n]

/-- For any `eps > 1` and `V > 0`, there exists `k : ℤ` with `1 ≤ V * eps ^ k < eps`. -/
private theorem exists_zpow_between {eps V : ℝ} (heps : 1 < eps) (hV : 0 < V) :
    ∃ k : ℤ, 1 ≤ V * eps ^ k ∧ V * eps ^ k < eps := by
  have heps_pos : 0 < eps := by linarith
  by_cases hV1 : 1 ≤ V
  · -- Find smallest `n : ℕ` with `V < eps ^ (n + 1)`; take `k = -(n : ℤ)`
    have hex : ∃ n : ℕ, V < eps ^ (n + 1) := by
      obtain ⟨n, hn⟩ := real_exists_pow_gt (X := V) heps
      exact ⟨n, lt_of_lt_of_le hn (by rw [pow_succ]; nlinarith [pow_pos heps_pos n])⟩
    classical
    let n := Nat.find hex
    have hhi : V < eps ^ (n + 1) := Nat.find_spec hex
    have hlo : eps ^ n ≤ V := by
      cases hn : n with
      | zero => simpa using hV1
      | succ m =>
        have hm : m < Nat.find hex := by change m < n; omega
        have hnot := Nat.find_min hex hm
        push Not at hnot; exact hnot
    refine ⟨-(n : ℤ), ?_, ?_⟩
    · rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv]
      exact (one_le_div (pow_pos heps_pos n)).mpr hlo
    · rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv]
      rw [div_lt_iff₀ (pow_pos heps_pos n)]
      rwa [← pow_succ']
  · push Not at hV1
    -- `0 < V < 1`: find smallest `n : ℕ` with `1 ≤ V * eps ^ n`
    have hex : ∃ n : ℕ, 1 ≤ V * eps ^ n := by
      obtain ⟨n, hn⟩ := real_exists_pow_gt (X := 1 / V) heps
      refine ⟨n, ?_⟩
      have := (div_lt_iff₀ hV).mp hn
      linarith
    classical
    let n := Nat.find hex
    have hlo : 1 ≤ V * eps ^ n := Nat.find_spec hex
    have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      rw [hn0, pow_zero, mul_one] at hlo
      linarith
    have hprev : V * eps ^ (n - 1) < 1 := by
      have hnot := Nat.find_min hex (by omega : n - 1 < n)
      push Not at hnot; exact hnot
    refine ⟨(n : ℤ), ?_, ?_⟩
    · rwa [zpow_natCast]
    · rw [zpow_natCast]
      have hpow : eps ^ n = eps ^ (n - 1) * eps := by
        rw [← pow_succ, show n - 1 + 1 = n by omega]
      rw [hpow, ← mul_assoc]
      nlinarith

/-- Upper bound on `|quadVal|` after `n` steps of `rho` from `initFormRep D`:
`|quadVal(R_n)| ≤ (3 * D) ^ n`. -/
private theorem initFormRep_rhoIter_abs_quadVal_le {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D) (n : ℕ) :
    |quadVal D ((initFormRep D).rhoIter n).u ((initFormRep D).rhoIter n).v| ≤ (3 * (D : ℝ)) ^ n := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hsqD_le : Real.sqrt (D : ℝ) ≤ (D : ℝ) := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ D by omega)
    calc Real.sqrt (D : ℝ) ≤ Real.sqrt ((D : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (D : ℝ) := Real.sqrt_sq (le_of_lt hD_pos)
  have h1 := (initFormRep D).rhoIter_abs_quadVal_le hD hns (initReducedForm_isReduced hD) n
  rw [initFormRep_abs_quadVal, mul_one] at h1
  exact le_trans h1 (pow_le_pow_left₀ (by positivity) (by linarith) n)

/-- `(3 * D) ^ (8 * D) ≤ 2 ^ (2 ^ (2 * Nat.log 2 D.toNat + 10))` for `D > 0`. -/
private theorem three_D_pow_eight_D_le {D : ℤ} (hD : 0 < D) :
    (3 * (D : ℝ)) ^ (8 * D.toNat) ≤ (2 : ℝ) ^ (2 ^ (2 * Nat.log 2 D.toNat + 10)) := by
  set k := Nat.log 2 D.toNat
  have hD_lt : D.toNat < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) D.toNat
  have hD_toNat : (D.toNat : ℝ) = (D : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (le_of_lt hD)
  have h3D_le : 3 * (D : ℝ) ≤ (2 : ℝ) ^ (k + 3) := by
    have h1 : 3 * D.toNat ≤ 2 ^ (k + 3) := by
      have : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by ring
      omega
    rw [← hD_toNat]; exact_mod_cast h1
  have h8D_le : 8 * D.toNat ≤ 2 ^ (k + 4) := by
    have : 2 ^ (k + 4) = 8 * 2 ^ (k + 1) := by ring
    omega
  have hexp_le : (k + 3) * (8 * D.toNat) ≤ 2 ^ (2 * k + 10) := by
    have hk_le : k + 3 ≤ 2 ^ (k + 3) := by
      have : ∀ m : ℕ, m ≤ 2 ^ m := fun m => Nat.le_of_lt Nat.lt_two_pow_self
      exact this (k + 3)
    calc (k + 3) * (8 * D.toNat)
        ≤ 2 ^ (k + 3) * 2 ^ (k + 4) := Nat.mul_le_mul hk_le h8D_le
      _ = 2 ^ (2 * k + 7) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (2 * k + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc (3 * (D : ℝ)) ^ (8 * D.toNat)
      ≤ ((2 : ℝ) ^ (k + 3)) ^ (8 * D.toNat) := pow_le_pow_left₀ (by positivity) h3D_le _
    _ = (2 : ℝ) ^ ((k + 3) * (8 * D.toNat)) := by rw [← pow_mul]
    _ ≤ (2 : ℝ) ^ (2 ^ (2 * k + 10)) := pow_le_pow_right₀ (by norm_num) hexp_le

/-! ### 5. Certificate construction for `M > 1` and `M ≥ 1` -/

/-- Helper: build `LagariasDagData` from a `DagPrefix` whose last node certifies `(D, M, a, b, lam)`. -/
def DagPrefix.toLagariasDagData {D M a b lam : ℤ} (P : DagPrefix D M)
    (g0 qa qb : ℤ)
    (hfin_lam : g0 * g0 * (P.reps[P.lastIdx]'P.lastIdx_lt).f.a = lam)
    (hfin_a : M * qa = g0 * ((P.reps[P.lastIdx]'P.lastIdx_lt).toResState M).uBar - a)
    (hfin_b : M * qb = g0 * ((P.reps[P.lastIdx]'P.lastIdx_lt).toResState M).vBar - b) :
    LagariasDagData D M a b lam where
  dagLen := P.reps.length - 1
  nodes := P.reps.map (FormRep.toResState M)
  steps := P.steps
  g0 := g0
  qa := qa
  qb := qb
  hnodes_len := by simp; have := P.hne; omega
  hsteps_len := by rw [P.hlen]; have := P.hne; omega
  hsteps_valid := by
    intro i hi
    have hi' : i < P.reps.length := by have := P.hne; omega
    have hget : (P.reps.map (FormRep.toResState M))[i]'(by simp; exact hi') =
        (P.reps[i]'hi').toResState M := List.getElem_map ..
    rw [hget]
    exact P.hvalid i hi'
  hfin_lam := by
    have hget : (P.reps.map (FormRep.toResState M))[P.reps.length - 1]'(by simp; exact P.hne) =
        (P.reps[P.lastIdx]'P.lastIdx_lt).toResState M := List.getElem_map ..
    rw [hget]; exact hfin_lam
  hfin_a := by
    have hget : (P.reps.map (FormRep.toResState M))[P.reps.length - 1]'(by simp; exact P.hne) =
        (P.reps[P.lastIdx]'P.lastIdx_lt).toResState M := List.getElem_map ..
    rw [hget]; exact hfin_a
  hfin_b := by
    have hget : (P.reps.map (FormRep.toResState M))[P.reps.length - 1]'(by simp; exact P.hne) =
        (P.reps[P.lastIdx]'P.lastIdx_lt).toResState M := List.getElem_map ..
    rw [hget]; exact hfin_b

/-- Bound `LagariasDagData.maxWidth` from `DagPrefix.maxAbs` and `g0, qa, qb`. -/
theorem DagPrefix.toLagariasDagData_maxWidth_le {D M a b lam : ℤ} (P : DagPrefix D M)
    (g0 qa qb : ℤ)
    (hlam : g0 * g0 * (P.reps[P.lastIdx]'P.lastIdx_lt).f.a = lam)
    (hfa : M * qa = g0 * ((P.reps[P.lastIdx]'P.lastIdx_lt).toResState M).uBar - a)
    (hfb : M * qb = g0 * ((P.reps[P.lastIdx]'P.lastIdx_lt).toResState M).vBar - b)
    (B : ℤ) (hB : 0 ≤ B)
    (hP : P.maxAbs ≤ B) (hg0 : |g0| ≤ B) (hqa : |qa| ≤ B) (hqb : |qb| ≤ B) :
    (P.toLagariasDagData g0 qa qb hlam hfa hfb).maxWidth ≤ B.natAbs.size + 2 := by
  have hword_size : ∀ w : ℤ, |w| ≤ B → w.natAbs.size ≤ B.natAbs.size := by
    intro w hw
    have hle : w.natAbs ≤ B.natAbs := by
      have h1 : (w.natAbs : ℤ) = |w| := Int.natCast_natAbs w
      have h2 : (B.natAbs : ℤ) = |B| := Int.natCast_natAbs B
      rw [abs_of_nonneg hB] at h2; omega
    exact Nat.size_le_size hle
  have hfold_le : ∀ (l : List ℕ) (m : ℕ), (∀ x ∈ l, x ≤ m) → 1 ≤ m → l.foldr max 1 ≤ m := by
    intro l m hl hm
    induction l with
    | nil => exact hm
    | cons x xs ih =>
      simp only [List.foldr_cons]
      exact max_le (hl x (by simp)) (ih (fun y hy => hl y (by simp [hy])))
  have hnode_le : ∀ st ∈ P.reps.map (FormRep.toResState M), formResStateWidth st ≤ B.natAbs.size + 2 := by
    intro st hst
    rw [List.mem_iff_getElem] at hst
    obtain ⟨i, hi, rfl⟩ := hst
    have hi' : i < P.reps.length := by simpa using hi
    rw [List.getElem_map]
    unfold formResStateWidth
    refine hfold_le _ _ ?_ (by omega)
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact le_trans (hword_size w (le_trans ((P.hbound i hi').1 w hw) hP)) (by omega)
  have hstep_le : ∀ s ∈ P.steps, lagariasStepWidth s ≤ B.natAbs.size + 2 := by
    intro s hs
    rw [List.mem_iff_getElem] at hs
    obtain ⟨i, hi, rfl⟩ := hs
    have hi' : i < P.reps.length := by rw [← P.hlen]; exact hi
    unfold lagariasStepWidth
    refine hfold_le _ _ ?_ (by omega)
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact le_trans (hword_size w (le_trans ((P.hbound i hi').2 w hw) hP)) (by omega)
  unfold LagariasDagData.maxWidth DagPrefix.toLagariasDagData
  dsimp only
  refine max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ (by omega)))))
  · exact hfold_le _ _ (fun x hx => by rw [List.mem_map] at hx; obtain ⟨st, hst, rfl⟩ := hx; exact hnode_le st hst) (by omega)
  · exact hfold_le _ _ (fun x hx => by rw [List.mem_map] at hx; obtain ⟨s, hs, rfl⟩ := hx; exact hstep_le s hs) (by omega)
  · exact le_trans (hword_size g0 hg0) (by omega)
  · exact le_trans (hword_size qa hqa) (by omega)
  · exact le_trans (hword_size qb hqb) (by omega)

private theorem dagPrefix_init_maxAbs_le {D M : ℤ} (hD : 0 < D) (hM : 1 < M) :
    (DagPrefix.init hD hM).maxAbs ≤ orbitMaxAbs D M := by
  unfold DagPrefix.init orbitMaxAbs; dsimp only
  have hD1 : D + 2 ≤ (D + 2) ^ 6 := le_self_pow₀ (by omega) (by decide)
  have hM1 : M + 2 ≤ (M + 2) ^ 12 := le_self_pow₀ (by omega) (by decide)
  have h1 : (D + 2) * (M + 2) ≤ (D + 2) ^ 6 * (M + 2) ^ 12 :=
    mul_le_mul hD1 hM1 (by omega) (pow_nonneg (by omega) 6)
  have h2 : D ≤ (D + 2) * (M + 2) := by nlinarith
  have h3 : M ≤ (D + 2) * (M + 2) := by nlinarith
  have ha : 1000000 * (D + 2) ^ 6 * (M + 2) ^ 12 = 1000000 * ((D + 2) ^ 6 * (M + 2) ^ 12) := by ring
  exact max_le (by linarith) (by linarith)

private theorem orbitMaxAbs_ge_linear {D M : ℤ} (hD : 0 < D) (hM : 0 < M) :
    3 * D + M + 6 ≤ orbitMaxAbs D M ∧ 2 * D ≤ orbitMaxAbs D M ∧
    2 * (D + 2) * (M + 1) ^ 2 + 4 ≤ orbitMaxAbs D M ∧
    4 * (2 * D + 2) * (D + 2) * (M + 1) + 4 ≤ orbitMaxAbs D M := by
  unfold orbitMaxAbs
  have hD6 : (D + 2) ^ 2 ≤ (D + 2) ^ 6 := pow_le_pow_right₀ (by omega) (by decide)
  have hM12 : (M + 2) ^ 2 ≤ (M + 2) ^ 12 := pow_le_pow_right₀ (by omega) (by decide)
  have hP : (D + 2) ^ 2 * (M + 2) ^ 2 ≤ (D + 2) ^ 6 * (M + 2) ^ 12 :=
    mul_le_mul hD6 hM12 (sq_nonneg _) (pow_nonneg (by omega) 6)
  have hDM2 : (D + 2) ^ 2 * (M + 2) ^ 2 = ((D + 2) * (M + 2)) ^ 2 := by ring
  have hA : (D + 2) * (M + 2) ≤ (D + 2) ^ 2 * (M + 2) ^ 2 := by
    rw [hDM2]; exact le_self_pow₀ (by nlinarith) (by decide)
  have hB : 2 * (D + 2) * (M + 1) ^ 2 ≤ 2 * ((D + 2) ^ 2 * (M + 2) ^ 2) := by
    have h1 : (M + 1) ^ 2 ≤ (M + 2) ^ 2 := pow_le_pow_left₀ (by omega) (by omega) 2
    have h2 : D + 2 ≤ (D + 2) ^ 2 := le_self_pow₀ (by omega) (by decide)
    have h3 : (D + 2) * (M + 1) ^ 2 ≤ (D + 2) ^ 2 * (M + 2) ^ 2 :=
      mul_le_mul h2 h1 (sq_nonneg _) (sq_nonneg _)
    linarith
  have hC : 4 * (2 * D + 2) * (D + 2) * (M + 1) ≤ 8 * ((D + 2) ^ 2 * (M + 2) ^ 2) := by
    have h1 : 4 * (2 * D + 2) ≤ 8 * (D + 2) := by omega
    have h2 : 4 * (2 * D + 2) * (D + 2) ≤ 8 * (D + 2) ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1 (by omega : 0 ≤ D + 2); linarith
    have h3 : M + 1 ≤ (M + 2) ^ 2 := le_trans (by omega) (le_self_pow₀ (by omega) (by decide))
    have h4 := mul_le_mul h2 h3 (by omega) (by positivity)
    linarith
  have hpos : 0 ≤ (D + 2) ^ 6 * (M + 2) ^ 12 := mul_nonneg (pow_nonneg (by omega) 6) (pow_nonneg (by omega) 12)
  have ha : 1000000 * (D + 2) ^ 6 * (M + 2) ^ 12 = 1000000 * ((D + 2) ^ 6 * (M + 2) ^ 12) := by ring
  have hlin : 3 * D + M + 6 ≤ 4 * ((D + 2) * (M + 2)) := by nlinarith
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

set_option maxHeartbeats 800000 in
/-- Main Lagarias DAG completeness for `M > 1`: given any integer solution `(x0, y0)` to
`x0^2 - D * y0^2 = lam` with `x0 ≡ a (mod M)` and `y0 ≡ b (mod M)`, constructs a valid
`LagariasDagData D M a b lam` with polynomial length and polynomial bit-width. -/
theorem exists_lagariasDagData_of_sol_gt1 {D M a b lam x0 y0 : ℤ}
    (hD : 0 < D) (hns : ¬ IsSquare D) (hM : 1 < M) (hlam : lam ≠ 0)
    (hsol : x0 ^ 2 - D * y0 ^ 2 = lam)
    (hxa : M ∣ (x0 - a)) (hyb : M ∣ (y0 - b)) :
    ∃ dag : LagariasDagData D M a b lam,
      dag.dagLen ≤
        2 * (2 * Nat.log 2 D.toNat + 11) * orbitLevelBudget D M +
        2 * Nat.log 2 (M.toNat ^ 2) + 2 * Nat.log 2 lam.natAbs + 20 ∧
      dag.maxWidth ≤
        (max (orbitMaxAbs D M)
          (8 * (2 * |lam| + 4 * D + M + 6) ^ 3 + |lam| * M + |a| + |b| + 20)).natAbs.size + 2 := by
  have hM0 : 0 < M := by omega
  -- Step 1: Factor `g0 = gcd(x0, y0)` and build `Rsol`
  obtain ⟨g0, Rsol, hg0_pos, hg0_le, hgu, hgv, hglam, ha0_ne, ha0_le, hb0_le⟩ :=
    exists_sol_formRep hlam hsol
  -- Step 2: Fast-reduce `Rsol` via `exists_unreduce_dag`
  obtain ⟨ts, hts_len, hRred_red, hts_max⟩ := exists_unreduce_dag hD hns hM0 Rsol ha0_ne
  set Rred := Rsol.applySteps ts
  -- Step 3: Fundamental Pell unit `Ueps` from `exists_pell_period`
  obtain ⟨L, hL1, hL_le, hRL_f, hRL_gt1⟩ := exists_pell_period hD hns
  set RL := (initFormRep D).rhoIter L
  set Ueps := RL.applyStep (SL2Step.shift (-isqrtZ D))
  have hUeps_f : Ueps.f = ⟨1, 0, -D⟩ := by
    change actForm 1 (-isqrtZ D) 0 1 RL.f = ⟨1, 0, -D⟩
    rw [hRL_f]; unfold initReducedForm actForm; dsimp only
    ext <;> ring
  have hUeps_u : Ueps.u = RL.u := by unfold Ueps FormRep.applyStep FormRep.act SL2Step.shift; simp
  have hUeps_v : Ueps.v = RL.v := by unfold Ueps FormRep.applyStep FormRep.act SL2Step.shift; simp
  have hUeps_norm : Ueps.u ^ 2 - D * Ueps.v ^ 2 = 1 := by
    have := Ueps.ha; rw [hUeps_f] at this; exact this
  have hUeps_gt1 : 1 < |quadVal D Ueps.u Ueps.v| := by rw [hUeps_u, hUeps_v]; exact hRL_gt1
  -- Step 4: Scale `Rred` by `Ueps^k` so `1 ≤ |quadVal Rsmall| < |quadVal Ueps|`
  have hRred_qv_pos : 0 < |quadVal D Rred.u Rred.v| := by
    apply abs_pos.mpr
    intro h0
    have hmul : quadVal D Rred.u Rred.v * quadVal D Rred.u (-Rred.v) = (Rred.f.a : ℝ) := by
      unfold quadVal; push_cast
      have hsq : Real.sqrt (D : ℝ) * Real.sqrt (D : ℝ) = (D : ℝ) :=
        Real.mul_self_sqrt (by exact_mod_cast le_of_lt hD)
      have haR : (Rred.u : ℝ) ^ 2 - (D : ℝ) * (Rred.v : ℝ) ^ 2 = (Rred.f.a : ℝ) := by exact_mod_cast Rred.ha
      linear_combination -(Rred.v : ℝ) ^ 2 * hsq + haR
    rw [h0, zero_mul] at hmul
    have ha0 : Rred.f.a = 0 := by exact_mod_cast hmul.symm
    exact Rred.a_ne_zero hns ha0
  obtain ⟨k, hk_lo, hk_hi⟩ := exists_zpow_between hUeps_gt1 hRred_qv_pos
  set Uk := (pellZPow D Ueps.u Ueps.v k).1
  set Vk := (pellZPow D Ueps.u Ueps.v k).2
  have hUk_norm : Uk ^ 2 - D * Vk ^ 2 = 1 := pellZPow_norm hUeps_norm k
  set Rsmall := Rred.mulUnit Uk Vk hUk_norm
  have hRsmall_red : IsReduced D Rsmall.f := hRred_red
  have hRsmall_qv : |quadVal D Rsmall.u Rsmall.v| =
      |quadVal D Rred.u Rred.v| * |quadVal D Ueps.u Ueps.v| ^ k := by
    rw [FormRep.mulUnit_quadVal hD Rred Uk Vk hUk_norm, abs_mul,
      pellZPow_quadVal hD hUeps_norm k, abs_zpow, mul_comm]
  have hRsmall_ge1 : 1 ≤ |quadVal D Rsmall.u Rsmall.v| := by rw [hRsmall_qv]; exact hk_lo
  have hRsmall_lt : |quadVal D Rsmall.u Rsmall.v| < |quadVal D RL.u RL.v| := by
    rw [hRsmall_qv, ← hUeps_u, ← hUeps_v]; exact hk_hi
  -- Step 5: Locate `Rsmall` on the orbit of `initFormRep D` (up to sign)
  obtain ⟨n, hn_eq⟩ := exists_rhoIter_of_isReduced hD hns Rsmall hRsmall_red hRsmall_ge1
  set tL : ℕ := 2 * Nat.log 2 D.toNat + 10
  have hRL_qv_le : |quadVal D RL.u RL.v| ≤ (2 : ℝ) ^ (2 ^ tL) := by
    have h1 := initFormRep_rhoIter_abs_quadVal_le hD hns L
    have hD1' : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hD
    have h2 : (3 * (D : ℝ)) ^ L ≤ (3 * (D : ℝ)) ^ (8 * D.toNat) :=
      pow_le_pow_right₀ (by linarith) hL_le
    exact le_trans h1 (le_trans h2 (three_D_pow_eight_D_le hD))
  have hRn_qv_le : |quadVal D ((initFormRep D).rhoIter n).u ((initFormRep D).rhoIter n).v| ≤ (2 : ℝ) ^ (2 ^ tL) := by
    have hEq : |quadVal D ((initFormRep D).rhoIter n).u ((initFormRep D).rhoIter n).v| =
        |quadVal D Rsmall.u Rsmall.v| := by
      rcases hn_eq with h1 | h2
      · rw [h1]
      · rw [h2, FormRep.neg_rhoIter, FormRep.neg, FormRep.applyStep_neg_quadVal, abs_neg]
    linarith
  -- Step 6: Modular period `ord` of `Ueps` mod `M`
  obtain ⟨ord, hord1, hord_le, hord_u, hord_v⟩ := exists_pell_mod_period hM0 hUeps_norm
  set e : ℕ := ((-k) % (ord : ℤ)).toNat
  have he_le : e ≤ M.toNat ^ 2 := by
    have hlt := Int.emod_lt_of_pos (-k) (by omega : (0 : ℤ) < (ord : ℤ))
    have hnn := Int.emod_nonneg (-k) (by omega : (ord : ℤ) ≠ 0)
    omega
  have hord_dvd_ke : (ord : ℤ) ∣ (k + (e : ℤ)) := by
    have hnn := Int.emod_nonneg (-k) (by omega : (ord : ℤ) ≠ 0)
    have he_eq : (e : ℤ) = (-k) % (ord : ℤ) := Int.toNat_of_nonneg hnn
    rw [he_eq]
    have hdiv := Int.mul_ediv_add_emod (-k) (ord : ℤ)
    refine ⟨-((-k) / (ord : ℤ)), ?_⟩
    linarith
  -- Construct the certificate graph.
  set Bmax : ℤ := max (orbitMaxAbs D M)
    (8 * (2 * |lam| + 4 * D + M + 6) ^ 3 + |lam| * M + |a| + |b| + 20)
  have hBmax_orb : orbitMaxAbs D M ≤ Bmax := le_max_left _ _
  have hP0_max : (DagPrefix.init hD hM).maxAbs ≤ orbitMaxAbs D M := dagPrefix_init_maxAbs_le hD hM
  -- Node 0 = `principFormRep D`, Node 1 = `initFormRep D`
  set P0 := DagPrefix.init hD hM
  have hP0_len : P0.reps.length = 1 := rfl
  set P1 := P0.pushUnim hM0 0 (by simp [P0, DagPrefix.init]) (SL2Step.shift (isqrtZ D))
  have hP1_len : P1.reps.length = 2 := by rw [P0.pushUnim_length]; rfl
  have hP1_0 : P1.reps[0]'(by omega) = principFormRep D := List.getElem_append_left (by simp [P0, DagPrefix.init])
  have hP0_shift_eq : (P0.reps[0]'(by simp [P0, DagPrefix.init])).applyStep (SL2Step.shift (isqrtZ D)) = initFormRep D := by
    change (principFormRep D).applyStep (SL2Step.shift (isqrtZ D)) = initFormRep D
    unfold principFormRep initFormRep initReducedForm FormRep.applyStep FormRep.act SL2Step.shift actForm
    congr 1 <;> (try ext) <;> dsimp only <;> ring
  have hP1_1 : P1.reps[1]'(by omega) = initFormRep D := by
    have hlast : P1.reps[P1.lastIdx]'P1.lastIdx_lt = initFormRep D := by
      rw [P0.pushUnim_last, hP0_shift_eq]
    have hidx : P1.lastIdx = 1 := by unfold DagPrefix.lastIdx; omega
    simpa only [hidx] using hlast
  have hs_le_D : isqrtZ D ≤ D := by have := isqrtZ_sq_lt hD hns; nlinarith
  have hs_nn : 0 ≤ isqrtZ D := by have := isqrtZ_pos hD; omega
  have ⟨horb_lin, horb_2D, horb_pow, horb_comp⟩ := orbitMaxAbs_ge_linear hD hM0
  have hP1_max : P1.maxAbs ≤ orbitMaxAbs D M := by
    have hpu := P0.pushUnim_maxAbs_le hM0 0 (by simp [P0, DagPrefix.init]) (SL2Step.shift (isqrtZ D))
    rw [hP0_shift_eq] at hpu
    have hshift_bd : (SL2Step.shift (isqrtZ D)).maxAbs ≤ D + 1 := by
      unfold SL2Step.shift SL2Step.maxAbs; simp [abs_of_nonneg hs_nn]; omega
    have hinit_c : |(initFormRep D).f.c| ≤ D := by
      unfold initFormRep initReducedForm; dsimp only
      have h1 := isqrtZ_sq_lt hD hns
      rw [abs_of_neg (by omega)]; nlinarith
    refine le_trans hpu (max_le hP0_max ?_)
    have ha1 : |(initFormRep D).f.a| = 1 := by unfold initFormRep initReducedForm; simp
    have hb1 : |(initFormRep D).f.beta| = isqrtZ D := by unfold initFormRep initReducedForm; simp [abs_of_nonneg hs_nn]
    exact max_le (max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))) (by linarith)
  -- Build `RL` via `exists_buildOrbitNode`
  obtain ⟨P2, idxRL, hidxRL, hge2, hlen2, hmax2, hrepRL, hpres2⟩ :=
    exists_buildOrbitNode hD hns hM0 P1 1 (by omega) hP1_1 tL L hRL_qv_le
  have hP2_max : P2.maxAbs ≤ orbitMaxAbs D M := le_trans hmax2 (max_le hP1_max (le_refl _))
  -- Shift `RL` by `-isqrtZ D` to get `Ueps`
  set P3 := P2.pushUnim hM0 idxRL hidxRL (SL2Step.shift (-isqrtZ D))
  have hlen3 : P3.reps.length = P2.reps.length + 1 := P2.pushUnim_length ..
  set idxU := P3.lastIdx
  have hidxU : idxU < P3.reps.length := P3.lastIdx_lt
  have hrepU : P3.reps[idxU]'hidxU = Ueps := by rw [P2.pushUnim_last, hrepRL]
  have hP3_0 : P3.reps[0]'(by omega) = principFormRep D := by
    have h1 : P3.reps[0]'(by omega) = P2.reps[0]'(by omega) := List.getElem_append_left (by omega)
    rw [h1, hpres2 0 (by omega), hP1_0]
  have hP3_1 : P3.reps[1]'(by omega) = initFormRep D := by
    have h1 : P3.reps[1]'(by omega) = P2.reps[1]'(by omega) := List.getElem_append_left (by omega)
    rw [h1, hpres2 1 (by omega), hP1_1]
  have hP3_max : P3.maxAbs ≤ orbitMaxAbs D M := by
    have hpu := P2.pushUnim_maxAbs_le hM0 idxRL hidxRL (SL2Step.shift (-isqrtZ D))
    rw [hrepRL] at hpu
    have hsh : (SL2Step.shift (-isqrtZ D)).maxAbs ≤ D + 1 := by
      unfold SL2Step.shift SL2Step.maxAbs; simp [abs_of_nonneg hs_nn]; omega
    refine le_trans hpu (max_le hP2_max ?_)
    change max (max (max |Ueps.f.a| |Ueps.f.beta|) (max |Ueps.f.c| M)) (3 * (SL2Step.shift (-isqrtZ D)).maxAbs + 2) ≤ orbitMaxAbs D M
    rw [hUeps_f]; simp only [abs_one, abs_zero, abs_neg, abs_of_pos hD]
    exact max_le (max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))) (by linarith)
  -- Build `Upow = Ueps^e` via `exists_buildPrincipPow`
  obtain ⟨P4, idxUpow, hidxUpow, hge4, hlen4, hmax4, hUpow_f, hUpow_u, hUpow_v, hpres4⟩ :=
    exists_buildPrincipPow hD hM0 P3 0 idxU (by omega) hidxU
      (by rw [hP3_0]; rfl) (by rw [hP3_0]; rfl) (by rw [hP3_0]; rfl)
      (by rw [hrepU]; exact hUeps_f) e
  have hP4_max : P4.maxAbs ≤ orbitMaxAbs D M := le_trans hmax4 (max_le hP3_max horb_pow)
  have hP4_1 : P4.reps[1]'(by omega) = initFormRep D := by rw [hpres4 1 (by omega), hP3_1]
  -- Build `(initFormRep D).rhoIter n` via `exists_buildOrbitNode`
  obtain ⟨P5, idxRn, hidxRn, hge5, hlen5, hmax5, hrepRn, hpres5⟩ :=
    exists_buildOrbitNode hD hns hM0 P4 1 (by omega) hP4_1 tL n hRn_qv_le
  have hP5_max : P5.maxAbs ≤ orbitMaxAbs D M := le_trans hmax5 (max_le hP4_max (le_refl _))
  -- Normalize sign to obtain `Rsmall`
  obtain ⟨P6, idxSm, hidxSm, hge6, hlen6, hmax6, hrepSm, hpres6⟩ :
      ∃ (P6 : DagPrefix D M) (idxSm : ℕ) (hidxSm : idxSm < P6.reps.length)
        (_ : P5.reps.length ≤ P6.reps.length),
        P6.reps.length ≤ P5.reps.length + 1 ∧
        P6.maxAbs ≤ orbitMaxAbs D M ∧
        P6.reps[idxSm]'hidxSm = Rsmall ∧
        (∀ j (hj : j < P5.reps.length), P6.reps[j]'(by omega) = P5.reps[j]'hj) := by
    rcases hn_eq with h1 | h2
    · exact ⟨P5, idxRn, hidxRn, le_refl _, by omega, hP5_max, by rw [hrepRn, ← h1], fun _ _ => rfl⟩
    · set P6 := P5.pushUnim hM0 idxRn hidxRn SL2Step.negStep
      have hlen6 : P6.reps.length = P5.reps.length + 1 := P5.pushUnim_length ..
      have hlast6 : P6.reps[P6.lastIdx]'P6.lastIdx_lt = (P5.reps[idxRn]'hidxRn).applyStep SL2Step.negStep :=
        P5.pushUnim_last ..
      have hrRn : IsReduced D (P5.reps[idxRn]'hidxRn).f := by
        rw [hrepRn]; exact FormRep.rhoIter_isReduced hD hns (initFormRep D) (initReducedForm_isReduced hD) n
      have hmax6 : P6.maxAbs ≤ orbitMaxAbs D M := by
        have hpu := P5.pushUnim_maxAbs_le hM0 idxRn hidxRn SL2Step.negStep
        have hfneg : ((P5.reps[idxRn]'hidxRn).applyStep SL2Step.negStep).f = (P5.reps[idxRn]'hidxRn).f := by
          unfold FormRep.applyStep FormRep.act SL2Step.negStep actForm; ext <;> dsimp only <;> ring
        rw [hfneg] at hpu
        have ha : |(P5.reps[idxRn]'hidxRn).f.a| ≤ 2 * D := by have := hrRn.2.2.2.2; have := hrRn.2.2.1; omega
        have hb : |(P5.reps[idxRn]'hidxRn).f.beta| ≤ 2 * D := by have := hrRn.2.1; have := hrRn.2.2.1; rw [abs_of_pos (by omega)]; omega
        have hc : |(P5.reps[idxRn]'hidxRn).f.c| ≤ 2 * D := by have := isReduced_abs_c_bounds hD hns hrRn; have := hrRn.2.2.1; omega
        have hneg_bd : SL2Step.negStep.maxAbs = 1 := by unfold SL2Step.negStep SL2Step.maxAbs; decide
        rw [hneg_bd] at hpu
        exact le_trans hpu (max_le hP5_max (max_le (max_le (max_le (le_trans ha horb_2D) (le_trans hb horb_2D)) (max_le (le_trans hc horb_2D) (by omega))) (by omega)))
      have hrep6 : (P5.reps[idxRn]'hidxRn).applyStep SL2Step.negStep = Rsmall := by
        rw [hrepRn, h2, FormRep.neg_rhoIter]; rfl
      exact ⟨P6, P6.lastIdx, P6.lastIdx_lt, by omega, by omega, hmax6,
        by rw [hlast6, hrep6], fun j hj => List.getElem_append_left hj⟩
  -- Compose `Upow` (at `idxUpow`) with `Rsmall` (at `idxSm`) via `principComposeWitness`
  have hidxUpow6 : idxUpow < P6.reps.length := by omega
  have hUpow6 : P6.reps[idxUpow]'hidxUpow6 = P4.reps[idxUpow]'hidxUpow := by
    rw [hpres6 idxUpow (by omega), hpres5 idxUpow hidxUpow]
  have hUpow6_f : (P6.reps[idxUpow]'hidxUpow6).f = ⟨1, 0, -D⟩ := by rw [hUpow6, hUpow_f]
  have hUpow6_a : (P6.reps[idxUpow]'hidxUpow6).f.a = 1 := by rw [hUpow6_f]
  set W := principComposeWitness (P6.reps[idxUpow]'hidxUpow6) (P6.reps[idxSm]'hidxSm) hUpow6_a
  set Rcomp := FormRep.compose W
  have hRcomp_a_ne : Rcomp.f.a ≠ 0 := Rcomp.a_ne_zero hns
  have hginv : M * (0 : ℤ) = W.g * 1 - 1 := by dsimp only [W, principComposeWitness]; ring
  set P7 := P6.pushCompose hM0 idxUpow idxSm hidxUpow6 hidxSm W 1 0 hginv hRcomp_a_ne
  have hlen7 : P7.reps.length = P6.reps.length + 1 := P6.pushCompose_length ..
  have hlast7 : P7.reps[P7.lastIdx]'P7.lastIdx_lt = Rcomp := P6.pushCompose_last ..
  -- Compare the composed representation with the reduced form and the unit action.
  have hRcomp_f : Rcomp.f = Rred.f := by
    have h1 := FormRep.compose_princip_f (P6.reps[idxUpow]'hidxUpow6) (P6.reps[idxSm]'hidxSm)
      hUpow6_a (by rw [hUpow6_f])
    change (FormRep.compose W).f = Rred.f
    rw [h1, hrepSm]; rfl
  have hP7_max : P7.maxAbs ≤ orbitMaxAbs D M := by
    have hRcomp_red : IsReduced D Rcomp.f := by rw [hRcomp_f]; exact hRred_red
    have hRa : |Rcomp.f.a| ≤ 2 * D := by have := hRcomp_red.2.2.2.2; have := hRcomp_red.2.2.1; omega
    have hRb : |Rcomp.f.beta| ≤ 2 * D := by
      have := hRcomp_red.2.1; have := hRcomp_red.2.2.1; rw [abs_of_pos (by omega)]; omega
    have hRc : |Rcomp.f.c| ≤ 2 * D := by
      have := isReduced_abs_c_bounds hD hns hRcomp_red; have := hRcomp_red.2.2.1; omega
    set K : ℤ := 2 * D + 2
    have hSm_a : |(P6.reps[idxSm]'hidxSm).f.a| ≤ 2 * D := by rw [hrepSm]; have := hRsmall_red.2.2.2.2; have := hRsmall_red.2.2.1; omega
    have hSm_b : |(P6.reps[idxSm]'hidxSm).f.beta| ≤ 2 * D := by
      rw [hrepSm]; have := hRsmall_red.2.1; have := hRsmall_red.2.2.1; rw [abs_of_pos (by omega)]; omega
    have hpc := P6.pushCompose_maxAbs_le hD hM0 idxUpow idxSm hidxUpow6 hidxSm W 1 0 hginv hRcomp_a_ne
      (2 * D) K (by omega) (by dsimp only [K]; omega) hRa hRb hRc
      (by simp only [W, principComposeWitness, K, abs_one]; omega)
      (by simp only [K, abs_one]; omega)
      (by simp only [K, abs_zero]; omega)
      (by simp only [W, principComposeWitness, K, abs_one]; omega)
      (by simp only [W, principComposeWitness, K, abs_zero]; omega)
      (by simp only [W, principComposeWitness, K, abs_zero]; omega)
      (by simp only [W, principComposeWitness, K, abs_one]; omega)
      (by simp only [W, principComposeWitness, K]; omega)
      (by simp only [W, principComposeWitness, K]; rw [hUpow6_f]; dsimp only; rw [zero_add]; omega)
    exact le_trans hpc (max_le hmax6 (max_le horb_2D horb_comp))
  -- Check `Rcomp ≡ Rred (mod M)` on `(u, v, r, s)`
  have hUpow6_uv : (P6.reps[idxUpow]'hidxUpow6).u = (pellPow D Ueps.u Ueps.v e).1 ∧
      (P6.reps[idxUpow]'hidxUpow6).v = (pellPow D Ueps.u Ueps.v e).2 := by
    rw [hUpow6, hUpow_u, hUpow_v, hrepU]; exact ⟨rfl, rfl⟩
  have hRcomp_mod : M ∣ (Rcomp.u - Rred.u) ∧ M ∣ (Rcomp.v - Rred.v) ∧
      M ∣ (Rcomp.r - Rred.r) ∧ M ∣ (Rcomp.s - Rred.s) := by
    have ⟨hp1, hp2⟩ := pellZPow_mul_nat hUeps_norm k e
    have ⟨hm1, hm2⟩ := pellZPow_mod_one_of_dvd hUeps_norm hord_u hord_v (k + (e : ℤ)) hord_dvd_ke
    set Utot := (pellZPow D Ueps.u Ueps.v (k + (e : ℤ))).1
    set Vtot := (pellZPow D Ueps.u Ueps.v (k + (e : ℤ))).2
    have hRu : Rcomp.u = Utot * Rred.u + D * Vtot * Rred.v := by
      have h1 : Rcomp.u = (P6.reps[idxUpow]'hidxUpow6).u * (P6.reps[idxSm]'hidxSm).u +
          D * (P6.reps[idxUpow]'hidxUpow6).v * (P6.reps[idxSm]'hidxSm).v := by
        have hcu := FormRep.compose_g_mul_u W
        change W.g * Rcomp.u = _ at hcu
        have hwg : W.g = 1 := rfl
        rw [hwg, one_mul] at hcu; linarith
      rw [h1, hUpow6_uv.1, hUpow6_uv.2, hrepSm]; unfold Rsmall FormRep.mulUnit; dsimp only
      linear_combination Rred.u * hp1 + D * Rred.v * hp2
    have hRv : Rcomp.v = Utot * Rred.v + Vtot * Rred.u := by
      have h1 : Rcomp.v = (P6.reps[idxUpow]'hidxUpow6).u * (P6.reps[idxSm]'hidxSm).v +
          (P6.reps[idxUpow]'hidxUpow6).v * (P6.reps[idxSm]'hidxSm).u := by
        have hcv := FormRep.compose_g_mul_v W
        change W.g * Rcomp.v = _ at hcv
        have hwg : W.g = 1 := rfl
        rw [hwg, one_mul] at hcv; linarith
      rw [h1, hUpow6_uv.1, hUpow6_uv.2, hrepSm]; unfold Rsmall FormRep.mulUnit; dsimp only
      linear_combination Rred.v * hp1 + Rred.u * hp2
    have hRr : Rcomp.r = Utot * Rred.r + D * Vtot * Rred.s := by
      have h1 : Rcomp.r = (P6.reps[idxUpow]'hidxUpow6).u * (P6.reps[idxSm]'hidxSm).r +
          D * (P6.reps[idxUpow]'hidxUpow6).v * (P6.reps[idxSm]'hidxSm).s := by
        unfold Rcomp FormRep.compose; dsimp only [W, principComposeWitness]; ring
      rw [h1, hUpow6_uv.1, hUpow6_uv.2, hrepSm]; unfold Rsmall FormRep.mulUnit; dsimp only
      linear_combination Rred.r * hp1 + D * Rred.s * hp2
    have hRs : Rcomp.s = Utot * Rred.s + Vtot * Rred.r := by
      have h1 : Rcomp.s = (P6.reps[idxUpow]'hidxUpow6).u * (P6.reps[idxSm]'hidxSm).s +
          (P6.reps[idxUpow]'hidxUpow6).v * (P6.reps[idxSm]'hidxSm).r := by
        unfold Rcomp FormRep.compose; dsimp only [W, principComposeWitness]; ring
      rw [h1, hUpow6_uv.1, hUpow6_uv.2, hrepSm]; unfold Rsmall FormRep.mulUnit; dsimp only
      linear_combination Rred.s * hp1 + Rred.r * hp2
    obtain ⟨c1, hc1⟩ := hm1; obtain ⟨c2, hc2⟩ := hm2
    refine ⟨⟨c1 * Rred.u + D * c2 * Rred.v, ?_⟩, ⟨c1 * Rred.v + c2 * Rred.u, ?_⟩,
            ⟨c1 * Rred.r + D * c2 * Rred.s, ?_⟩, ⟨c1 * Rred.s + c2 * Rred.r, ?_⟩⟩
    · linear_combination hRu + Rred.u * hc1 + D * Rred.v * hc2
    · linear_combination hRv + Rred.v * hc1 + Rred.u * hc2
    · linear_combination hRr + Rred.r * hc1 + D * Rred.s * hc2
    · linear_combination hRs + Rred.s * hc1 + Rred.r * hc2
  -- Step 8: Push `SL2Step.invList ts` onto `P7` at `P7.lastIdx`
  set P8 := P7.pushUnimList hM0 P7.lastIdx P7.lastIdx_lt (SL2Step.invList ts)
  have hlen8 : P8.reps.length = P7.reps.length + ts.length := by
    rw [DagPrefix.pushUnimList_length, SL2Step.invList_length]
  have hP8_last : P8.reps[P8.lastIdx]'P8.lastIdx_lt = Rcomp.applySteps (SL2Step.invList ts) := by
    by_cases hts_nil : ts = []
    · subst hts_nil
      simp only [P8, SL2Step.invList, List.reverse_nil, List.map_nil, DagPrefix.pushUnimList, FormRep.applySteps]
      exact hlast7
    · have hne : SL2Step.invList ts ≠ [] := by
        intro h; have := SL2Step.invList_length ts; rw [h] at this; exact hts_nil (List.eq_nil_of_length_eq_zero this.symm)
      rw [DagPrefix.pushUnimList_last hM0 P7 P7.lastIdx P7.lastIdx_lt (SL2Step.invList ts) hne, hlast7]
  have hP8_max : P8.maxAbs ≤ Bmax := by
    have h1 := hts_max P7 P7.lastIdx P7.lastIdx_lt (by rw [hlast7]; exact hRcomp_f)
    have h2 : 8 * (|Rsol.f.a| + |Rsol.f.beta| + 4 * D + M + 6) ^ 3 + 20 ≤ Bmax := by
      have hsub : |Rsol.f.a| + |Rsol.f.beta| + 4 * D + M + 6 ≤ 2 * |lam| + 4 * D + M + 6 := by linarith
      have hcub : (|Rsol.f.a| + |Rsol.f.beta| + 4 * D + M + 6) ^ 3 ≤ (2 * |lam| + 4 * D + M + 6) ^ 3 :=
        pow_le_pow_left₀ (by linarith [abs_nonneg Rsol.f.a, abs_nonneg Rsol.f.beta]) hsub 3
      have hnn : 0 ≤ |lam| * M := mul_nonneg (abs_nonneg _) (le_of_lt hM0)
      exact le_trans (by linarith [abs_nonneg a, abs_nonneg b]) (le_max_right _ _)
    exact le_trans h1 (max_le (le_trans hP7_max hBmax_orb) h2)
  -- Final node `Rfin` satisfies `Rfin.f = Rsol.f`, `Rfin.u ≡ Rsol.u (mod M)`, `Rfin.v ≡ Rsol.v (mod M)`
  set Rfin := P8.reps[P8.lastIdx]'P8.lastIdx_lt
  have hRfin_f : Rfin.f = Rsol.f := by
    rw [show Rfin = Rcomp.applySteps (SL2Step.invList ts) from hP8_last,
      FormRep.applySteps_f_eq hRcomp_f, FormRep.applySteps_invList]
  have hRfin_congr := FormRep.applySteps_congr_mod hRcomp_mod.1 hRcomp_mod.2.1 hRcomp_mod.2.2.1 hRcomp_mod.2.2.2 (SL2Step.invList ts)
  rw [← hP8_last, FormRep.applySteps_invList] at hRfin_congr
  have hRfin_u_dvd : M ∣ (g0 * (Rfin.toResState M).uBar - a) := by
    have hmod : M ∣ (Rfin.u % M - Rfin.u) := by
      have h := Int.mod_modEq Rfin.u M; exact Int.modEq_iff_dvd.mp h.symm
    have h1 : M ∣ (Rfin.u % M - Rsol.u) := by
      have : Rfin.u % M - Rsol.u = (Rfin.u % M - Rfin.u) + (Rfin.u - Rsol.u) := by ring
      rw [this]; exact dvd_add hmod hRfin_congr.1
    have h2 : M ∣ (g0 * (Rfin.u % M) - x0) := by
      rw [← hgu, ← mul_sub]; exact dvd_mul_of_dvd_right h1 g0
    have : g0 * (Rfin.toResState M).uBar - a = (g0 * (Rfin.u % M) - x0) + (x0 - a) := by
      unfold FormRep.toResState; dsimp only; ring
    rw [this]; exact dvd_add h2 hxa
  have hRfin_v_dvd : M ∣ (g0 * (Rfin.toResState M).vBar - b) := by
    have hmod : M ∣ (Rfin.v % M - Rfin.v) := by
      have h := Int.mod_modEq Rfin.v M; exact Int.modEq_iff_dvd.mp h.symm
    have h1 : M ∣ (Rfin.v % M - Rsol.v) := by
      have : Rfin.v % M - Rsol.v = (Rfin.v % M - Rfin.v) + (Rfin.v - Rsol.v) := by ring
      rw [this]; exact dvd_add hmod hRfin_congr.2.1
    have h2 : M ∣ (g0 * (Rfin.v % M) - y0) := by
      rw [← hgv, ← mul_sub]; exact dvd_mul_of_dvd_right h1 g0
    have : g0 * (Rfin.toResState M).vBar - b = (g0 * (Rfin.v % M) - y0) + (y0 - b) := by
      unfold FormRep.toResState; dsimp only; ring
    rw [this]; exact dvd_add h2 hyb
  set qa : ℤ := (g0 * (Rfin.toResState M).uBar - a) / M
  set qb : ℤ := (g0 * (Rfin.toResState M).vBar - b) / M
  have hqa_eq : M * qa = g0 * (Rfin.toResState M).uBar - a := Int.mul_ediv_cancel' hRfin_u_dvd
  have hqb_eq : M * qb = g0 * (Rfin.toResState M).vBar - b := Int.mul_ediv_cancel' hRfin_v_dvd
  have hfin_lam : g0 * g0 * Rfin.f.a = lam := by rw [hRfin_f, hglam]
  -- Bounds on `|g0|, |qa|, |qb| ≤ Bmax`
  have hBmax_nn : 0 ≤ Bmax := le_trans P8.hmax_nn hP8_max
  have hg0_B : |g0| ≤ Bmax := by
    rw [abs_of_pos hg0_pos]
    have h1 : |lam| ≤ |lam| * M := le_mul_of_one_le_right (abs_nonneg _) (by omega)
    have hnn : 0 ≤ 8 * (2 * |lam| + 4 * D + M + 6) ^ 3 :=
      mul_nonneg (by decide) (pow_nonneg (by linarith [abs_nonneg lam]) 3)
    exact le_trans (by linarith [abs_nonneg a, abs_nonneg b]) (le_max_right _ _)
  have hqa_B : |qa| ≤ Bmax := by
    have h1 : |qa| ≤ M * |qa| := le_mul_of_one_le_left (abs_nonneg _) (by omega)
    have h2 : M * |qa| = |g0 * (Rfin.toResState M).uBar - a| := by
      rw [show M * |qa| = |M| * |qa| by rw [abs_of_pos hM0], ← abs_mul, hqa_eq]
    have hu_nn : 0 ≤ (Rfin.toResState M).uBar := Int.emod_nonneg _ (ne_of_gt hM0)
    have hu_lt : (Rfin.toResState M).uBar < M := Int.emod_lt_of_pos _ hM0
    have h3 : |g0 * (Rfin.toResState M).uBar - a| ≤ |lam| * M + |a| := by
      have htri := abs_sub (g0 * (Rfin.toResState M).uBar) a
      have hmul : |g0 * (Rfin.toResState M).uBar| ≤ |lam| * M := by
        rw [abs_mul, abs_of_pos hg0_pos, abs_of_nonneg hu_nn]
        exact mul_le_mul hg0_le (le_of_lt hu_lt) hu_nn (abs_nonneg _)
      linarith
    have hnn : 0 ≤ 8 * (2 * |lam| + 4 * D + M + 6) ^ 3 :=
      mul_nonneg (by decide) (pow_nonneg (by linarith [abs_nonneg lam]) 3)
    exact le_trans (by linarith [abs_nonneg b]) (le_max_right _ _)
  have hqb_B : |qb| ≤ Bmax := by
    have h1 : |qb| ≤ M * |qb| := le_mul_of_one_le_left (abs_nonneg _) (by omega)
    have h2 : M * |qb| = |g0 * (Rfin.toResState M).vBar - b| := by
      rw [show M * |qb| = |M| * |qb| by rw [abs_of_pos hM0], ← abs_mul, hqb_eq]
    have hv_nn : 0 ≤ (Rfin.toResState M).vBar := Int.emod_nonneg _ (ne_of_gt hM0)
    have hv_lt : (Rfin.toResState M).vBar < M := Int.emod_lt_of_pos _ hM0
    have h3 : |g0 * (Rfin.toResState M).vBar - b| ≤ |lam| * M + |b| := by
      have htri := abs_sub (g0 * (Rfin.toResState M).vBar) b
      have hmul : |g0 * (Rfin.toResState M).vBar| ≤ |lam| * M := by
        rw [abs_mul, abs_of_pos hg0_pos, abs_of_nonneg hv_nn]
        exact mul_le_mul hg0_le (le_of_lt hv_lt) hv_nn (abs_nonneg _)
      linarith
    have hnn : 0 ≤ 8 * (2 * |lam| + 4 * D + M + 6) ^ 3 :=
      mul_nonneg (by decide) (pow_nonneg (by linarith [abs_nonneg lam]) 3)
    exact le_trans (by linarith [abs_nonneg a]) (le_max_right _ _)
  refine ⟨P8.toLagariasDagData g0 qa qb hfin_lam hqa_eq hqb_eq, ?_, ?_⟩
  · -- Length bound
    change P8.reps.length - 1 ≤ _
    have hlog_e : Nat.log 2 e ≤ Nat.log 2 (M.toNat ^ 2) := Nat.log_mono_right he_le
    have hlog_a0 : Nat.log 2 Rsol.f.a.natAbs ≤ Nat.log 2 lam.natAbs := by
      apply Nat.log_mono_right
      have h1 : (Rsol.f.a.natAbs : ℤ) = |Rsol.f.a| := Int.natCast_natAbs _
      have h2 : (lam.natAbs : ℤ) = |lam| := Int.natCast_natAbs _
      omega
    have h2tL : 2 * (2 * Nat.log 2 D.toNat + 11) * orbitLevelBudget D M =
        (tL + 1) * orbitLevelBudget D M + (tL + 1) * orbitLevelBudget D M := by
      dsimp only [tL]; ring
    omega
  · exact P8.toLagariasDagData_maxWidth_le g0 qa qb hfin_lam hqa_eq hqb_eq Bmax hBmax_nn
      hP8_max hg0_B hqa_B hqb_B

/-- Double the quotient fields of a `LagariasStepData` to convert a valid `M = 2` step into
a valid `M = 1` step. -/
private def doubleQuotientsStep (s : LagariasStepData) : LagariasStepData :=
  if s.tag = 1 then
    { s with f5 := 2 * s.f5, f6 := 2 * s.f6, f7 := 2 * s.f7, f8 := 2 * s.f8 }
  else if s.tag = 2 then
    { s with f3 := 2 * s.f3, f10 := 2 * s.f10, f11 := 2 * s.f11, f12 := 2 * s.f12, f13 := 2 * s.f13 }
  else s

private theorem doubleQuotientsStep_valid {D : ℤ} {nodes : List FormResState}
    {i : ℕ} {st : FormResState} {s : LagariasStepData}
    (hv : LagariasStepValid D 2 nodes i st s) :
    LagariasStepValid D 1 nodes i st (doubleQuotientsStep s) := by
  unfold LagariasStepValid at hv ⊢
  rcases hv with h0 | h1 | h2
  · left
    unfold doubleQuotientsStep
    rw [h0.1]; simp only [show (0 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 2 by decide, ↓reduceIte]
    exact h0
  · right; left
    unfold doubleQuotientsStep
    rw [h1.1]; simp only [↓reduceIte]
    obtain ⟨htag, hp1, st1, hst1, hdet, ha, hb, hc, hqu, hqv, hqr, hqs⟩ := h1
    exact ⟨trivial, hp1, ⟨st1, hst1, hdet, ha, hb, hc, by linarith, by linarith, by linarith, by linarith⟩⟩
  · right; right
    unfold doubleQuotientsStep
    rw [h2.1]; simp only [show (2 : ℤ) ≠ 1 by decide, ↓reduceIte]
    obtain ⟨htag, hp1, hp2, st1, st2, hst1, hst2, hg, ha0, hginv, hbez, hqa1, hqa2, hqb12, hga, hgb, hdisc,
      hqu3, hqv3, hqr3, hqs3⟩ := h2
    exact ⟨trivial, hp1, hp2, ⟨st1, st2, hst1, hst2, hg, ha0, by linarith, hbez, hqa1, hqa2, hqb12,
      hga, hgb, hdisc, by linarith, by linarith, by linarith, by linarith⟩⟩

private theorem lagariasStepWidth_doubleQuotients (s : LagariasStepData) :
    lagariasStepWidth (doubleQuotientsStep s) ≤ lagariasStepWidth s + 1 := by
  have h2sz : ∀ x : ℤ, (2 * x).natAbs.size ≤ x.natAbs.size + 1 := by
    intro x
    have h : (2 * x).natAbs = 2 * x.natAbs := by rw [Int.natAbs_mul]; rfl
    rw [h]
    rcases eq_or_ne x.natAbs 0 with hx | hx
    · simp [hx]
    · exact Nat.size_le.mpr (by rw [pow_succ']; have := Nat.lt_size_self x.natAbs; omega)
  have h1 : ∀ a b a' b' : ℕ, a ≤ a' + 1 → b ≤ b' + 1 → max a b ≤ max a' b' + 1 := fun a b a' b' ha hb => by omega
  unfold doubleQuotientsStep
  split_ifs
  · unfold lagariasStepWidth LagariasStepData.toWords
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    repeat (apply h1; first | exact Nat.le_succ _ | exact h2sz _)
    omega
  · unfold lagariasStepWidth LagariasStepData.toWords
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    repeat (apply h1; first | exact Nat.le_succ _ | exact h2sz _)
    omega
  · omega

/-- Full Lagarias DAG completeness for all `M ≥ 1`: given any non-square `D > 0`,
`M ≥ 1`, `a, b : ℤ`, `lam ≠ 0`, and any integer solution `(x0, y0)` to `x0^2 - D * y0^2 = lam`
with `M ∣ (x0 - a)` and `M ∣ (y0 - b)`, there exists a valid `LagariasDagData D M a b lam`
with polynomial length and polynomial bit-width. -/
theorem exists_lagariasDagData_of_sol {D M a b lam x0 y0 : ℤ}
    (hD : 0 < D) (hns : ¬ IsSquare D) (hM : 1 ≤ M) (hlam : lam ≠ 0)
    (hsol : x0 ^ 2 - D * y0 ^ 2 = lam)
    (hxa : M ∣ (x0 - a)) (hyb : M ∣ (y0 - b)) :
    ∃ dag : LagariasDagData D M a b lam,
      dag.dagLen ≤
        2 * (2 * Nat.log 2 D.toNat + 11) * orbitLevelBudget D (max M 2) +
        2 * Nat.log 2 ((max M 2).toNat ^ 2) + 2 * Nat.log 2 lam.natAbs + 20 ∧
      dag.maxWidth ≤
        (max (orbitMaxAbs D (max M 2))
          (8 * (2 * |lam| + 4 * D + (max M 2) + 6) ^ 3 + |lam| * (max M 2) + |a| + |b| + 20)).natAbs.size + 6 := by
  by_cases hM1 : 1 < M
  · have hmax : max M 2 = M := max_eq_left (by omega)
    rw [hmax]
    obtain ⟨dag, hlen, hwid⟩ := exists_lagariasDagData_of_sol_gt1 hD hns hM1 hlam hsol hxa hyb
    exact ⟨dag, hlen, by omega⟩
  · have hMeq : M = 1 := by omega
    subst hMeq
    have hmax : max (1 : ℤ) 2 = 2 := by decide
    rw [hmax]
    set a' : ℤ := x0 % 2
    set b' : ℤ := y0 % 2
    have hxa' : (2 : ℤ) ∣ (x0 - a') := Int.modEq_iff_dvd.mp (Int.mod_modEq x0 2)
    have hyb' : (2 : ℤ) ∣ (y0 - b') := Int.modEq_iff_dvd.mp (Int.mod_modEq y0 2)
    obtain ⟨dag2, hlen2, hwid2⟩ := exists_lagariasDagData_of_sol_gt1 hD hns (by decide : (1 : ℤ) < 2)
      hlam hsol hxa' hyb'
    set stFin := dag2.nodes[dag2.dagLen]'(by rw [dag2.hnodes_len]; omega)
    set qa1 : ℤ := dag2.g0 * stFin.uBar - a
    set qb1 : ℤ := dag2.g0 * stFin.vBar - b
    set dag1 : LagariasDagData D 1 a b lam := {
      dagLen := dag2.dagLen
      nodes := dag2.nodes
      steps := dag2.steps.map doubleQuotientsStep
      g0 := dag2.g0
      qa := qa1
      qb := qb1
      hnodes_len := dag2.hnodes_len
      hsteps_len := by simp [dag2.hsteps_len]
      hsteps_valid := by
        intro i hi
        rw [List.getElem_map]
        exact doubleQuotientsStep_valid (dag2.hsteps_valid i hi)
      hfin_lam := dag2.hfin_lam
      hfin_a := by dsimp only [qa1, stFin]; ring
      hfin_b := by dsimp only [qb1, stFin]; ring
    }
    -- Bound `dag1.maxWidth`
    set B2 : ℤ := max (orbitMaxAbs D 2) (8 * (2 * |lam| + 4 * D + 2 + 6) ^ 3 + |lam| * 2 + |a'| + |b'| + 20)
    set B1 : ℤ := max (orbitMaxAbs D 2) (8 * (2 * |lam| + 4 * D + 2 + 6) ^ 3 + |lam| * 2 + |a| + |b| + 20)
    have ha'_bd : |a'| ≤ 2 := by
      have h1 := Int.emod_nonneg x0 (by decide : (2 : ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos x0 (by decide : (0 : ℤ) < 2)
      dsimp only [a']; rw [abs_of_nonneg h1]; omega
    have hb'_bd : |b'| ≤ 2 := by
      have h1 := Int.emod_nonneg y0 (by decide : (2 : ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos y0 (by decide : (0 : ℤ) < 2)
      dsimp only [b']; rw [abs_of_nonneg h1]; omega
    have hB1_nn : 0 ≤ B1 := by
      dsimp only [B1]
      have h1 : 0 ≤ 8 * (2 * |lam| + 4 * D + 2 + 6) ^ 3 :=
        mul_nonneg (by decide) (pow_nonneg (by linarith [abs_nonneg lam]) 3)
      have h2 : 0 ≤ |lam| * 2 := by linarith [abs_nonneg lam]
      exact le_trans (by linarith [abs_nonneg a, abs_nonneg b]) (le_max_right _ _)
    have hB2_le : B2 ≤ B1 + 4 := by
      have hL : orbitMaxAbs D 2 ≤ B1 := le_max_left _ _
      have hR : 8 * (2 * |lam| + 4 * D + 2 + 6) ^ 3 + |lam| * 2 + |a| + |b| + 20 ≤ B1 := le_max_right _ _
      dsimp only [B2]
      exact max_le (by linarith) (by linarith [abs_nonneg a, abs_nonneg b])
    have hB2_sz : B2.natAbs.size ≤ B1.natAbs.size + 1 := by
      have h2B1 : B2.natAbs ≤ 2 * B1.natAbs := by
        have h1 : (B2.natAbs : ℤ) = |B2| := Int.natCast_natAbs _
        have h2 : (B1.natAbs : ℤ) = |B1| := Int.natCast_natAbs _
        have hB2_nn : 0 ≤ B2 := by
          dsimp only [B2]
          have h1' : 0 ≤ 8 * (2 * |lam| + 4 * D + 2 + 6) ^ 3 :=
            mul_nonneg (by decide) (pow_nonneg (by linarith [abs_nonneg lam]) 3)
          exact le_trans (by linarith [abs_nonneg lam, abs_nonneg a', abs_nonneg b']) (le_max_right _ _)
        have hB1_ge4 : 4 ≤ B1 := by
          dsimp only [B1]
          have h1' : 0 ≤ 8 * (2 * |lam| + 4 * D + 2 + 6) ^ 3 :=
            mul_nonneg (by decide) (pow_nonneg (by linarith [abs_nonneg lam]) 3)
          exact le_trans (by linarith [abs_nonneg lam, abs_nonneg a, abs_nonneg b]) (le_max_right _ _)
        rw [abs_of_nonneg hB2_nn] at h1; rw [abs_of_nonneg hB1_nn] at h2; omega
      rcases eq_or_ne B1.natAbs 0 with h0 | hpos
      · simp [h0] at h2B1; simp [h2B1]
      · exact le_trans (Nat.size_le_size h2B1)
          (Nat.size_le.mpr (by rw [pow_succ']; have := Nat.lt_size_self B1.natAbs; omega))
    have hlt_pow : ∀ n : ℕ, n < 2 ^ n.size := fun n => Nat.lt_size_self n
    have hsize_of_lt : ∀ n k : ℕ, n < 2 ^ k → n.size ≤ k := fun n k hlt => Nat.size_le.mpr hlt
    have hq_sz : ∀ (q2 v v' : ℤ), q2.natAbs.size ≤ B2.natAbs.size + 2 → |v'| ≤ 2 → |v| ≤ B1 →
        (2 * q2 + v' - v).natAbs.size ≤ B1.natAbs.size + 6 := by
      intro q2 v v' hq2 hv' hv
      apply hsize_of_lt
      have h1 : q2.natAbs < 2 ^ (B2.natAbs.size + 2) :=
        lt_of_lt_of_le (hlt_pow q2.natAbs) (Nat.pow_le_pow_right (by norm_num) hq2)
      have h2 : v.natAbs ≤ B1.natAbs := by
        have ha1 : (v.natAbs : ℤ) = |v| := Int.natCast_natAbs _
        have ha2 : (B1.natAbs : ℤ) = |B1| := Int.natCast_natAbs _
        rw [abs_of_nonneg hB1_nn] at ha2; omega
      have h3 : B1.natAbs < 2 ^ B1.natAbs.size := hlt_pow B1.natAbs
      have h4 : 2 ^ (B2.natAbs.size + 2) ≤ 2 ^ (B1.natAbs.size + 3) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h5 : (2 * q2 + v' - v).natAbs ≤ 2 * q2.natAbs + 2 + v.natAbs := by
        have hc1 : ((2 * q2 + v' - v).natAbs : ℤ) = |2 * q2 + v' - v| := Int.natCast_natAbs _
        have hc2 : (q2.natAbs : ℤ) = |q2| := Int.natCast_natAbs _
        have hc3 : (v.natAbs : ℤ) = |v| := Int.natCast_natAbs _
        have ht1 := abs_sub (2 * q2 + v') v
        have ht2 := abs_add_le (2 * q2) v'
        have hm2 : |2 * q2| = 2 * |q2| := by rw [abs_mul]; simp
        omega
      have hpow_ge : 2 ^ (B1.natAbs.size + 6) = 8 * 2 ^ (B1.natAbs.size + 3) := by
        rw [show B1.natAbs.size + 6 = (B1.natAbs.size + 3) + 3 by omega, pow_add]; ring
      have hpow_le : 2 ^ B1.natAbs.size ≤ 2 ^ (B1.natAbs.size + 3) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpow_pos : 1 ≤ 2 ^ (B1.natAbs.size + 3) := Nat.one_le_pow _ _ (by norm_num)
      omega
    have ha_B1 : |a| ≤ B1 := by
      dsimp only [B1]
      have h1 : 0 ≤ 8 * (2 * |lam| + 4 * D + 2 + 6) ^ 3 :=
        mul_nonneg (by decide) (pow_nonneg (by linarith [abs_nonneg lam]) 3)
      exact le_trans (by linarith [abs_nonneg lam, abs_nonneg b]) (le_max_right _ _)
    have hb_B1 : |b| ≤ B1 := by
      dsimp only [B1]
      have h1 : 0 ≤ 8 * (2 * |lam| + 4 * D + 2 + 6) ^ 3 :=
        mul_nonneg (by decide) (pow_nonneg (by linarith [abs_nonneg lam]) 3)
      exact le_trans (by linarith [abs_nonneg lam, abs_nonneg a]) (le_max_right _ _)
    have hqa1_sz : qa1.natAbs.size ≤ B1.natAbs.size + 6 := by
      have h1 : qa1 = 2 * dag2.qa + a' - a := by have := dag2.hfin_a; dsimp only [qa1, stFin] at *; linarith
      rw [h1]
      have hqa2 : dag2.qa.natAbs.size ≤ B2.natAbs.size + 2 := by
        have : dag2.qa.natAbs.size ≤ dag2.maxWidth := by
          unfold LagariasDagData.maxWidth
          exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        exact le_trans this hwid2
      exact hq_sz dag2.qa a a' hqa2 ha'_bd ha_B1
    have hqb1_sz : qb1.natAbs.size ≤ B1.natAbs.size + 6 := by
      have h1 : qb1 = 2 * dag2.qb + b' - b := by have := dag2.hfin_b; dsimp only [qb1, stFin] at *; linarith
      rw [h1]
      have hqb2 : dag2.qb.natAbs.size ≤ B2.natAbs.size + 2 := by
        have : dag2.qb.natAbs.size ≤ dag2.maxWidth := by
          unfold LagariasDagData.maxWidth
          exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _))))
        exact le_trans this hwid2
      exact hq_sz dag2.qb b b' hqb2 hb'_bd hb_B1
    refine ⟨dag1, hlen2, ?_⟩
    unfold LagariasDagData.maxWidth dag1
    dsimp only
    have hnw_le : (dag2.nodes.map formResStateWidth).foldr max 1 ≤ dag2.maxWidth := by
      unfold LagariasDagData.maxWidth; exact le_max_left _ _
    have hsw2_le : (dag2.steps.map lagariasStepWidth).foldr max 1 ≤ dag2.maxWidth := by
      unfold LagariasDagData.maxWidth; exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hsw1_le : ((dag2.steps.map doubleQuotientsStep).map lagariasStepWidth).foldr max 1 ≤
        (dag2.steps.map lagariasStepWidth).foldr max 1 + 1 := by
      induction dag2.steps with
      | nil => simp
      | cons s ss ih =>
        simp only [List.map_cons, List.foldr_cons]
        have h1 := lagariasStepWidth_doubleQuotients s
        omega
    have hg0_le : dag2.g0.natAbs.size ≤ dag2.maxWidth := by
      unfold LagariasDagData.maxWidth
      exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    refine max_le (by omega) (max_le (by omega) (max_le (by omega) (max_le hqa1_sz (max_le hqb1_sz (by omega)))))

end Smale5
