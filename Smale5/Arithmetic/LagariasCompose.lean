import Smale5.Arithmetic.LagariasReduce
import Smale5.Machine.PellWitnessEncoder

/-! # Composition of quadratic forms

Gauss composition combines form representations. Each composition extends a valid prefix
of a Lagarias certificate while preserving the earlier nodes.
-/

set_option autoImplicit false

namespace Smale5

open Smale5.Machine

/-! ### 1. Exact Gauss/Dirichlet composition on `FormRep D` -/

/-- Auxiliary identity `a * r = β * u + D * v` for any `R : FormRep D`. -/
theorem FormRep.a_mul_r {D : ℤ} (R : FormRep D) :
    R.f.a * R.r = R.f.beta * R.u + D * R.v := by
  have h1 := R.ha; have h2 := R.hb; have h3 := R.hdet
  linear_combination -R.r * h1 + R.u * h2 + D * R.v * h3

/-- Auxiliary identity `a * s = u + β * v` for any `R : FormRep D`. -/
theorem FormRep.a_mul_s {D : ℤ} (R : FormRep D) :
    R.f.a * R.s = R.u + R.f.beta * R.v := by
  have h1 := R.ha; have h2 := R.hb; have h3 := R.hdet
  linear_combination -R.s * h1 + R.v * h2 + R.u * h3

/-- Exact composition witness data for two `FormRep D` with common divisor `g` of
`a₁, a₂, β₁ + β₂` expressed via Bézout coefficients `w₁ a₁ + w₂ a₂ + w₃ (β₁ + β₂) = g`. -/
structure ComposeWitness {D : ℤ} (R1 R2 : FormRep D) where
  g : ℤ
  hg_ne : g ≠ 0
  w1 : ℤ
  w2 : ℤ
  w3 : ℤ
  qa1 : ℤ
  qa2 : ℤ
  qb12 : ℤ
  hbez : w1 * R1.f.a + w2 * R2.f.a + w3 * (R1.f.beta + R2.f.beta) = g
  hqa1 : g * qa1 = R1.f.a
  hqa2 : g * qa2 = R2.f.a
  hqb12 : g * qb12 = R1.f.beta + R2.f.beta

/-- Construct the canonical `ComposeWitness` for any `R1, R2` with `R1.f.a ≠ 0`
using `Int.gcd` and `Int.gcdA`/`Int.gcdB`. -/
def mkComposeWitness {D : ℤ} (R1 R2 : FormRep D) (ha1 : R1.f.a ≠ 0) :
    ComposeWitness R1 R2 :=
  let g12 : ℤ := (Int.gcd R1.f.a R2.f.a : ℤ)
  let g : ℤ := (Int.gcd g12 (R1.f.beta + R2.f.beta) : ℤ)
  let x1 := Int.gcdA R1.f.a R2.f.a
  let x2 := Int.gcdB R1.f.a R2.f.a
  let y1 := Int.gcdA g12 (R1.f.beta + R2.f.beta)
  let y2 := Int.gcdB g12 (R1.f.beta + R2.f.beta)
  let w1 := y1 * x1
  let w2 := y1 * x2
  let w3 := y2
  have hg12_ne : g12 ≠ 0 := by
    dsimp only [g12]
    exact Nat.cast_ne_zero.mpr (by intro h; exact ha1 (Int.gcd_eq_zero_iff.mp h).1)
  have hg_ne : g ≠ 0 := by
    dsimp only [g]
    exact Nat.cast_ne_zero.mpr (by intro h; exact hg12_ne (Int.gcd_eq_zero_iff.mp h).1)
  have hbez12 : R1.f.a * x1 + R2.f.a * x2 = g12 := (Int.gcd_eq_gcd_ab R1.f.a R2.f.a).symm
  have hbez : w1 * R1.f.a + w2 * R2.f.a + w3 * (R1.f.beta + R2.f.beta) = g := by
    have h2 : g12 * y1 + (R1.f.beta + R2.f.beta) * y2 = g :=
      (Int.gcd_eq_gcd_ab g12 (R1.f.beta + R2.f.beta)).symm
    dsimp only [w1, w2, w3]; linear_combination y1 * hbez12 + h2
  have hdvd_g12 : g ∣ g12 := Int.gcd_dvd_left g12 (R1.f.beta + R2.f.beta)
  have hdvd_a1 : g ∣ R1.f.a := dvd_trans hdvd_g12 (Int.gcd_dvd_left R1.f.a R2.f.a)
  have hdvd_a2 : g ∣ R2.f.a := dvd_trans hdvd_g12 (Int.gcd_dvd_right R1.f.a R2.f.a)
  have hdvd_b12 : g ∣ (R1.f.beta + R2.f.beta) := Int.gcd_dvd_right g12 (R1.f.beta + R2.f.beta)
  { g := g
    hg_ne := hg_ne
    w1 := w1
    w2 := w2
    w3 := w3
    qa1 := R1.f.a / g
    qa2 := R2.f.a / g
    qb12 := (R1.f.beta + R2.f.beta) / g
    hbez := hbez
    hqa1 := Int.mul_ediv_cancel' hdvd_a1
    hqa2 := Int.mul_ediv_cancel' hdvd_a2
    hqb12 := Int.mul_ediv_cancel' hdvd_b12 }

/-- Composed `FormRep D` from a `ComposeWitness`. -/
def FormRep.compose {D : ℤ} {R1 R2 : FormRep D} (W : ComposeWitness R1 R2) : FormRep D :=
  let u3 := W.qa1 * (R1.r * R2.v) + W.qa2 * (R1.u * R2.s) - W.qb12 * (R1.u * R2.v)
  let v3 := W.qa1 * (R1.s * R2.v) + W.qa2 * (R2.s * R1.v) - W.qb12 * (R1.v * R2.v)
  let r3 := W.w1 * (R1.u * R2.r + D * (R1.v * R2.s)) +
            W.w2 * (R1.r * R2.u + D * (R1.s * R2.v)) +
            W.w3 * (R1.r * R2.r + D * (R1.s * R2.s))
  let s3 := W.w1 * (R1.u * R2.s + R1.v * R2.r) +
            W.w2 * (R1.r * R2.v + R1.s * R2.u) +
            W.w3 * (R1.r * R2.s + R1.s * R2.r)
  let a3 := W.qa1 * W.qa2
  let b3 := W.w1 * W.qa1 * R2.f.beta + W.w2 * W.qa2 * R1.f.beta +
            W.w3 * (W.qb12 * R1.f.beta - W.qa1 * R1.f.c)
  let c3 := r3 ^ 2 - D * s3 ^ 2
  have hgu : W.g * u3 = R1.u * R2.u + D * (R1.v * R2.v) := by
    have h1 := R1.a_mul_r; have h2 := R2.a_mul_s
    have ha1 := W.hqa1; have ha2 := W.hqa2; have hb12 := W.hqb12
    dsimp only [u3]
    linear_combination (R1.r * R2.v) * ha1 + (R1.u * R2.s) * ha2 - (R1.u * R2.v) * hb12 +
      R2.v * h1 + R1.u * h2
  have hgv : W.g * v3 = R1.u * R2.v + R1.v * R2.u := by
    have h1 := R1.a_mul_s; have h2 := R2.a_mul_s
    have ha1 := W.hqa1; have ha2 := W.hqa2; have hb12 := W.hqb12
    dsimp only [v3]
    linear_combination (R1.s * R2.v) * ha1 + (R2.s * R1.v) * ha2 - (R1.v * R2.v) * hb12 +
      R2.v * h1 + R1.v * h2
  have hdet : u3 * s3 - v3 * r3 = 1 := by
    apply mul_left_cancel₀ W.hg_ne
    have hmul : W.g * (u3 * s3 - v3 * r3) =
        (W.g * u3) * s3 - (W.g * v3) * r3 := by ring
    rw [hmul, hgu, hgv]
    have h1a := R1.ha; have h2a := R2.ha
    have h1b := R1.hb; have h2b := R2.hb
    have h1d := R1.hdet; have h2d := R2.hdet
    have hbez := W.hbez
    dsimp only [r3, s3]
    linear_combination
      W.w1 * (R2.u * R2.s - R2.v * R2.r) * h1a +
      W.w1 * R1.f.a * h2d +
      W.w2 * (R1.u * R1.s - R1.v * R1.r) * h2a +
      W.w2 * R2.f.a * h1d +
      W.w3 * (R1.u * R1.s - R1.v * R1.r) * h2b +
      W.w3 * (R2.u * R2.s - R2.v * R2.r) * h1b +
      W.w3 * (R1.f.beta * h2d + R2.f.beta * h1d) +
      hbez
  have ha : u3 ^ 2 - D * v3 ^ 2 = a3 := by
    have hg2 : W.g * W.g ≠ 0 := mul_ne_zero W.hg_ne W.hg_ne
    apply mul_left_cancel₀ hg2
    have hmul : (W.g * W.g) * (u3 ^ 2 - D * v3 ^ 2) =
        (W.g * u3) ^ 2 - D * (W.g * v3) ^ 2 := by ring
    rw [hmul, hgu, hgv]
    have h1a := R1.ha; have h2a := R2.ha
    have ha1 := W.hqa1; have ha2 := W.hqa2
    dsimp only [a3]
    linear_combination (R2.u ^ 2 - D * R2.v ^ 2) * h1a + R1.f.a * h2a -
      (W.g * W.qa2) * ha1 - R1.f.a * ha2
  have hgb : W.g * b3 =
      W.w1 * R1.f.a * R2.f.beta + W.w2 * R2.f.a * R1.f.beta +
      W.w3 * (R1.f.beta * R2.f.beta + D) := by
    have ha1 := W.hqa1; have ha2 := W.hqa2; have hb12 := W.hqb12
    have hd1 := R1.disc
    dsimp only [b3]
    linear_combination (W.w1 * R2.f.beta) * ha1 + (W.w2 * R1.f.beta) * ha2 +
      (W.w3 * R1.f.beta) * hb12 - (W.w3 * R1.f.c) * ha1 + W.w3 * hd1
  have hb : u3 * r3 - D * v3 * s3 = b3 := by
    apply mul_left_cancel₀ W.hg_ne
    have hmul : W.g * (u3 * r3 - D * v3 * s3) =
        (W.g * u3) * r3 - D * (W.g * v3) * s3 := by ring
    rw [hmul, hgu, hgv, hgb]
    have h1a := R1.ha; have h2a := R2.ha
    have h1b := R1.hb; have h2b := R2.hb
    have h1d := R1.hdet; have h2d := R2.hdet
    dsimp only [r3, s3]
    linear_combination
      W.w1 * (R2.u * R2.r - D * R2.v * R2.s) * h1a +
      W.w1 * R1.f.a * h2b +
      W.w2 * (R1.u * R1.r - D * R1.v * R1.s) * h2a +
      W.w2 * R2.f.a * h1b +
      W.w3 * (R2.u * R2.r - D * R2.v * R2.s) * h1b +
      W.w3 * R1.f.beta * h2b +
      W.w3 * D * (R2.u * R2.s - R2.v * R2.r) * h1d +
      W.w3 * D * h2d
  { f := ⟨a3, b3, c3⟩
    u := u3
    v := v3
    r := r3
    s := s3
    hdet := hdet
    ha := ha
    hb := hb
    hc := rfl }

theorem FormRep.compose_g_mul_u {D : ℤ} {R1 R2 : FormRep D} (W : ComposeWitness R1 R2) :
    W.g * (FormRep.compose W).u = R1.u * R2.u + D * (R1.v * R2.v) := by
  have h1 := R1.a_mul_r; have h2 := R2.a_mul_s
  have ha1 := W.hqa1; have ha2 := W.hqa2; have hb12 := W.hqb12
  unfold FormRep.compose; dsimp only
  linear_combination (R1.r * R2.v) * ha1 + (R1.u * R2.s) * ha2 - (R1.u * R2.v) * hb12 +
    R2.v * h1 + R1.u * h2

theorem FormRep.compose_g_mul_v {D : ℤ} {R1 R2 : FormRep D} (W : ComposeWitness R1 R2) :
    W.g * (FormRep.compose W).v = R1.u * R2.v + R1.v * R2.u := by
  have h1 := R1.a_mul_s; have h2 := R2.a_mul_s
  have ha1 := W.hqa1; have ha2 := W.hqa2; have hb12 := W.hqb12
  unfold FormRep.compose; dsimp only
  linear_combination (R1.s * R2.v) * ha1 + (R2.s * R1.v) * ha2 - (R1.v * R2.v) * hb12 +
    R2.v * h1 + R1.v * h2

theorem FormRep.compose_g_mul_beta {D : ℤ} {R1 R2 : FormRep D} (W : ComposeWitness R1 R2) :
    W.g * (FormRep.compose W).f.beta =
      W.w1 * R1.f.a * R2.f.beta + W.w2 * R2.f.a * R1.f.beta +
      W.w3 * (R1.f.beta * R2.f.beta + D) := by
  have ha1 := W.hqa1; have ha2 := W.hqa2; have hb12 := W.hqb12
  have hd1 := R1.disc
  unfold FormRep.compose; dsimp only
  linear_combination (W.w1 * R2.f.beta) * ha1 + (W.w2 * R1.f.beta) * ha2 +
    (W.w3 * R1.f.beta) * hb12 - (W.w3 * R1.f.c) * ha1 + W.w3 * hd1

theorem FormRep.compose_quadVal {D : ℤ} (hD : 0 < D) {R1 R2 : FormRep D}
    (W : ComposeWitness R1 R2) :
    (W.g : ℝ) * quadVal D (FormRep.compose W).u (FormRep.compose W).v =
      quadVal D R1.u R1.v * quadVal D R2.u R2.v := by
  unfold quadVal
  have hgu : (W.g : ℝ) * ((FormRep.compose W).u : ℝ) =
      (R1.u : ℝ) * (R2.u : ℝ) + (D : ℝ) * ((R1.v : ℝ) * (R2.v : ℝ)) := by
    exact_mod_cast FormRep.compose_g_mul_u W
  have hgv : (W.g : ℝ) * ((FormRep.compose W).v : ℝ) =
      (R1.u : ℝ) * (R2.v : ℝ) + (R1.v : ℝ) * (R2.u : ℝ) := by
    exact_mod_cast FormRep.compose_g_mul_v W
  have hsq : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (by positivity)
  linear_combination hgu + Real.sqrt (D : ℝ) * hgv - ((R1.v : ℝ) * (R2.v : ℝ)) * hsq

theorem FormRep.compose_abs_quadVal {D : ℤ} (hD : 0 < D) {R1 R2 : FormRep D}
    (W : ComposeWitness R1 R2) :
    |quadVal D (FormRep.compose W).u (FormRep.compose W).v| =
      |quadVal D R1.u R1.v| * |quadVal D R2.u R2.v| / |(W.g : ℝ)| := by
  have hg0 : |(W.g : ℝ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr W.hg_ne)
  rw [eq_div_iff hg0, mul_comm, ← abs_mul, FormRep.compose_quadVal hD W, abs_mul]

/-- Trivial `ComposeWitness` when `R1.f.a = 1` (e.g., principal form `(1, 0, -D)`). -/
def principComposeWitness {D : ℤ} (R1 R2 : FormRep D) (ha1 : R1.f.a = 1) :
    ComposeWitness R1 R2 :=
  { g := 1
    hg_ne := one_ne_zero
    w1 := 1
    w2 := 0
    w3 := 0
    qa1 := 1
    qa2 := R2.f.a
    qb12 := R1.f.beta + R2.f.beta
    hbez := by rw [ha1]; ring
    hqa1 := by rw [ha1]; ring
    hqa2 := by ring
    hqb12 := by ring }

theorem FormRep.compose_princip_f {D : ℤ} (R1 R2 : FormRep D) (ha1 : R1.f.a = 1)
    (hb1 : R1.f.beta = 0) :
    (FormRep.compose (principComposeWitness R1 R2 ha1)).f = R2.f := by
  unfold FormRep.compose principComposeWitness
  dsimp only
  have ha3 : 1 * R2.f.a = R2.f.a := one_mul _
  have hb3 : 1 * 1 * R2.f.beta + 0 * R2.f.a * R1.f.beta +
      0 * ((R1.f.beta + R2.f.beta) * R1.f.beta - 1 * R1.f.c) = R2.f.beta := by ring
  have hc3 : (1 * (R1.u * R2.r + D * (R1.v * R2.s)) +
      0 * (R1.r * R2.u + D * (R1.s * R2.v)) +
      0 * (R1.r * R2.r + D * (R1.s * R2.s))) ^ 2 -
      D * (1 * (R1.u * R2.s + R1.v * R2.r) +
      0 * (R1.r * R2.v + R1.s * R2.u) +
      0 * (R1.r * R2.s + R1.s * R2.r)) ^ 2 = R2.f.c := by
    have h1 := R1.ha; rw [ha1] at h1
    have h2 := R2.hc
    linear_combination (R2.r ^ 2 - D * R2.s ^ 2) * h1 + h2
  ext
  · exact ha3
  · exact hb3
  · exact hc3

/-! ### 2. `FormRep` → `FormResState` and `DagPrefix` builder -/

/-- Canonical residue state modulo `M` associated to `R : FormRep D`. -/
def FormRep.toResState {D : ℤ} (M : ℤ) (R : FormRep D) : FormResState :=
  { a := R.f.a
    beta := R.f.beta
    c := R.f.c
    uBar := R.u % M
    vBar := R.v % M
    rBar := R.r % M
    sBar := R.s % M }

/-- Principal identity `FormRep D` with form `(1, 0, -D)` and `(u, v, r, s) = (1, 0, 0, 1)`. -/
def principFormRep (D : ℤ) : FormRep D :=
  { f := ⟨1, 0, -D⟩
    u := 1
    v := 0
    r := 0
    s := 1
    hdet := by ring
    ha := by ring
    hb := by ring
    hc := by ring }

/-- `initFormRep D` is one shift step from `principFormRep D`. -/
theorem initFormRep_eq_shift (D : ℤ) :
    initFormRep D = (principFormRep D).applyStep (SL2Step.shift (isqrtZ D)) := by
  unfold initFormRep principFormRep FormRep.applyStep FormRep.act SL2Step.shift actForm
    initReducedForm
  refine (FormRep.mk.injEq ..).mpr ⟨?_, by ring, by ring, by ring, by ring⟩
  ext <;> dsimp only <;> ring

/-- Validity of a single step is preserved when appending extra nodes at the end of `nodes`. -/
theorem lagariasStepValid_append {D M : ℤ} {nodes extra : List FormResState}
    {i : ℕ} {st : FormResState} {step : LagariasStepData}
    (hvalid : LagariasStepValid D M nodes i st step) :
    LagariasStepValid D M (nodes ++ extra) i st step := by
  rcases hvalid with h0 | ⟨htag, hp1, st1, hget1, hrest⟩ | ⟨htag, hp1, hp2, st1, st2, hget1, hget2, hrest⟩
  · exact Or.inl h0
  · refine Or.inr (Or.inl ⟨htag, hp1, st1, ?_, hrest⟩)
    have hlt : step.p1 < nodes.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hget1
      cases hget1
    rw [List.getElem?_append_left hlt]; exact hget1
  · refine Or.inr (Or.inr ⟨htag, hp1, hp2, st1, st2, ?_, ?_, hrest⟩)
    · have hlt : step.p1 < nodes.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hget1
        cases hget1
      rw [List.getElem?_append_left hlt]; exact hget1
    · have hlt : step.p2 < nodes.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hget2
        cases hget2
      rw [List.getElem?_append_left hlt]; exact hget2

/-- An append-only prefix of a valid Lagarias DAG, carrying exact `FormRep D` witnesses
for every node and a uniform entry magnitude bound `maxAbs`. -/
structure DagPrefix (D M : ℤ) where
  reps : List (FormRep D)
  steps : List LagariasStepData
  maxAbs : ℤ
  hmax_nn : 0 ≤ maxAbs
  hlen : steps.length = reps.length
  hne : 0 < reps.length
  hvalid : ∀ i (hi : i < reps.length),
    LagariasStepValid D M (reps.map (FormRep.toResState M)) i
      ((reps[i]'hi).toResState M) (steps[i]'(by rw [hlen]; exact hi))
  hbound : ∀ i (hi : i < reps.length),
    (∀ w ∈ formResStateToWords ((reps[i]'hi).toResState M), |w| ≤ maxAbs) ∧
    (∀ w ∈ (steps[i]'(by rw [hlen]; exact hi)).toWords, |w| ≤ maxAbs)

/-- Helper: `M * ((x - y) / M) = x - y` whenever `M ∣ (x - y)`. -/
private theorem mul_ediv_of_dvd {M x y : ℤ} (h : M ∣ (x - y)) :
    M * ((x - y) / M) = x - y := Int.mul_ediv_cancel' h

/-- Helper: `M ∣ (c1 * (x1 % M) + c2 * (x2 % M) - (c1 * x1 + c2 * x2) % M)`. -/
private theorem dvd_lincomb_mod {M c1 c2 x1 x2 : ℤ} :
    M ∣ ((c1 * (x1 % M) + c2 * (x2 % M)) - (c1 * x1 + c2 * x2) % M) := by
  have h1 : x1 % M ≡ x1 [ZMOD M] := Int.mod_modEq x1 M
  have h2 : x2 % M ≡ x2 [ZMOD M] := Int.mod_modEq x2 M
  have h3 : (c1 * x1 + c2 * x2) % M ≡ c1 * x1 + c2 * x2 [ZMOD M] := Int.mod_modEq _ M
  have hcomb : c1 * (x1 % M) + c2 * (x2 % M) ≡ (c1 * x1 + c2 * x2) % M [ZMOD M] :=
    ((h1.mul_left c1).add (h2.mul_left c2)).trans h3.symm
  exact Int.modEq_iff_dvd.mp hcomb.symm

/-- Helper: `|a / M| ≤ |a|` for `M > 0`. -/
private theorem abs_ediv_le_abs {M a : ℤ} (hM : 0 < M) : |a / M| ≤ |a| := by
  by_cases h1 : M = 1
  · subst h1; simp
  · have hM2 : 1 ≤ M := by omega
    have hrem := Int.mul_ediv_add_emod a M
    have hlo := Int.emod_nonneg a (ne_of_gt hM)
    have hhi := Int.emod_lt_of_pos a hM
    rcases le_or_gt 0 a with ha | ha
    · have hq := Int.ediv_nonneg ha (le_of_lt hM)
      rw [abs_of_nonneg hq, abs_of_nonneg ha]
      exact Int.ediv_le_self M ha
    · have hq : a / M < 0 := Int.ediv_neg_of_neg_of_pos ha hM
      rw [abs_of_neg hq, abs_of_neg ha]
      have : M * (-(a / M)) = -a + a % M := by linarith
      nlinarith

/-- Initial `DagPrefix` with node 0 = `principFormRep D` (requires `M > 1` so `1 % M = 1`;
for `M = 1`, `toResState` has `uBar = 0`, so we handle `M = 1` separately or require `1 < M`). -/
def DagPrefix.init {D M : ℤ} (hD : 0 < D) (hM : 1 < M) : DagPrefix D M :=
  let R0 := principFormRep D
  let st0 : LagariasStepData := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  { reps := [R0]
    steps := [st0]
    maxAbs := max D M
    hmax_nn := le_trans (le_of_lt hD) (le_max_left D M)
    hlen := rfl
    hne := by simp
    hvalid := by
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      left
      simp only [List.getElem_cons_zero, FormRep.toResState, R0, principFormRep, st0]
      refine ⟨trivial, trivial, trivial, trivial, ?_, ?_, ?_, ?_⟩
      · exact Int.emod_eq_of_lt (by omega) (by omega)
      · exact Int.zero_emod M
      · exact Int.zero_emod M
      · exact Int.emod_eq_of_lt (by omega) (by omega)
    hbound := by
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      constructor
      · intro w hw
        simp only [List.getElem_cons_zero, FormRep.toResState, R0, principFormRep,
          formResStateToWords, List.mem_cons, List.not_mem_nil, or_false] at hw
        have h1m : (1 : ℤ) % M = 1 := Int.emod_eq_of_lt (by omega) (by omega)
        have h0m : (0 : ℤ) % M = 0 := Int.zero_emod M
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals simp only [h1m, h0m, abs_neg, abs_one, abs_zero]
        all_goals (try rw [abs_of_pos hD]); omega
      · intro w hw
        simp only [List.getElem_cons_zero, st0, LagariasStepData.toWords,
          List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals simp only [abs_zero]; omega }

/-- Append a single unimodular step `T` applied to parent `idx` in `P`. -/
def DagPrefix.pushUnim {D M : ℤ} (hM : 0 < M) (P : DagPrefix D M)
    (idx : ℕ) (hidx : idx < P.reps.length) (T : SL2Step) : DagPrefix D M :=
  let R1 := P.reps[idx]'hidx
  let R2 := R1.applyStep T
  let st1 := R1.toResState M
  let st2 := R2.toResState M
  let qu := (T.t11 * st1.uBar + T.t21 * st1.rBar - st2.uBar) / M
  let qv := (T.t11 * st1.vBar + T.t21 * st1.sBar - st2.vBar) / M
  let qr := (T.t12 * st1.uBar + T.t22 * st1.rBar - st2.rBar) / M
  let qs := (T.t12 * st1.vBar + T.t22 * st1.sBar - st2.sBar) / M
  let step : LagariasStepData :=
    ⟨1, idx, 0, T.t11, T.t12, T.t21, T.t22, qu, qv, qr, qs, 0, 0, 0, 0, 0⟩
  let newMax := max P.maxAbs (max (max (max |R2.f.a| |R2.f.beta|) (max |R2.f.c| M))
    (max (3 * T.maxAbs + 2) (max |qu| (max |qv| (max |qr| |qs|)))))
  { reps := P.reps ++ [R2]
    steps := P.steps ++ [step]
    maxAbs := newMax
    hmax_nn := le_trans P.hmax_nn (le_max_left _ _)
    hlen := by simp [P.hlen]
    hne := by simp
    hvalid := by
      intro i hi
      rw [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < P.reps.length
      · have hrep : (P.reps ++ [R2])[i]'(by simp; omega) = P.reps[i]'hlt :=
          List.getElem_append_left hlt
        have hstep : (P.steps ++ [step])[i]'(by simp [P.hlen]; omega) =
            P.steps[i]'(by rw [P.hlen]; exact hlt) :=
          List.getElem_append_left (by rw [P.hlen]; exact hlt)
        rw [hrep, hstep, List.map_append]
        exact lagariasStepValid_append (P.hvalid i hlt)
      · have hi_eq : i = P.reps.length := by omega
        subst hi_eq
        have hrep : (P.reps ++ [R2])[P.reps.length]'(by simp) = R2 := by simp
        have hstep : (P.steps ++ [step])[P.reps.length]'(by simp [P.hlen]) = step := by
          simp [P.hlen]
        rw [hrep, hstep, List.map_append]
        refine Or.inr (Or.inl ⟨rfl, hidx, st1, ?_, ?_⟩)
        · rw [List.getElem?_append_left (by simp; exact hidx), List.getElem?_map,
            List.getElem?_eq_getElem hidx]
          rfl
        · refine ⟨T.hdet, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [st2, st1, R2, FormRep.toResState, FormRep.applyStep, FormRep.act, actForm]; ring
          · dsimp only [st2, st1, R2, FormRep.toResState, FormRep.applyStep, FormRep.act, actForm]; ring
          · dsimp only [st2, st1, R2, FormRep.toResState, FormRep.applyStep, FormRep.act, actForm]; ring
          · dsimp only [step, st2, st1, R2, FormRep.toResState, FormRep.applyStep, FormRep.act, qu]
            rw [mul_comm R1.u T.t11, mul_comm R1.r T.t21]
            exact mul_ediv_of_dvd (@dvd_lincomb_mod M T.t11 T.t21 R1.u R1.r)
          · dsimp only [step, st2, st1, R2, FormRep.toResState, FormRep.applyStep, FormRep.act, qv]
            rw [mul_comm R1.v T.t11, mul_comm R1.s T.t21]
            exact mul_ediv_of_dvd (@dvd_lincomb_mod M T.t11 T.t21 R1.v R1.s)
          · dsimp only [step, st2, st1, R2, FormRep.toResState, FormRep.applyStep, FormRep.act, qr]
            rw [mul_comm R1.u T.t12, mul_comm R1.r T.t22]
            exact mul_ediv_of_dvd (@dvd_lincomb_mod M T.t12 T.t22 R1.u R1.r)
          · dsimp only [step, st2, st1, R2, FormRep.toResState, FormRep.applyStep, FormRep.act, qs]
            rw [mul_comm R1.v T.t12, mul_comm R1.s T.t22]
            exact mul_ediv_of_dvd (@dvd_lincomb_mod M T.t12 T.t22 R1.v R1.s)
    hbound := by
      intro i hi
      rw [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < P.reps.length
      · have hrep : (P.reps ++ [R2])[i]'(by simp; omega) = P.reps[i]'hlt :=
          List.getElem_append_left hlt
        have hstep : (P.steps ++ [step])[i]'(by simp [P.hlen]; omega) =
            P.steps[i]'(by rw [P.hlen]; exact hlt) :=
          List.getElem_append_left (by rw [P.hlen]; exact hlt)
        rw [hrep, hstep]
        obtain ⟨hb1, hb2⟩ := P.hbound i hlt
        exact ⟨fun w hw => le_trans (hb1 w hw) (le_max_left _ _),
               fun w hw => le_trans (hb2 w hw) (le_max_left _ _)⟩
      · have hi_eq : i = P.reps.length := by omega
        subst hi_eq
        have hrep : (P.reps ++ [R2])[P.reps.length]'(by simp) = R2 := by simp
        have hstep : (P.steps ++ [step])[P.reps.length]'(by simp [P.hlen]) = step := by
          simp [P.hlen]
        rw [hrep, hstep]
        have hmod_le : ∀ x : ℤ, |x % M| ≤ M := fun x => by
          have h1 := Int.emod_nonneg x (ne_of_gt hM)
          have h2 := Int.emod_lt_of_pos x hM
          rw [abs_of_nonneg h1]; omega
        have hT_nn : 0 ≤ T.maxAbs := by
          unfold SL2Step.maxAbs; exact le_trans (abs_nonneg _) (le_max_left _ _)
        have ht11 : |T.t11| ≤ T.maxAbs := le_max_left _ _
        have ht12 : |T.t12| ≤ T.maxAbs := le_trans (le_max_left _ _) (le_max_right _ _)
        have ht21 : |T.t21| ≤ T.maxAbs :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        have ht22 : |T.t22| ≤ T.maxAbs :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        constructor
        · intro w hw
          simp only [FormRep.toResState, formResStateToWords, List.mem_cons,
            List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
              (le_trans (le_max_left _ _) (le_max_right _ _))
          · exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
              (le_trans (le_max_left _ _) (le_max_right _ _))
          · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
              (le_trans (le_max_left _ _) (le_max_right _ _))
          all_goals exact le_trans (hmod_le _) (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) (le_max_right _ _)))
        · intro w hw
          simp only [step, LagariasStepData.toWords, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp only [abs_one]
            exact le_trans (by omega : (1 : ℤ) ≤ 3 * T.maxAbs + 2)
              (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
          · exact le_trans (by omega : |T.t11| ≤ 3 * T.maxAbs + 2)
              (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
          · exact le_trans (by omega : |T.t12| ≤ 3 * T.maxAbs + 2)
              (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
          · exact le_trans (by omega : |T.t21| ≤ 3 * T.maxAbs + 2)
              (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
          · exact le_trans (by omega : |T.t22| ≤ 3 * T.maxAbs + 2)
              (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
          · exact le_trans (le_max_left _ _)
              (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
          · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
              (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
          · exact le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
              (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
          · exact le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
              (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
          all_goals simp only [abs_zero]; exact le_trans P.hmax_nn (le_max_left _ _) }

/-- Bound on `maxAbs` after `pushUnim`: the quotients `qu, qv, qr, qs` are bounded by `2 * T.maxAbs + 2`. -/
theorem DagPrefix.pushUnim_maxAbs_le {D M : ℤ} (hM : 0 < M) (P : DagPrefix D M)
    (idx : ℕ) (hidx : idx < P.reps.length) (T : SL2Step) :
    (P.pushUnim hM idx hidx T).maxAbs ≤
      max P.maxAbs (max (max (max |((P.reps[idx]'hidx).applyStep T).f.a|
                                   |((P.reps[idx]'hidx).applyStep T).f.beta|)
                             (max |((P.reps[idx]'hidx).applyStep T).f.c| M))
                        (3 * T.maxAbs + 2)) := by
  unfold DagPrefix.pushUnim; dsimp only
  have hq_le : ∀ t1 t2 x1 x2 y : ℤ, |t1| ≤ T.maxAbs → |t2| ≤ T.maxAbs →
      0 ≤ x1 → x1 < M → 0 ≤ x2 → x2 < M → 0 ≤ y → y < M →
      |(t1 * x1 + t2 * x2 - y) / M| ≤ 3 * T.maxAbs + 2 := by
    intro t1 t2 x1 x2 y ht1 ht2 hx1 hx1' hx2 hx2' hy hy'
    have hT_nn : 0 ≤ T.maxAbs := le_trans (abs_nonneg _) ht1
    have hnum : |t1 * x1 + t2 * x2 - y| ≤ (2 * T.maxAbs + 1) * M := by
      have h1 : |t1 * x1| ≤ T.maxAbs * M := by
        rw [abs_mul, abs_of_nonneg hx1]; nlinarith
      have h2 : |t2 * x2| ≤ T.maxAbs * M := by
        rw [abs_mul, abs_of_nonneg hx2]; nlinarith
      have h3 : |y| ≤ M := by rw [abs_of_nonneg hy]; omega
      have htri1 := abs_sub (t1 * x1 + t2 * x2) y
      have htri2 := abs_add_le (t1 * x1) (t2 * x2)
      linarith
    have hrem := Int.mul_ediv_add_emod (t1 * x1 + t2 * x2 - y) M
    have hmlo := Int.emod_nonneg (t1 * x1 + t2 * x2 - y) (ne_of_gt hM)
    have hmhi := Int.emod_lt_of_pos (t1 * x1 + t2 * x2 - y) hM
    have hmq : M * |(t1 * x1 + t2 * x2 - y) / M| ≤ (2 * T.maxAbs + 2) * M := by
      have heq : M * ((t1 * x1 + t2 * x2 - y) / M) =
          (t1 * x1 + t2 * x2 - y) - (t1 * x1 + t2 * x2 - y) % M := by linarith
      have habs : M * |(t1 * x1 + t2 * x2 - y) / M| = |M * ((t1 * x1 + t2 * x2 - y) / M)| := by
        rw [abs_mul, abs_of_pos hM]
      rw [habs, heq]
      have htri := abs_sub (t1 * x1 + t2 * x2 - y) ((t1 * x1 + t2 * x2 - y) % M)
      rw [abs_of_nonneg hmlo] at htri
      linarith
    nlinarith
  have ht11 : |T.t11| ≤ T.maxAbs := le_max_left _ _
  have ht12 : |T.t12| ≤ T.maxAbs := le_trans (le_max_left _ _) (le_max_right _ _)
  have ht21 : |T.t21| ≤ T.maxAbs :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have ht22 : |T.t22| ≤ T.maxAbs :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  set R1 := P.reps[idx]'hidx
  set R2 := R1.applyStep T
  have hqu := hq_le T.t11 T.t21 (R1.u % M) (R1.r % M) (R2.u % M) ht11 ht21
    (Int.emod_nonneg _ (ne_of_gt hM)) (Int.emod_lt_of_pos _ hM)
    (Int.emod_nonneg _ (ne_of_gt hM)) (Int.emod_lt_of_pos _ hM)
    (Int.emod_nonneg _ (ne_of_gt hM)) (Int.emod_lt_of_pos _ hM)
  have hqv := hq_le T.t11 T.t21 (R1.v % M) (R1.s % M) (R2.v % M) ht11 ht21
    (Int.emod_nonneg _ (ne_of_gt hM)) (Int.emod_lt_of_pos _ hM)
    (Int.emod_nonneg _ (ne_of_gt hM)) (Int.emod_lt_of_pos _ hM)
    (Int.emod_nonneg _ (ne_of_gt hM)) (Int.emod_lt_of_pos _ hM)
  have hqr := hq_le T.t12 T.t22 (R1.u % M) (R1.r % M) (R2.r % M) ht12 ht22
    (Int.emod_nonneg _ (ne_of_gt hM)) (Int.emod_lt_of_pos _ hM)
    (Int.emod_nonneg _ (ne_of_gt hM)) (Int.emod_lt_of_pos _ hM)
    (Int.emod_nonneg _ (ne_of_gt hM)) (Int.emod_lt_of_pos _ hM)
  have hqs := hq_le T.t12 T.t22 (R1.v % M) (R1.s % M) (R2.s % M) ht12 ht22
    (Int.emod_nonneg _ (ne_of_gt hM)) (Int.emod_lt_of_pos _ hM)
    (Int.emod_nonneg _ (ne_of_gt hM)) (Int.emod_lt_of_pos _ hM)
    (Int.emod_nonneg _ (ne_of_gt hM)) (Int.emod_lt_of_pos _ hM)
  dsimp only [FormRep.toResState]
  omega

/-- Index of the last node in `P`. -/
def DagPrefix.lastIdx {D M : ℤ} (P : DagPrefix D M) : ℕ := P.reps.length - 1

theorem DagPrefix.lastIdx_lt {D M : ℤ} (P : DagPrefix D M) : P.lastIdx < P.reps.length := by
  unfold lastIdx; have := P.hne; omega

theorem DagPrefix.pushUnim_length {D M : ℤ} (hM : 0 < M) (P : DagPrefix D M)
    (idx : ℕ) (hidx : idx < P.reps.length) (T : SL2Step) :
    (P.pushUnim hM idx hidx T).reps.length = P.reps.length + 1 := by
  simp [DagPrefix.pushUnim]

theorem DagPrefix.pushUnim_last {D M : ℤ} (hM : 0 < M) (P : DagPrefix D M)
    (idx : ℕ) (hidx : idx < P.reps.length) (T : SL2Step) :
    (P.pushUnim hM idx hidx T).reps[(P.pushUnim hM idx hidx T).lastIdx]'
      (P.pushUnim hM idx hidx T).lastIdx_lt =
    (P.reps[idx]'hidx).applyStep T := by
  simp [DagPrefix.pushUnim, DagPrefix.lastIdx]

/-- Append a sequence of unimodular steps starting from parent `idx`, returning the new prefix. -/
def DagPrefix.pushUnimList {D M : ℤ} (hM : 0 < M) :
    (P : DagPrefix D M) → (idx : ℕ) → idx < P.reps.length → List SL2Step → DagPrefix D M
  | P, _, _, [] => P
  | P, idx, hidx, T :: ts =>
    let P1 := P.pushUnim hM idx hidx T
    DagPrefix.pushUnimList hM P1 P1.lastIdx P1.lastIdx_lt ts

theorem DagPrefix.pushUnimList_length {D M : ℤ} (hM : 0 < M)
    (P : DagPrefix D M) (idx : ℕ) (hidx : idx < P.reps.length) (ts : List SL2Step) :
    (P.pushUnimList hM idx hidx ts).reps.length = P.reps.length + ts.length := by
  induction ts generalizing P idx with
  | nil => simp [DagPrefix.pushUnimList]
  | cons T ts ih =>
    simp only [DagPrefix.pushUnimList, List.length_cons]
    rw [ih, DagPrefix.pushUnim_length]; omega

theorem DagPrefix.pushUnimList_last {D M : ℤ} (hM : 0 < M)
    (P : DagPrefix D M) (idx : ℕ) (hidx : idx < P.reps.length)
    (ts : List SL2Step) (hne : ts ≠ []) :
    (P.pushUnimList hM idx hidx ts).reps[(P.pushUnimList hM idx hidx ts).lastIdx]'
      (P.pushUnimList hM idx hidx ts).lastIdx_lt =
    (P.reps[idx]'hidx).applySteps ts := by
  induction ts generalizing P idx with
  | nil => exact absurd rfl hne
  | cons T ts ih =>
    cases ts with
    | nil =>
      simp only [DagPrefix.pushUnimList, FormRep.applySteps]
      exact P.pushUnim_last hM idx hidx T
    | cons T2 ts2 =>
      set P1 := P.pushUnim hM idx hidx T
      have h1 := ih P1 P1.lastIdx P1.lastIdx_lt (List.cons_ne_nil _ _)
      rw [P.pushUnim_last hM idx hidx T] at h1
      exact h1

/-- Append a composition node (tag 2) composing `P.reps[idx1]` and `P.reps[idx2]` using
a `ComposeWitness W` with `g * gInv - M * qgInv = 1` and `(compose W).f.a ≠ 0`. -/
def DagPrefix.pushCompose {D M : ℤ} (hM : 0 < M) (P : DagPrefix D M)
    (idx1 idx2 : ℕ) (h1 : idx1 < P.reps.length) (h2 : idx2 < P.reps.length)
    (W : ComposeWitness (P.reps[idx1]'h1) (P.reps[idx2]'h2))
    (gInv qgInv : ℤ) (hginv : M * qgInv = W.g * gInv - 1)
    (ha3_ne : (FormRep.compose W).f.a ≠ 0) : DagPrefix D M :=
  let R1 := P.reps[idx1]'h1
  let R2 := P.reps[idx2]'h2
  let R3 := FormRep.compose W
  let st1 := R1.toResState M
  let st2 := R2.toResState M
  let st3 := R3.toResState M
  let qu3 := (gInv * (st1.uBar * st2.uBar + D * (st1.vBar * st2.vBar)) - st3.uBar) / M
  let qv3 := (gInv * (st1.uBar * st2.vBar + st1.vBar * st2.uBar) - st3.vBar) / M
  let qr3 := ((W.w1 * (st1.uBar * st2.rBar + D * (st1.vBar * st2.sBar)) +
               W.w2 * (st1.rBar * st2.uBar + D * (st1.sBar * st2.vBar)) +
               W.w3 * (st1.rBar * st2.rBar + D * (st1.sBar * st2.sBar))) - st3.rBar) / M
  let qs3 := ((W.w1 * (st1.uBar * st2.sBar + st1.vBar * st2.rBar) +
               W.w2 * (st1.rBar * st2.vBar + st1.sBar * st2.uBar) +
               W.w3 * (st1.rBar * st2.sBar + st1.sBar * st2.rBar)) - st3.sBar) / M
  let step : LagariasStepData :=
    ⟨2, idx1, idx2, W.g, gInv, qgInv, W.w1, W.w2, W.w3, W.qa1, W.qa2, W.qb12, qu3, qv3, qr3, qs3⟩
  let stMax := (formResStateToWords st3).map (fun w => |w|) |>.foldr max 0
  let stepMax := (step.toWords).map (fun w => |w|) |>.foldr max 0
  let newMax := max P.maxAbs (max stMax stepMax)
  have hfold_le : ∀ (l : List ℤ) (w : ℤ), w ∈ l → |w| ≤ (l.map (fun x => |x|)).foldr max 0 := by
    intro l w hw
    induction l with
    | nil => exact absurd hw (List.not_mem_nil)
    | cons a t ih =>
      simp only [List.map_cons, List.foldr_cons]
      rcases List.mem_cons.mp hw with rfl | hmem
      · exact le_max_left _ _
      · exact le_trans (ih hmem) (le_max_right _ _)
  { reps := P.reps ++ [R3]
    steps := P.steps ++ [step]
    maxAbs := newMax
    hmax_nn := le_trans P.hmax_nn (le_max_left _ _)
    hlen := by simp [P.hlen]
    hne := by simp
    hvalid := by
      intro i hi
      rw [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < P.reps.length
      · have hrep : (P.reps ++ [R3])[i]'(by simp; omega) = P.reps[i]'hlt :=
          List.getElem_append_left hlt
        have hstep : (P.steps ++ [step])[i]'(by simp [P.hlen]; omega) =
            P.steps[i]'(by rw [P.hlen]; exact hlt) :=
          List.getElem_append_left (by rw [P.hlen]; exact hlt)
        rw [hrep, hstep, List.map_append]
        exact lagariasStepValid_append (P.hvalid i hlt)
      · have hi_eq : i = P.reps.length := by omega
        subst hi_eq
        have hrep : (P.reps ++ [R3])[P.reps.length]'(by simp) = R3 := by simp
        have hstep : (P.steps ++ [step])[P.reps.length]'(by simp [P.hlen]) = step := by
          simp [P.hlen]
        rw [hrep, hstep, List.map_append]
        refine Or.inr (Or.inr ⟨rfl, h1, h2, st1, st2, ?_, ?_, ?_⟩)
        · rw [List.getElem?_append_left (by simp; exact h1), List.getElem?_map,
            List.getElem?_eq_getElem h1]; rfl
        · rw [List.getElem?_append_left (by simp; exact h2), List.getElem?_map,
            List.getElem?_eq_getElem h2]; rfl
        · have hu1 : st1.uBar ≡ R1.u [ZMOD M] := Int.mod_modEq _ _
          have hv1 : st1.vBar ≡ R1.v [ZMOD M] := Int.mod_modEq _ _
          have hr1 : st1.rBar ≡ R1.r [ZMOD M] := Int.mod_modEq _ _
          have hs1 : st1.sBar ≡ R1.s [ZMOD M] := Int.mod_modEq _ _
          have hu2 : st2.uBar ≡ R2.u [ZMOD M] := Int.mod_modEq _ _
          have hv2 : st2.vBar ≡ R2.v [ZMOD M] := Int.mod_modEq _ _
          have hr2 : st2.rBar ≡ R2.r [ZMOD M] := Int.mod_modEq _ _
          have hs2 : st2.sBar ≡ R2.s [ZMOD M] := Int.mod_modEq _ _
          have hu3 : st3.uBar ≡ R3.u [ZMOD M] := Int.mod_modEq _ _
          have hv3 : st3.vBar ≡ R3.v [ZMOD M] := Int.mod_modEq _ _
          have hr3 : st3.rBar ≡ R3.r [ZMOD M] := Int.mod_modEq _ _
          have hs3 : st3.sBar ≡ R3.s [ZMOD M] := Int.mod_modEq _ _
          have hginv_mod : W.g * gInv ≡ 1 [ZMOD M] := by
            rw [Int.modEq_iff_dvd]
            exact ⟨-qgInv, by linarith⟩
          refine ⟨W.hg_ne, ha3_ne, hginv, W.hbez, W.hqa1, W.hqa2, W.hqb12, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · change W.g * W.g * (W.qa1 * W.qa2) = R1.f.a * R2.f.a
            rw [← W.hqa1, ← W.hqa2]; ring
          · exact FormRep.compose_g_mul_beta W
          · have hd := R3.disc; dsimp only [st3, FormRep.toResState]; linarith
          · apply mul_ediv_of_dvd
            have hcong : gInv * (st1.uBar * st2.uBar + D * (st1.vBar * st2.vBar)) ≡ st3.uBar [ZMOD M] := by
              have hA : st1.uBar * st2.uBar + D * (st1.vBar * st2.vBar) ≡
                  R1.u * R2.u + D * (R1.v * R2.v) [ZMOD M] :=
                (hu1.mul hu2).add ((hv1.mul hv2).mul_left D)
              rw [← FormRep.compose_g_mul_u W] at hA
              have hB : gInv * (W.g * R3.u) = (W.g * gInv) * R3.u := by ring
              have hC : gInv * (W.g * R3.u) ≡ R3.u [ZMOD M] := by
                rw [hB]; simpa using hginv_mod.mul_right R3.u
              exact ((hA.mul_left gInv).trans hC).trans hu3.symm
            exact Int.modEq_iff_dvd.mp hcong.symm
          · apply mul_ediv_of_dvd
            have hcong : gInv * (st1.uBar * st2.vBar + st1.vBar * st2.uBar) ≡ st3.vBar [ZMOD M] := by
              have hA : st1.uBar * st2.vBar + st1.vBar * st2.uBar ≡
                  R1.u * R2.v + R1.v * R2.u [ZMOD M] :=
                (hu1.mul hv2).add (hv1.mul hu2)
              rw [← FormRep.compose_g_mul_v W] at hA
              have hB : gInv * (W.g * R3.v) = (W.g * gInv) * R3.v := by ring
              have hC : gInv * (W.g * R3.v) ≡ R3.v [ZMOD M] := by
                rw [hB]; simpa using hginv_mod.mul_right R3.v
              exact ((hA.mul_left gInv).trans hC).trans hv3.symm
            exact Int.modEq_iff_dvd.mp hcong.symm
          · apply mul_ediv_of_dvd
            have hcong :
                W.w1 * (st1.uBar * st2.rBar + D * (st1.vBar * st2.sBar)) +
                W.w2 * (st1.rBar * st2.uBar + D * (st1.sBar * st2.vBar)) +
                W.w3 * (st1.rBar * st2.rBar + D * (st1.sBar * st2.sBar)) ≡ st3.rBar [ZMOD M] := by
              have hA : W.w1 * (st1.uBar * st2.rBar + D * (st1.vBar * st2.sBar)) +
                  W.w2 * (st1.rBar * st2.uBar + D * (st1.sBar * st2.vBar)) +
                  W.w3 * (st1.rBar * st2.rBar + D * (st1.sBar * st2.sBar)) ≡ R3.r [ZMOD M] :=
                ((((hu1.mul hr2).add ((hv1.mul hs2).mul_left D)).mul_left W.w1).add
                  (((hr1.mul hu2).add ((hs1.mul hv2).mul_left D)).mul_left W.w2)).add
                  (((hr1.mul hr2).add ((hs1.mul hs2).mul_left D)).mul_left W.w3)
              exact hA.trans hr3.symm
            exact Int.modEq_iff_dvd.mp hcong.symm
          · apply mul_ediv_of_dvd
            have hcong :
                W.w1 * (st1.uBar * st2.sBar + st1.vBar * st2.rBar) +
                W.w2 * (st1.rBar * st2.vBar + st1.sBar * st2.uBar) +
                W.w3 * (st1.rBar * st2.sBar + st1.sBar * st2.rBar) ≡ st3.sBar [ZMOD M] := by
              have hA : W.w1 * (st1.uBar * st2.sBar + st1.vBar * st2.rBar) +
                  W.w2 * (st1.rBar * st2.vBar + st1.sBar * st2.uBar) +
                  W.w3 * (st1.rBar * st2.sBar + st1.sBar * st2.rBar) ≡ R3.s [ZMOD M] :=
                ((((hu1.mul hs2).add (hv1.mul hr2)).mul_left W.w1).add
                  (((hr1.mul hv2).add (hs1.mul hu2)).mul_left W.w2)).add
                  (((hr1.mul hs2).add (hs1.mul hr2)).mul_left W.w3)
              exact hA.trans hs3.symm
            exact Int.modEq_iff_dvd.mp hcong.symm
    hbound := by
      intro i hi
      rw [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < P.reps.length
      · have hrep : (P.reps ++ [R3])[i]'(by simp; omega) = P.reps[i]'hlt :=
          List.getElem_append_left hlt
        have hstep : (P.steps ++ [step])[i]'(by simp [P.hlen]; omega) =
            P.steps[i]'(by rw [P.hlen]; exact hlt) :=
          List.getElem_append_left (by rw [P.hlen]; exact hlt)
        rw [hrep, hstep]
        obtain ⟨hb1, hb2⟩ := P.hbound i hlt
        exact ⟨fun w hw => le_trans (hb1 w hw) (le_max_left _ _),
               fun w hw => le_trans (hb2 w hw) (le_max_left _ _)⟩
      · have hi_eq : i = P.reps.length := by omega
        subst hi_eq
        have hrep : (P.reps ++ [R3])[P.reps.length]'(by simp) = R3 := by simp
        have hstep : (P.steps ++ [step])[P.reps.length]'(by simp [P.hlen]) = step := by
          simp [P.hlen]
        rw [hrep, hstep]
        exact ⟨fun w hw => le_trans (hfold_le _ w hw) (le_trans (le_max_left _ _) (le_max_right _ _)),
               fun w hw => le_trans (hfold_le _ w hw) (le_trans (le_max_right _ _) (le_max_right _ _))⟩ }

theorem DagPrefix.pushCompose_length {D M : ℤ} (hM : 0 < M) (P : DagPrefix D M)
    (idx1 idx2 : ℕ) (h1 : idx1 < P.reps.length) (h2 : idx2 < P.reps.length)
    (W : ComposeWitness (P.reps[idx1]'h1) (P.reps[idx2]'h2))
    (gInv qgInv : ℤ) (hginv : M * qgInv = W.g * gInv - 1)
    (ha3_ne : (FormRep.compose W).f.a ≠ 0) :
    (P.pushCompose hM idx1 idx2 h1 h2 W gInv qgInv hginv ha3_ne).reps.length =
      P.reps.length + 1 := by
  simp [DagPrefix.pushCompose]

theorem DagPrefix.pushCompose_last {D M : ℤ} (hM : 0 < M) (P : DagPrefix D M)
    (idx1 idx2 : ℕ) (h1 : idx1 < P.reps.length) (h2 : idx2 < P.reps.length)
    (W : ComposeWitness (P.reps[idx1]'h1) (P.reps[idx2]'h2))
    (gInv qgInv : ℤ) (hginv : M * qgInv = W.g * gInv - 1)
    (ha3_ne : (FormRep.compose W).f.a ≠ 0) :
    (P.pushCompose hM idx1 idx2 h1 h2 W gInv qgInv hginv ha3_ne).reps[(P.pushCompose hM idx1 idx2 h1 h2 W gInv qgInv hginv ha3_ne).lastIdx]'(P.pushCompose hM idx1 idx2 h1 h2 W gInv qgInv hginv ha3_ne).lastIdx_lt =
    FormRep.compose W := by
  simp [DagPrefix.pushCompose, DagPrefix.lastIdx]

/-! ### 3. Binary exponentiation of principal units `(1, 0, -D)` -/

/-- Exact power of a principal unit `(U, V)` (`U² - D V² = 1`) in `ℤ[√D]`. -/
def pellPow (D U V : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let (u, v) := pellPow D U V n
    (u * U + D * v * V, u * V + v * U)

theorem pellPow_add (D U V : ℤ) (m n : ℕ) :
    pellPow D U V (m + n) =
      ((pellPow D U V m).1 * (pellPow D U V n).1 + D * (pellPow D U V m).2 * (pellPow D U V n).2,
       (pellPow D U V m).1 * (pellPow D U V n).2 + (pellPow D U V m).2 * (pellPow D U V n).1) := by
  induction n with
  | zero => simp [pellPow]
  | succ n ih =>
    rw [← Nat.add_assoc, pellPow, ih, pellPow]
    ext <;> dsimp only <;> ring

/-- Compose two principal `FormRep D` nodes (`f = (1, 0, -D)`) via `principComposeWitness`. -/
def DagPrefix.pushPrincipMul {D M : ℤ} (hM : 0 < M) (P : DagPrefix D M)
    (idx1 idx2 : ℕ) (h1 : idx1 < P.reps.length) (h2 : idx2 < P.reps.length)
    (ha1 : (P.reps[idx1]'h1).f.a = 1) (ha2 : (P.reps[idx2]'h2).f.a = 1) : DagPrefix D M :=
  P.pushCompose hM idx1 idx2 h1 h2
    (principComposeWitness (P.reps[idx1]'h1) (P.reps[idx2]'h2) ha1)
    1 0 (by simp [principComposeWitness])
    (by simp [FormRep.compose, principComposeWitness, ha2])

/-- Bound on `maxAbs` of `pushPrincipMul` when both parents have `f = (1, 0, -D)`. -/
theorem DagPrefix.pushPrincipMul_maxAbs_le {D M : ℤ} (hD : 0 < D) (hM : 0 < M)
    (P : DagPrefix D M) (idx1 idx2 : ℕ) (h1 : idx1 < P.reps.length) (h2 : idx2 < P.reps.length)
    (hf1 : (P.reps[idx1]'h1).f = ⟨1, 0, -D⟩) (hf2 : (P.reps[idx2]'h2).f = ⟨1, 0, -D⟩) :
    (P.pushPrincipMul hM idx1 idx2 h1 h2 (by rw [hf1]) (by rw [hf2])).maxAbs ≤
      max P.maxAbs (2 * (D + 2) * (M + 1) ^ 2 + 4) := by
  unfold DagPrefix.pushPrincipMul DagPrefix.pushCompose
  dsimp only
  have hfold_all : ∀ (l : List ℤ) (B : ℤ), 0 ≤ B → (∀ w ∈ l, |w| ≤ B) →
      (l.map (fun x => |x|)).foldr max 0 ≤ B := by
    intro l B hB hall
    induction l with
    | nil => exact hB
    | cons a t ih =>
      simp only [List.map_cons, List.foldr_cons]
      exact max_le (hall a (List.mem_cons_self ..)) (ih fun w hw => hall w (List.mem_cons_of_mem _ hw))
  set B := 2 * (D + 2) * (M + 1) ^ 2 + 4
  have hB_nn : 0 ≤ B := by dsimp only [B]; nlinarith
  have hmod_le : ∀ x : ℤ, |x % M| ≤ M := fun x => by
    rw [abs_of_nonneg (Int.emod_nonneg x (ne_of_gt hM))]
    exact le_of_lt (Int.emod_lt_of_pos x hM)
  have h1a : (P.reps[idx1]'h1).f.a = 1 := by rw [hf1]
  have h1b : (P.reps[idx1]'h1).f.beta = 0 := by rw [hf1]
  have h1c : (P.reps[idx1]'h1).f.c = -D := by rw [hf1]
  have h2a : (P.reps[idx2]'h2).f.a = 1 := by rw [hf2]
  have h2b : (P.reps[idx2]'h2).f.beta = 0 := by rw [hf2]
  have h2c : (P.reps[idx2]'h2).f.c = -D := by rw [hf2]
  apply max_le (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  apply max_le
  · apply hfold_all _ B hB_nn
    intro w hw
    simp only [FormRep.toResState, formResStateToWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    have hf3_eq : (FormRep.compose (principComposeWitness (P.reps[idx1]'h1) (P.reps[idx2]'h2) (by rw [hf1]))).f = ⟨1, 0, -D⟩ := by
      rw [FormRep.compose_princip_f _ _ (by rw [hf1]) h1b]; exact hf2
    have hM2 : 4 ≤ (M + 1) ^ 2 := by nlinarith
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hf3_eq]; simp only [abs_one]; dsimp only [B]; nlinarith
    · rw [hf3_eq]; simp only [abs_zero]; exact hB_nn
    · rw [hf3_eq]; simp only [abs_neg, abs_of_pos hD]; dsimp only [B]; nlinarith
    all_goals exact le_trans (hmod_le _) (by dsimp only [B]; nlinarith)
  · apply hfold_all _ B hB_nn
    intro w hw
    simp only [LagariasStepData.toWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    have hM2 : 4 ≤ (M + 1) ^ 2 := by nlinarith
    have hq_quad : ∀ x1 x2 y1 y2 z : ℤ, |x1| ≤ M → |x2| ≤ M → |y1| ≤ M → |y2| ≤ M → |z| ≤ M →
        |(1 * (x1 * x2 + D * (y1 * y2)) - z) / M| ≤ B := by
      intro x1 x2 y1 y2 z hx1 hx2 hy1 hy2 hz
      apply le_trans (abs_ediv_le_abs hM)
      have h1' : |x1 * x2| ≤ M ^ 2 := by rw [abs_mul]; nlinarith [abs_nonneg x1, abs_nonneg x2]
      have h2' : |y1 * y2| ≤ M ^ 2 := by rw [abs_mul]; nlinarith [abs_nonneg y1, abs_nonneg y2]
      have h3' : |D * (y1 * y2)| ≤ D * M ^ 2 := by rw [abs_mul, abs_of_pos hD]; nlinarith
      have h4' : |x1 * x2 + D * (y1 * y2)| ≤ (D + 1) * M ^ 2 :=
        le_trans (abs_add_le _ _) (by linarith)
      have h5' : |1 * (x1 * x2 + D * (y1 * y2)) - z| ≤ (D + 1) * M ^ 2 + M := by
        rw [one_mul]; exact le_trans (abs_sub _ _) (by linarith)
      dsimp only [B]; nlinarith
    have hq_quad2 : ∀ x1 x2 y1 y2 z : ℤ, |x1| ≤ M → |x2| ≤ M → |y1| ≤ M → |y2| ≤ M → |z| ≤ M →
        |(1 * (x1 * x2 + y1 * y2) - z) / M| ≤ B := by
      intro x1 x2 y1 y2 z hx1 hx2 hy1 hy2 hz
      apply le_trans (abs_ediv_le_abs hM)
      have h1' : |x1 * x2| ≤ M ^ 2 := by rw [abs_mul]; nlinarith [abs_nonneg x1, abs_nonneg x2]
      have h2' : |y1 * y2| ≤ M ^ 2 := by rw [abs_mul]; nlinarith [abs_nonneg y1, abs_nonneg y2]
      have h4' : |x1 * x2 + y1 * y2| ≤ 2 * M ^ 2 := le_trans (abs_add_le _ _) (by linarith)
      have h5' : |1 * (x1 * x2 + y1 * y2) - z| ≤ 2 * M ^ 2 + M := by
        rw [one_mul]; exact le_trans (abs_sub _ _) (by linarith)
      dsimp only [B]; nlinarith
    dsimp only [principComposeWitness, FormRep.toResState] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [abs_of_pos (by norm_num : (0 : ℤ) < 2)]; dsimp only [B]; nlinarith
    · simp only [abs_one]; dsimp only [B]; nlinarith
    · simp only [abs_one]; dsimp only [B]; nlinarith
    · simp only [abs_zero]; exact hB_nn
    · simp only [abs_one]; dsimp only [B]; nlinarith
    · simp only [abs_zero]; exact hB_nn
    · simp only [abs_zero]; exact hB_nn
    · simp only [abs_one]; dsimp only [B]; nlinarith
    · rw [h2a]; simp only [abs_one]; dsimp only [B]; nlinarith
    · rw [h1b, h2b]; simp only [add_zero, abs_zero]; exact hB_nn
    · exact hq_quad _ _ _ _ _ (hmod_le _) (hmod_le _) (hmod_le _) (hmod_le _) (hmod_le _)
    · exact hq_quad2 _ _ _ _ _ (hmod_le _) (hmod_le _) (hmod_le _) (hmod_le _) (hmod_le _)
    · rw [zero_mul, zero_mul, add_zero, add_zero]
      exact hq_quad _ _ _ _ _ (hmod_le _) (hmod_le _) (hmod_le _) (hmod_le _) (hmod_le _)
    · rw [zero_mul, zero_mul, add_zero, add_zero]
      exact hq_quad2 _ _ _ _ _ (hmod_le _) (hmod_le _) (hmod_le _) (hmod_le _) (hmod_le _)

/-- Binary exponentiation of a principal unit node `idxU` (`f = (1, 0, -D)`, `(u, v) = (U, V)`)
to any exponent `e : ℕ`, adding at most `2 * Nat.log 2 e + 2` nodes and preserving
`maxAbs ≤ max P.maxAbs (2 * (D + 2) * (M + 1)^2 + 4)`. -/
theorem exists_buildPrincipPow {D M : ℤ} (hD : 0 < D) (hM : 0 < M)
    (P : DagPrefix D M) (idx0 idxU : ℕ)
    (h0 : idx0 < P.reps.length) (hU : idxU < P.reps.length)
    (hf0 : (P.reps[idx0]'h0).f = ⟨1, 0, -D⟩)
    (hu0 : (P.reps[idx0]'h0).u = 1) (hv0 : (P.reps[idx0]'h0).v = 0)
    (hfU : (P.reps[idxU]'hU).f = ⟨1, 0, -D⟩)
    (e : ℕ) :
    ∃ (P' : DagPrefix D M) (idxOut : ℕ) (hout : idxOut < P'.reps.length)
      (hge : P.reps.length ≤ P'.reps.length),
      P'.reps.length ≤ P.reps.length + 2 * Nat.log 2 e + 2 ∧
      P'.maxAbs ≤ max P.maxAbs (2 * (D + 2) * (M + 1) ^ 2 + 4) ∧
      (P'.reps[idxOut]'hout).f = ⟨1, 0, -D⟩ ∧
      (P'.reps[idxOut]'hout).u = (pellPow D (P.reps[idxU]'hU).u (P.reps[idxU]'hU).v e).1 ∧
      (P'.reps[idxOut]'hout).v = (pellPow D (P.reps[idxU]'hU).u (P.reps[idxU]'hU).v e).2 ∧
      (∀ j (hj : j < P.reps.length), P'.reps[j]'(lt_of_lt_of_le hj hge) = P.reps[j]'hj) := by
  set U := (P.reps[idxU]'hU).u
  set V := (P.reps[idxU]'hU).v
  induction e using Nat.strongRecOn with
  | ind e ih =>
    by_cases he0 : e = 0
    · subst he0
      exact ⟨P, idx0, h0, le_refl _, by omega, le_max_left _ _, hf0, hu0, hv0, fun _ _ => rfl⟩
    · by_cases he1 : e = 1
      · subst he1
        refine ⟨P, idxU, hU, le_refl _, by omega, le_max_left _ _, hfU, ?_, ?_, fun _ _ => rfl⟩
        · simp [pellPow, U]
        · simp [pellPow, V]
      · have hhalf_lt : e / 2 < e := Nat.div_lt_self (by omega) (by omega)
        obtain ⟨P1, idxH, hH, hge1, hlen1, hmax1, hfH, huH, hvH, hpres1⟩ := ih (e / 2) hhalf_lt
        have hU1 : idxU < P1.reps.length := by omega
        have hU1_eq : P1.reps[idxU]'hU1 = P.reps[idxU]'hU := hpres1 idxU hU
        -- Square `idxH` to get `2 * (e / 2)`
        set P2 := P1.pushPrincipMul hM idxH idxH hH hH (by rw [hfH]) (by rw [hfH])
        have hlen2 : P2.reps.length = P1.reps.length + 1 := P1.pushCompose_length ..
        have hmax2 : P2.maxAbs ≤ max P.maxAbs (2 * (D + 2) * (M + 1) ^ 2 + 4) := by
          have := P1.pushPrincipMul_maxAbs_le hD hM idxH idxH hH hH hfH hfH
          exact le_trans this (max_le hmax1 (le_max_right _ _))
        have hlast2 : P2.reps[P2.lastIdx]'P2.lastIdx_lt =
            FormRep.compose (principComposeWitness (P1.reps[idxH]'hH) (P1.reps[idxH]'hH) (by rw [hfH])) :=
          P1.pushCompose_last hM idxH idxH hH hH
            (principComposeWitness (P1.reps[idxH]'hH) (P1.reps[idxH]'hH) (by rw [hfH]))
            1 0 (by simp [principComposeWitness])
            (by simp [FormRep.compose, principComposeWitness, hfH])
        have hf2 : (P2.reps[P2.lastIdx]'P2.lastIdx_lt).f = ⟨1, 0, -D⟩ := by
          rw [hlast2]
          rw [FormRep.compose_princip_f _ _ (by rw [hfH]) (by rw [hfH])]
          exact hfH
        have hu2 : (P2.reps[P2.lastIdx]'P2.lastIdx_lt).u = (pellPow D U V (e / 2 + e / 2)).1 := by
          rw [hlast2, pellPow_add]
          have hgu := FormRep.compose_g_mul_u (principComposeWitness (P1.reps[idxH]'hH) (P1.reps[idxH]'hH) (by rw [hfH]))
          change 1 * (FormRep.compose (principComposeWitness (P1.reps[idxH]'hH) (P1.reps[idxH]'hH) (by rw [hfH]))).u = _ at hgu
          rw [one_mul] at hgu
          rw [hgu, huH, hvH]; ring
        have hv2 : (P2.reps[P2.lastIdx]'P2.lastIdx_lt).v = (pellPow D U V (e / 2 + e / 2)).2 := by
          rw [hlast2, pellPow_add]
          have hgv := FormRep.compose_g_mul_v (principComposeWitness (P1.reps[idxH]'hH) (P1.reps[idxH]'hH) (by rw [hfH]))
          change 1 * (FormRep.compose (principComposeWitness (P1.reps[idxH]'hH) (P1.reps[idxH]'hH) (by rw [hfH]))).v = _ at hgv
          rw [one_mul] at hgv
          rw [hgv, huH, hvH]
        have hpres2 : ∀ j (hj : j < P.reps.length), P2.reps[j]'(by omega) = P.reps[j]'hj := by
          intro j hj
          have : P2.reps[j]'(by omega) = P1.reps[j]'(by omega) :=
            List.getElem_append_left (by omega)
          rw [this, hpres1 j hj]
        have hlog : Nat.log 2 (e / 2) + 1 ≤ Nat.log 2 e := by
          have h2le : 2 * (e / 2) ≤ e := by omega
          have hpos : 0 < e / 2 := by omega
          have hpow := Nat.pow_log_le_self 2 (ne_of_gt hpos)
          have hpow2 : 2 ^ (Nat.log 2 (e / 2) + 1) ≤ e := by rw [pow_succ']; omega
          exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hpow2
        by_cases heven : e % 2 = 0
        · have heq : e / 2 + e / 2 = e := by omega
          rw [heq] at hu2 hv2
          exact ⟨P2, P2.lastIdx, P2.lastIdx_lt, by omega, by omega, hmax2, hf2, hu2, hv2, hpres2⟩
        · have hU2 : idxU < P2.reps.length := by omega
          have hU2_eq : P2.reps[idxU]'hU2 = P.reps[idxU]'hU := hpres2 idxU hU
          have hfU2 : (P2.reps[idxU]'hU2).f = ⟨1, 0, -D⟩ := by rw [hU2_eq]; exact hfU
          set P3 := P2.pushPrincipMul hM P2.lastIdx idxU P2.lastIdx_lt hU2 (by rw [hf2]) (by rw [hfU2])
          have hlen3 : P3.reps.length = P2.reps.length + 1 := P2.pushCompose_length ..
          have hmax3 : P3.maxAbs ≤ max P.maxAbs (2 * (D + 2) * (M + 1) ^ 2 + 4) := by
            have := P2.pushPrincipMul_maxAbs_le hD hM P2.lastIdx idxU P2.lastIdx_lt hU2 hf2 hfU2
            exact le_trans this (max_le hmax2 (le_max_right _ _))
          have hlast3 : P3.reps[P3.lastIdx]'P3.lastIdx_lt =
              FormRep.compose (principComposeWitness (P2.reps[P2.lastIdx]'P2.lastIdx_lt) (P2.reps[idxU]'hU2) (by rw [hf2])) :=
            P2.pushCompose_last hM P2.lastIdx idxU P2.lastIdx_lt hU2
              (principComposeWitness (P2.reps[P2.lastIdx]'P2.lastIdx_lt) (P2.reps[idxU]'hU2) (by rw [hf2]))
              1 0 (by simp [principComposeWitness])
              (by simp [FormRep.compose, principComposeWitness, hfU2])
          have hf3 : (P3.reps[P3.lastIdx]'P3.lastIdx_lt).f = ⟨1, 0, -D⟩ := by
            rw [hlast3]
            rw [FormRep.compose_princip_f _ _ (by rw [hf2]) (by rw [hf2])]
            exact hfU2
          have heq : e / 2 + e / 2 + 1 = e := by omega
          have hu3 : (P3.reps[P3.lastIdx]'P3.lastIdx_lt).u = (pellPow D U V e).1 := by
            rw [hlast3, ← heq, pellPow]
            have hgu := FormRep.compose_g_mul_u
              (principComposeWitness (P2.reps[P2.lastIdx]'P2.lastIdx_lt) (P2.reps[idxU]'hU2) (by rw [hf2]))
            change 1 * (FormRep.compose (principComposeWitness (P2.reps[P2.lastIdx]'P2.lastIdx_lt) (P2.reps[idxU]'hU2) (by rw [hf2]))).u = _ at hgu
            rw [one_mul] at hgu
            rw [hgu, hu2, hv2, hU2_eq]; dsimp only [U, V]; ring
          have hv3 : (P3.reps[P3.lastIdx]'P3.lastIdx_lt).v = (pellPow D U V e).2 := by
            rw [hlast3, ← heq, pellPow]
            have hgv := FormRep.compose_g_mul_v
              (principComposeWitness (P2.reps[P2.lastIdx]'P2.lastIdx_lt) (P2.reps[idxU]'hU2) (by rw [hf2]))
            change 1 * (FormRep.compose (principComposeWitness (P2.reps[P2.lastIdx]'P2.lastIdx_lt) (P2.reps[idxU]'hU2) (by rw [hf2]))).v = _ at hgv
            rw [one_mul] at hgv
            rw [hgv, hu2, hv2, hU2_eq]
          have hpres3 : ∀ j (hj : j < P.reps.length), P3.reps[j]'(by omega) = P.reps[j]'hj := by
            intro j hj
            have : P3.reps[j]'(by omega) = P2.reps[j]'(by omega) :=
              List.getElem_append_left (by omega)
            rw [this, hpres2 j hj]
          exact ⟨P3, P3.lastIdx, P3.lastIdx_lt, by omega, by omega, hmax3, hf3, hu3, hv3, hpres3⟩

end Smale5
