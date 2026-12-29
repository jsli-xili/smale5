/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Paper.RationalReduction
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-! # The places at infinity of a rational parametrization

For a base-point-free parametrization `(A/C, B/C)`, the poles of the coordinates occur
precisely at the projective roots of `C`. The resulting bijection commutes with the action
of the absolute Galois group of ℚ.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.Paper.Places
open Polynomial
open scoped WithZero ComplexConjugate

abbrev K := AlgebraicNumbers
abbrev R := RatFunc K
abbrev G := K ≃ₐ[ℚ] K

abbrev chart (u : IntBivPoly) := toRatFuncQbar (dehomog u)
abbrev coord (u c : IntBivPoly) := chart u / chart c
def liftG (σ : G) : R ≃+* R :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv σ.toRingEquiv)

/-- The parameter `[1:0]` is represented by `none`. -/
def atPt : Option K → CurvePlace R
  | none => ratFuncPlaceInf
  | some t => ratFuncPlaceFin t

theorem atPt_bij : Function.Bijective atPt := by
  constructor
  · intro p q h
    cases p with
    | none =>
      cases q with
      | none => rfl
      | some a => exact (ratFuncPlaceFin_ne_inf a h.symm).elim
    | some b =>
      cases q with
      | none => exact (ratFuncPlaceFin_ne_inf b h).elim
      | some a => exact congrArg some (ratFuncPlaceFin_injective h)
  · intro v
    rcases ratFunc_place_eq_inf_or_fin v with h|⟨a,h⟩
    · exact ⟨none,h.symm⟩
    · exact ⟨some a,h.symm⟩

theorem lift_poly (σ : G) (p : K[X]) :
    liftG σ (algebraMap K[X] R p) = algebraMap K[X] R (p.map σ.toRingHom) := by
  unfold liftG
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap,Polynomial.mapEquiv_apply]
  rfl

theorem lift_const (σ : G) (a : K) :
    liftG σ (algebraMap K R a) = algebraMap K R (σ a) := by
  have h := lift_poly σ (C a)
  rw [Polynomial.map_C] at h
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_C] at h
  exact h

theorem lift_fixed (σ : G) (u : IntBivPoly) : liftG σ (chart u) = chart u := by
  have hh : σ.toRingHom.comp (Int.castRingHom K) = Int.castRingHom K := by ext; simp
  change liftG σ (algebraMap K[X] R ((dehomog u).map _)) = _
  rw [lift_poly,Polynomial.map_map,hh]
  rfl

theorem lift_val_pol (σ : G) (p : Option K) (f : K[X]) :
    (atPt (p.map σ)).1 (liftG σ (algebraMap K[X] R f)) =
      (atPt p).1 (algebraMap K[X] R f) := by
  by_cases hf : f = 0
  · simp [hf]
  have hf' : f.map σ.toRingHom ≠ 0 := by
    intro h
    exact hf (Polynomial.map_injective σ.toRingHom σ.injective (h.trans (Polynomial.map_zero _).symm))
  rw [lift_poly]
  cases p with
  | none =>
    simp only [Option.map_none,atPt]
    rw [ratFuncPlaceInf_toRat _ hf', ratFuncPlaceInf_toRat f hf,
      Polynomial.natDegree_map_eq_of_injective σ.injective]
  | some t =>
    simp only [Option.map_some,atPt]
    rw [ratFuncPlaceFin_toRat _ _ hf', ratFuncPlaceFin_toRat _ f hf,
        Polynomial.eq_rootMultiplicity_map (p := f) (f := σ.toRingHom) σ.injective t]
    rfl

theorem lift_val (σ : G) (p : Option K) (z : R) :
    (atPt (p.map σ)).1 (liftG σ z) = (atPt p).1 z := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective K[X] z
  rw [map_div₀,map_div₀,map_div₀,lift_val_pol,lift_val_pol]

variable {Ω : Type} [Field Ω] [Algebra K Ω]

def ExtendsAt (x y : Ω) (σ : G) (τ : Ω ≃+* Ω) : Prop :=
  (∀ a : K, τ (algebraMap K Ω a) = algebraMap K Ω (σ a)) ∧ τ x = x ∧ τ y = y

theorem ext_unique {x y : Ω} (gen : IntermediateField.adjoin K ({x,y} : Set Ω) = ⊤)
    {σ : G} {τ ρ : Ω ≃+* Ω} (h : ExtendsAt x y σ τ) (h' : ExtendsAt x y σ ρ) :
    τ = ρ := by
  apply RingEquiv.ext
  intro z
  have hz : z ∈ IntermediateField.adjoin K ({x,y} : Set Ω) := by rw [gen]; trivial
  refine IntermediateField.adjoin_induction K (p := fun t _ => τ t = ρ t) ?_ ?_ ?_ ?_ ?_ hz
  · intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | e
    · exact h.2.1.trans h'.2.1.symm
    · rw [Set.mem_singleton_iff.mp e, h.2.2,h'.2.2]
  · intro a; rw [h.1,h'.1]
  · intro a b _ _ ha hb; rw [map_add,map_add,ha,hb]
  · intro a _ ha; rw [map_inv₀,map_inv₀,ha]
  · intro a b _ _ ha hb; rw [map_mul,map_mul,ha,hb]

def transport (e : Ω ≃ₐ[K] R) (σ : G) : Ω ≃+* Ω :=
  e.toRingEquiv.trans ((liftG σ).trans e.symm.toRingEquiv)

theorem transport_spec {A B C : IntBivPoly} {x y : Ω}
    (e : Ω ≃ₐ[K] R) (ex : e x = coord A C) (ey : e y = coord B C) (σ : G) :
    ExtendsAt x y σ (transport e σ) := by
  have h (z : Ω) : transport e σ z = e.symm (liftG σ (e z)) := rfl
  refine ⟨?_,?_,?_⟩
  · intro a
    rw [h,AlgEquiv.commutes,lift_const,AlgEquiv.commutes]
  · rw [h,ex,coord,map_div₀,lift_fixed,lift_fixed]
    exact (congrArg e.symm ex.symm).trans (e.symm_apply_apply x)
  · rw [h,ey,coord,map_div₀,lift_fixed,lift_fixed]
    exact (congrArg e.symm ey.symm).trans (e.symm_apply_apply y)

section

def threshold (m : ℕ) (p : Option K) : ℤᵐ⁰ :=
  match p with
  | none => WithZero.exp (m:ℤ)
  | some _ => 1

theorem chart_nonzero {P : IntBivPoly} (h : dehomog P ≠ 0) :
    (dehomog P).map (Int.castRingHom K) ≠ 0 := by
  intro e
  exact h (Polynomial.map_injective _ Int.cast_injective (e.trans (Polynomial.map_zero _).symm))

theorem value_at {P : IntBivPoly} {m : ℕ} (hp : P.IsHomogeneous m)
    (p : Option K) :
    (atPt p).1 (chart P) ≤ threshold m p ∧
    ((atPt p).1 (chart P) < threshold m p ↔ p ∈ projRoots P) := by
  by_cases hz : P = 0
  · subst P
    have h : 0 < threshold m p := by
      cases p with
      | none => exact zero_lt_iff.mpr WithZero.coe_ne_zero
      | some _ => exact zero_lt_one
    have h0 : chart 0 = 0 := by simp [chart,toRatFuncQbar,dehomog]
    have hr : p ∈ projRoots 0 := by
      cases p <;> simp [projRoots,evalQbar,toAlgClosure]
    rw [h0,map_zero]
    exact ⟨h.le,iff_of_true h hr⟩
  have hn := chart_nonzero (dehomog_ne_zero hp hz)
  change (atPt p).1 (algebraMap K[X] R ((dehomog P).map (Int.castRingHom K))) ≤ _ ∧
    ((atPt p).1 (algebraMap K[X] R ((dehomog P).map (Int.castRingHom K))) < _ ↔ _)
  cases p with
  | none =>
    change _ ≤ WithZero.exp (m:ℤ) ∧ (_ < WithZero.exp (m:ℤ) ↔ evalQbar P 1 0 = 0)
    simp only [atPt]
    rw [ratFuncPlaceInf_toRat _ hn,WithZero.exp_le_exp,WithZero.exp_lt_exp,
        Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
        evalQbar_one_zero_eq_zero_iff hp hz]
    exact ⟨Int.ofNat_le.mpr (dehomog_natDegree_le hp),Int.ofNat_lt⟩
  | some t =>
    change _ ≤ 1 ∧ (_ < 1 ↔ evalQbar P t 1 = 0)
    simp only [atPt]
    rw [ratFuncPlaceFin_toRat t _ hn,← WithZero.exp_zero,WithZero.exp_le_exp,
      WithZero.exp_lt_exp,evalQbar_t_one_eq_aeval_dehomog]
    constructor
    · omega
    · have e : ((dehomog P).map (Int.castRingHom K)).IsRoot t ↔
          aeval t ((dehomog P).map (Int.castRingHom K)) = 0 := by
        simp [Polynomial.IsRoot,Polynomial.aeval_def,Polynomial.eval₂_id]
      rw [← e, ← Polynomial.rootMultiplicity_pos hn]
      omega

variable {F : IntBivPoly} {m H : ℕ}

def infinity {Ω : Type} [Field Ω] [Algebra K Ω] (x y : Ω) : Set (CurvePlace Ω) :=
  {v | 1 < v.1 x ∨ 1 < v.1 y}

theorem root_iff (p : Forms F m H) (q : Option K) :
    q ∈ projRoots p.C ↔ atPt q ∈ infinity (coord p.A p.C) (coord p.B p.C) := by
  have hi : chart p.C ≠ 0 :=
    fun h => chart_nonzero p.generic ((IsFractionRing.injective K[X] R) (h.trans (map_zero _).symm))
  have hc : 0 < (atPt q).1 (chart p.C) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hi)
  obtain ⟨ha,ra⟩ := value_at p.homA q
  obtain ⟨hb,rb⟩ := value_at p.homB q
  obtain ⟨_,rc⟩ := value_at p.homC q
  change _ ↔ 1 < (atPt q).1 (chart p.A / chart p.C) ∨ 1 < (atPt q).1 (chart p.B / chart p.C)
  rw [map_div₀,map_div₀,lt_div_iff₀ hc,lt_div_iff₀ hc,one_mul]
  constructor
  · intro h
    rcases p.free q h with nea|neb
    · exact Or.inl ((rc.mpr h).trans_le (not_lt.mp (mt ra.mp nea)))
    · exact Or.inr ((rc.mpr h).trans_le (not_lt.mp (mt rb.mp neb)))
  · rintro (h|h)
    · exact rc.mp (h.trans_le ha)
    · exact rc.mp (h.trans_le hb)

end

section

variable {F : IntBivPoly} {m H : ℕ} {Ω : Type} [Field Ω] [Algebra K Ω] {x y : Ω}

/-- The coordinates generate the function field over the algebraic closure. -/
structure Model (F : IntBivPoly) {Ω : Type} [Field Ω] [Algebra K Ω] (x y : Ω) : Prop where
  trans : Transcendental K x ∨ Transcendental K y
  gen : IntermediateField.adjoin K ({x,y} : Set Ω) = ⊤
  eqn : MvPolynomial.aeval ![x,y] (toAlgClosure F) = 0

theorem line_relation (hd : F.totalDegree ≤ 1) (h : Model F x y) :
    (coeffIJ F 0 0:Ω) + (coeffIJ F 1 0:Ω)*x + (coeffIJ F 0 1:Ω)*y = 0 := by
  have hon := h.eqn
  rw [line_eq hd] at hon
  simpa [toAlgClosure,varX,varY] using hon

theorem iso (h : Model F x y) (hf : IsAbsIrreducible F) (p : Forms F m H) :
    ∃ e : Ω ≃ₐ[K] R, e x = coord p.A p.C ∧ e y = coord p.B p.C := by
  let X' := coord p.A p.C
  let Y' := coord p.B p.C
  have h' : Model F X' Y' :=
    ⟨transcendental_or_of_adjoin_eq_top p.birational,p.birational,
      aeval_toAlgClosure_eq_zero_of_pullback3 le_rfl p.generic p.onCurve⟩
  by_cases hd : 2 ≤ F.totalDegree
  · obtain ⟨hx,hy⟩ := degrees_pos hf hd
    exact algEquiv_of_birational_param hf hx hy h.trans h.gen h.eqn h'.trans h'.gen h'.eqn
  have hd' : F.totalDegree ≤ 1 := by omega
  let : CharZero Ω := by
    refine ⟨fun i j h => ?_⟩
    exact_mod_cast (show (i : K) = (j : K) by
      apply (algebraMap K Ω).injective
      rw [map_natCast,map_natCast,h])
  let a := coeffIJ F 1 0
  let b := coeffIJ F 0 1
  let c := coeffIJ F 0 0
  have hD : a^2+b^2 ≠ 0 := sumsq_ne (line_coeff hd' hf)
  have he : (c:Ω) + a*x + b*y = 0 := line_relation hd' h
  have he' : (c:R) + a*X' + b*Y' = 0 := line_relation hd' h'
  obtain ⟨f,hf⟩ := field_from_line x y a b c hD he h.trans h.gen
  obtain ⟨g,hg⟩ := field_from_line X' Y' a b c hD he' h'.trans h'.gen
  let e := f.symm.trans g
  have h0 : e (b*x-a*y) = b*X'-a*Y' := by
    rw [← hf,← hg]
    exact congrArg g (f.symm_apply_apply ratFuncX)
  have h1 := congrArg e he
  simp only [map_sub,map_mul,map_add,map_intCast,map_zero] at h0 h1
  have hD' : (a:R)^2+(b:R)^2 ≠ 0 := by exact_mod_cast hD
  refine ⟨e,show e x = X' from ?_,show e y = Y' from ?_⟩
  · apply mul_left_cancel₀ hD'
    linear_combination (a:R)*h1 - (a:R)*he' + (b:R)*h0
  · apply mul_left_cancel₀ hD'
    linear_combination (b:R)*h1 - (b:R)*he' - (a:R)*h0

end

section

variable {Ω : Type} [Field Ω] [Algebra K Ω] {x y : Ω}
variable {F : IntBivPoly} {m H : ℕ} {p : Forms F m H}

/-- An automorphism extending `σ` and fixing `x` and `y` carries the place `v` to `w`. -/
def Moves (x y : Ω) (σ : G) (v w : CurvePlace Ω) : Prop :=
  ∃ τ : Ω ≃+* Ω, ExtendsAt x y σ τ ∧ ∀ z, w.1 (τ z) = v.1 z

/-- A rational place is fixed by every element of the absolute Galois group of ℚ. -/
def RationalAt (x y : Ω) (v : CurvePlace Ω) : Prop := ∀ σ : G, Moves x y σ v v

def pullPlace {L : Type} [Field L] [Algebra K L] (e : Ω ≃ₐ[K] L)
    (v : CurvePlace L) : CurvePlace Ω :=
  ⟨v.1.comap e.toRingHom, fun g => by
    obtain ⟨z,hz⟩ := v.2.1 g
    exact ⟨e.symm z, by change v.1 (e (e.symm z)) = g; rw [e.apply_symm_apply,hz]⟩,
   fun a ha => by
    change v.1 (e (algebraMap K Ω a)) = 1
    rw [e.commutes]; exact v.2.2 a ha⟩

theorem pull_bij {L : Type} [Field L] [Algebra K L] (e : Ω ≃ₐ[K] L) :
    Function.Bijective (pullPlace e) := by
  have inv {M N : Type} [Field M] [Field N] [Algebra K M] [Algebra K N]
      (f : M ≃ₐ[K] N) (v : CurvePlace N) : pullPlace f.symm (pullPlace f v) = v := by
    apply Subtype.ext
    apply Valuation.ext
    intro z
    change v.1 (f (f.symm z)) = v.1 z
    rw [f.apply_symm_apply]
  constructor
  · exact (show Function.LeftInverse (pullPlace e.symm) (pullPlace e) from inv e).injective
  · exact (show Function.RightInverse (pullPlace e.symm) (pullPlace e) from inv e.symm).surjective

def pointAt (e : Ω ≃ₐ[K] R) (q : Option K) := pullPlace e (atPt q)

theorem point_bij (e : Ω ≃ₐ[K] R) : Function.Bijective (pointAt e) :=
  (pull_bij e).comp atPt_bij

theorem point_inf (e : Ω ≃ₐ[K] R) (hx : e x = coord p.A p.C) (hy : e y = coord p.B p.C)
    (q : Option K) : pointAt e q ∈ infinity x y ↔ q ∈ projRoots p.C := by
  change 1 < (atPt q).1 (e x) ∨ 1 < (atPt q).1 (e y) ↔ _
  rw [hx,hy]
  exact (root_iff p q).symm

theorem point_mov (h : Model F x y) (e : Ω ≃ₐ[K] R) (hx : e x = coord p.A p.C)
    (hy : e y = coord p.B p.C) (σ : G) (q t : Option K) :
    Moves x y σ (pointAt e q) (pointAt e t) ↔ q.map σ = t := by
  have he := transport_spec e hx hy σ
  have val (z : Ω) : (pointAt e (q.map σ)).1 (transport e σ z) = (pointAt e q).1 z := by
    change (atPt (q.map σ)).1 (e (e.symm (liftG σ (e z)))) = (atPt q).1 (e z)
    rw [e.apply_symm_apply, lift_val]
  constructor
  · rintro ⟨τ,hτ,hm⟩
    have eq := ext_unique h.gen hτ he
    subst τ
    apply (point_bij e).1
    apply Subtype.ext
    apply Valuation.ext
    intro w
    obtain ⟨z,rfl⟩ := (transport e σ).surjective w
    exact (val z).trans (hm z).symm
  · rintro rfl
    exact ⟨_,he,val⟩

/-- The roots of `C` correspond bijectively to the places at infinity, compatibly with the
Galois action. -/
def Corresponds (p : Forms F m H) (x y : Ω) (e : Ω ≃ₐ[K] R) : Prop :=
  e x = coord p.A p.C ∧ e y = coord p.B p.C ∧
  Set.BijOn (pointAt e) (projRoots p.C) (infinity x y) ∧
  (∀ σ : G, ∃! τ, ExtendsAt x y σ τ) ∧
  (∀ (σ : G) (q t : Option K), Moves x y σ (pointAt e q) (pointAt e t) ↔ q.map σ = t)

theorem correspondence (hf : IsAbsIrreducible F) (h : Model F x y) (p : Forms F m H) :
    ∃ e : Ω ≃ₐ[K] R, Corresponds p x y e := by
  obtain ⟨e,hx,hy⟩ := iso h hf p
  refine ⟨e,hx,hy,?_,?_,point_mov (p:=p) h e hx hy⟩
  · refine ⟨fun q hq => (point_inf (p:=p) e hx hy q).mpr hq,
      (point_bij e).1.injOn,?_⟩
    intro v hv
    obtain ⟨q,rfl⟩ := (point_bij e).2 v
    exact ⟨q,(point_inf (p:=p) e hx hy q).mp hv,rfl⟩
  · intro σ
    have spec := transport_spec e hx hy σ
    exact ⟨_,spec,fun _ hτ => ext_unique h.gen hτ spec⟩

end

section

variable {F : IntBivPoly} {m H r k : ℕ} {p : Forms F m H}

theorem model_exists (h : HasCurveType F 0 r) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (x y : Ω),
      Model F x y ∧ (infinity x y).encard = r := by
  obtain ⟨_,Ω,f,a,x,y,tr,gen,eq,_,nr⟩ := h
  exact ⟨Ω,f,a,x,y,⟨tr,gen,eq⟩,nr⟩

variable {Ω : Type} [Field Ω] [Algebra K Ω] {x y : Ω}
theorem moves_as_action {e : Ω ≃ₐ[K] R} (h : Corresponds p x y e) :
    (∀ (σ : G) (v : CurvePlace Ω), ∃! w, Moves x y σ v w) ∧
    (∀ v, Moves x y (1 : G) v v) ∧
    (∀ (σ τ : G) (v w z : CurvePlace Ω),
      Moves x y τ v w → Moves x y σ w z → Moves x y (σ*τ) v z) := by
  have ne := h.2.2.2.2
  refine ⟨?_,?_,?_⟩
  · intro σ v
    obtain ⟨q,rfl⟩ := (point_bij e).2 v
    refine ⟨pointAt e (q.map σ),(ne _ _ _).mpr rfl,?_⟩
    intro w hw
    obtain ⟨t,rfl⟩ := (point_bij e).2 w
    exact congrArg _ ((ne _ _ _).mp hw).symm
  · intro v
    obtain ⟨q,rfl⟩ := (point_bij e).2 v
    apply (ne _ _ _).mpr
    cases q <;> rfl
  · intro σ τ v w z hvw hwz
    obtain ⟨q,rfl⟩ := (point_bij e).2 v
    obtain ⟨t,rfl⟩ := (point_bij e).2 w
    obtain ⟨u,rfl⟩ := (point_bij e).2 z
    apply (ne _ _ _).mpr
    rw [← (ne _ _ _).mp hwz,← (ne _ _ _).mp hvw]
    cases q <;> rfl

end

section

open NumberField.ComplexEmbedding
variable {Ω : Type} [Field Ω] [Algebra K Ω] {x y : Ω}
variable {F : IntBivPoly} {m H : ℕ} {p : Forms F m H} {e : Ω ≃ₐ[K] R}

theorem preserves_infinity {σ : G} {v w : CurvePlace Ω} (h : Moves x y σ v w) :
    w ∈ infinity x y ↔ v ∈ infinity x y := by
  obtain ⟨τ,⟨_,hx,hy⟩,hw⟩ := h
  have ax := hw x
  have ay := hw y
  rw [hx] at ax
  rw [hy] at ay
  change 1 < w.1 x ∨ 1 < w.1 y ↔ 1 < v.1 x ∨ 1 < v.1 y
  rw [ax,ay]

theorem rational_parameter (h : Corresponds p x y e) (t : K) :
    RationalAt x y (pointAt e (some t)) ↔ ∃ a : ℚ, algebraMap ℚ K a = t := by
  change RationalAt x y (pointAt e (some t)) ↔ t ∈ Set.range (algebraMap ℚ K)
  rw [← IntermediateField.mem_bot, InfiniteGalois.mem_bot_iff_fixed]
  unfold RationalAt
  apply forall_congr'
  intro σ
  rw [h.2.2.2.2]
  simp

theorem real_parameter (h : Corresponds p x y e) (t : K)
    {ι : K →+* ℂ} {σ : G} (hσ : IsConj ι σ) :
    Moves x y σ (pointAt e (some t)) (pointAt e (some t)) ↔
      ∃ a : ℝ, (a:ℂ) = ι t := by
  have hc : ι (σ t) = conj (ι t) := hσ.eq t
  rw [h.2.2.2.2,Option.map_some,Option.some.injEq,← ι.injective.eq_iff,hc,
    Complex.conj_eq_iff_re]
  refine ⟨fun he => ⟨_,he⟩,?_⟩
  rintro ⟨a,ha⟩
  rw [← ha]
  simp

theorem change_model {Ω' : Type} [Field Ω'] [Algebra K Ω'] {x' y' : Ω'}
    (hf : IsAbsIrreducible F) (p : Forms F m H) (h : Model F x y) (h' : Model F x' y') :
    ∃ b : CurvePlace Ω ≃ CurvePlace Ω',
      (∀ v, b v ∈ infinity x' y' ↔ v ∈ infinity x y) ∧
      (∀ σ v w, Moves x' y' σ (b v) (b w) ↔ Moves x y σ v w) := by
  obtain ⟨i,hi⟩ := correspondence hf h p
  obtain ⟨j,hj⟩ := correspondence hf h' p
  let g := Equiv.ofBijective _ (point_bij i)
  let f := Equiv.ofBijective _ (point_bij j)
  let b := g.symm.trans f
  have hb (q) : b (pointAt i q) = pointAt j q := by
    change f (g.symm (g q)) = f q
    rw [g.symm_apply_apply]
  refine ⟨b,?_,?_⟩
  · intro v
    obtain ⟨q,rfl⟩ := (point_bij i).2 v
    rw [hb,point_inf (p:=p) j hj.1 hj.2.1,point_inf (p:=p) i hi.1 hi.2.1]
  · intro σ v w
    obtain ⟨q,rfl⟩ := (point_bij i).2 v
    obtain ⟨t,rfl⟩ := (point_bij i).2 w
    rw [hb,hb,hj.2.2.2.2,hi.2.2.2.2]

end

end Smale5.Paper.Places
