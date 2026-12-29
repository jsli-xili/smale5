/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Paper.Places
import Smale5.Paper.QuadraticPair

/-! # Arithmetic of the places at infinity -/
set_option autoImplicit false
noncomputable section
namespace Smale5.Paper.Places
open Polynomial
open scoped WithZero ComplexConjugate

section

open NumberField.ComplexEmbedding

theorem conjugation (ι : K →+* ℂ) : ∃ σ : G, IsConj ι σ := by
  have eq : ι.comp (algebraMap ℚ K) = (conjugate ι).comp (algebraMap ℚ K) := by
    exact Subsingleton.elim _ _
  obtain ⟨σ,hσ⟩ := exists_comp_symm_eq_of_comp_eq ι (conjugate ι) eq
  exact ⟨σ.symm,hσ.symm⟩

theorem exists_embedding : Nonempty (K →+* ℂ) :=
  ⟨(IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom⟩

variable {D c : ℤ} {m i j : ℕ} {t : K}

theorem not_zero (hd : ¬ IsSquare D) (ht : t^2 = (D:K)) : t ≠ 0 := by
  intro h
  have h0 : D = 0 := Int.cast_eq_zero.mp (by simpa [h] using ht.symm : (D:K) = 0)
  exact hd ⟨0,by rw [h0,mul_zero]⟩

theorem some_exchange (hd : ¬ IsSquare D) (ht : t^2 = (D:K)) : ∃ σ : G, σ t = -t := by
  have hnot : ¬ ∀ σ : G, σ t = t := by
    intro h
    obtain ⟨q,hq⟩ := IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed (k:=ℚ) t).mpr h)
    apply no_rational_direction hd q 1 (Or.inr one_ne_zero)
    apply (algebraMap ℚ K).injective
    rw [map_sub,map_pow,hq,ht,map_mul,map_pow,map_intCast,map_one,map_zero]
    ring
  obtain ⟨σ,hσ⟩ := not_forall.mp hnot
  have e : (σ t)^2 = t^2 := by rw [← map_pow,ht,map_intCast]
  exact ⟨σ,(sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_left hσ⟩

theorem real_fixed (hd : ¬ IsSquare D) (ht : t^2 = (D:K))
    {ι : K →+* ℂ} {σ : G} (hσ : IsConj ι σ) :
    σ t = t ↔ 0 < D := by
  have eq : (ι t)^2 = (D:ℂ) := by rw [← map_pow,ht,map_intCast]
  have hc : ι (σ t) = conj (ι t) := hσ.eq t
  rw [← ι.injective.eq_iff, hc,Complex.conj_eq_iff_re]
  constructor
  · intro h
    apply (real_direction_iff hd).mp
    refine ⟨(ι t).re,1,Or.inr one_ne_zero,?_⟩
    apply Complex.ofReal_injective
    push_cast
    rw [h,eq]
    ring
  · intro pos
    let a := Real.sqrt (D:ℝ)
    have he : a^2 = (D:ℝ) := Real.sq_sqrt (by exact_mod_cast pos.le)
    have he' : (a:ℂ)^2 = (D:ℂ) := by exact_mod_cast he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (eq.trans he'.symm) with h|h <;> simp [h]

theorem roots1 (hc : c ≠ 0) (hm : 1 ≤ m) :
    projRoots (MvPolynomial.C c * varY^m) = {none} := by
  ext q
  cases q <;> simp [projRoots,evalQbar,toAlgClosure,varY,hc,zero_pow (by omega : m ≠ 0)]

theorem roots2 (hc : c ≠ 0) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    projRoots (MvPolynomial.C c * varX^i * varY^j) = {none,some 0} := by
  ext q
  cases q <;> simp [projRoots,evalQbar,toAlgClosure,varX,varY,hc,zero_pow (by omega : j ≠ 0),
    pow_eq_zero_iff (by omega : i ≠ 0)]

theorem rootsQ (hc : c ≠ 0) (hm : 1 ≤ m) (ht : t^2 = (D:K)) :
    projRoots (MvPolynomial.C c * (varX^2 - MvPolynomial.C D * varY^2)^m) =
    {some t,some (-t)} := by
  ext q
  cases q with
  | none => simp [projRoots,evalQbar,toAlgClosure,varX,varY,hc]
  | some a =>
    simp [projRoots,evalQbar,toAlgClosure,varX,varY,hc,pow_eq_zero_iff (by omega : m ≠ 0),
       sub_eq_zero, ← ht, sq_eq_sq_iff_eq_or_eq_neg]

end

section

open NumberField.ComplexEmbedding
variable {Ω : Type} [Field Ω] [Algebra K Ω] {x y : Ω}
variable {F : IntBivPoly} {m H : ℕ} {p : Forms F m H} {e : Ω ≃ₐ[K] R}

def OneRat (x y : Ω) : Prop :=
  ∃ v, infinity x y = {v} ∧ RationalAt x y v

def SplitRat (x y : Ω) : Prop :=
  ∃ v w, v ≠ w ∧ infinity x y = {v,w} ∧ RationalAt x y v ∧ RationalAt x y w

def Pair (x y : Ω) : Prop :=
  ∃ v w, v ≠ w ∧ infinity x y = {v,w} ∧ ¬ RationalAt x y v ∧ ¬ RationalAt x y w ∧
    ∃ σ, Moves x y σ v w ∧ Moves x y σ w v

def AllReal (x y : Ω) (ι : K →+* ℂ) : Prop :=
  ∃ σ : G, IsConj ι σ ∧ ∀ v ∈ infinity x y, Moves x y σ v v

def NoReal (x y : Ω) (ι : K →+* ℂ) : Prop :=
  ∃ σ : G, IsConj ι σ ∧ ∀ v ∈ infinity x y, ¬ Moves x y σ v v

theorem one_class (h : Corresponds p x y e) (roots : projRoots p.C = {none}) :
    OneRat x y := by
  refine ⟨pointAt e none,?_,fun σ => (h.2.2.2.2 σ _ _).mpr rfl⟩
  rw [← h.2.2.1.image_eq,roots,Set.image_singleton]

theorem split_class (h : Corresponds p x y e) (roots : projRoots p.C = {none,some 0}) :
    SplitRat x y := by
  refine ⟨pointAt e none,pointAt e (some 0),(point_bij e).1.ne (by simp),?_,
    fun σ => (h.2.2.2.2 σ _ _).mpr rfl,fun σ => (h.2.2.2.2 σ _ _).mpr (by simp)⟩
  rw [← h.2.2.1.image_eq,roots,Set.image_insert_eq,Set.image_singleton]

theorem pair_class (h : Corresponds p x y e) {D : ℤ} {t : K}
    (hd : ¬ IsSquare D) (ht : t^2 = (D:K))
    (roots : projRoots p.C = {some t, some (-t)}) :
    Pair x y ∧ (∀ ι : K →+* ℂ, (AllReal x y ι ↔ 0 < D) ∧ (NoReal x y ι ↔ D < 0)) := by
  let v := pointAt e (some t)
  let w := pointAt e (some (-t))
  have neq : t ≠ -t := by
    intro he
    exact not_zero hd ht ((mul_eq_zero.mp
      (show 2*t = 0 by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp he)).resolve_left (by norm_num))
  have vw : v ≠ w := (point_bij e).1.ne (by simpa using neq)
  have hs : infinity x y = {v,w} := by
    rw [← h.2.2.1.image_eq,roots,Set.image_insert_eq,Set.image_singleton]
  have va (σ : G) : Moves x y σ v v ↔ σ t = t := by
    rw [show v = pointAt e (some t) from rfl,h.2.2.2.2]
    simp
  have wa (σ : G) : Moves x y σ w w ↔ σ t = t := by
    rw [show w = pointAt e (some (-t)) from rfl,h.2.2.2.2]
    simp
  have dn : D ≠ 0 := fun h0 => hd ⟨0,by rw [h0,mul_zero]⟩
  obtain ⟨γ,hγ⟩ := some_exchange hd ht
  constructor
  · refine ⟨v,w,vw,hs,fun hv => neq (((va γ).mp (hv γ)).symm.trans hγ),
      fun hw => neq (((wa γ).mp (hw γ)).symm.trans hγ),γ,?_,?_⟩
    · exact (h.2.2.2.2 γ _ _).mpr (congrArg some hγ)
    · exact (h.2.2.2.2 γ _ _).mpr (by simp [hγ])
  · intro ι
    obtain ⟨σ,hσ⟩ := conjugation ι
    have vm : v ∈ infinity x y := by rw [hs];simp
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · rintro ⟨ρ,hρ,k⟩
      exact (real_fixed hd ht hρ).mp ((va ρ).mp (k v vm))
    · intro hpos
      refine ⟨σ,hσ,?_⟩
      rw [hs]
      have heq := (real_fixed hd ht hσ).mpr hpos
      intro u hu
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl
      · exact (va σ).mpr heq
      · exact (wa σ).mpr heq
    · rintro ⟨ρ,hρ,k⟩
      have hn : ¬ 0 < D := fun hpos => k v vm ((va ρ).mpr ((real_fixed hd ht hρ).mpr hpos))
      omega
    · intro hneg
      refine ⟨σ,hσ,?_⟩
      rw [hs]
      have heq : ¬ σ t = t := fun ht' => (not_lt_of_ge hneg.le) ((real_fixed hd ht hσ).mp ht')
      intro u hu
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl
      · exact mt (va σ).mp heq
      · exact mt (wa σ).mp heq

end

section

variable {F : IntBivPoly} {m H r k : ℕ} {p : Forms F m H}

/-- A property of the coordinates on every function field model of `F`. -/
def OnModels (F : IntBivPoly)
    (P : ∀ {Ω : Type} [Field Ω] [Algebra K Ω], Ω → Ω → Prop) : Prop :=
  ∀ {Ω : Type} [Field Ω] [Algebra K Ω] (x y : Ω), Model F x y → P x y

def Classified (F C : IntBivPoly) (m r k : ℕ) : Prop :=
  ∃ c : ℤ, c ≠ 0 ∧
    ((r = 1 ∧ C = MvPolynomial.C c * varY ^ m ∧
        OnModels F (fun x y => OneRat x y)) ∨
     (r = 2 ∧ ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a+b=m ∧
        C = MvPolynomial.C c * varX ^ a * varY ^ b ∧
        OnModels F (fun x y => SplitRat x y)) ∨
     (r = 2 ∧ ∃ (j : ℕ) (D : ℤ), 1 ≤ j ∧ 2*j=m ∧ ¬ IsSquare D ∧
        D.natAbs.size ≤ k ∧
        C = MvPolynomial.C c * (varX^2 - MvPolynomial.C D * varY^2)^j ∧
        OnModels F (fun x y => Pair x y ∧
          ∀ ι : K →+* ℂ, (AllReal x y ι ↔ 0 < D) ∧ (NoReal x y ι ↔ D < 0))))

theorem classify (p : Forms F m H) (hf : IsAbsIrreducible F)
    (h : Denominator p.C m r k) : Classified F p.C m r k := by
  obtain ⟨c,hc,disj⟩ := h
  refine ⟨c,hc,?_⟩
  rcases disj with h1 | h2 | h3
  · obtain ⟨hr,he⟩ := h1
    refine Or.inl ⟨hr,he,?_⟩
    intro Ω _ _ x y hv
    obtain ⟨e,q⟩ := correspondence hf hv p
    exact one_class q (by rw [he]; exact roots1 hc p.positive)
  · obtain ⟨hr,u,v,hu,hv,hdeg,he⟩ := h2
    refine Or.inr (Or.inl ⟨hr,u,v,hu,hv,hdeg,he,?_⟩)
    intro Ω _ _ x y hxy
    obtain ⟨e,q⟩ := correspondence hf hxy p
    exact split_class q (by rw [he]; exact roots2 hc hu hv)
  · obtain ⟨hr,j,D,hj,hdeg,hd,hsize,he⟩ := h3
    refine Or.inr (Or.inr ⟨hr,j,D,hj,hdeg,hd,hsize,he,?_⟩)
    intro Ω _ _ x y hxy
    obtain ⟨e,q⟩ := correspondence hf hxy p
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (D:K) (by decide : 0 < 2)
    exact pair_class q hd ht (by rw [he]; exact rootsQ hc hj ht)

theorem forget_class {C : IntBivPoly} (h : Classified F C m r k) :
    Denominator C m r k := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,?_⟩
  rcases h with ⟨hr,he,_⟩ | ⟨hr,u,v,hu,hv,hdeg,he,_⟩ | ⟨hr,j,D,hj,hdeg,hd,hsize,he,_⟩
  · exact Or.inl ⟨hr,he⟩
  · exact Or.inr (Or.inl ⟨hr,u,v,hu,hv,hdeg,he⟩)
  · exact Or.inr (Or.inr ⟨hr,j,D,hj,hdeg,hd,hsize,he⟩)

/-- The classification uses the same three forms and preserves the bounds on degree and
coefficient size. -/
theorem denominator_iff_classified (hf : IsAbsIrreducible F) (p : Forms F m H) :
    Denominator p.C m r k ↔ Classified F p.C m r k :=
  ⟨classify p hf, forget_class⟩

variable {Ω : Type} [Field Ω] [Algebra K Ω] {x y : Ω}

theorem split_not_pair (x y : Ω) (hs : SplitRat x y) : ¬ Pair x y := by
  obtain ⟨v,w,_,hs,hv,hw⟩ := hs
  rintro ⟨u,z,_,hp,hu,_⟩
  have he : u ∈ ({v,w} : Set (CurvePlace Ω)) := by rw [← hs,hp];simp
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at he
  rcases he with rfl|rfl
  · exact hu hv
  · exact hu hw

def SplitShape (C : IntBivPoly) (m : ℕ) : Prop :=
  ∃ (c : ℤ) (i j : ℕ), c ≠ 0 ∧ 1 ≤ i ∧ 1 ≤ j ∧ i+j=m ∧
    C = MvPolynomial.C c * varX^i * varY^j

def PairShape (C : IntBivPoly) (m k : ℕ) : Prop :=
  ∃ (c D : ℤ) (j : ℕ), c ≠ 0 ∧ 1 ≤ j ∧ 2*j=m ∧ ¬ IsSquare D ∧
    D.natAbs.size ≤ k ∧ C = MvPolynomial.C c * (varX^2 - MvPolynomial.C D * varY^2)^j

theorem split_of_shape (hf : IsAbsIrreducible F) (h : Model F x y) (p : Forms F m H)
    (s : SplitShape p.C m) : SplitRat x y := by
  obtain ⟨c,i,j,hc,hi,hj,_,he⟩ := s
  obtain ⟨e,ce⟩ := correspondence hf h p
  exact split_class ce (by rw [he]; exact roots2 hc hi hj)

theorem pair_of_shape (hf : IsAbsIrreducible F) (h : Model F x y) (p : Forms F m H)
    (s : PairShape p.C m k) : Pair x y := by
  obtain ⟨c,D,j,hc,hj,_,hd,_,he⟩ := s
  obtain ⟨e,ce⟩ := correspondence hf h p
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (D:K) (by decide : 0 < 2)
  exact (pair_class ce hd ht (by rw [he]; exact rootsQ hc hj ht)).1

/-- For a denominator in normal form, the two places at infinity are rational exactly when the
denominator splits into linear factors. Otherwise they form a conjugate pair. -/
theorem two_place_cases (hf : IsAbsIrreducible F) (h : Model F x y) (p : Forms F m H)
    (den : Denominator p.C m 2 k) :
    (SplitRat x y ↔ SplitShape p.C m) ∧ (Pair x y ↔ PairShape p.C m k) := by
  have d : SplitShape p.C m ∨ PairShape p.C m k := by
    obtain ⟨c,hc,⟨he,_⟩|⟨_,i,j,hi,hj,hd,he⟩|⟨_,j,D,hj,hm,hd,hb,he⟩⟩ := den
    · omega
    · exact Or.inl ⟨c,i,j,hc,hi,hj,hd,he⟩
    · exact Or.inr ⟨c,D,j,hc,hj,hm,hd,hb,he⟩
  refine ⟨⟨?_,split_of_shape hf h p⟩,⟨?_,pair_of_shape hf h p⟩⟩
  · intro hs
    exact d.resolve_right (fun hp => split_not_pair _ _ hs (pair_of_shape hf h p hp))
  · intro hp
    exact d.resolve_left (fun hs => split_not_pair _ _ (split_of_shape hf h p hs) hp)

end

end Smale5.Paper.Places

namespace Smale5.Paper
open Places

/-- Lemma 4 with the Galois action on the places at infinity and the sign of `D` for a conjugate
pair. -/
def Lemma4WithPlaces : Prop :=
  ∃ c e : ℕ, ∀ (F : IntBivPoly) (r : ℕ),
    HasCurveType F 0 r → 1 ≤ r → r ≤ 2 →
    (∃ x y : ℚ, SmoothRat F x y) →
    let budget := c * ((encodeDense F).length + 1)^e
    ∃ (m H : ℕ) (p : Forms F m H),
      m ≤ budget ∧ H.size ≤ budget ∧ Classified F p.C m r budget ∧
        OnModels F (fun x y => ∃ e, Corresponds p x y e)

theorem lemma4_iff_places : Lemma4 ↔ Lemma4WithPlaces := by
  constructor
  · rintro ⟨c,e,h⟩
    refine ⟨c,e,?_⟩
    intro F r hF hr hr' point
    obtain ⟨m,H,p,hm,hH,form⟩ := h F r hF hr hr' point
    refine ⟨m,H,p,hm,hH,classify p hF.1 form,?_⟩
    intro Ω _ _ x y hv
    exact correspondence hF.1 hv p
  · rintro ⟨c,e,h⟩
    refine ⟨c,e,?_⟩
    intro F r hF hr hr' point
    obtain ⟨m,H,p,hm,hH,form,_⟩ := h F r hF hr hr' point
    exact ⟨m,H,p,hm,hH,forget_class form⟩

end Smale5.Paper
