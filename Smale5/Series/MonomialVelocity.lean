/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.VelocityDisks
import Smale5.Series.Balance
import Smale5.Series.HasseRatio

/-!
# Rigidity of logarithmic first derivatives under a monomial resultant

Use the same global numerator in the zero and infinity expansions.
The residue characteristic may be positive.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
open scoped PowerSeries
universe u
variable {k : Type u} [Field k] {e d n : ℕ}
    {F : Polynomial (Polynomial k)} {u : k} {r : Fin d → PowerSeries k}

theorem split_disk_at_origin {he : e ≠ 0} (hs : F.map (toDisk k he) = branchPoly r) :
    F.map (atPoint (coord k^e)) = branchPoly (fun i => inc k (r i)) := by
  rw [atPoint_disk he,← Polynomial.map_map,hs,branchPoly_map]

theorem origin_ratio {he : e ≠ 0} (hs : F.map (toDisk k he) = branchPoly r)
    (hΔ : discrRes F d ≠ 0) (c : k) :
    discrRes (branchPoly (perturb r 1 c)) d =
      discrRes (branchPoly r) d * ratio r 1 c := by
  have hn : discrRes (branchPoly r) d ≠ 0 := by
    rw [← hs,← discrRes_map]
    exact fun h => hΔ (toDisk_injective he (h.trans (map_zero _).symm))
  have ht := (eqCount_eq_degree_iff r).mpr hn
  have h := ratio_identity r 1 c
  rw [ht,shiftRes_at_degree,shiftRes_at_degree] at h
  exact h

theorem monomial_velocity_regular [IsAlgClosed k] (hf : F.Monic) (hd : F.natDegree = d)
    (hd0 : 0 < d) (hk : (d.factorial : k) ≠ 0) (hu : u ≠ 0)
    (hΔ : discrRes F d = C u * X^n) {he : e ≠ 0}
    (hek : (e : k) ≠ 0) (hs : F.map (toDisk k he) = branchPoly r) (c : k) :
    RegularAtBoth he (ratio r 1 c) := by
  obtain ⟨J,hJ⟩ := velocity_numerator hd hd0 c (e : k)
  obtain ⟨D,hD⟩ := disk_derivation (e : k)⁻¹
  have hx : D (coord k^e) = coord k^e := by rw [hD.power,mul_inv_cancel₀ hek,map_one,one_mul]
  have hs0 := split_disk_at_origin hs
  have h0 := hJ (DiskField k) D _ hx _ hs0
  have hn : discrRes F d ≠ 0 := by
    rw [hΔ]
    exact mul_ne_zero (C_ne_zero.mpr hu) (pow_ne_zero _ X_ne_zero)
  have hor : discrRes (branchPoly (fun i => velocity c (e : k) D (inc k (r i)))) d =
      atPoint (coord k ^ e) (discrRes F d) * inc k (ratio r 1 c) := by
    have hh := congrArg (inc k) (origin_ratio hs hn c)
    rw [map_mul,discrRes_map,discrRes_map,branchPoly_map,branchPoly_map,← hs0,
      ← discrRes_map] at hh
    simp only [velocity_on_origin hek hD]
    exact hh
  rw [hor] at h0
  obtain ⟨w,hw,hwk,a,s,hse⟩ := infinity_split hf hd hk
  obtain ⟨E,hE,hz⟩ := minus_chart hwk
  have hrw : ((coord k ^ w)^a)⁻¹ = ((coord k ^ w)⁻¹)^a := (inv_pow _ _).symm
  simp only [hrw] at hse
  have hI := hJ (DiskField k) E _ hz _ hse
  obtain ⟨S,hS⟩ := velocity_on_infinity hE hz a c (e : k) s
  dsimp only at hS
  rw [hS,← hse,← discrRes_map] at hI
  exact compare_disks he hw (normalize_eval hu hΔ h0) (normalize_eval hu hΔ hI)

end Smale5.TameBranches
