/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.GapDiscriminant

/-! # The polynomial of the logarithmic Hasse coefficients of nonzero differences -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
open scoped PowerSeries
variable {k : Type*} [Field k] {d : ℕ}

def ratio (r : Fin d → PowerSeries k) (m : ℕ) (c : k) :=
  ∏ p ∈ differentPairs r, (PowerSeries.C c - logHasse m (gap r p))

theorem ratio_identity (r : Fin d → PowerSeries k) (m : ℕ) (c : k) :
    (shiftRes (branchPoly (perturb r m c)) d).coeff (eqCount r) =
      (shiftRes (branchPoly r) d).coeff (eqCount r) * ratio r m c := by
  rw [shiftRes_perturb,shiftRes_lead,changedProduct_eq]
  rfl

end Smale5.TameBranches
