-- SPDX-License-Identifier: Apache-2.0
-- Source: https://github.com/PalomarArchive/Dominik-O22--erdos424-density--234c44671c69/blob/880d923260c4553da6747f3893b42eddc36323b5/E424/HighBand/L30.lean
-- Modified for Lean4Human problem 2C1E.

import E424.HighBand.L30Core
import E424.DirichletError.L29ab

/-!
 Section 8 of the outline: L30
-/

open Finset MeasureTheory

namespace E424

/-- **Lemma 30** (on `𝒯`, the complement of `𝒰`). -/
theorem L30 (η cS e : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 1000) (hc : 0 < cS) (he : 0 < e) :
    ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 →
    ∀ (ρ : ℕ) (S : Finset ℕ), ρ = 53 ∨ ρ = 23 → BlockFam cS (K2 W.lo) ρ S →
      ∑ k ∈ W.dy, ∫ t in Low W.lo (2 ^ k) \ Ubad W.lo S, ‖Fp (2 ^ k) t‖ ^ 2 ≤
        e * W.len + 3 * errSum W S :=
  L30_core η cS e hη hη1 hc he

end E424
