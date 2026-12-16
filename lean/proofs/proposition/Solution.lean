-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Lean4Human problem 61D8 from Dominik Opwis's erdos424-density.
-- Claude agents developed the argument and formalized it under Opwis's direction.
-- The Apache License 2.0 text is in the repository root LICENSE.
-- Source: https://github.com/Dominik-O22/erdos424-density/blob/880d923260c4553da6747f3893b42eddc36323b5/Solution.lean

import Target
import E424.Main

private theorem hofstadter_generated_iff (n : ℕ) :
    E424.Inp.Gen n ↔ HofstadterProductMinusOneGenerated n := by
  constructor <;> intro h
  · induction h with
    | two => exact .two
    | three => exact .three
    | mul_sub_one _ _ hab iha ihb => exact .step iha ihb hab
  · induction h with
    | two => exact .two
    | three => exact .three
    | step _ _ hab iha ihb => exact .mul_sub_one iha ihb hab

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  refine ⟨(2 / 3 : ℝ), by norm_num, ?_⟩
  simpa only [hofstadter_generated_iff] using E424.hasDensity_two_thirds
