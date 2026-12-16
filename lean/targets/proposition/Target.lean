import Mathlib

/-
The inductive predicate below is adapted from Hofstadter.Generated in
Dominik Opwis's erdos424-density, Challenge.lean at
880d923260c4553da6747f3893b42eddc36323b5 (Apache-2.0).
The predicate is renamed and the target asks for existence and positivity.
https://github.com/Dominik-O22/erdos424-density/blob/880d923260c4553da6747f3893b42eddc36323b5/LICENSE
-/

/-- Membership in the set generated from 2 and 3 by taking products of
    distinct members and subtracting one. -/
inductive HofstadterProductMinusOneGenerated : ℕ → Prop
  | two : HofstadterProductMinusOneGenerated 2
  | three : HofstadterProductMinusOneGenerated 3
  | step {a b : ℕ} : HofstadterProductMinusOneGenerated a →
      HofstadterProductMinusOneGenerated b → a ≠ b →
      HofstadterProductMinusOneGenerated (a * b - 1)

/-- Hofstadter's set has a natural density, and that density is positive. -/
def wishpool_target_prop : Prop :=
  ∃ d : ℝ, 0 < d ∧
    Filter.Tendsto
      (fun n : ℕ =>
        (Set.ncard {m : ℕ | m < n ∧ HofstadterProductMinusOneGenerated m} : ℝ) / n)
      Filter.atTop (nhds d)
