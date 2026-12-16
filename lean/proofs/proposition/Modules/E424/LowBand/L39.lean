-- SPDX-License-Identifier: Apache-2.0
-- Source: https://github.com/PalomarArchive/Dominik-O22--erdos424-density--234c44671c69/blob/880d923260c4553da6747f3893b42eddc36323b5/E424/LowBand/L39.lean
-- Modified for Lean4Human problem 2C1E.

import E424.LowBand.Chain
import E424.LowBand.L39Aux

/-!
 Section 9 of the outline: L39

On `[0, L]`, `ρ(0, ·)` is at most `C √v`. `chain_core` gives the bound from a packing of translates
of `U`, and `rhoq_le_dq` gives the step bound `ρ ≤ 4√v + 164 (L + 1) / |X|` between translates.
`N0` depends on `τ` and `v`; `L ≥ 2` makes `U ⊆ [a, a + 2L]` hold for `a = ell - 1`.
-/

open Finset MeasureTheory

namespace E424

private theorem L39_geometry {η τ v : ℝ} (W : Win)
    (hη : 0 < η) (hη1 : η ≤ 1 / 1000) (hτ : 0 < τ) (hτη : τ ≤ η / 4)
    (hv : 0 < v) (hτv : τ ≤ η * Real.sqrt v)
    (hT : 300 + 5 / τ + 20 / η + 328 / (η * Real.sqrt v) ≤ Real.log W.lo)
    (hlen : η * Real.log W.lo ≤ W.len) :
    300 ≤ Real.log W.lo ∧ Lt W τ ≤ Real.log W.lo / 10000 ∧ 2 ≤ Lt W τ ∧
      0 < Xlen W τ ∧ 164 * (Lt W τ + 1) / Xlen W τ ≤ 133 * Real.sqrt v := by
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
  have h5 : 0 ≤ 20 / η := by positivity
  have h6 : 0 ≤ 328 / (η * Real.sqrt v) := by positivity
  have h7 : 0 ≤ 5 / τ := by positivity
  have hT300 : 300 ≤ Real.log W.lo := by linarith only [hT, h5, h6, h7]
  have hT0 : 0 ≤ Real.log W.lo := by linarith only [hT300]
  have hτT : 5 ≤ Real.log W.lo * τ := (div_le_iff₀ hτ).1 (by linarith only [hT, h5, h6])
  have hηT : 20 ≤ Real.log W.lo * η := (div_le_iff₀ hη).1 (by linarith only [hT, h6, h7])
  have hAT : 328 ≤ Real.log W.lo * (η * Real.sqrt v) :=
    (div_le_iff₀ (mul_pos hη hsv)).1 (by linarith only [hT, h5, h7])
  have hL : Lt W τ = 0.4 * (τ * Real.log W.lo) := by
    show τ * (0.4 * Real.log W.lo) = _
    ring
  have hL2 : 2 ≤ Lt W τ := by rw [hL]; nlinarith only [hτT]
  have hLsmall : Lt W τ ≤ 0.1 * (η * Real.log W.lo) := by
    rw [hL]
    nlinarith only [mul_le_mul_of_nonneg_right hτη hT0]
  have hLscale : Lt W τ ≤ Real.log W.lo / 10000 := by
    nlinarith only [hLsmall, mul_le_mul_of_nonneg_right hη1 hT0]
  have hXl : Xlen W τ = W.len - 6 - 2 * Lt W τ := rfl
  have hXlb : 0.5 * (η * Real.log W.lo) ≤ Xlen W τ := by
    rw [hXl]
    nlinarith only [hlen, hηT, hLsmall]
  have hXpos : 0 < Xlen W τ := by nlinarith only [hXlb, hηT]
  refine ⟨hT300, hLscale, hL2, hXpos, ?_⟩
  rw [div_le_iff₀ hXpos]
  have hm1 : Lt W τ ≤ 0.4 * (η * Real.sqrt v * Real.log W.lo) := by
    rw [hL]
    nlinarith only [mul_le_mul_of_nonneg_right hτv hT0]
  have hm2 := mul_le_mul_of_nonneg_left hXlb hsv.le
  nlinarith only [hm1, hm2, hAT]

private theorem L39_scales (W : Win) (τ : ℝ) (hlo0 : 0 < W.lo)
    (hT300 : 300 ≤ Real.log W.lo) (hLscale : Lt W τ ≤ Real.log W.lo / 10000) :
    100 ≤ Qs W.lo ∧ 100 ≤ Qs (Wy W).lo ∧
      40 * Qs W.lo ≤ Real.exp (Real.log W.lo + 1 - Lt W τ) ∧
      40 * Qs (Wy W).lo ≤ Real.exp (Real.log W.lo - ell W + 2 - Lt W τ) := by
  have hell : ell W = 0.4 * Real.log W.lo := rfl
  -- domains of `F̄` at the two scales
  have hQ : 100 ≤ Qs W.lo := by
    unfold Qs
    rw [Real.rpow_def_of_pos hlo0]
    refine (Real.log_le_iff_le_exp (by norm_num)).1 ?_
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100)
    linarith only [this, hT300]
  have hlogWy : Real.log (Wy W).lo = 0.6 * Real.log W.lo := by
    show Real.log (W.lo / Y5 W) = _
    unfold Y5
    rw [Real.log_div hlo0.ne' (Real.rpow_pos_of_pos hlo0 _).ne', Real.log_rpow hlo0]
    ring
  have hWypos : 0 < (Wy W).lo := by
    show 0 < W.lo / Y5 W
    exact div_pos hlo0 (Real.rpow_pos_of_pos hlo0 _)
  have hQ' : 100 ≤ Qs (Wy W).lo := by
    unfold Qs
    rw [Real.rpow_def_of_pos hWypos]
    refine (Real.log_le_iff_le_exp (by norm_num)).1 ?_
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100)
    rw [hlogWy]; linarith only [this, hT300]
  have hG : 40 * Qs W.lo ≤ Real.exp (Real.log W.lo + 1 - Lt W τ) := by
    unfold Qs
    rw [Real.rpow_def_of_pos hlo0]
    have h40 : 40 * Real.exp (Real.log W.lo * 0.59) = Real.exp (Real.log 40 + Real.log W.lo * 0.59) := by
      rw [Real.exp_add, Real.exp_log (by norm_num)]
    rw [h40]
    apply Real.exp_le_exp.2
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 40)
    linarith only [this, hT300, hLscale]
  have hH : 40 * Qs (Wy W).lo ≤ Real.exp (Real.log W.lo - ell W + 2 - Lt W τ) := by
    unfold Qs
    rw [Real.rpow_def_of_pos hWypos, hlogWy]
    have h40 : 40 * Real.exp (0.6 * Real.log W.lo * 0.59)
        = Real.exp (Real.log 40 + 0.6 * Real.log W.lo * 0.59) := by
      rw [Real.exp_add, Real.exp_log (by norm_num)]
    rw [h40, hell]
    apply Real.exp_le_exp.2
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 40)
    linarith only [this, hT300, hLscale]
  exact ⟨hQ, hQ', hG, hH⟩

/-- **Lemma 39.** The edge `L/|X| ≤ C τ/η` is controlled by the explicit hypothesis `τ ≤ η √v`. -/
theorem L39 (c1 : ℝ) (hc : 0 < c1) : ∃ C > 0, ∀ η τ v : ℝ, 0 < η → η ≤ 1 / 1000 → 0 < τ →
    τ ≤ η / 4 → 0 < v → v ≤ 1 / 4 → τ ≤ η * Real.sqrt v → ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 →
    IsCompact (Uset W τ v) → c1 * Lt W τ ≤ (volume (Uset W τ v)).toReal →
      ∀ x ∈ Set.Icc 0 (Lt W τ), rhoq W τ 0 x ≤ C * Real.sqrt v := by
  refine ⟨140 * (12 / c1 + 4), by positivity, fun η τ v hη hη1 hτ hτη hv hv1 hτv => ?_⟩
  refine ⟨Real.exp (300 + 5 / τ + 20 / η + 328 / (η * Real.sqrt v)), fun W hW hU hvol x hx => ?_⟩
  have hlo3 : 3 ≤ W.lo := hW.three_le
  have hhi : W.lo < W.hi := hW.lo_lt
  have hT : 300 + 5 / τ + 20 / η + 328 / (η * Real.sqrt v) ≤ Real.log W.lo := by
    have := Real.log_le_log (Real.exp_pos _) hW.le_lo
    rwa [Real.log_exp] at this
  obtain ⟨hT300, hLscale, hL2, hXpos, hE⟩ := L39_geometry W hη hη1 hτ hτη hv hτv hT hW.le_len
  obtain ⟨hQ, hQ', hG, hH⟩ := L39_scales W τ hW.lo_pos hT300 hLscale
  have hLpos : 0 < Lt W τ := by linarith only [hL2]
  have hL0 := hLpos.le
  have hD : ∀ a ∈ Set.Icc (0 : ℝ) (Lt W τ), ∀ b ∈ Set.Icc (0 : ℝ) (Lt W τ), ∀ u ∈ Uset W τ v,
      ∀ u' ∈ Uset W τ v, a - b = u - u' →
        rhoq W τ a b ≤ 4 * Real.sqrt v + 164 * (Lt W τ + 1) / Xlen W τ := by
    intro a ha b hb u hu u' hu' hab
    have := rhoq_le_dq W τ a b u u' hlo3 hhi hL0 hQ hQ' hG hH hXpos ha.1 hb.1 hb.2 hab
      ⟨hu.1.1, hu.1.2⟩ ⟨hu'.1.1, hu'.1.2⟩
    linarith only [this, hu.2, hu'.2]
  have hUa : Uset W τ v ⊆ Set.Icc (ell W - 1) (ell W - 1 + 2 * Lt W τ) :=
    fun u hu => ⟨hu.1.1, by linarith only [hu.1.2, hL2]⟩
  have chain := chain_core (Lt W τ) c1 (4 * Real.sqrt v + 164 * (Lt W τ + 1) / Xlen W τ)
    (ell W - 1) hLpos hc (Uset W τ v) hU hUa hvol (rhoq W τ)
    (fun a _ b _ => rhoq_symm W τ a b)
    (fun a ha b hb c hc' => rhoq_tri W τ a b c hlo3 hhi hL0 hQ hXpos ha.1 hb.1 hc'.1 hG) hD
  have hD' : 4 * Real.sqrt v + 164 * (Lt W τ + 1) / Xlen W τ ≤ 137 * Real.sqrt v := by linarith only [hE]
  have hpos : 0 < 12 / c1 + 4 := by positivity
  calc rhoq W τ 0 x ≤ (12 / c1 + 4) * (4 * Real.sqrt v + 164 * (Lt W τ + 1) / Xlen W τ) := chain x hx
    _ ≤ (12 / c1 + 4) * (137 * Real.sqrt v) := mul_le_mul_of_nonneg_left hD' hpos.le
    _ ≤ 140 * (12 / c1 + 4) * Real.sqrt v := by
      nlinarith only [mul_nonneg hpos.le (Real.sqrt_nonneg v)]

end E424
