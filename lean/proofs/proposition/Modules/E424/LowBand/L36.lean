-- SPDX-License-Identifier: Apache-2.0
-- Source: https://github.com/PalomarArchive/Dominik-O22--erdos424-density--234c44671c69/blob/880d923260c4553da6747f3893b42eddc36323b5/E424/LowBand/L36.lean
-- Modified for Lean4Human problem 2C1E.

import E424.LowBand.Defs
import E424.LowBand.L36Aux2

/-!
 Section 9 of the outline: L36
-/

open Finset MeasureTheory

namespace E424

private theorem L36_average {T m len X u v q R δ cS τ e : ℝ}
    (hm : 0 < m) (hlen : 0 < len) (hX : len ≤ 2 * X)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hq : 0 ≤ q) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hc : 0 < cS) (hτ : 0 < τ) (hmass : cS * τ ≤ m)
    (hT : T ≤ m * (v * len + 3 * (δ * len)) +
      R * (2 * (u * len + δ * len)) + q * m * len)
    (he : (6 + 4 * R / (cS * τ)) * δ ≤ e) :
    T / X / m ≤ (2 + 4 * R / cS) * (q + u / τ + v) + e := by
  have hX0 : 0 < X := by linarith only [hlen, hX]
  have hmass' : 1 ≤ m / (cS * τ) := (one_le_div (mul_pos hc hτ)).mpr hmass
  have herr : R * (2 * (u * len + δ * len)) ≤
      m * len * (2 * R * (u + δ) / (cS * τ)) := by
    calc
      _ ≤ R * (2 * (u * len + δ * len)) * (m / (cS * τ)) :=
        le_mul_of_one_le_right (by positivity) hmass'
      _ = _ := by ring
  let V := v + 3 * δ + q + 2 * R * (u + δ) / (cS * τ)
  have hV0 : 0 ≤ V := by dsimp [V]; positivity
  have hT' : T ≤ m * len * V := by
    dsimp [V]
    nlinarith only [hT, herr]
  have hfin : T / X / m ≤ 2 * V := by
    rw [div_div, div_le_iff₀ (mul_pos hX0 hm)]
    refine hT'.trans ?_
    have hmul := mul_le_mul_of_nonneg_left hX (mul_nonneg hm.le hV0)
    nlinarith only [hmul]
  refine hfin.trans ?_
  have hV : 2 * V = 2 * v + 2 * q + 4 * R / cS * (u / τ) +
      (6 + 4 * R / (cS * τ)) * δ := by
    dsimp [V]
    field_simp [hc.ne', hτ.ne'] <;> ring
  have hk : 0 ≤ 4 * R / cS := by positivity
  rw [hV]
  nlinarith only [he, mul_nonneg hk hq, mul_nonneg hk hv, div_nonneg hu hτ.le]

private theorem L36_restrict_error (W : Win) (a b d : ℝ) {ς : ℝ}
    (ha : Real.log (Wy W).lo + 3 = a) (hd : Real.log (Wy W).hi - 3 = d)
    (hab : a ≤ b) (hbd : b ≤ d)
    (hLip : ∀ x ∈ Set.Icc a d, ∀ x' ∈ Set.Icc a d,
      |Fb (Qs (Wy W).lo) x - Fb (Qs (Wy W).lo) x'| ≤
        4 * Qs (Wy W).lo * |x - x'|)
    (hVy : L2err (Wy W) ≤ ς * W.len) :
    (∫ x in a..b, (F ⌊Real.exp x⌋₊ - Fb (Qs (Wy W).lo) x) ^ 2) ≤ ς * W.len := by
  refine le_trans ?_ hVy
  unfold L2err
  rw [ha, hd]
  refine intervalIntegral.integral_mono_interval le_rfl hab hbd
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) (ii_F_sub (hab.trans hbd) ?_).2
  exact continuousOn_of_lip (C := 4 * Qs (Wy W).lo) fun x hx y hy => hLip x hx y hy

/-- **Lemma 36**, `S`-average of `d`. The factor `1/τ` on `√ςn` is missing in v2. `C` must not depend
on `τ`. -/
theorem L36 (η cS : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 1000) (hc : 0 < cS) : ∃ C > 0, ∀ τ e : ℝ,
    0 < τ → τ ≤ 1 / 100 → τ ≤ η / 4 → 0 < e → ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 →
    W.len ≤ 21 / 10 * η * Real.log W.lo →
    ∀ (ρ : ℕ) (S : Finset ℕ), ρ = 53 ∨ ρ = 23 → MacroFam cS τ (Y5 W) ρ S → ∀ ςn ςy q : ℝ,
    0 ≤ ςn → 0 ≤ ςy → L2err W ≤ ςn * W.len → L2err (Wy W) ≤ ςy * W.len →
    W.E (badCount S) / ms S ≤ q →
      (∑ s ∈ S, 1 / (s : ℝ) * dq W τ (Real.log s)) / ms S ≤
        C * (q + Real.sqrt ςn / τ + Real.sqrt ςy) + e := by
  obtain ⟨N1, hN1⟩ := L35_bounds
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = 2 ^ 252 := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hRdef]; positivity
  refine ⟨2 + 4 * R / cS, by positivity, fun τ e hτ hτ1 hτη he => ?_⟩
  -- everything needed for large `lo`
  set M := 6 + 4 * R / (cS * τ) with hM
  have hM0 : 0 < M := by positivity
  have ev1 : ∀ᶠ lo : ℝ in Filter.atTop, max (20 / η) (5 / 2 / τ) ≤ Real.log lo :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have ev2 : ∀ᶠ lo : ℝ in Filter.atTop, 4 * M / e ≤ lo ^ (0.01 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have ev3 : ∀ᶠ lo : ℝ in Filter.atTop, 2 ≤ lo ^ (0.004 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have ev4 : ∀ᶠ lo : ℝ in Filter.atTop, N1 ≤ lo ^ (0.6 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (ev1.and (ev2.and (ev3.and ev4)))
  refine ⟨max N1 N2, fun W hW _ ρ S _ hS ςn ςy q hςn hςy hVn hVy hq => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hN2 W.lo ((le_max_right _ _).trans hW.le_lo)
  have hlo0 := hW.lo_pos
  have hhi0 := hW.hi_pos
  have hlo1 : 1 ≤ W.lo := by linarith only [hW.three_le]
  set lo := W.lo with hlo
  set Lo := Real.log lo with hLo
  have hLη : 20 ≤ η * Lo := by
    have := (le_max_left _ _).trans h1
    rwa [div_le_iff₀ hη, mul_comm] at this
  have hLτ : 5 / 2 ≤ τ * Lo := by
    have := (le_max_right _ _).trans h1
    rwa [div_le_iff₀ hτ, mul_comm] at this
  have hLo0 : 0 < Lo := by linarith only [hLo, hlo, hW.one_lt_log]
  have hlen1 := hW.le_len
  have hlen2 := hW.len_le
  have hlen : W.len = Real.log W.hi - Lo := Real.log_div hhi0.ne' hlo0.ne'
  set Λ := W.len with hΛ
  have hΛ20 : 20 ≤ Λ := by linarith only [hLη, hlen1, hLo, hlo, hΛ]
  have hell : ell W = 0.4 * Lo := rfl
  have hLt : Lt W τ = τ * (0.4 * Lo) := rfl
  have hLt1 : 1 ≤ Lt W τ := by rw [hLt]; nlinarith only [hLτ]
  have hLt2 : Lt W τ ≤ 0.1 * Λ := by
    rw [hLt]
    have hlenLo : η * Lo ≤ Λ := hlen1
    nlinarith only [mul_le_mul_of_nonneg_right hτη hLo0.le, hlenLo]
  have hX : Xlen W τ = Λ - 6 - 2 * Lt W τ := rfl
  have hX2 : Λ ≤ 2 * Xlen W τ := by rw [hX]; linarith only [hΛ20, hLt2]
  have hY0 : 0 < Y5 W := Real.rpow_pos_of_pos hlo0 _
  have hYlog : Real.log (Y5 W) = ell W := Real.log_rpow hlo0 _
  have hY1 : 1 ≤ Y5 W := Real.one_le_rpow hlo1 (by norm_num)
  have hWlo : (Wy W).lo = lo ^ (0.6 : ℝ) := by
    change lo / lo ^ (0.4 : ℝ) = _
    rw [div_eq_iff (by positivity), ← Real.rpow_add hlo0]; norm_num
  have hWlog : Real.log (Wy W).lo = Lo - ell W := by
    rw [hWlo, Real.log_rpow hlo0, hell]; ring
  have hWhi : Real.log (Wy W).hi = Real.log W.hi - ell W := by
    rw [← hYlog]; exact Real.log_div hhi0.ne' hY0.ne'
  have hFn := hN1 lo ((le_max_left _ _).trans hW.le_lo)
  have hFy := hN1 (Wy W).lo (by rw [hWlo]; exact h4)
  have hWlo1 : 1 ≤ (Wy W).lo := by rw [hWlo]; exact Real.one_le_rpow hlo1 (by norm_num)
  have hup : ∀ l : ℝ, 1 ≤ l → l ^ (-(0.4 : ℝ)) ≤ 1 := fun l h =>
    Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)
  have hm0 : 0 < ms S := lt_of_lt_of_le (by positivity) hS.mass
  set δ := 4 * lo ^ (-(0.01 : ℝ)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hexp : Real.exp (-(Lo - ell W + 3)) ≤ lo ^ (-(0.6 : ℝ)) := by
    rw [Real.rpow_def_of_pos hlo0]
    refine Real.exp_le_exp.mpr ?_
    rw [← hLo, hell]; linarith
  have hab : Lo - ell W + 3 ≤ Real.log W.hi - ell W - 3 - 2 * Lt W τ := by
    linarith only [hlen, hΛ, hX, hX2, hΛ20]
  have hn_dom (x : ℝ) (hx : Lo + 3 ≤ x) : Real.log lo + 1 ≤ x := by
    linarith only [hLo, hx]
  have hy_dom (x : ℝ) (hx : Lo - ell W + 3 ≤ x) : Real.log (Wy W).lo + 1 ≤ x := by
    linarith only [hWlog, hx]
  have hn_bound : ∀ x, Lo + 3 ≤ x → 0 ≤ Fb (Qs lo) x ∧ Fb (Qs lo) x ≤ 2 :=
    fun x hx => ⟨(hFn x (hn_dom x hx)).1, by linarith only [(hFn x (hn_dom x hx)).2.1, hup lo hlo1]⟩
  have hy_bound : ∀ x, Lo - ell W + 3 ≤ x →
      0 ≤ Fb (Qs (Wy W).lo) x ∧ Fb (Qs (Wy W).lo) x ≤ 2 :=
    fun x hx => ⟨(hFy x (hy_dom x hx)).1, by linarith only [(hFy x (hy_dom x hx)).2.1, hup _ hWlo1]⟩
  have hKn : 0 ≤ 4 * Qs lo := by
    unfold Qs
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg hlo0.le _)
  -- the core estimate
  have key := L36_core (S := S) (φn := Fb (Qs lo)) (φy := Fb (Qs (Wy W).lo)) (a := Lo - ell W + 3)
    (b := Real.log W.hi - ell W - 3 - 2 * Lt W τ) (α := Lo + 3) (β := Real.log W.hi - 3) (ℓ := ell W)
    (t := Lt W τ) (δ := δ) (ςn := ςn) (ςy := ςy) (Λ := Λ) (Kn := 4 * Qs lo) (Ky := 4 * Qs (Wy W).lo)
    (R := R) (by rw [hell]; linarith only [hLo0]) (by rw [hell]; positivity) (by ring) (by ring)
    (by linarith only [hLt1]) (by linarith only [hX, hX2, hΛ20, hlen, hΛ])
    (by
      intro s hs
      obtain ⟨-, -, hs1, hs2, -⟩ := hS.mem s hs
      have hs0 : (0 : ℝ) < s := lt_of_lt_of_le hY0 hs1
      refine ⟨by exact_mod_cast hY1.trans hs1, ?_, ?_⟩
      · rw [← hYlog]; exact Real.log_le_log hY0 hs1
      · have := Real.log_le_log hs0 hs2
        rw [Real.log_rpow hY0, hYlog] at this
        have hLt_eq : Lt W τ = τ * ell W := rfl
        nlinarith only [this, hLt_eq])
    (by
      set β := Real.log W.hi - 3
      have hβ : 1 ≤ β := by dsimp [β]; linarith only [hlen, hΛ, hΛ20, hLo0]
      have e1 : Real.exp (β - Lt W τ) ≤ Real.exp (β - 1) :=
        Real.exp_le_exp.mpr (by linarith only [hLt1])
      have e2 : Real.exp β = Real.exp (β - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
      have e3 : 1 ≤ Real.exp (β - 1) := Real.one_le_exp (by linarith only [hβ])
      have e4 : 2 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have e5 := mul_le_mul_of_nonneg_left e4 (Real.exp_pos (β - 1)).le
      linarith only [e1, e2, e3, e5])
    hKn
    hn_bound (fun x x' hx hx' => (hFn x (hn_dom x hx)).2.2 x' (hn_dom x' hx'))
    hy_bound (fun x x' hx hx' => (hFy x (hy_dom x hx)).2.2 x' (hy_dom x' hx'))
    (by
      calc 4 * Qs lo * Real.exp (-(Lo - ell W + 3)) ≤ 4 * Qs lo * lo ^ (-(0.6 : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp hKn
        _ = 4 * (lo ^ (0.59 : ℝ) * lo ^ (-(0.6 : ℝ))) := by unfold Qs; ring
        _ = δ := by rw [← Real.rpow_add hlo0, hδ]; norm_num)
    (by
      have : lo ^ (-(0.6 : ℝ)) ≤ lo ^ (-(0.01 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hlo1 (by norm_num)
      rw [hδ]; linarith only [hexp, this, Real.rpow_nonneg hlo0.le (-(0.01 : ℝ))])
    hςn hςy (by linarith only [hΛ20]) (by linarith only [hlen, hΛ]) hVn
    (L36_restrict_error W _ _ _
      (by rw [hWlog]) (by rw [hWhi]) hab (by linarith only [hLt1])
      (fun x hx y hy => (hFy x (hy_dom x hx.1)).2.2 y (hy_dom y hy.1)) hVy)
    hR0.le
    (by
      intro n hn1 hn
      rw [hRdef]
      refine L14_pointwise (Y5 W ^ (1 / 100 : ℝ)) ?_ S (fun s hs => (hS.mem s hs).2.2.2.2) 252 n hn1 ?_
      · unfold Y5; rw [← Real.rpow_mul hlo0.le]; norm_num at h3 ⊢; exact h3
      · refine hn.trans ?_
        unfold Y5
        rw [← Real.rpow_mul hlo0.le, ← Real.rpow_natCast, ← Real.rpow_mul hlo0.le, Real.rpow_def_of_pos hlo0]
        refine Real.exp_le_exp.mpr ?_
        rw [← hLo]
        -- The cutoff exponent is 0.4 * 0.01 * 252 = 1 + 8 / 1000.
        have hlenLo : Λ ≤ 8 * η * Lo := hlen2
        have hηLo := mul_le_mul_of_nonneg_right hη1 hLo0.le
        push_cast
        nlinarith only [hlenLo, hlen, hΛ, hηLo])
  -- the middle term
  have hΛ0 : 0 < Λ := by linarith only [hΛ20]
  have hbc0 : ∀ n, 0 ≤ badCount S n := fun n => sum_nonneg fun _ _ => ind_nonneg _
  have hBS : ∑ n ∈ Ico ⌈Real.exp (Lo + 3)⌉₊ ⌊Real.exp (Real.log W.hi - 3)⌋₊, badCount S n / n ≤
      q * ms S * Λ := by
    have hE : W.E (badCount S) ≤ q * ms S := (div_le_iff₀ hm0).mp hq
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hE hΛ0.le)
    rw [← Win.sum_eq_E_mul hΛ0]
    refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun n _ _ => div_nonneg (hbc0 n) n.cast_nonneg
    obtain ⟨ha, hb⟩ := mem_Ico.mp hn
    rw [Win.mem_pts hlo0.le hhi0.le]
    constructor
    · refine lt_of_lt_of_le ?_ (Nat.ceil_le.mp ha)
      rw [← hlo, ← Real.log_lt_iff_lt_exp hlo0]; linarith only [hLo]
    · refine ((Nat.le_floor_iff (Real.exp_pos _).le).mp hb.le).trans ?_
      rw [← Real.le_log_iff_exp_le hhi0]; linarith only
  have hq0 : 0 ≤ q := le_trans (div_nonneg (Win.E_nonneg hΛ0.le fun n _ => hbc0 n) hm0.le) hq
  -- conclusion
  have hdq : ∑ s ∈ S, 1 / (s : ℝ) * dq W τ (Real.log s) =
      (∑ s ∈ S, 1 / (s : ℝ) * ∫ x in (Lo - ell W + 3)..(Real.log W.hi - ell W - 3 - 2 * Lt W τ),
        |Fb (Qs lo) (x + Real.log s) - Fb (Qs (Wy W).lo) x|) / Xlen W τ := by
    rw [sum_div]
    refine sum_congr rfl fun s _ => ?_
    unfold dq
    rw [mul_div_assoc]
  rw [hdq]
  set T := ∑ s ∈ S, 1 / (s : ℝ) * ∫ x in (Lo - ell W + 3)..(Real.log W.hi - ell W - 3 - 2 * Lt W τ),
        |Fb (Qs lo) (x + Real.log s) - Fb (Qs (Wy W).lo) x| with hT
  have hδe : M * δ ≤ e := by
    have : lo ^ (-(0.01 : ℝ)) = 1 / lo ^ (0.01 : ℝ) := by rw [Real.rpow_neg hlo0.le, one_div]
    rw [hδ, this]
    rw [div_le_iff₀ he] at h2
    have hp : 0 < lo ^ (0.01 : ℝ) := by positivity
    rw [show M * (4 * (1 / lo ^ (0.01 : ℝ))) = 4 * M / lo ^ (0.01 : ℝ) by ring, div_le_iff₀ hp]
    nlinarith only [h2]
  have hCore := key.trans (add_le_add le_rfl hBS)
  exact L36_average hm0 hΛ0 hX2 (Real.sqrt_nonneg ςn) (Real.sqrt_nonneg ςy)
    hq0 hR0.le hδ0.le hc hτ hS.mass hCore (by rw [← hM]; exact hδe)

end E424
