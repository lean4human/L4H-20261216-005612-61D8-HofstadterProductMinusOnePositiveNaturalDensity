-- SPDX-License-Identifier: Apache-2.0
-- Source: https://github.com/PalomarArchive/Dominik-O22--erdos424-density--234c44671c69/blob/880d923260c4553da6747f3893b42eddc36323b5/E424/LowBand/L37.lean
-- Modified for Lean4Human problem 2C1E.

import E424.LowBand.Defs
import E424.HighBand.L35
import E424.LowBand.L37Aux

/-!
 Section 9 of the outline: L37

`dq` is Lipschitz in `u` with Lipschitz bound `8 Q_y`. Substituting `x ↦ z - w`, `w = u' - u`, moves the
shift onto `F̄_y`, which is `4 Q_y`-Lipschitz (`L35_bounds`). The two boundary strips of length `w`
cost `2 · 2 · w` (both integrands are bounded by `2`), which `X ≥ 1` and `Q_y ≥ 1` absorb.
-/

open Finset MeasureTheory

namespace E424

private theorem L37_shift (f g : ℝ → ℝ) {a b u u' Kf Kg : ℝ}
    (hu : u ≤ u') (hw : a + (u' - u) ≤ b) (hKg : 0 ≤ Kg)
    (hfB : ∀ z, a ≤ z → 0 ≤ f (z + u) ∧ f (z + u) ≤ 2)
    (hgB : ∀ z, a ≤ z → 0 ≤ g z ∧ g z ≤ 2)
    (hfL : ∀ z z', a ≤ z → a ≤ z' →
      |f (z + u) - f (z' + u)| ≤ Kf * |z - z'|)
    (hgL : ∀ z z', a ≤ z → a ≤ z' → |g z - g z'| ≤ Kg * |z - z'|) :
    |(∫ x in a..b, |f (x + u) - g x|) - (∫ x in a..b, |f (x + u') - g x|)| ≤
      Kg * (u' - u) * (b - a) + 2 * 2 * (u' - u) := by
  let J (t z : ℝ) := |f (z + u) - g (z - t)|
  have hw0 : 0 ≤ u' - u := sub_nonneg.mpr hu
  have hJc (t : ℝ) (ht : 0 ≤ t) : ContinuousOn (J t) (Set.Icc (a + t) (b + t)) := by
    refine continuousOn_of_lip (C := Kf + Kg) ?_
    intro z hz z' hz'
    have hza : a + t ≤ z := hz.1
    have hz'a : a + t ≤ z' := hz'.1
    have hA := hfL z z' ((le_add_of_nonneg_right ht).trans hza)
      ((le_add_of_nonneg_right ht).trans hz'a)
    have hB := hgL (z - t) (z' - t) (by linarith only [hza]) (by linarith only [hz'a])
    rw [show z - t - (z' - t) = z - z' by ring] at hB
    change |(|f (z + u) - g (z - t)| - |f (z' + u) - g (z' - t)|)| ≤ _
    exact (abs_abs_sub_le hA hB).trans (le_of_eq (by ring))
  have hJb (t z : ℝ) (ht : 0 ≤ t) (hz : a + t ≤ z) : |J t z| ≤ 2 := by
    have hA := hfB z (by linarith only [hz, ht])
    have hB := hgB (z - t) (by linarith only [hz])
    change |(|f (z + u) - g (z - t)|)| ≤ 2
    rw [abs_abs, abs_le]
    constructor <;> linarith only [hA.1, hA.2, hB.1, hB.2]
  have hKJ : ∀ z ∈ Set.Icc (a + (u' - u)) b, |J (u' - u) z - J 0 z| ≤ Kg * (u' - u) := by
    intro z hz
    have h1 := abs_abs_sub_le_self (A := f (z + u)) (B := g (z - (u' - u))) (C := g z)
    have h2 := hgL (z - (u' - u)) z (by linarith only [hz.1]) (by linarith only [hz.1, hw0])
    rw [show z - (u' - u) - z = -(u' - u) by ring, abs_neg, abs_of_nonneg hw0] at h2
    simpa only [J, sub_zero] using h1.trans h2
  have hJ0 : ContinuousOn (J 0) (Set.Icc a b) := by
    simpa only [add_zero] using hJc 0 le_rfl
  have hbound := shift_bound hw0 hw (mul_nonneg hKg hw0) (hJc (u' - u) hw0) hJ0 hKJ
    (fun z hz => hJb (u' - u) z hw0 (hw.trans hz.1))
    (fun z hz => hJb 0 z le_rfl (by simpa only [add_zero] using hz.1))
  have hIu' : (∫ x in a..b, |f (x + u') - g x|) =
      ∫ z in (a + (u' - u))..(b + (u' - u)), J (u' - u) z := by
    rw [← intervalIntegral.integral_comp_add_right (J (u' - u)) (u' - u)]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [J]
    rw [show x + (u' - u) + u = x + u' by ring, show x + (u' - u) - (u' - u) = x by ring]
  rw [hIu', abs_sub_comm]
  simpa only [J, sub_zero] using hbound

/-- **Lemma 37**, `d` is Lipschitz with the small bound `8 Q_y`. -/
theorem L37 (η τ : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 1000) (hτ : 0 < τ) (hτ1 : τ ≤ η / 4) :
    ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 →
    ∀ u ∈ Set.Icc (ell W - 1) (ell W + Lt W τ + 1), ∀ u' ∈ Set.Icc (ell W - 1) (ell W + Lt W τ + 1),
      |dq W τ u - dq W τ u'| ≤ 8 * Qs (Wy W).lo * |u - u'| := by
  obtain ⟨N1, hN1⟩ := L35_bounds
  refine ⟨Real.exp (max (12 / η) (2 * |Real.log (max N1 1)| + 1)), fun W hW => ?_⟩
  intro u hu u' hu'
  wlog huu : u ≤ u' generalizing u u'
  · have h := this u' hu' u hu (le_of_not_ge huu)
    rw [abs_sub_comm (dq W τ u), abs_sub_comm u]
    exact h
  set T := max (12 / η) (2 * |Real.log (max N1 1)| + 1) with hT
  have hTa : 12 / η ≤ T := le_max_left _ _
  have hTb : 2 * |Real.log (max N1 1)| + 1 ≤ T := le_max_right _ _
  have hlo0 : 0 < W.lo := by linarith only [hW.three_le]
  have hlo1 : 1 ≤ W.lo := by linarith only [hW.three_le]
  have hLT : T ≤ Real.log W.lo := by
    rw [← Real.log_exp T]
    exact Real.log_le_log (Real.exp_pos T) hW.le_lo
  have hL0 : 0 < Real.log W.lo := lt_of_lt_of_le (div_pos (by norm_num) hη) (hTa.trans hLT)
  have hηL : 12 ≤ η * Real.log W.lo := by
    have h := hTa.trans hLT
    rwa [div_le_iff₀ hη, mul_comm] at h
  have hlen : η * Real.log W.lo ≤ W.len := hW.le_len
  have hLt : Lt W τ = τ * (0.4 * Real.log W.lo) := rfl
  have hLt1 : Lt W τ ≤ 0.1 * (η * Real.log W.lo) := by
    rw [hLt]
    nlinarith only [mul_le_mul_of_nonneg_right hτ1 hL0.le]
  have hXdef : Xlen W τ = W.len - 6 - 2 * Lt W τ := rfl
  have hX1 : 1 ≤ Xlen W τ := by rw [hXdef]; linarith only [hηL, hlen, hLt1]
  have hXw : Lt W τ + 2 ≤ Xlen W τ := by rw [hXdef]; linarith only [hηL, hlen, hLt1]
  have hXpos : 0 < Xlen W τ := by linarith only [hX1]
  -- the scale `lo' = lo / Y5 = lo^0.6`, the lower limit of `dq` is `log lo' + 3`
  have hY5pos : 0 < Y5 W := Real.rpow_pos_of_pos hlo0 _
  have hY5log : Real.log (Y5 W) = 0.4 * Real.log W.lo := by
    unfold Y5; rw [Real.log_rpow hlo0]
  have hlo'eq : (Wy W).lo = W.lo / Y5 W := rfl
  have hlo'pos : 0 < (Wy W).lo := div_pos hlo0 hY5pos
  have hlo'log : Real.log (Wy W).lo = 0.6 * Real.log W.lo := by
    rw [hlo'eq, Real.log_div hlo0.ne' hY5pos.ne', hY5log]; ring
  have hM1 : 1 ≤ max N1 1 := le_max_right _ _
  have hMpos : 0 < max N1 1 := lt_of_lt_of_le one_pos hM1
  have hlogM : Real.log (max N1 1) ≤ 0.6 * Real.log W.lo := by
    have h1 := le_abs_self (Real.log (max N1 1))
    have h2 : 2 * |Real.log (max N1 1)| + 1 ≤ Real.log W.lo := hTb.trans hLT
    linarith only [h1, h2, hL0]
  have hMlo' : max N1 1 ≤ (Wy W).lo :=
    (Real.log_le_log_iff hMpos hlo'pos).1 (by rw [hlo'log]; exact hlogM)
  have hMlo : max N1 1 ≤ W.lo :=
    (Real.log_le_log_iff hMpos hlo0).1 (by linarith only [hlogM, hL0])
  have hFn := hN1 W.lo ((le_max_left _ _).trans hMlo)
  have hFy := hN1 (Wy W).lo ((le_max_left _ _).trans hMlo')
  have hlo'1 : 1 ≤ (Wy W).lo := hM1.trans hMlo'
  have hQ' : 1 ≤ Qs (Wy W).lo := Real.one_le_rpow hlo'1 (by norm_num)
  have hQ'0 : 0 ≤ Qs (Wy W).lo := by linarith only [hQ']
  have hup : ∀ lo : ℝ, 1 ≤ lo → lo ^ (-(0.4 : ℝ)) ≤ 1 := fun lo h =>
    Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)
  have hupn := hup W.lo hlo1
  have hupy := hup (Wy W).lo hlo'1
  have hFnB : ∀ x, Real.log W.lo + 1 ≤ x → 0 ≤ Fb (Qs W.lo) x ∧ Fb (Qs W.lo) x ≤ 2 := fun x hx =>
    ⟨(hFn x hx).1, by linarith only [(hFn x hx).2.1, hupn]⟩
  have hFyB : ∀ x, Real.log (Wy W).lo + 1 ≤ x → 0 ≤ Fb (Qs (Wy W).lo) x ∧ Fb (Qs (Wy W).lo) x ≤ 2 :=
    fun x hx => ⟨(hFy x hx).1, by linarith only [(hFy x hx).2.1, hupy]⟩
  have hFnL : ∀ x x', Real.log W.lo + 1 ≤ x → Real.log W.lo + 1 ≤ x' →
      |Fb (Qs W.lo) x - Fb (Qs W.lo) x'| ≤ 4 * Qs W.lo * |x - x'| :=
    fun x x' hx hx' => (hFn x hx).2.2 x' hx'
  have hFyL : ∀ x x', Real.log (Wy W).lo + 1 ≤ x → Real.log (Wy W).lo + 1 ≤ x' →
      |Fb (Qs (Wy W).lo) x - Fb (Qs (Wy W).lo) x'| ≤ 4 * Qs (Wy W).lo * |x - x'| :=
    fun x x' hx hx' => (hFy x hx).2.2 x' hx'
  -- the window limits of `dq`
  unfold dq
  set a := Real.log W.lo - ell W + 3 with ha
  set b := Real.log W.hi - ell W - 3 - 2 * Lt W τ with hb
  have hell : ell W = 0.4 * Real.log W.lo := rfl
  have hab : b - a = Xlen W τ := by
    rw [ha, hb, hXdef, Win.len, Real.log_div (lt_trans hlo0 hW.lo_lt).ne' hlo0.ne', hell]
    ring
  have hw0 : 0 ≤ u' - u := sub_nonneg.2 huu
  have hwb : a + (u' - u) ≤ b := by
    linarith only [hu.1, hu'.2, hab, hXw]
  -- arguments stay in the regions where `F̄_n` and `F̄_y` are bounded and Lipschitz
  have hAr : ∀ z, a ≤ z → Real.log W.lo + 1 ≤ z + u := fun z hz => by
    linarith only [hu.1, hz, hell, ha]
  have hBr : ∀ z, a ≤ z → Real.log (Wy W).lo + 1 ≤ z := fun z hz => by
    linarith only [hz, hlo'log, hell, ha]
  have hKg : 0 ≤ 4 * Qs (Wy W).lo := mul_nonneg (by norm_num) hQ'0
  have key := L37_shift (Fb (Qs W.lo)) (Fb (Qs (Wy W).lo)) huu hwb hKg
    (fun z hz => hFnB (z + u) (hAr z hz)) (fun z hz => hFyB z (hBr z hz))
    (Kf := 4 * Qs W.lo)
    (fun z z' hz hz' => by
      have h := hFnL (z + u) (z' + u) (hAr z hz) (hAr z' hz')
      rwa [show z + u - (z' + u) = z - z' by ring] at h)
    (fun z z' hz hz' => hFyL z z' (hBr z hz) (hBr z' hz'))
  rw [hab] at key
  have habs : |u - u'| = u' - u := by rw [abs_sub_comm]; exact abs_of_nonneg hw0
  have hQX : 1 ≤ Qs (Wy W).lo * Xlen W τ := by
    simpa only [one_mul] using mul_le_mul hQ' hX1 (by norm_num : (0 : ℝ) ≤ 1) hQ'0
  have hw_le : u' - u ≤ (u' - u) * (Qs (Wy W).lo * Xlen W τ) := le_mul_of_one_le_right hw0 hQX
  rw [← sub_div, abs_div, abs_of_pos hXpos, div_le_iff₀ hXpos, habs]
  nlinarith only [key, hw_le]

end E424
