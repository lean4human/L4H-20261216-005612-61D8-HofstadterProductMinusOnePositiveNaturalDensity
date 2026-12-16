-- SPDX-License-Identifier: Apache-2.0
-- Source: https://github.com/PalomarArchive/Dominik-O22--erdos424-density--234c44671c69/blob/880d923260c4553da6747f3893b42eddc36323b5/E424/HighBand/L35.lean
-- Modified for Lean4Human problem 2C1E.

import E424.DirichletError.Basic
import E424.PropD
import E424.Tools.T4
import E424.Tools.T11
import E424.HighBand.L35Aux5

/-!
 Section 8 of the outline: L35
-/

open Finset MeasureTheory

namespace E424

/-- **Lemma 35**, bounds for `F̄` on `[log lo + 1, ∞)`. -/
theorem L35_bounds : ∃ N0 : ℝ, ∀ lo ≥ N0, ∀ x, Real.log lo + 1 ≤ x →
    0 ≤ Fb (Qs lo) x ∧ Fb (Qs lo) x ≤ 1 + lo ^ (-(0.4 : ℝ)) ∧
    ∀ x', Real.log lo + 1 ≤ x' → |Fb (Qs lo) x - Fb (Qs lo) x'| ≤ 4 * Qs lo * |x - x'| :=
  Sm35.bounds

private theorem L35_dyadic_cutoff {η N0 : ℝ} (W : Win) (hW : W.Adm η N0)
    (hη1 : η ≤ 1 / 1000) (hlo1 : 1 ≤ W.lo) :
    ∀ k ∈ W.dy, ((2 : ℝ) ^ k) ^ (0.58 : ℝ) ≤ W.lo ^ (-(0.005 : ℝ)) * Qs W.lo := by
  have hlo0 := hW.lo_pos
  have hhi0 := hW.hi_pos
  have hlen : W.len = Real.log W.hi - Real.log W.lo := Real.log_div hhi0.ne' hlo0.ne'
  have hhi : W.hi ≤ W.lo ^ (1.008 : ℝ) := by
    rw [← Real.log_le_log_iff hhi0 (by positivity), Real.log_rpow hlo0]
    have hη8 : 8 * η ≤ (0.008 : ℝ) := by linarith only [hη1]
    have hscaled := mul_le_mul_of_nonneg_right hη8 (Real.log_nonneg hlo1)
    linarith only [hW.len_le, hlen, hscaled]
  intro k hk
  have hk2 := (mem_filter.mp hk).2.2
  have hp0 : (0 : ℝ) < 2 ^ k := by positivity
  calc ((2 : ℝ) ^ k) ^ (0.58 : ℝ) ≤ (W.lo ^ (1.008 : ℝ)) ^ (0.58 : ℝ) :=
        Real.rpow_le_rpow hp0.le (by linarith only [hk2, hhi, hp0.le]) (by norm_num)
    _ = W.lo ^ (0.58464 : ℝ) := by rw [← Real.rpow_mul hlo0.le]; norm_num
    _ ≤ W.lo ^ (0.585 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlo1 (by norm_num)
    _ = W.lo ^ (-(0.005 : ℝ)) * Qs W.lo := by
        unfold Qs; rw [← Real.rpow_add hlo0]; norm_num

private theorem L35_error_budget {K e e1 lo L T H : ℝ} (hK : 0 < K) (hlo0 : 0 < lo)
    (he1 : e1 = e / (4 * K)) (he10 : 0 < e1) (hL21 : 21 ≤ L) (hHL : L ≤ H)
    (hH : H = T * L) (hT0 : 0 < T) (hLe : 1 / e1 ≤ L) (hloE : 1 / e1 ≤ lo ^ (0.01 : ℝ)) :
    K * (1 / H ^ 2 + e1 + (lo ^ (-(0.005 : ℝ))) ^ 2 + (T / H) ^ 4) ≤ e := by
  have hL1 : 1 ≤ L := (by norm_num : (1 : ℝ) ≤ 21).trans hL21
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hLe' : 1 / L ≤ e1 := by
    rw [div_le_iff₀ hL0, mul_comm e1 L]
    exact (div_le_iff₀ he10).mp hLe
  have hH1 : 1 ≤ H := hL1.trans hHL
  have hHsq : H ≤ H ^ 2 := by
    calc H = 1 * H := (one_mul _).symm
      _ ≤ H * H := mul_le_mul_of_nonneg_right hH1 (zero_le_one.trans hH1)
      _ = H ^ 2 := (pow_two _).symm
  have t1 : 1 / H ^ 2 ≤ e1 := (one_div_le_one_div_of_le hL0 (hHL.trans hHsq)).trans hLe'
  have t2 : (lo ^ (-(0.005 : ℝ))) ^ 2 ≤ e1 := by
    have hpow : (lo ^ (-(0.005 : ℝ))) ^ 2 = 1 / lo ^ (0.01 : ℝ) := by
      rw [pow_two, ← Real.rpow_add hlo0, one_div, ← Real.rpow_neg hlo0.le]; norm_num
    rw [hpow, div_le_iff₀ (Real.rpow_pos_of_pos hlo0 _), mul_comm e1]
    exact (div_le_iff₀ he10).mp hloE
  have t3 : (T / H) ^ 4 ≤ e1 := by
    have hratio : T / H = 1 / L := by
      rw [hH]
      field_simp [hT0.ne', hL0.ne'] <;> ring
    rw [hratio]
    calc (1 / L) ^ 4 ≤ (1 / L) ^ 1 :=
          pow_le_pow_of_le_one (by positivity) ((div_le_one hL0).mpr hL1) (by norm_num)
      _ = 1 / L := pow_one _
      _ ≤ e1 := hLe'
  calc
    K * (1 / H ^ 2 + e1 + (lo ^ (-(0.005 : ℝ))) ^ 2 + (T / H) ^ 4)
      ≤ K * (e1 + e1 + e1 + e1) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add t1 le_rfl) t2) t3) hK.le
    _ = e := by
      rw [he1]
      field_simp [hK.ne'] <;> ring

/-- **Lemma 35**, main bound. Step (1) uses the *averaged* discrepancy `(1/H') ∑_h D_W(h)`. -/
theorem L35 (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 1000) : ∃ C > 0, ∀ e > 0, ∃ N0 : ℝ,
    ∀ W : Win, W.Adm η N0 →
      L2err W ≤ C * (∑ k ∈ W.dy, ∫ t in Band W.lo (2 ^ k), ‖Fp (2 ^ k) t‖ ^ 2) + e * W.len := by
  obtain ⟨K, hK, hex⟩ := Sm35.explicit_bound
  refine ⟨2, by norm_num, fun e he => ?_⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = C2 * 200 := ⟨_, rfl⟩
  have hH1 : ∀ lo, H1 lo = Real.log lo ^ p := fun lo => by rw [H1, K2, ← pow_mul, ← hp]
  set e1 := e / (4 * K) with he1
  have he10 : 0 < e1 := by positivity
  obtain ⟨N1, hD⟩ := PropD η hη (p + 2) e1 he10
  -- everything needed for large `lo`
  have hlog := Real.tendsto_log_atTop
  have ev1 : ∀ᶠ lo : ℝ in Filter.atTop, max (max 21 (6 / η)) (1 / e1) ≤ Real.log lo :=
    hlog.eventually_ge_atTop _
  have ev2 : ∀ᶠ lo : ℝ in Filter.atTop, Real.log lo ^ (p + 2) ≤ lo ^ (0.1 : ℝ) := by
    have := (isLittleO_log_rpow_rpow_atTop ((p + 2 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 0.1)).bound one_pos
    filter_upwards [this, Filter.eventually_ge_atTop 1] with lo h h1
    rw [Real.rpow_natCast, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (Real.log_nonneg h1) _), abs_of_nonneg (by positivity)] at h
    exact h
  have ev3 : ∀ᶠ lo : ℝ in Filter.atTop, 1 / e1 ≤ lo ^ (0.01 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have ev4 : ∀ᶠ lo : ℝ in Filter.atTop, 10 ≤ lo ^ (0.59 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (ev1.and (ev2.and (ev3.and ev4)))
  refine ⟨max N1 N2, fun W hW => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hN2 W.lo ((le_max_right _ _).trans hW.le_lo)
  obtain ⟨_, hD, _⟩ := hD W (hW.mono (le_max_left _ _))
  have hLpos := hW.len_pos hη
  have hlo0 := hW.lo_pos
  have hlo1 : 1 ≤ W.lo := by linarith only [hW.three_le]
  set lo := W.lo with hlo
  set L := Real.log lo with hL
  have hL21 : 21 ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans h1)
  have hL6 : 6 / η ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans h1)
  have hLe : 1 / e1 ≤ L := (le_max_right _ _).trans h1
  have hL1 : 1 ≤ L := (by norm_num : (1 : ℝ) ≤ 21).trans hL21
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hlen6 : 6 ≤ W.len := by
    have hlenl : η * L ≤ W.len := hW.le_len
    rw [div_le_iff₀ hη, mul_comm L η] at hL6
    exact hL6.trans hlenl
  set T := H1 lo with hT
  have hTp : T = L ^ p := hH1 lo
  have hT1 : 1 ≤ T := by rw [hTp]; exact one_le_pow₀ hL1
  have hT0 : 0 < T := zero_lt_one.trans_le hT1
  set H := T * L with hH
  have hHL : L ≤ H := by
    rw [hH]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hT1 hL0.le
  have hTH : T ≤ H := by
    rw [hH]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hL1 hT0.le
  have hH0 : 0 < H := hL0.trans_le hHL
  have h21 : 21 * H ≤ L ^ (p + 2) := by
    have hpow : L ^ (p + 2) = H * L := by rw [hH, hTp]; ring
    rw [hpow, mul_comm 21 H]
    exact mul_le_mul_of_nonneg_left hL21 hH0.le
  have h21' : 21 * H ≤ lo ^ (0.1 : ℝ) := h21.trans h2
  have hpow : ∀ a : ℝ, a ≤ 1 → lo ^ a ≤ lo := fun a ha => by
    calc lo ^ a ≤ lo ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlo1 ha
      _ = lo := Real.rpow_one lo
  set M := ⌈20 * H⌉₊ with hM
  have hM1 : 20 * H ≤ M := Nat.le_ceil _
  have hM2 : (M : ℝ) ≤ 21 * H := by
    have hceil : (M : ℝ) ≤ 20 * H + 1 :=
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ 20 * H)).le
    linarith only [hceil, hL21, hHL]
  have key := hex W (Qs lo) H T M (lo ^ (-(0.005 : ℝ))) e1 hlo1 hW.lo_lt hlen6 h4
    (by linarith only [hL21, hHL])
    (by
      calc 20 * H ^ 2 ≤ (21 * H) * (21 * H) := by nlinarith only [sq_nonneg H]
        _ ≤ lo ^ (0.1 : ℝ) * lo ^ (0.1 : ℝ) := by gcongr
        _ = lo ^ (0.2 : ℝ) := by rw [← Real.rpow_add hlo0]; norm_num
        _ ≤ lo := hpow _ (by norm_num))
    (by
      calc Qs lo * H ≤ lo ^ (0.59 : ℝ) * lo ^ (0.1 : ℝ) := by
            unfold Qs
            exact mul_le_mul_of_nonneg_left (by linarith only [h21', hH0]) (by positivity)
        _ = lo ^ (0.69 : ℝ) := by rw [← Real.rpow_add hlo0]; norm_num
        _ ≤ lo := hpow _ (by norm_num))
    hM1 hM2 (hM2.trans (h21'.trans (hpow _ (by norm_num)))) hT0 hTH hT1
    (by positivity) he10.le (L35_dyadic_cutoff W hW hη1 hlo1)
    (by
      intro h hh1 hhM
      rw [Win.sum_eq_E_mul hLpos]
      refine mul_le_mul_of_nonneg_right ?_ hLpos.le
      refine hD h hh1 (le_trans ?_ (hM2.trans h21))
      exact_mod_cast hhM)
  have hbudget := L35_error_budget hK hlo0 he1 he10 hL21 hHL hH hT0 hLe h3
  exact key.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hbudget hLpos.le))

end E424
