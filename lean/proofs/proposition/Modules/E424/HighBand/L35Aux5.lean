-- SPDX-License-Identifier: Apache-2.0
-- Source: https://github.com/PalomarArchive/Dominik-O22--erdos424-density--234c44671c69/blob/880d923260c4553da6747f3893b42eddc36323b5/E424/HighBand/L35Aux5.lean
-- Modified for Lean4Human problem 2C1E.

import E424.HighBand.L35Aux4

/-!
 Lemma 35, part 5: the bound with all parameters explicit
-/

open Finset MeasureTheory

open E424 E424.Sm35

/-- `∑_N` of the coarse smoothings is `F̄`. -/
theorem E424.Sm35.sum_Sm_eq_Fb (W : Win) (hlo : 1 ≤ W.lo) {Q x : ℝ} (hQ : 10 ≤ Q)
    (hx1 : 20 * W.lo ≤ Real.exp x) (hx2 : 20 * Real.exp x ≤ W.hi) :
    ∑ k ∈ W.dy, Sm (2 ^ k) Q x = Fb Q x := by
  have hQ0 : 0 < Q := by linarith
  set X := Real.exp x with hX
  have hX0 : 0 < X := Real.exp_pos x
  have hM1 : Real.exp (x + 1) ≤ (⌈W.hi⌉₊ : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [Real.exp_add]
    have := Real.exp_one_lt_d9
    nlinarith
  rw [Fb_eq (by linarith) hM1]
  have h1 : ∀ k ∈ W.dy, Sm (2 ^ k) Q x = ∑ n ∈ Icc 1 ⌈W.hi⌉₊, cf (2 ^ k) n * tri Q (x - Real.log n) := by
    intro k hk
    refine Sm_extend (by positivity) ?_
    have := (mem_filter.mp hk).2.2
    have hp : (0 : ℝ) < 2 ^ k := by positivity
    exact le_trans (by linarith) (Nat.le_ceil W.hi)
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [← sum_mul]
  by_cases hz : tri Q (x - Real.log n) = 0
  · rw [hz, mul_zero, mul_zero]
  congr 1
  have hδ : 1 / Q ≤ 1 / 10 := by gcongr
  have h2 := near (by norm_num) (by norm_num) (mem_Icc.mp hn).1
    ((lt_of_tri_ne_zero hQ0 hz).le.trans hδ)
  have h3 := sum_gw W (by linarith) (y := n) (by nlinarith [h2.1]) (by nlinarith [h2.2])
    (by nlinarith [h2.1])
  unfold cf
  rw [← sum_div, ← sum_mul, h3, one_mul]

private theorem smoothingPointwiseBound {C : ℝ} (hC : 0 < C)
    (hstep : ∀ (N H x : ℝ) (M : ℕ), 2 ≤ H → 20 * H ^ 2 ≤ N → 20 * H ≤ M →
      |Sm N (N / H) x - gw (Real.exp x / N) * F ⌊Real.exp x⌋₊| ≤
        C / H * (1 + Kf M ⌊Real.exp x⌋₊))
    (W : Win) {Q H : ℝ} {M : ℕ} (hlo : 1 ≤ W.lo) (hhi0 : 0 < W.hi) (hQ : 10 ≤ Q)
    (hH : 2 ≤ H) (hHlo : 20 * H ^ 2 ≤ W.lo) (hM1 : 20 * H ≤ M)
    (hM2 : (M : ℝ) ≤ 21 * H) :
    ∀ x ∈ Set.Icc (Real.log W.lo + 3) (Real.log W.hi - 3),
      (F ⌊Real.exp x⌋₊ - Fb Q x) ^ 2 ≤ 64 * C ^ 2 / H ^ 2 + 2688 * C ^ 2 / H * Kf M ⌊Real.exp x⌋₊ +
        8 * ∑ k ∈ W.dy, (Sm (2 ^ k) (2 ^ k / H) x - Sm (2 ^ k) Q x) ^ 2 := by
  have hlo0 : 0 < W.lo := zero_lt_one.trans_le hlo
  have hH0 : 0 < H := by linarith only [hH]
  have hE : 20 ≤ Real.exp 3 := by
    have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    have := Real.exp_one_gt_d9
    calc (20 : ℝ) ≤ 2.7182818283 ^ 3 := by norm_num
      _ ≤ _ := by gcongr
  have hdy : ∀ k ∈ W.dy, 4 * W.lo ≤ (2 : ℝ) ^ k ∧ 16 * (2 : ℝ) ^ k ≤ W.hi := fun k hk => (mem_filter.mp hk).2
  let S1 : ℕ → ℝ → ℝ := fun k x => Sm (2 ^ k) (2 ^ k / H) x
  let S2 : ℕ → ℝ → ℝ := fun k x => Sm (2 ^ k) Q x
  change ∀ x ∈ Set.Icc (Real.log W.lo + 3) (Real.log W.hi - 3),
    (F ⌊Real.exp x⌋₊ - Fb Q x) ^ 2 ≤ 64 * C ^ 2 / H ^ 2 + 2688 * C ^ 2 / H * Kf M ⌊Real.exp x⌋₊ +
      8 * ∑ k ∈ W.dy, (S1 k x - S2 k x) ^ 2
  intro x hx
  set X := Real.exp x with hX
  have hX0 : 0 < X := Real.exp_pos x
  have hX1 : 20 * W.lo ≤ X := by
    calc 20 * W.lo ≤ Real.exp 3 * W.lo := by gcongr
      _ = Real.exp (Real.log W.lo + 3) := by rw [Real.exp_add, Real.exp_log hlo0, mul_comm]
      _ ≤ X := Real.exp_le_exp.mpr hx.1
  have hX2 : 20 * X ≤ W.hi := by
    have h1 : X ≤ W.hi / Real.exp 3 := by
      calc X ≤ Real.exp (Real.log W.hi - 3) := Real.exp_le_exp.mpr hx.2
        _ = _ := by rw [Real.exp_sub, Real.exp_log hhi0]
    rw [le_div_iff₀ (Real.exp_pos 3)] at h1
    calc 20 * X ≤ Real.exp 3 * X := mul_le_mul_of_nonneg_right hE hX0.le
      _ ≤ W.hi := by simpa only [mul_comm] using h1
  set m := ⌊X⌋₊ with hm
  have hK0 := Kf_nonneg M m
  have hK1 : Kf M m ≤ 42 * H := (Kf_le M m).trans (by linarith only [hM2])
  have hgw := sum_gw W hlo0 (y := X) (by linarith) (by linarith) (by linarith)
  have hFsum : F m = ∑ k ∈ W.dy, gw (X / 2 ^ k) * F m := by rw [← sum_mul, hgw, one_mul]
  have hFb := sum_Sm_eq_Fb W hlo hQ hX1 hX2
  have hout : ∀ k : ℕ, ¬(X / 8 < 2 ^ k ∧ (2 : ℝ) ^ k < 2 * X) → X ≤ 2 ^ k / 2 ∨ 8 * 2 ^ k ≤ X := by
    intro k hk
    rw [not_and_or, not_lt, not_lt] at hk
    rcases hk with hk | hk
    · exact Or.inr (by linarith only [hk])
    · exact Or.inl (by linarith only [hk])
  have hrk : ∀ k ∈ W.dy, (10 : ℝ) ≤ 2 ^ k / H := by
    intro k hk
    rw [le_div_iff₀ hH0]
    have h10 : 10 * H ≤ 20 * H ^ 2 := by nlinarith only [hH, sq_nonneg (H - 2)]
    have hN := (hdy k hk).1
    exact h10.trans (hHlo.trans (by linarith only [hlo, hN]))
  set u := ∑ k ∈ W.dy, (gw (X / 2 ^ k) * F m - S1 k x) with hu
  set v := ∑ k ∈ W.dy, (S1 k x - S2 k x) with hv
  have huv : F m - Fb Q x = u + v := by
    rw [hu, hv, ← sum_add_distrib, ← hFb]
    nth_rewrite 1 [hFsum]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  have hu2 : u ^ 2 ≤ 16 * (C / H * (1 + Kf M m)) ^ 2 := by
    set B := C / H * (1 + Kf M m) with hB
    have hB0 : 0 ≤ B := by positivity
    have hk1 : ∀ k ∈ W.dy, (gw (X / 2 ^ k) * F m - S1 k x) ^ 2 ≤
        if X / 8 < 2 ^ k ∧ (2 : ℝ) ^ k < 2 * X then B ^ 2 else 0 := by
      intro k hk
      split_ifs with hc
      · rw [← sq_abs, abs_sub_comm]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        have hN := (hdy k hk).1
        exact hstep (2 ^ k) H x M hH (hHlo.trans (by linarith only [hlo, hN])) hM1
      · simp only [S1]
        rw [gw_exp_eq_zero (by positivity) (hout k hc), Sm_eq_zero (by positivity) (hrk k hk) (hout k hc)]
        norm_num
    have h1 := sq_sum_overlap W.dy X (fun k => gw (X / 2 ^ k) * F m - S1 k x) (fun k hk hc => by
      simp only [S1]
      rw [gw_exp_eq_zero (by positivity) (hout k hc), Sm_eq_zero (by positivity) (hrk k hk) (hout k hc)]
      rw [zero_mul, sub_zero])
    refine h1.trans ?_
    have h2 := sum_le_sum hk1
    rw [← sum_filter, sum_const, nsmul_eq_mul] at h2
    have h3 : ((W.dy.filter fun k : ℕ => X / 8 < 2 ^ k ∧ (2 : ℝ) ^ k < 2 * X).card : ℝ) ≤ 4 := by
      exact_mod_cast card_overlap W.dy X
    have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg B)
    linarith only [h2, h4]
  have hv2 : v ^ 2 ≤ 4 * ∑ k ∈ W.dy, (S1 k x - S2 k x) ^ 2 :=
    sq_sum_overlap W.dy X (fun k => S1 k x - S2 k x) (fun k hk hc => by
      simp only [S1, S2]
      rw [Sm_eq_zero (by positivity) (hrk k hk) (hout k hc),
        Sm_eq_zero (by positivity) hQ (hout k hc), sub_zero])
  have hB2 : (C / H * (1 + Kf M m)) ^ 2 ≤ 2 * C ^ 2 / H ^ 2 + 84 * C ^ 2 / H * Kf M m := by
    have e1 : (C / H * (1 + Kf M m)) ^ 2 = C ^ 2 / H ^ 2 * (1 + Kf M m) ^ 2 := by ring
    have e2 : 2 * C ^ 2 / H ^ 2 + 84 * C ^ 2 / H * Kf M m =
        C ^ 2 / H ^ 2 * (2 + 2 * (42 * H) * Kf M m) := by field_simp; ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hprod := mul_le_mul_of_nonneg_right hK1 hK0
    nlinarith only [sq_nonneg (1 - Kf M m), hprod]
  rw [huv]
  have e3 : 64 * C ^ 2 / H ^ 2 + 2688 * C ^ 2 / H * Kf M m =
      32 * (2 * C ^ 2 / H ^ 2 + 84 * C ^ 2 / H * Kf M m) := by ring
  rw [e3]
  have e4 : (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by
    linarith only [sq_nonneg (u - v), sub_sq u v, add_sq u v]
  linarith only [hu2, hv2, hB2, e4]

private theorem quarterOfFourierBound {interval whole error bound mass : ℝ}
    (hinterval : interval ≤ whole) (hwhole : 0 ≤ whole)
    (hweight : 2 * Real.pi * whole ≤ error + mass) (herror : error ≤ bound) :
    interval ≤ (1 / 4) * (bound + mass) := by
  have hpi : (4 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
  have hscale : 4 * interval ≤ 4 * whole :=
    mul_le_mul_of_nonneg_left hinterval (by norm_num)
  have hfourier : 4 * whole ≤ 2 * Real.pi * whole :=
    mul_le_mul_of_nonneg_right hpi hwhole
  have hsum : 4 * interval ≤ bound + mass :=
    hscale.trans (hfourier.trans (hweight.trans (add_le_add_left herror mass)))
  linarith only [hsum]

private theorem smoothingBandIntegral {K : ℝ} (hK : 0 < K)
    (hwt : ∀ N T1 T0 q Q : ℝ, 1 ≤ N → 0 ≤ T1 → T1 ≤ N → 0 < T0 → T0 ≤ N →
      0 < Q → Q ≤ q →
      ∫ t, (Real.sinc (t / (2 * q)) ^ 2 - Real.sinc (t / (2 * Q)) ^ 2) ^ 2 * ‖Fp N t‖ ^ 2 ≤
        K * ((T1 / Q) ^ 2 + (q / T0) ^ 4) + ∫ t in {t : ℝ | T1 ≤ |t| ∧ |t| ≤ T0}, ‖Fp N t‖ ^ 2)
    (W : Win) {Q H T d : ℝ} (hlo : 1 ≤ W.lo) (hQ0 : 0 < Q) (hH0 : 0 < H)
    (hQH : Q * H ≤ W.lo) (hT : 0 < T) (hT1 : 1 ≤ T)
    (hab : Real.log W.lo + 3 ≤ Real.log W.hi - 3)
    {k : ℕ} (hk : k ∈ W.dy) (hdk : ((2 : ℝ) ^ k) ^ (0.58 : ℝ) ≤ d * Q) :
    (∫ x in (Real.log W.lo + 3)..(Real.log W.hi - 3),
      (Sm (2 ^ k) (2 ^ k / H) x - Sm (2 ^ k) Q x) ^ 2) ≤
      (1 / 4) * (K * (d ^ 2 + (T / H) ^ 4) +
        ∫ t in {t : ℝ | ((2 : ℝ) ^ k) ^ (0.58 : ℝ) ≤ |t| ∧ |t| ≤ 2 ^ k / T}, ‖Fp (2 ^ k) t‖ ^ 2) := by
  let N : ℝ := 2 ^ k
  let difference : ℝ → ℝ := fun x => Sm N (N / H) x - Sm N Q x
  change (∫ x in (Real.log W.lo + 3)..(Real.log W.hi - 3), (difference x) ^ 2) ≤
    (1 / 4) * (K * (d ^ 2 + (T / H) ^ 4) +
      ∫ t in {t : ℝ | N ^ (0.58 : ℝ) ≤ |t| ∧ |t| ≤ N / T}, ‖Fp N t‖ ^ 2)
  have hk1 : 4 * W.lo ≤ N := (mem_filter.mp hk).2.1
  have hN1 : 1 ≤ N := by linarith only [hlo, hk1]
  have hN0 : 0 < N := zero_lt_one.trans_le hN1
  have hq : 0 < N / H := div_pos hN0 hH0
  have hQq : Q ≤ N / H := by
    rw [le_div_iff₀ hH0]
    exact hQH.trans (by linarith only [hlo, hk1])
  have hcont : Continuous fun x => (difference x) ^ 2 :=
    ((continuous_Sm N (N / H)).sub (continuous_Sm N Q)).pow 2
  have hcompact : HasCompactSupport fun x => (difference x) ^ 2 :=
    ((hasCompactSupport_Sm N hq).sub (hasCompactSupport_Sm N hQ0)).comp_left
      (g := fun y : ℝ => y ^ 2) (by norm_num)
  have hinterval : (∫ x in (Real.log W.lo + 3)..(Real.log W.hi - 3), (difference x) ^ 2) ≤
      ∫ x, (difference x) ^ 2 := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_le_integral (hcont.integrable_of_hasCompactSupport hcompact)
      (Filter.Eventually.of_forall fun x => sq_nonneg (difference x))
  have hexp : N ^ (0.58 : ℝ) ≤ N := by
    calc N ^ (0.58 : ℝ) ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = N := Real.rpow_one N
  have hweight := hwt N (N ^ (0.58 : ℝ)) (N / T) (N / H) Q hN1 (Real.rpow_nonneg hN0.le _)
    hexp (div_pos hN0 hT) (div_le_self hN0.le hT1) hQ0 hQq
  have hratio : N / H / (N / T) = T / H := by
    field_simp [hN0.ne', hH0.ne', hT.ne'] <;> ring
  rw [hratio, plancherel_Sm hq hQ0 N] at hweight
  change 2 * Real.pi * (∫ x, (difference x) ^ 2) ≤
    K * ((N ^ (0.58 : ℝ) / Q) ^ 2 + (T / H) ^ 4) +
      ∫ t in {t : ℝ | N ^ (0.58 : ℝ) ≤ |t| ∧ |t| ≤ N / T}, ‖Fp N t‖ ^ 2 at hweight
  have hd' : (N ^ (0.58 : ℝ) / Q) ^ 2 ≤ d ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (Real.rpow_nonneg hN0.le _) hQ0.le) ((div_le_iff₀ hQ0).mpr hdk) 2
  have herror : K * ((N ^ (0.58 : ℝ) / Q) ^ 2 + (T / H) ^ 4) ≤ K * (d ^ 2 + (T / H) ^ 4) :=
    mul_le_mul_of_nonneg_left (add_le_add_left hd' ((T / H) ^ 4)) hK.le
  exact quarterOfFourierBound hinterval (integral_nonneg fun x => sq_nonneg (difference x)) hweight herror

/-- The bound with explicit parameters. -/
theorem E424.Sm35.explicit_bound : ∃ K > 0, ∀ (W : Win) (Q H T : ℝ) (M : ℕ) (d D : ℝ), 1 ≤ W.lo → W.lo < W.hi → 6 ≤ W.len →
    10 ≤ Q → 2 ≤ H → 20 * H ^ 2 ≤ W.lo → Q * H ≤ W.lo → 20 * H ≤ M → (M : ℝ) ≤ 21 * H → (M : ℝ) ≤ W.lo →
    0 < T → T ≤ H → 1 ≤ T → 0 ≤ d → 0 ≤ D →
    (∀ k ∈ W.dy, ((2 : ℝ) ^ k) ^ (0.58 : ℝ) ≤ d * Q) →
    (∀ h : ℕ, 1 ≤ h → h ≤ M → W.sum (fun n => ind (F (n + h) ≠ F n)) ≤ D * W.len) →
    (∫ x in (Real.log W.lo + 3)..(Real.log W.hi - 3), (F ⌊Real.exp x⌋₊ - Fb Q x) ^ 2) ≤
      2 * (∑ k ∈ W.dy, ∫ t in {t : ℝ | ((2 : ℝ) ^ k) ^ (0.58 : ℝ) ≤ |t| ∧ |t| ≤ 2 ^ k / T},
        ‖Fp (2 ^ k) t‖ ^ 2) + K * (1 / H ^ 2 + D + d ^ 2 + (T / H) ^ 4) * W.len := by
  obtain ⟨C, hC, hstep⟩ := step1
  obtain ⟨K, hK, hwt⟩ := weight_bound
  refine ⟨64 * C ^ 2 + 2688 * C ^ 2 * 42 + 4 * K, by positivity, ?_⟩
  intro W Q H T M d D hlo hlt hlen hQ hH hHlo hQH hM1 hM2 hM3 hT hTH hT1 hd hD hdk hDh
  have hlo0 : 0 < W.lo := zero_lt_one.trans_le hlo
  have hhi0 : 0 < W.hi := hlo0.trans hlt
  have hH0 : 0 < H := by linarith only [hH]
  have hQ0 : 0 < Q := by linarith only [hQ]
  have hlen' : W.len = Real.log W.hi - Real.log W.lo := Real.log_div hhi0.ne' hlo0.ne'
  -- the two families of smoothings
  let S1 : ℕ → ℝ → ℝ := fun k x => Sm (2 ^ k) (2 ^ k / H) x
  let S2 : ℕ → ℝ → ℝ := fun k x => Sm (2 ^ k) Q x
  have hab : Real.log W.lo + 3 ≤ Real.log W.hi - 3 := by linarith only [hlen, hlen']
  have hpt : ∀ x ∈ Set.Icc (Real.log W.lo + 3) (Real.log W.hi - 3),
      (F ⌊Real.exp x⌋₊ - Fb Q x) ^ 2 ≤ 64 * C ^ 2 / H ^ 2 + 2688 * C ^ 2 / H * Kf M ⌊Real.exp x⌋₊ +
        8 * ∑ k ∈ W.dy, (S1 k x - S2 k x) ^ 2 :=
    smoothingPointwiseBound hC hstep W hlo hhi0 hQ hH hHlo hM1 hM2
  -- integrate
  have hcont : ∀ k, Continuous fun x => (S1 k x - S2 k x) ^ 2 := fun k =>
    ((continuous_Sm (2 ^ k) (2 ^ k / H)).sub (continuous_Sm (2 ^ k) Q)).pow 2
  have hKint : IntervalIntegrable (fun x => Kf M ⌊Real.exp x⌋₊) volume (Real.log W.lo + 3)
      (Real.log W.hi - 3) :=
    integrable_floor_exp (B := 2 * M) (fun n => by rw [abs_of_nonneg (Kf_nonneg M n)]; exact Kf_le M n) _ _
  have hSint : IntervalIntegrable (fun x => ∑ k ∈ W.dy, (S1 k x - S2 k x) ^ 2) volume
      (Real.log W.lo + 3) (Real.log W.hi - 3) :=
    (continuous_finsetSum _ fun k _ => hcont k).intervalIntegrable _ _
  have hmono : (∫ x in (Real.log W.lo + 3)..(Real.log W.hi - 3), (F ⌊Real.exp x⌋₊ - Fb Q x) ^ 2) ≤
      ∫ x in (Real.log W.lo + 3)..(Real.log W.hi - 3), (64 * C ^ 2 / H ^ 2 +
        2688 * C ^ 2 / H * Kf M ⌊Real.exp x⌋₊ + 8 * ∑ k ∈ W.dy, (S1 k x - S2 k x) ^ 2) := by
    have hR := ((intervalIntegrable_const (c := 64 * C ^ 2 / H ^ 2)).add
      (hKint.const_mul (2688 * C ^ 2 / H))).add (hSint.const_mul 8)
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _) hR.1 ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    exact hpt x ⟨hx.1.le, hx.2⟩
  refine hmono.trans ?_
  rw [intervalIntegral.integral_add ((intervalIntegrable_const).add (hKint.const_mul _))
    (hSint.const_mul _), intervalIntegral.integral_add intervalIntegrable_const (hKint.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, smul_eq_mul]
  -- part 1
  have q1 : (Real.log W.hi - 3 - (Real.log W.lo + 3)) * (64 * C ^ 2 / H ^ 2) ≤
      64 * C ^ 2 * (1 / H ^ 2) * W.len := by
    have : 64 * C ^ 2 * (1 / H ^ 2) * W.len = W.len * (64 * C ^ 2 / H ^ 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith only [hlen']) (by positivity)
  -- part 2
  have q2 : 2688 * C ^ 2 / H * (∫ x in (Real.log W.lo + 3)..(Real.log W.hi - 3), Kf M ⌊Real.exp x⌋₊) ≤
      2688 * C ^ 2 * 42 * D * W.len := by
    have h1 := int_Kf W hlo hlt hlen M hM3 (D * W.len) hDh
    have h2 : 2 * (M : ℝ) * (D * W.len) ≤ 2 * (21 * H) * (D * W.len) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM2 (by norm_num))
        (mul_nonneg hD (by linarith only [hlen]))
    calc _ ≤ 2688 * C ^ 2 / H * (2 * (21 * H) * (D * W.len)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = _ := by field_simp; ring
  -- part 3
  have q3 : ∀ k ∈ W.dy, ∫ x in (Real.log W.lo + 3)..(Real.log W.hi - 3), (S1 k x - S2 k x) ^ 2 ≤
      (1 / 4) * (K * (d ^ 2 + (T / H) ^ 4) + ∫ t in {t : ℝ | ((2 : ℝ) ^ k) ^ (0.58 : ℝ) ≤ |t| ∧
        |t| ≤ 2 ^ k / T}, ‖Fp (2 ^ k) t‖ ^ 2) :=
    fun k hk => smoothingBandIntegral hK hwt W hlo hQ0 hH0 hQH hT hT1 hab hk (hdk k hk)
  have q4 : ∫ x in (Real.log W.lo + 3)..(Real.log W.hi - 3), ∑ k ∈ W.dy, (S1 k x - S2 k x) ^ 2 ≤
      ∑ k ∈ W.dy, (1 / 4) * (K * (d ^ 2 + (T / H) ^ 4) + ∫ t in {t : ℝ | ((2 : ℝ) ^ k) ^ (0.58 : ℝ) ≤ |t| ∧
        |t| ≤ 2 ^ k / T}, ‖Fp (2 ^ k) t‖ ^ 2) := by
    rw [intervalIntegral.integral_finsetSum fun k _ => (hcont k).intervalIntegrable _ _]
    exact sum_le_sum q3
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at q4
  set Z := ∑ k ∈ W.dy, ∫ t in {t : ℝ | ((2 : ℝ) ^ k) ^ (0.58 : ℝ) ≤ |t| ∧ |t| ≤ 2 ^ k / T},
    ‖Fp (2 ^ k) t‖ ^ 2 with hZ
  have q5 : (W.dy.card : ℝ) * (K * (d ^ 2 + (T / H) ^ 4)) ≤ 2 * W.len * (K * (d ^ 2 + (T / H) ^ 4)) :=
    mul_le_mul_of_nonneg_right (card_dy W hlo hlt hlen) (by positivity)
  set a1 := 1 / H ^ 2 with ha1
  set a4 := d ^ 2 + (T / H) ^ 4 with ha4
  have n1 : 0 ≤ a1 := by positivity
  have n4 : 0 ≤ a4 := by positivity
  have nL : 0 ≤ W.len := by linarith
  have e : (64 * C ^ 2 + 2688 * C ^ 2 * 42 + 4 * K) * (a1 + D + d ^ 2 + (T / H) ^ 4) * W.len =
      64 * C ^ 2 * a1 * W.len + 2688 * C ^ 2 * 42 * D * W.len + 4 * W.len * (K * a4) +
      (64 * C ^ 2 * (D + a4) * W.len + 2688 * C ^ 2 * 42 * (a1 + a4) * W.len +
        4 * K * (a1 + D) * W.len) := by rw [ha4]; ring
  rw [e]
  have r1 : 0 ≤ 64 * C ^ 2 * (D + a4) * W.len := by positivity
  have r2 : 0 ≤ 2688 * C ^ 2 * 42 * (a1 + a4) * W.len := by positivity
  have r3 : 0 ≤ 4 * K * (a1 + D) * W.len := by positivity
  linarith only [q1, q2, q4, q5, r1, r2, r3]
