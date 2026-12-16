-- SPDX-License-Identifier: Apache-2.0
-- Source: https://github.com/PalomarArchive/Dominik-O22--erdos424-density--234c44671c69/blob/880d923260c4553da6747f3893b42eddc36323b5/E424/Rigidity/L25.lean
-- Modified for Lean4Human problem 2C1E.

import E424.Rigidity.L25Aux

/-!
 Section 5: Lemma 25, one bootstrap step
-/

open Finset

namespace E424

private theorem l25_window_errors {K l E H b e q : ℝ}
    (hl : 1 ≤ l) (hE : 1 ≤ E) (hH : H ≤ K ^ 6 * l ^ 6) (hb0 : 0 ≤ b)
    (hb : b ≤ (K ^ 2 + 1) * l * E) (he : 0 ≤ e)
    (hq : (54 * K ^ 6 * (K ^ 2 + 1) ^ 4 + 1) * l ^ 10 * E ^ 4 * e ≤ q) :
    54 * H * b ^ 4 * e ≤ q ∧ 54 * H * b * e ≤ q ∧ e ≤ q := by
  let B : ℝ := (K ^ 2 + 1) * l * E
  have hl0 : 0 ≤ l := zero_le_one.trans hl
  have hK2 : 1 ≤ K ^ 2 + 1 := by linarith only [sq_nonneg K]
  have hB : 1 ≤ B := calc
    1 ≤ K ^ 2 + 1 := hK2
    _ ≤ (K ^ 2 + 1) * l := le_mul_of_one_le_right (zero_le_one.trans hK2) hl
    _ ≤ B := le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hK2) hl0) hE
  have hmain (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ B ^ 4) : 54 * H * u * e ≤ q := by
    refine le_trans ?_ hq
    calc
      54 * H * u * e ≤ 54 * (K ^ 6 * l ^ 6) * B ^ 4 * e :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hH (by norm_num)) hu hu0 (by positivity)) he
      _ = (54 * K ^ 6 * (K ^ 2 + 1) ^ 4) * l ^ 10 * E ^ 4 * e := by
        dsimp only [B]
        ring
      _ ≤ (54 * K ^ 6 * (K ^ 2 + 1) ^ 4 + 1) * l ^ 10 * E ^ 4 * e :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (pow_nonneg hl0 10))
          (pow_nonneg (zero_le_one.trans hE) 4)) he
  refine ⟨hmain (b ^ 4) (by positivity) (pow_le_pow_left₀ hb0 hb 4),
    hmain b hb0 (hb.trans (le_self_pow₀ hB (by norm_num))), ?_⟩
  have ha1 : 1 ≤ 54 * K ^ 6 * (K ^ 2 + 1) ^ 4 + 1 := by
    have ha0 : 0 ≤ 54 * K ^ 6 * (K ^ 2 + 1) ^ 4 := by positivity
    exact le_add_of_nonneg_left ha0
  have hal : 1 ≤ (54 * K ^ 6 * (K ^ 2 + 1) ^ 4 + 1) * l ^ 10 :=
    ha1.trans (le_mul_of_one_le_right (zero_le_one.trans ha1) (one_le_pow₀ hl))
  have halE : 1 ≤ (54 * K ^ 6 * (K ^ 2 + 1) ^ 4 + 1) * l ^ 10 * E ^ 4 :=
    hal.trans (le_mul_of_one_le_right (zero_le_one.trans hal) (one_le_pow₀ hE))
  exact (le_mul_of_one_le_left he halE).trans hq

private theorem l25_shift_bound {K η N0 : ℝ} {W : Win} {J ρ r : ℕ} {T : Finset ℕ}
    (hη : 0 < η) (hA : W.Adm η N0) (hR : RigHyp K W J ρ T)
    (hH : 1 ≤ J ^ 6) (hJ : (0 : ℝ) < J) {y e : ℝ} (he : e = 4 / (W.lo * W.len))
    (hD : ∀ h ≤ 54 * J ^ 6, W.D h ≤ y) (hG : W.mu G1 ≤ y) :
    |W.E fun n => ind (n % 54 = r) * f (n - 1) * (ms T - rc T n)| ≤
      2 * ((y + e) ^ (3 / 4 : ℝ) *
        (K * (J : ℝ) ^ 2 + 54 * ((J ^ 6 : ℕ) : ℝ) * (ms T + T.card) ^ 4 * e) ^ (1 / 4 : ℝ)) +
      54 * ((J ^ 6 : ℕ) : ℝ) * (ms T + T.card) * e +
      ((J : ℝ) ^ 2 * (K * J / ((J ^ 6 : ℕ) : ℝ) + W.lo ^ (-(0.01 : ℝ))) +
        (1 + e) / (J : ℝ) ^ 2) := by
  have hD' : ∀ i ∈ Icc 1 (J ^ 6), W.D (54 * i) ≤ y :=
    fun i hi => hD (54 * i) (Nat.mul_le_mul_left 54 (mem_Icc.mp hi).2)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    (shift_core hη hA T (H := J ^ 6) hH (fun n => ind (n % 54 = r))
      (fun _ => ind_nonneg _) (fun _ => ind_le_one _)
      (fun n i => by simp only [Nat.add_mul_mod_self_left])
      (y := y) (V := K * (J : ℝ) ^ 2)
      (v := K * J / ((J ^ 6 : ℕ) : ℝ) + W.lo ^ (-(0.01 : ℝ)))
      (t := (J : ℝ) ^ 2) (pow_pos hJ 2) he hD' hG hR.m4 (hR.m2 (J ^ 6) hH))

private theorem l25_holder_term {K j y e B D : ℝ}
    (hK : 0 ≤ K) (hj : 1 ≤ j) (hy : 0 ≤ y) (he : 0 ≤ e)
    (hB0 : 0 ≤ B) (hB : B ≤ 1) (hD : 0 ≤ D) (heD : e ^ (3 / 4 : ℝ) ≤ D) :
    2 * ((y + e) ^ (3 / 4 : ℝ) * (K * j ^ 2 + B) ^ (1 / 4 : ℝ)) ≤
      2 * (K + 1) * (j ^ (-(1 / 2) : ℝ) * y ^ (3 / 4 : ℝ) + D) * j := by
  have hj0 : 0 < j := zero_lt_one.trans_le hj
  have hK1 : 1 ≤ K + 1 := le_add_of_nonneg_left hK
  have hj2 : 1 ≤ j ^ 2 := one_le_pow₀ hj
  have hv0 : 0 ≤ K * j ^ 2 + B := add_nonneg (mul_nonneg hK (sq_nonneg j)) hB0
  have hv : K * j ^ 2 + B ≤ (K + 1) * j ^ 2 := calc
    _ ≤ K * j ^ 2 + j ^ 2 := add_le_add (le_refl (K * j ^ 2)) (hB.trans hj2)
    _ = _ := by ring
  have hjpow : (j ^ 2) ^ (1 / 4 : ℝ) = j ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_two j, ← Real.rpow_mul hj0.le]
    norm_num
  have hKpow : (K + 1) ^ (1 / 4 : ℝ) ≤ K + 1 := calc
    (K + 1) ^ (1 / 4 : ℝ) ≤ (K + 1) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num)
    _ = K + 1 := Real.rpow_one _
  have hV : (K * j ^ 2 + B) ^ (1 / 4 : ℝ) ≤ (K + 1) * j ^ (1 / 2 : ℝ) := calc
    (K * j ^ 2 + B) ^ (1 / 4 : ℝ) ≤ ((K + 1) * j ^ 2) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hv0 hv (by norm_num)
    _ = (K + 1) ^ (1 / 4 : ℝ) * j ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (zero_le_one.trans hK1) (sq_nonneg j), hjpow]
    _ ≤ _ := mul_le_mul_of_nonneg_right hKpow (Real.rpow_nonneg hj0.le _)
  let Y : ℝ := y ^ (3 / 4 : ℝ)
  let R : ℝ := j ^ (-(1 / 2) : ℝ)
  have hY : 0 ≤ Y := Real.rpow_nonneg hy _
  have hy34 : (y + e) ^ (3 / 4 : ℝ) ≤ Y + D :=
    (rpow34_add hy he).trans (add_le_add (le_refl Y) heD)
  have hR : R ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hj (by norm_num)
  have hjR : j ^ (1 / 2 : ℝ) = R * j := by
    change j ^ (1 / 2 : ℝ) = j ^ (-(1 / 2) : ℝ) * j
    rw [← Real.rpow_add_one (ne_of_gt hj0)]
    norm_num
  calc
    _ ≤ 2 * ((Y + D) * ((K + 1) * j ^ (1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hy34 hV (Real.rpow_nonneg hv0 _) (add_nonneg hY hD)) (by norm_num)
    _ = 2 * (K + 1) * (R * Y + R * D) * j := by rw [hjR]; ring
    _ ≤ 2 * (K + 1) * (R * Y + D) * j :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add (le_refl (R * Y)) (mul_le_of_le_one_left hD hR))
          (mul_nonneg (by norm_num) (zero_le_one.trans hK1))) hj0.le

private theorem l25_second_moment_term {K j l q e D : ℝ}
    (hK : 0 ≤ K) (hj : 1 ≤ j) (hq : 0 ≤ q) (he : e ≤ 1) (hjl : j ≤ K * l)
    (hlq : l * q ≤ D) :
    j ^ 2 * (K * j / j ^ 6 + q) + (1 + e) / j ^ 2 ≤
      ((K + 2) * (1 / j ^ 2) + K * D) * j := by
  have hj0 : 0 < j := zero_lt_one.trans_le hj
  set P : ℝ := 1 / j ^ 2 with hP
  have hP0 : 0 ≤ P := div_nonneg zero_le_one (sq_nonneg j)
  have hinv : 1 / j ≤ j := ((div_le_one hj0).2 hj).trans hj
  have d1 : j ^ 2 * (K * j / j ^ 6) ≤ K * P * j := calc
    j ^ 2 * (K * j / j ^ 6) = K * P * (1 / j) := by
      rw [hP]
      field_simp [ne_of_gt hj0] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hinv (mul_nonneg hK hP0)
  have d2 : j ^ 2 * q ≤ K * D * j := calc
    j ^ 2 * q = j * q * j := by ring
    _ ≤ (K * l) * q * j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hjl hq) hj0.le
    _ = K * (l * q) * j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlq hK) hj0.le
  have d3 : (1 + e) / j ^ 2 ≤ 2 * P * j := calc
    (1 + e) / j ^ 2 = (1 + e) * P := by simp only [hP, div_eq_mul_inv, one_mul]
    _ ≤ 2 * P := mul_le_mul_of_nonneg_right (by linarith only [he]) hP0
    _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (by norm_num) hP0) hj
  rw [mul_add]
  calc
    _ ≤ K * P * j + K * D * j + 2 * P * j := add_le_add (add_le_add d1 d2) d3
    _ = _ := by ring

private theorem l25_combine_terms {K j M P Z D : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hP : 0 ≤ P) (hZ : 0 ≤ Z) (hD : 0 ≤ D)
    (hJM : j ≤ K * M) :
    2 * (K + 1) * (Z + D) * j + D * j + ((K + 2) * P + K * D) * j ≤
      (4 * (K * (K + 1)) + K + K * (K + 2) + K ^ 2 + 1) * (P + Z + D) * M := by
  set C : ℝ := 4 * (K * (K + 1)) + K + K * (K + 2) + K ^ 2 + 1 with hC
  let S : ℝ := 2 * (K + 1) * (Z + D) + D + ((K + 2) * P + K * D)
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have f1 : K * (2 * (K + 1)) ≤ C := by rw [hC]; nlinarith only [hK, sq_nonneg K]
  have f2 : K * (K + 2) ≤ C := by rw [hC]; nlinarith only [hK, sq_nonneg K]
  have f3 : K * (2 * (K + 1)) + K + K * K ≤ C := by
    rw [hC]
    nlinarith only [hK, sq_nonneg K]
  have hCS : K * S ≤ C * (P + Z + D) := calc
    K * S = K * (2 * (K + 1)) * Z + K * (K + 2) * P + (K * (2 * (K + 1)) + K + K * K) * D := by
      dsimp only [S]
      ring
    _ ≤ C * Z + C * P + C * D :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right f1 hZ) (mul_le_mul_of_nonneg_right f2 hP))
        (mul_le_mul_of_nonneg_right f3 hD)
    _ = C * (P + Z + D) := by ring
  calc
    _ = S * j := by dsimp only [S]; ring
    _ ≤ S * (K * M) := mul_le_mul_of_nonneg_left hJM hS
    _ = (K * S) * M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hCS hM

/-- **Lemma 25**, one step of the bootstrap: `y` bounds all `D_W h`, `h ≤ 54 J^6`, and `μ_W(G1)`. -/
theorem L25_step (K η : ℝ) (hη : 0 < η) : ∃ C > 0, ∃ N0 : ℝ, ∀ W J T x, Setup K η N0 W J T x →
    ∀ y : ℝ, (∀ h ≤ 54 * J ^ 6, W.D h ≤ y) → W.mu G1 ≤ y →
    ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 → ∀ a < 54,
      Dl W (T ρ) a ≤ C * ((J : ℝ) ^ (-(2 : ℝ)) + (J : ℝ) ^ (-(1 / 2) : ℝ) * y ^ (3 / 4 : ℝ) + W.edge) := by
  obtain ⟨N1, h1⟩ := tiny_le η hη (54 * K ^ 6 * (K ^ 2 + 1) ^ 4 + 1) 10
  obtain ⟨N2, h2⟩ := lo_rpow_le η 1 2 one_pos
  refine ⟨4 * (|K| * (|K| + 1)) + |K| + |K| * (|K| + 2) + |K| ^ 2 + 1, by positivity, max N1 N2,
    fun W J T x hS y hD hG ρ hρ r hr => ?_⟩
  have hA := hS.adm
  have hR := hS.rig ρ hρ
  have hM : 0 < ms (T ρ) := hR.ms_pos hS.three_le
  have hK : 0 < K := hR.K_pos hS.three_le
  have hJ : 1 ≤ J := (by decide : 1 ≤ 3).trans hS.three_le
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJ0 : (0 : ℝ) < J := zero_lt_one.trans_le hJ1
  have hH : 1 ≤ J ^ 6 := Nat.one_le_pow _ _ (by omega)
  have hy : 0 ≤ y := (D_nonneg hη hA 0).trans (hD 0 (by positivity))
  let l : ℝ := Real.log W.lo
  let E : ℝ := Real.exp (Real.sqrt l)
  let e : ℝ := 4 / (W.lo * W.len)
  let q : ℝ := W.lo ^ (-(0.01 : ℝ))
  let b : ℝ := ms (T ρ) + (T ρ).card
  have hl : 1 < l := hA.one_lt_log
  have hl0 : 0 < l := zero_lt_one.trans hl
  have hE1 : 1 ≤ E := Real.one_le_exp (Real.sqrt_nonneg l)
  have he0 : 0 < e := div_pos (by norm_num) (mul_pos hA.lo_pos (hA.len_pos hη))
  have hq0 : 0 < q := Real.rpow_pos_of_pos hA.lo_pos _
  have hb0 : 0 ≤ b := add_nonneg hM.le (Nat.cast_nonneg _)
  have hJl : (J : ℝ) ≤ K * l :=
    hS.J_le.trans (mul_le_mul_of_nonneg_left (Real.log_le_self hl0.le) hK.le)
  have hcard : ((T ρ).card : ℝ) ≤ E := card_le_of_le (Real.exp_pos _).le fun s hs =>
    ⟨by have := (hR.mem s hs).2.1; omega, (hR.mem s hs).2.2⟩
  have hms : ms (T ρ) ≤ K ^ 2 * l := calc
    ms (T ρ) ≤ K * J := hR.ms_le
    _ ≤ K * (K * l) := mul_le_mul_of_nonneg_left hJl hK.le
    _ = _ := by ring
  have hb : b ≤ (K ^ 2 + 1) * l * E := calc
    b ≤ K ^ 2 * l + E := add_le_add hms hcard
    _ ≤ K ^ 2 * l * E + l * E := add_le_add
      (le_mul_of_one_le_right (mul_nonneg (sq_nonneg K) hl0.le) hE1)
      (le_mul_of_one_le_left (zero_le_one.trans hE1) hl.le)
    _ = _ := by ring
  have hH6 : ((J ^ 6 : ℕ) : ℝ) ≤ K ^ 6 * l ^ 6 := by
    rw [Nat.cast_pow]
    calc
      (J : ℝ) ^ 6 ≤ (K * l) ^ 6 := pow_le_pow_left₀ hJ0.le hJl 6
      _ = _ := by ring
  have hTiny : (54 * K ^ 6 * (K ^ 2 + 1) ^ 4 + 1) * l ^ 10 * E ^ 4 * e ≤ q :=
    h1 W (hA.mono (le_max_left _ _))
  obtain ⟨hb4e, hbe, heq⟩ := l25_window_errors hl.le hE1 hH6 hb0 hb he0.le hTiny
  have hqLogSq : q ≤ 1 / l ^ 2 := by
    simpa only [one_mul] using h2 W (hA.mono (le_max_right _ _))
  have hlq : l * q ≤ 1 / l := calc
    l * q ≤ l * (1 / l ^ 2) := mul_le_mul_of_nonneg_left hqLogSq hl0.le
    _ = _ := by field_simp [ne_of_gt hl0] <;> ring
  have hqLog : q ≤ 1 / l := (le_mul_of_one_le_left hq0.le hl.le).trans hlq
  have hed : 0 < W.edge := edge_pos hA
  have hed1 : W.edge ≤ 1 := edge_le_one hA
  have hLogEdge : 1 / l ≤ W.edge := (inv_log_le_edge hA).trans (by
    rw [sq]
    exact mul_le_of_le_one_left hed.le hed1)
  have hqEdge : q ≤ W.edge := hqLog.trans hLogEdge
  have hq1 : q ≤ 1 := hqEdge.trans hed1
  have heEdge : e ^ (3 / 4 : ℝ) ≤ W.edge := by
    have heLog : e ≤ (1 : ℝ) * (1 / Real.log W.lo) := by
      rw [one_mul]
      exact heq.trans hqLog
    simpa only [Real.one_rpow, one_mul] using rpow34_le_edge hA he0.le zero_le_one heLog
  have hb4e0 : 0 ≤ 54 * ((J ^ 6 : ℕ) : ℝ) * b ^ 4 * e := by positivity
  have c1 : 2 * ((y + e) ^ (3 / 4 : ℝ) *
      (K * (J : ℝ) ^ 2 + 54 * ((J ^ 6 : ℕ) : ℝ) * b ^ 4 * e) ^ (1 / 4 : ℝ)) ≤
      2 * (K + 1) * ((J : ℝ) ^ (-(1 / 2) : ℝ) * y ^ (3 / 4 : ℝ) + W.edge) * J :=
    l25_holder_term hK.le hJ1 hy he0.le hb4e0 (hb4e.trans hq1) hed.le heEdge
  have c2 : 54 * ((J ^ 6 : ℕ) : ℝ) * b * e ≤ W.edge * J :=
    hbe.trans (hqEdge.trans (le_mul_of_one_le_right hed.le hJ1))
  have c3 : (J : ℝ) ^ 2 * (K * J / ((J ^ 6 : ℕ) : ℝ) + q) + (1 + e) / (J : ℝ) ^ 2 ≤
      ((K + 2) * (1 / (J : ℝ) ^ 2) + K * W.edge) * J := by
    simpa only [Nat.cast_pow] using
      l25_second_moment_term hK.le hJ1 hq0.le (heq.trans hq1) hJl (hlq.trans hLogEdge)
  have hP : (J : ℝ) ^ (-(2 : ℝ)) = 1 / (J : ℝ) ^ 2 := by
    simp only [Real.rpow_neg hJ0.le, Real.rpow_two, one_div]
  rw [abs_of_pos hK, hP]
  unfold Dl
  refine (div_le_iff₀ hM).2 ?_
  have hcore := l25_shift_bound (r := r) (e := e) hη hA hR hH hJ0 rfl hD hG
  have hterms := add_le_add (add_le_add c1 c2) c3
  have hP0 : 0 ≤ 1 / (J : ℝ) ^ 2 := div_nonneg zero_le_one (sq_nonneg _)
  have hZ0 : 0 ≤ (J : ℝ) ^ (-(1 / 2) : ℝ) * y ^ (3 / 4 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hJ0.le _) (Real.rpow_nonneg hy _)
  have hsum := l25_combine_terms hK.le hM.le hP0 hZ0 hed.le hR.le_ms
  exact hcore.trans (hterms.trans hsum)

end E424
