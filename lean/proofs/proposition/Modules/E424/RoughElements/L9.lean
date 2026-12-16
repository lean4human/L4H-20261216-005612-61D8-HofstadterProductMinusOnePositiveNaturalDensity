-- SPDX-License-Identifier: Apache-2.0
-- Source: https://github.com/PalomarArchive/Dominik-O22--erdos424-density--234c44671c69/blob/880d923260c4553da6747f3893b42eddc36323b5/E424/RoughElements/L9.lean
-- Modified for Lean4Human problem 2C1E.
-- The sieve remainder is now a separate lemma.

import E424.RoughElements.L8
import E424.Tools.T2
import E424.Tools.T10
import E424.RoughElements.L9Aux

/-!
 Section 3 of the outline: L9
-/

open Finset

open E424 E424.L9Aux

/-- The set counted in Lemma 9. -/
noncomputable def E424.rough9 (a b X : ℝ) (ρ : ℕ) : Finset ℕ :=
  open Classical in (AIoc (a * X) (b * X)).filter fun s =>
    s % 54 = ρ ∧ Rough (X ^ (1 / 100 : ℝ)) s

theorem E424.mem_rough9 {a b X : ℝ} {ρ s : ℕ} (ha : 0 ≤ a * X) (hb : 0 ≤ b * X) :
    s ∈ rough9 a b X ρ ↔ (a * X < s ∧ (s : ℝ) ≤ b * X) ∧ s ∈ A ∧ s % 54 = ρ ∧
      Rough (X ^ (1 / 100 : ℝ)) s := by
  simp only [rough9, AIoc, mem_filter, mem_Ioc, Nat.floor_lt ha, Nat.le_floor_iff hb]
  tauto


open Classical in
private theorem sieveRemainderBound (Pc : ℕ) (z CB V bound : ℝ)
    (lm w : ℕ → ℝ) (T : Finset ℕ)
    (hT : T = (Pc.divisors.erase 1).filter fun e : ℕ => (e : ℝ) ≤ z ^ 12)
    (hIzero : ∀ e ∈ Pc.divisors, z ^ 12 < (e : ℝ) →
      ∑ d ∈ Pc.divisors with e ∣ d, lm d / d = 0)
    (hcon : ∀ e ∈ Pc.divisors, |∑ d ∈ Pc.divisors with e ∣ d, lm d / d| ≤
      CB * V * CB ^ e.primeFactors.card / e)
    (hTdiv : ∀ e ∈ T, e ∈ Pc.divisors)
    (hpowp : ∀ e ∈ T, CB ^ e.primeFactors.card / e ≤ (e : ℝ) ^ (-(3 / 4 : ℝ)))
    (hCBV : 0 ≤ CB * V)
    (hdy : ∑ e ∈ T, |w e| * (e : ℝ) ^ (-(3 / 4 : ℝ)) ≤ bound) :
    |∑ e ∈ Pc.divisors.erase 1, w e * ∑ d ∈ Pc.divisors with e ∣ d, lm d / d| ≤
      CB * V * bound := by
  classical
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hfilt : ∑ e ∈ Pc.divisors.erase 1, |w e * ∑ d ∈ Pc.divisors with e ∣ d, lm d / d| =
      ∑ e ∈ T, |w e * ∑ d ∈ Pc.divisors with e ∣ d, lm d / d| := by
    rw [hT]
    refine (Finset.sum_filter_of_ne ?_).symm
    intro e he hne
    by_contra hp
    have hp' := not_le.1 hp
    apply hne
    rw [hIzero e (Finset.mem_of_mem_erase he) hp', mul_zero, abs_zero]
  rw [hfilt]
  calc ∑ e ∈ T, |w e * ∑ d ∈ Pc.divisors with e ∣ d, lm d / d|
      ≤ ∑ e ∈ T, CB * V * (|w e| * (e : ℝ) ^ (-(3 / 4 : ℝ))) := by
        refine Finset.sum_le_sum fun e he => ?_
        have hedv := hTdiv e he
        have hI := hcon e hedv
        have hpw := hpowp e he
        rw [abs_mul]
        calc |w e| * |∑ d ∈ Pc.divisors with e ∣ d, lm d / d|
            ≤ |w e| * (CB * V * ((CB : ℝ) ^ e.primeFactors.card / e)) := by
              refine mul_le_mul_of_nonneg_left (le_of_le_of_eq hI ?_) (abs_nonneg _)
              ring
          _ ≤ |w e| * (CB * V * (e : ℝ) ^ (-(3 / 4 : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpw hCBV) (abs_nonneg _)
          _ = CB * V * (|w e| * (e : ℝ) ^ (-(3 / 4 : ℝ))) := by ring
    _ = CB * V * ∑ e ∈ T, |w e| * (e : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ CB * V * bound := mul_le_mul_of_nonneg_left hdy hCBV

private theorem sieveScale {X t : ℝ} (hX1 : 1 < X)
    (ht : t = X ^ (1 / 3 : ℝ)) {K : ℕ}
    (hQ0 : (Inp.q : ℝ) ^ (K + 2) ≤ t) :
    ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, M ≤ n → n ≤ M + K →
      0 < ((Inp.q ^ n : ℕ) : ℝ) ∧ t ≤ ((Inp.q ^ n : ℕ) : ℝ) ∧
        ((Inp.q ^ n : ℕ) : ℝ) ≤ t ^ 2 := by
  have hXpos : 0 < X := zero_lt_one.trans hX1
  have htpos : 0 < t := by
    rw [ht]
    exact Real.rpow_pos_of_pos hXpos _
  have hqN : 2 ≤ Inp.q := by norm_num [Inp.q]
  have hq2 : (2 : ℝ) ≤ Inp.q := by exact_mod_cast hqN
  have hlogq : 0 < Real.log (Inp.q : ℝ) := Real.log_pos (by linarith)
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX1.le
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈Real.log X / (3 * Real.log (Inp.q : ℝ))⌉₊ + 1 :=
    ⟨_, rfl⟩
  have hdiv0 : 0 ≤ Real.log X / (3 * Real.log (Inp.q : ℝ)) :=
    div_nonneg hlogX (by linarith)
  have hMlo : Real.log X / (3 * Real.log (Inp.q : ℝ)) ≤ M := by
    have := Nat.le_ceil (Real.log X / (3 * Real.log (Inp.q : ℝ)))
    rw [hM]
    push_cast
    linarith
  have hMhi : (M : ℝ) ≤ Real.log X / (3 * Real.log (Inp.q : ℝ)) + 2 := by
    have := Nat.ceil_lt_add_one hdiv0
    rw [hM]
    push_cast
    linarith
  have hMpos : 0 < M := by rw [hM]; omega
  refine ⟨M, hMpos, ?_⟩
  intro n hMn hnK
  have hnle : (n : ℝ) ≤ M + K := by exact_mod_cast hnK
  have hMn' : (M : ℝ) ≤ n := by exact_mod_cast hMn
  have hkey : Real.log X / (3 * Real.log (Inp.q : ℝ)) * Real.log (Inp.q : ℝ) =
      Real.log X / 3 := by
    field_simp
  have hlogt : Real.log t = Real.log X / 3 := by
    rw [ht, Real.log_rpow hXpos]
    ring
  have hQN : 0 < Inp.q ^ n := pow_pos (by omega) n
  have hQpos : (0 : ℝ) < ((Inp.q ^ n : ℕ) : ℝ) := Nat.cast_pos.2 hQN
  have hQlo : t ≤ ((Inp.q ^ n : ℕ) : ℝ) := by
    rw [← Real.log_le_log_iff htpos hQpos, Nat.cast_pow, Real.log_pow, hlogt]
    have := mul_le_mul_of_nonneg_right (hMlo.trans hMn') hlogq.le
    rw [hkey] at this
    exact this
  have hQhi : ((Inp.q ^ n : ℕ) : ℝ) ≤ t ^ 2 := by
    have ht2pos : 0 < t ^ 2 := by positivity
    rw [← Real.log_le_log_iff hQpos ht2pos, Nat.cast_pow, Real.log_pow, Real.log_pow, hlogt]
    have hlq : ((K : ℝ) + 2) * Real.log (Inp.q : ℝ) =
        Real.log ((Inp.q : ℝ) ^ (K + 2)) := by
      rw [Real.log_pow]
      push_cast
      ring
    have hle : Real.log ((Inp.q : ℝ) ^ (K + 2)) ≤ Real.log t :=
      Real.log_le_log (by positivity) hQ0
    have hn2 : (n : ℝ) * Real.log (Inp.q : ℝ) ≤ (M + K) * Real.log (Inp.q : ℝ) :=
      mul_le_mul_of_nonneg_right hnle hlogq.le
    have hM2 : (M : ℝ) * Real.log (Inp.q : ℝ) ≤
        Real.log X / 3 + 2 * Real.log (Inp.q : ℝ) := by
      have := mul_le_mul_of_nonneg_right hMhi hlogq.le
      rw [add_mul, hkey] at this
      linarith
    push_cast
    linarith
  exact ⟨hQpos, hQlo, hQhi⟩

open Classical in
private theorem sieveDyadicFibres {P Q : ℕ} {α t z Z B : ℝ}
    (htpos : 0 < t) (hα1 : α ≤ 1) (hz24P : 8 * (P : ℝ) * z ^ 24 ≤ α * t)
    (hQlo : t ≤ (Q : ℝ)) (hZt : t ≤ Z)
    (T : Finset ℕ) (w : ℕ → ℝ)
    (hlarge : ∀ e ∈ T, 1 < e)
    (hcop : ∀ e ∈ T, e.Coprime (6 * P))
    (hwS : ∀ E : ℕ, 1 ≤ E → 4 * (E : ℝ) ^ 2 * P ≤ (Q : ℝ) →
      4 * (E : ℝ) ^ 2 * P ≤ Z →
      ∑ e ∈ Ioc E (2 * E) with e.Coprime (6 * P), |w e| ≤ B) :
    ∀ j : ℕ, (2 : ℝ) ^ j < z ^ 12 →
      ∑ e ∈ T.filter (fun e => Nat.log 2 (e - 1) = j), |w e| ≤ B := by
  intro j hj
  have hj' : ((2 ^ j : ℕ) : ℝ) < z ^ 12 := by
    push_cast
    exact hj
  have hsq : ((2 ^ j : ℕ) : ℝ) ^ 2 ≤ z ^ 24 := by
    calc ((2 ^ j : ℕ) : ℝ) ^ 2 ≤ (z ^ 12) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hj'.le 2
      _ = z ^ 24 := by ring
  have h4 : 4 * ((2 ^ j : ℕ) : ℝ) ^ 2 * P ≤ α * t / 2 := by
    have h1 : 4 * ((2 ^ j : ℕ) : ℝ) ^ 2 * P ≤ 4 * z ^ 24 * P :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) (Nat.cast_nonneg P)
    linarith only [h1, hz24P]
  have hαt' : α * t ≤ t := mul_le_of_le_one_left htpos.le hα1
  have hE1 : 4 * ((2 ^ j : ℕ) : ℝ) ^ 2 * P ≤ (Q : ℝ) := by
    linarith only [h4, hαt', htpos, hQlo]
  have hE2 : 4 * ((2 ^ j : ℕ) : ℝ) ^ 2 * P ≤ Z := by
    linarith only [h4, hαt', htpos, hZt]
  have hsub : T.filter (fun e => Nat.log 2 (e - 1) = j) ⊆
      (Ioc (2 ^ j) (2 * 2 ^ j)).filter (fun e => e.Coprime (6 * P)) := by
    intro e he
    obtain ⟨heT, hlog⟩ := Finset.mem_filter.mp he
    have he1 := hlarge e heT
    have hle1 : 2 ^ j ≤ e - 1 := by
      rw [← hlog]
      exact Nat.pow_log_le_self 2 (show e - 1 ≠ 0 by omega)
    have hlt1 : e - 1 < 2 ^ (j + 1) := by
      rw [← hlog]
      exact Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (e - 1)
    rw [pow_succ] at hlt1
    rw [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨by omega, by omega⟩, hcop e heT⟩
  calc ∑ e ∈ T.filter (fun e => Nat.log 2 (e - 1) = j), |w e|
      ≤ ∑ e ∈ (Ioc (2 ^ j) (2 * 2 ^ j)).filter (fun e => e.Coprime (6 * P)), |w e| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
    _ ≤ B := hwS (2 ^ j) Nat.one_le_two_pow hE1 hE2

private theorem sieveInputBounds {Q w c : ℕ} {X Z α : ℝ}
    (hQpos : 0 < (Q : ℝ)) (hcQ : c < Q) (hx : 1 ≤ Q * w - c)
    (hQZ : (Q : ℝ) * Z = X) (hQle : (Q : ℝ) ≤ α * X / 4)
    (hlo : α * Z / 2 < (w : ℝ)) (hhi : (w : ℝ) ≤ Z) :
    α * X / 4 ≤ ((Q * w - c : ℕ) : ℝ) - 1 ∧ ((Q * w - c : ℕ) : ℝ) ≤ X := by
  have hsub : c ≤ Q * w := by omega
  have hxR : ((Q * w - c : ℕ) : ℝ) = (Q : ℝ) * (w : ℝ) - (c : ℝ) := by
    rw [Nat.cast_sub hsub, Nat.cast_mul]
  have hcR : (c : ℝ) + 1 ≤ Q := by
    exact_mod_cast (show c + 1 ≤ Q from hcQ)
  have hQw : α * X / 2 ≤ (Q : ℝ) * (w : ℝ) := by
    calc α * X / 2 = (Q : ℝ) * (α * Z / 2) := by rw [← hQZ]; ring
      _ ≤ (Q : ℝ) * (w : ℝ) := mul_le_mul_of_nonneg_left hlo.le hQpos.le
  have hQw' : (Q : ℝ) * (w : ℝ) ≤ X := by
    rw [← hQZ]
    exact mul_le_mul_of_nonneg_left hhi hQpos.le
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  rw [hxR]
  exact ⟨by linarith only [hcR, hQw, hQle], by linarith only [hQw', hc0]⟩

private theorem sieveOutputBounds {P k x : ℕ} {o : ℕ → ℕ} {α X : ℝ}
    (ho : ∀ i, o i < 6 ^ k) (hx : 1 ≤ x) (hα : 0 < α) (hX : 0 < X)
    (hxm : α * X / 4 ≤ (x : ℝ) - 1) (hxX : (x : ℝ) ≤ X) :
    min 1 (10 * (6 : ℝ) ^ k * α) * X < (sfun P k o x : ℝ) ∧
      (sfun P k o x : ℝ) ≤ 84 * (6 : ℝ) ^ k * X := by
  obtain ⟨hloN, hhiN⟩ := sfun_bounds (P := P) ho hx
  have hg : (0 : ℝ) < 6 ^ k := pow_pos (by norm_num) k
  have h84g : (0 : ℝ) ≤ 84 * 6 ^ k := mul_nonneg (by norm_num) hg.le
  have hcast : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by
    simp only [Nat.cast_sub hx, Nat.cast_one]
  have hlo : 84 * ((6 : ℝ) ^ k * ((x - 1 : ℕ) : ℝ)) ≤ (sfun P k o x : ℝ) := by
    exact_mod_cast hloN
  rw [hcast, ← mul_assoc] at hlo
  have hhi : (sfun P k o x : ℝ) < 84 * ((6 : ℝ) ^ k * (x : ℝ)) := by
    exact_mod_cast hhiN
  rw [← mul_assoc] at hhi
  constructor
  · calc min 1 (10 * (6 : ℝ) ^ k * α) * X ≤ 10 * (6 : ℝ) ^ k * α * X :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hX.le
      _ = 10 * ((6 : ℝ) ^ k * α * X) := by ring
      _ < 21 * ((6 : ℝ) ^ k * α * X) :=
          mul_lt_mul_of_pos_right (by norm_num) (mul_pos (mul_pos hg hα) hX)
      _ = 84 * (6 : ℝ) ^ k * (α * X / 4) := by ring
      _ ≤ 84 * (6 : ℝ) ^ k * ((x : ℝ) - 1) := mul_le_mul_of_nonneg_left hxm h84g
      _ ≤ (sfun P k o x : ℝ) := hlo
  · exact hhi.le.trans (mul_le_mul_of_nonneg_left hxX h84g)

private theorem sieveOutputRough {P Pc s K0 : ℕ} {z : ℝ}
    (hdivP : ∀ q : ℕ, q.Prime → q ≤ K0 → q ∣ 6 * P)
    (hPc : Pc = ∏ q ∈ primesIoc (K0 : ℝ) z, q)
    (hz : 0 ≤ z) (hmod : 84 * P ∣ s + 1) (hcop : s.Coprime Pc) :
    Rough z s := by
  intro q hq hqs
  by_contra hlt
  have hqz : (q : ℝ) ≤ z := not_lt.mp hlt
  by_cases hK : q ≤ K0
  · have h84 : q ∣ 84 * P := dvd_trans (hdivP q hq hK) ⟨14, by ring⟩
    have h1 : q ∣ s + 1 := dvd_trans h84 hmod
    exact (ne_of_gt hq.one_lt) (Nat.dvd_one.mp ((Nat.dvd_add_right hqs).mp h1))
  · have hK' : (K0 : ℝ) < q := by exact_mod_cast (show K0 < q by omega)
    have hqPc : q ∣ Pc := by
      rw [hPc]
      exact Finset.dvd_prod_of_mem (fun q => q)
        ((BH.mem_primesIoc (Nat.cast_nonneg _) hz).mpr ⟨hK', hqz, hq⟩)
    have hg : q ∣ Nat.gcd s Pc := Nat.dvd_gcd hqs hqPc
    rw [hcop.gcd_eq_one] at hg
    exact (ne_of_gt hq.one_lt) (Nat.dvd_one.mp hg)

open Classical in
private theorem sieveSurvivorsCardLe {P Pc K0 k Q ρ : ℕ} {o : ℕ → ℕ} {α X Z z : ℝ}
    (pairs : Finset (ℕ × ℕ))
    (hpf : ∀ p ∈ pairs, 16 < p.1 ∧ p.2 < Q ∧ α * Z / 2 < (p.1 : ℝ) ∧
      (p.1 : ℝ) ≤ Z ∧ (Q * p.1 - p.2 ∈ A))
    (ho : ∀ i, o i < 6 ^ k)
    (hAk : ∀ x ∈ A, 14 < x → sfun P k o x ∈ A)
    (hmod : ∀ x, 1 ≤ x → sfun P k o x % 54 = ρ ∧ 84 * P ∣ sfun P k o x + 1)
    (hdivP : ∀ q : ℕ, q.Prime → q ≤ K0 → q ∣ 6 * P)
    (hPc : Pc = ∏ q ∈ primesIoc (K0 : ℝ) z, q)
    (hα : 0 < α) (hX : 0 < X) (hQ : 0 < (Q : ℝ))
    (hQZ : (Q : ℝ) * Z = X) (hQle : (Q : ℝ) ≤ α * X / 4)
    (hz : 0 ≤ z) (hzX : z = X ^ (1 / 100 : ℝ)) :
    (pairs.filter fun p => (sfun P k o (Q * p.1 - p.2)).Coprime Pc).card ≤
      (rough9 (min 1 (10 * (6 : ℝ) ^ k * α)) (84 * (6 : ℝ) ^ k) X ρ).card := by
  have hxp : ∀ p ∈ pairs, 1 ≤ Q * p.1 - p.2 ∧ 14 < Q * p.1 - p.2 := by
    intro p hp
    obtain ⟨h16, hcQ, _⟩ := hpf p hp
    have hQ16 : Q * 16 ≤ Q * p.1 := Nat.mul_le_mul_left _ h16.le
    constructor <;> omega
  have ha0 : 0 ≤ 10 * (6 : ℝ) ^ k * α := by positivity
  have ha : 0 ≤ min 1 (10 * (6 : ℝ) ^ k * α) * X :=
    mul_nonneg (le_min zero_le_one ha0) hX.le
  have hb : 0 ≤ 84 * (6 : ℝ) ^ k * X := by positivity
  apply Finset.card_le_card_of_injOn (fun p => sfun P k o (Q * p.1 - p.2))
  · intro p hp
    obtain ⟨hp', hcop⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hcQ, hlo, hhi, hxA⟩ := hpf p hp'
    obtain ⟨hx, hx14⟩ := hxp p hp'
    obtain ⟨hxm, hxX⟩ := sieveInputBounds hQ hcQ hx hQZ hQle hlo hhi
    have hsize := sieveOutputBounds (P := P) ho hx hα hX hxm hxX
    have hres := hmod (Q * p.1 - p.2) hx
    change sfun P k o (Q * p.1 - p.2) ∈
      (rough9 (min 1 (10 * (6 : ℝ) ^ k * α)) (84 * (6 : ℝ) ^ k) X ρ : Set ℕ)
    refine Finset.mem_coe.mpr ((mem_rough9 ha hb).mpr ?_)
    rw [← hzX]
    exact ⟨hsize, hAk _ hxA hx14, hres.1, sieveOutputRough hdivP hPc hz hres.2 hcop⟩
  · rintro ⟨w1, c1⟩ hp1 ⟨w2, c2⟩ hp2 heq
    have hp1' := (Finset.mem_filter.mp hp1).1
    have hp2' := (Finset.mem_filter.mp hp2).1
    have hc1 : c1 < Q := (hpf (w1, c1) hp1').2.1
    have hc2 : c2 < Q := (hpf (w2, c2) hp2').2.1
    have hx1 : 1 ≤ Q * w1 - c1 := (hxp (w1, c1) hp1').1
    have hx2 : 1 ≤ Q * w2 - c2 := (hxp (w2, c2) hp2').1
    have hxeq := sfun_injOn (P := P) ho (Set.mem_Ici.mpr hx1) (Set.mem_Ici.mpr hx2) heq
    obtain ⟨hw, hc⟩ := qz_inj hc1 hc2 hxeq hx1
    rw [hw, hc]

/-- **Lemma 9** (sieve).

Constants, in the order they are fixed:
* `κ, K` from `inputK`; `α, x0` from `L3_top`; `cB, CB, KT` from `T2_brun_hooley`; `CM` from `T10_mertens_prod`;
  `C8` from `L8`.
* `ε = CB · √(C8/(α κ)) · (1 - 2^(-3/4))⁻¹`, and `K0 ≥ max(KT, 7, CB^4)` with `ε (K0/2)^(-3/4) ≤ cB/2`.
* `P = ∏_{4 < p ≤ K0} p`; `k` from `L7 P`; `g = 6^k`; `a = min 1 (10 g α)`, `b = 84 g`,
  `c = 25 cB α κ log K0 / CM`.
* `X0` from `eventually_params`. For `X ≥ X0`: `t = X^(1/3)`, `z = X^(1/100)`, `n` a good exponent
  with `Q = q^n ∈ [t, t²]`, `Z = X/Q ∈ [t, t²]`, `𝒵 = A ∩ (αZ/2, Z]`, `𝒞 = C_Q`.
  Sieve over `𝒫 = ∏_{K0 < p ≤ z} p` with the Brun-Hooley weights `lm` of `T2`.

Main term `M · cB · V` with `M = |𝒵||𝒞| ≥ ακX/2` and `V ≥ log K0 / (CM log z)`. Remainder
`≤ M V ε (K0/2)^(-3/4)` by `dyadic_bound` on `L8`'s blocks. Survivors `s = S(Qz - c)` are in `rough9`
and the map is injective. -/
theorem E424.L9 : ∃ a b c X0 : ℝ, 0 < a ∧ a ≤ 1 ∧ 1 ≤ b ∧ a < b ∧ 0 < c ∧ 1 < X0 ∧
    ∀ X ≥ X0, ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 →
      c * X / Real.log X ≤ (rough9 a b X ρ).card := by
  classical
  obtain ⟨κ, hκ, hκ1, K, hK⟩ := inputK
  obtain ⟨α, hα, hα1, x0, hx0, hL3⟩ := L3_top
  obtain ⟨cB, CB, KT, hcB, hCB1, hKT2, hT2⟩ := T2_brun_hooley
  obtain ⟨CM, hCM, hT10⟩ := T10_mertens_prod
  obtain ⟨C8, hC8, hL8⟩ := L8
  have hr1 : (2 : ℝ) ^ (-(3 / 4 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hr0 : 0 ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by positivity
  set ε : ℝ := CB * Real.sqrt (C8 / (α * κ)) * (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹ with hε
  have hεpos : 0 < ε :=
    mul_pos (mul_pos (by linarith) (Real.sqrt_pos.2 (div_pos hC8 (mul_pos hα hκ))))
      (inv_pos.2 (by linarith))
  obtain ⟨K0, hK0T, hK07, hK0C, hK0ε⟩ :=
    exists_K0 KT (t := cB / 2) (B := CB ^ 4) hεpos (by linarith)
  have hK0R : (7 : ℝ) ≤ K0 := by exact_mod_cast hK07
  -- the prime set of P, and its basic facts
  set P : ℕ := ∏ p ∈ primesIoc 4 (K0 : ℝ), p with hP
  have hmemP : ∀ p : ℕ, p ∈ primesIoc 4 (K0 : ℝ) ↔ 4 < p ∧ p ≤ K0 ∧ p.Prime := by
    intro p
    rw [BH.mem_primesIoc (by norm_num) (by positivity)]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, h3⟩
  have hPsq : Squarefree P := BH.squarefree_P (fun p hp => ((hmemP p).1 hp).2.2)
  have hPpos : 0 < P := Finset.prod_pos fun p hp => ((hmemP p).1 hp).2.2.pos
  have hcop6 : P.Coprime 6 := by
    rw [hP]
    refine Nat.Coprime.prod_left fun p hp => ?_
    obtain ⟨_, _, hpr⟩ := (hmemP p).1 hp
    refine (Nat.Prime.coprime_iff_not_dvd hpr).2 fun h => ?_
    have := Nat.le_of_dvd (by norm_num) h
    interval_cases p <;> first | omega | norm_num at hpr
  have h35 : 35 ∣ P := by
    have h5 : 5 ∈ primesIoc 4 (K0 : ℝ) := (hmemP 5).2 ⟨by norm_num, by omega, by norm_num⟩
    have h7 : 7 ∈ primesIoc 4 (K0 : ℝ) := (hmemP 7).2 ⟨by norm_num, hK07, by norm_num⟩
    have hsub : ({5, 7} : Finset ℕ) ⊆ primesIoc 4 (K0 : ℝ) := by
      intro p hp
      rw [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> assumption
    have := Finset.prod_dvd_prod_of_subset ({5, 7} : Finset ℕ) (primesIoc 4 (K0 : ℝ)) id hsub
    rw [hP]
    norm_num [Finset.prod_pair] at this ⊢
    exact this
  -- primes dividing `6P` are at most `K0`, and primes `≤ K0` (other than 2, 3) divide `P`
  have hsmall : ∀ k : ℕ, k.Prime → k ∣ 6 * P → k ≤ K0 := by
    intro k hk hdiv
    rcases (Nat.Prime.dvd_mul hk).1 hdiv with h6 | hPk
    · have := Nat.le_of_dvd (by norm_num) h6
      omega
    · rw [hP] at hPk
      obtain ⟨q', hq', hkq⟩ := (Prime.dvd_finsetProd_iff hk.prime _).1 hPk
      have hk' : k = q' := (Nat.prime_dvd_prime_iff_eq hk ((hmemP q').1 hq').2.2).1 hkq
      rw [hk']
      exact ((hmemP q').1 hq').2.1
  have hdivP : ∀ k : ℕ, k.Prime → k ≤ K0 → k ∣ 6 * P := by
    intro k hk hkK
    by_cases h4 : k ≤ 4
    · have h6 : k ∣ 6 := by
        interval_cases k <;> first | decide | norm_num at hk
      exact Dvd.dvd.mul_right h6 P
    · have hkP : k ∣ P := by
        rw [hP]
        exact Finset.dvd_prod_of_mem (fun p => p) ((hmemP k).2 ⟨by omega, hkK, hk⟩)
      exact Dvd.dvd.mul_left hkP 6
  -- L7 gives the exponent `k` and the maps `o`
  obtain ⟨k, hk2, hk⟩ := L7 P hcop6 hPpos
  obtain ⟨X0, hX0⟩ := eventually_params (α := α) (x0 := x0)
    (Cq := ((Inp.q : ℝ)) ^ (K + 2)) (K0r := (K0 : ℝ)) (P := (P : ℝ))
  have hg1 : (1 : ℝ) ≤ (6 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  refine ⟨min 1 (10 * (6 : ℝ) ^ k * α), 84 * (6 : ℝ) ^ k,
    25 * cB * α * κ * Real.log K0 / CM, max X0 2, lt_min one_pos (mul_pos (mul_pos (by norm_num)
      (by linarith)) hα), min_le_left _ _, by linarith, ?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  · exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hcB) hα) hκ)
      (Real.log_pos (by linarith))) hCM
  · exact lt_of_lt_of_le one_lt_two (le_max_right _ _)
  intro X hX ρ hρ
  obtain ⟨hX1, hz0, ht0, ht1, ht2, hQ0, hP8⟩ := hX0 X (le_of_max_le_left hX)
  obtain ⟨o, ho, hAk, hmod⟩ := hk ρ hρ
  have hXpos : 0 < X := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = X ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = X ^ (1 / 100 : ℝ) := ⟨_, rfl⟩
  rw [← ht] at ht0 ht1 ht2 hQ0
  rw [← hz] at hz0
  have htpos : 0 < t := by rw [ht]; exact Real.rpow_pos_of_pos hXpos _
  have hzpos : 0 < z := by rw [hz]; exact Real.rpow_pos_of_pos hXpos _
  have ht1' : 1 < t := by rw [ht]; exact Real.one_lt_rpow hX1 (by norm_num)
  have hX3 : t ^ 3 = X := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
    norm_num
  have hα0 : α ≠ 0 := hα.ne'
  -- `8 P z^24 ≤ α t`, from `8P/α ≤ X^(7/75)` and `t = z^24 X^(7/75)`
  have hz24P : 8 * (P : ℝ) * z ^ 24 ≤ α * t := by
    have e1 : t = z ^ 24 * X ^ (7 / 75 : ℝ) := by
      rw [ht, hz, ← Real.rpow_natCast (X ^ (1 / 100 : ℝ)) 24, ← Real.rpow_mul hXpos.le,
        ← Real.rpow_add hXpos]
      norm_num
    calc 8 * (P : ℝ) * z ^ 24 = (8 * P / α) * (α * z ^ 24) := by field_simp
      _ ≤ X ^ (7 / 75 : ℝ) * (α * z ^ 24) :=
          mul_le_mul_of_nonneg_right hP8 (mul_nonneg hα.le (pow_nonneg hzpos.le 24))
      _ = α * t := by rw [e1]; ring
  -- the good exponent `n` and `Q = q^n ∈ [t, t²]`
  obtain ⟨M, hMpos, hscale⟩ := sieveScale hX1 ht hQ0
  obtain ⟨n, hMn, hnK, 𝒞, hκQ, h𝒞⟩ := hK M hMpos
  have hnpos : 1 ≤ n := hMpos.trans_le hMn
  obtain ⟨hQpos, hQlo, hQhi⟩ := hscale n hMn hnK
  -- `Z = X / Q ∈ [t, t²]`
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = X / ((Inp.q ^ n : ℕ) : ℝ) := ⟨_, rfl⟩
  have hQZ : ((Inp.q ^ n : ℕ) : ℝ) * Z = X := by
    rw [hZ]
    field_simp
  have hZt : t ≤ Z := by
    rw [hZ, le_div_iff₀ hQpos]
    calc t * ((Inp.q ^ n : ℕ) : ℝ) ≤ t * t ^ 2 := mul_le_mul_of_nonneg_left hQhi htpos.le
      _ = X := by rw [← hX3]; ring
  have hx0Z : x0 ≤ Z := ht0.trans hZt
  have hαt : 32 ≤ α * t := by
    have := (div_le_iff₀ hα).1 ht1
    linarith
  have h4α : 4 ≤ α * t := by
    have := (div_le_iff₀ hα).1 ht2
    linarith
  have hαZ : 32 ≤ α * Z := le_trans hαt (mul_le_mul_of_nonneg_left hZt hα.le)
  have hZ0 : 0 ≤ Z := by linarith
  -- the sieve set `𝒵 = A ∩ (αZ/2, Z]`, and `𝒞 = C_Q`
  obtain ⟨𝒵, h𝒵⟩ : ∃ 𝒵 : Finset ℕ, 𝒵 = AIoc (α * Z / 2) Z := ⟨_, rfl⟩
  have hcard𝒵 : α * Z / 2 ≤ (𝒵.card : ℝ) := by rw [h𝒵]; exact hL3 Z hx0Z
  have hmem𝒵 : ∀ w ∈ 𝒵, α * Z / 2 < w ∧ (w : ℝ) ≤ Z ∧ w ∈ A := by
    intro w hw
    rw [h𝒵] at hw
    have hu0 : 0 ≤ α * Z / 2 := div_nonneg (mul_nonneg hα.le hZ0) (by norm_num)
    simp only [AIoc, Finset.mem_filter, Finset.mem_Ioc, Nat.floor_lt hu0,
      Nat.le_floor_iff hZ0] at hw
    exact ⟨hw.1.1, hw.1.2, hw.2⟩
  have hcond𝒵 : ∀ w ∈ 𝒵, 1 ≤ w ∧ (w : ℝ) ≤ Z := by
    intro w hw
    obtain ⟨h1, h2, _⟩ := hmem𝒵 w hw
    have h16 : (16 : ℝ) < w := by linarith
    have h16' : 16 < w := by exact_mod_cast h16
    exact ⟨by omega, h2⟩
  have hcond𝒞 : ∀ c ∈ 𝒞, 0 < c ∧ c < Inp.q ^ n := fun c hc => ⟨(h𝒞 c hc).1, (h𝒞 c hc).2.1⟩
  obtain ⟨w, hwN, hwS⟩ := hL8 P hPsq hcop6 h35 k o ho n hnpos α κ Z 𝒵 𝒞 hα hκ (by linarith)
    (fun w hw => hcond𝒵 w hw) hcard𝒵 hcond𝒞 hκQ
  -- the sieve data
  obtain ⟨S, hS⟩ : ∃ S : ℕ × ℕ → ℕ,
      S = fun p => sfun P k o (Inp.q ^ n * p.1 - p.2) := ⟨_, rfl⟩
  obtain ⟨pairs, hpairs⟩ : ∃ pr : Finset (ℕ × ℕ), pr = 𝒵 ×ˢ 𝒞 := ⟨_, rfl⟩
  obtain ⟨lm, lp, hz12, -, hsieve, hlow, -, hcon⟩ := hT2 K0 z hK0T hz0
  set Pc : ℕ := ∏ p ∈ primesIoc (K0 : ℝ) z, p with hPc
  set V : ℝ := ∏ p ∈ primesIoc (K0 : ℝ) z, (1 - 1 / (p : ℝ)) with hV
  have hzN : 0 ≤ z := hzpos.le
  have hK0N : (0 : ℝ) ≤ K0 := by positivity
  -- primes of `Pc` exceed `K0`
  have hbigp : ∀ p : ℕ, p.Prime → p ∣ Pc → K0 < p := by
    intro p hp hpd
    rw [hPc] at hpd
    obtain ⟨q', hq', hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hpd
    obtain ⟨h1, _, h3⟩ := (BH.mem_primesIoc hK0N hzN).1 hq'
    have hpq' : p = q' := (Nat.prime_dvd_prime_iff_eq hp h3).1 hpq
    rw [hpq']
    exact_mod_cast h1
  have hKbig : ∀ e ∈ Pc.divisors, e ≠ 1 → K0 < e := by
    intro e he hne
    have he1 : 1 < e := by
      have := Nat.pos_of_mem_divisors he
      omega
    obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.2 he1
    have hpe := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    exact lt_of_lt_of_le (hbigp p hpe (hpd.trans (Nat.dvd_of_mem_divisors he)))
      (Nat.le_of_dvd (Nat.pos_of_mem_divisors he) hpd)
  have hcopd : ∀ d ∈ Pc.divisors, d.Coprime (6 * P) := by
    intro d hd
    apply Nat.coprime_of_dvd
    intro p hp hpd hp6
    have h1 : K0 < p := hbigp p hp (hpd.trans (Nat.dvd_of_mem_divisors hd))
    have h2 := hsmall p hp hp6
    omega
  -- the sieve identity (from L8) and the sieve inequality (from T2 (a))
  have hNd : ∀ d ∈ Pc.divisors, ((pairs.filter fun p => d ∣ S p).card : ℝ) =
      ((𝒵.card : ℝ) * 𝒞.card + ∑ e ∈ d.divisors.erase 1, w e) / d := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    rw [hpairs, hS]
    exact hwN d hd1 (hcopd d hd)
  have hsv : ∑ d ∈ Pc.divisors, lm d * ((pairs.filter fun p => d ∣ S p).card : ℝ) ≤
      ((pairs.filter fun p => (S p).Coprime Pc).card : ℝ) := by
    apply sieve_count pairs S Pc lm
    intro p _
    exact (hsieve (S p)).1
  have hexp := sieve_expand Pc lm w ((𝒵.card : ℝ) * 𝒞.card)
    (fun d => ((pairs.filter fun p => d ∣ S p).card : ℝ)) hNd
  have hMz0 : (0 : ℝ) ≤ (𝒵.card : ℝ) * 𝒞.card :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hVnn : 0 ≤ V := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by
      exact_mod_cast ((BH.mem_primesIoc hK0N hzN).1 hp).2.2.two_le
    have : 1 / (p : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  -- main term
  have hmain : ((𝒵.card : ℝ) * 𝒞.card) * (cB * V) ≤
      ((𝒵.card : ℝ) * 𝒞.card) * ∑ d ∈ Pc.divisors, lm d / d :=
    mul_le_mul_of_nonneg_left hlow hMz0
  -- remainder: each `e ∈ Pc.divisors` with `e ≠ 1` and `e ≤ z^12` is in `T`
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = (Pc.divisors.erase 1).filter fun e : ℕ => (e : ℝ) ≤ z ^ 12 :=
    ⟨_, rfl⟩
  have hIzero : ∀ e ∈ Pc.divisors, z ^ 12 < (e : ℝ) →
      ∑ d ∈ Pc.divisors with e ∣ d, lm d / d = 0 := by
    intro e _ hbig
    apply Finset.sum_eq_zero
    intro d hd
    rw [Finset.mem_filter] at hd
    have hed : e ≤ d := Nat.le_of_dvd (Nat.pos_of_mem_divisors hd.1) hd.2
    have hlt : z ^ 12 < (d : ℝ) := lt_of_lt_of_le hbig (by exact_mod_cast hed)
    rw [(hz12 d hlt).1, zero_div]
  have hTprop : ∀ e ∈ T, K0 < e ∧ (e : ℝ) ≤ z ^ 12 := by
    intro e he
    rw [hT, Finset.mem_filter, Finset.mem_erase] at he
    exact ⟨hKbig e he.1.2 he.1.1, he.2⟩
  have hTdiv : ∀ e ∈ T, e ∈ Pc.divisors := by
    intro e he
    rw [hT] at he
    exact Finset.mem_of_mem_erase (Finset.mem_filter.1 he).1
  have hTlarge : ∀ e ∈ T, 1 < e := by
    intro e he
    have hK01 : 1 < K0 := lt_of_lt_of_le (by decide : 1 < 7) hK07
    exact hK01.trans (hTprop e he).1
  have hBfib := sieveDyadicFibres (P := P) (Q := Inp.q ^ n) htpos hα1 hz24P hQlo hZt
    T w hTlarge (fun e he => hcopd e (hTdiv e he)) hwS
  have hpowp : ∀ e ∈ T, (CB : ℝ) ^ e.primeFactors.card / e ≤ (e : ℝ) ^ (-(3 / 4 : ℝ)) := by
    intro e he
    have hedv := hTdiv e he
    have he0 : e ≠ 0 := (Nat.pos_of_mem_divisors hedv).ne'
    have hpr : ∀ p ∈ e.primeFactors, CB ^ 4 ≤ (p : ℝ) := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      have h1 := hbigp p hpp (hpd.trans (Nat.dvd_of_mem_divisors hedv))
      have h2 : (K0 : ℝ) < p := by exact_mod_cast h1
      linarith
    have h1 := pow_card_primeFactors_le (C := CB) (by linarith) he0 hpr
    have hepos : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_ne_zero he0
    rw [div_le_iff₀ hepos]
    calc (CB : ℝ) ^ e.primeFactors.card ≤ (e : ℝ) ^ (1 / 4 : ℝ) := h1
      _ = (e : ℝ) ^ (-(3 / 4 : ℝ)) * e := by
        rw [show (1 / 4 : ℝ) = -(3 / 4) + 1 by norm_num, Real.rpow_add hepos, Real.rpow_one]
  have hCBV : 0 ≤ CB * V := mul_nonneg (by linarith) hVnn
  have hdy := dyadic_bound (v := fun e => |w e|) (fun e => abs_nonneg _) (K0 := K0) (by omega)
    (Y := z ^ 12) (B := Real.sqrt (C8 / (α * κ)) * ((𝒵.card : ℝ) * 𝒞.card))
    (mul_nonneg (Real.sqrt_nonneg _) hMz0) T hTprop hBfib
  have hRm : |∑ e ∈ Pc.divisors.erase 1, w e * ∑ d ∈ Pc.divisors with e ∣ d, lm d / d| ≤
      CB * V * (Real.sqrt (C8 / (α * κ)) * ((𝒵.card : ℝ) * 𝒞.card) *
        ((1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹ * ((K0 : ℝ) / 2) ^ (-(3 / 4 : ℝ)))) := by
    exact sieveRemainderBound Pc z CB V _ lm w T hT hIzero hcon hTdiv hpowp hCBV hdy
  have hRm_final : |∑ e ∈ Pc.divisors.erase 1, w e * ∑ d ∈ Pc.divisors with e ∣ d, lm d / d| ≤
      ((𝒵.card : ℝ) * 𝒞.card) * V * (cB / 2) := by
    calc _ ≤ _ := hRm
      _ = ((𝒵.card : ℝ) * 𝒞.card) * V * (ε * ((K0 : ℝ) / 2) ^ (-(3 / 4 : ℝ))) := by
          rw [hε]
          ring
      _ ≤ ((𝒵.card : ℝ) * 𝒞.card) * V * (cB / 2) :=
          mul_le_mul_of_nonneg_left hK0ε (mul_nonneg hMz0 hVnn)
  -- the sieve lower bound
  beta_reduce at hexp
  have hGlow : ((𝒵.card : ℝ) * 𝒞.card) * V * (cB / 2) ≤
      ((pairs.filter fun p => (S p).Coprime Pc).card : ℝ) := by
    have h1 := hsv
    rw [hexp] at h1
    have h2 := (abs_le.1 hRm_final).1
    linarith only [h1, h2, hmain]
  -- V lower bound (Mertens), and the size of `𝒵 × 𝒞`
  have h2K : (2 : ℝ) ≤ K0 := by linarith
  have hVlow : Real.log K0 / (CM * Real.log z) ≤ V :=
    L9Aux.V_lower hCM h2K hz0 (hT10 K0 z h2K hz0).1
  have hlogz : Real.log z = Real.log X / 100 := by
    rw [hz, Real.log_rpow hXpos]
    ring
  have hCM0 : CM ≠ 0 := hCM.ne'
  have hlogX : 0 < Real.log X := Real.log_pos hX1
  have hVlow' : 100 * Real.log K0 / (CM * Real.log X) ≤ V := by
    have e1 : Real.log K0 / (CM * (Real.log X / 100)) = 100 * Real.log K0 / (CM * Real.log X) := by
      field_simp
    rw [← e1, ← hlogz]
    exact hVlow
  have hMz_lo : α * κ * X / 2 ≤ (𝒵.card : ℝ) * 𝒞.card := by
    calc α * κ * X / 2 = (α * Z / 2) * (κ * ((Inp.q ^ n : ℕ) : ℝ)) := by
          rw [← hQZ]
          ring
      _ ≤ (𝒵.card : ℝ) * 𝒞.card :=
          mul_le_mul hcard𝒵 hκQ (mul_nonneg hκ.le hQpos.le) (Nat.cast_nonneg _)
  have hpf : ∀ p ∈ pairs, 16 < p.1 ∧ p.2 < Inp.q ^ n ∧ α * Z / 2 < (p.1 : ℝ) ∧
      (p.1 : ℝ) ≤ Z ∧ (Inp.q ^ n * p.1 - p.2 ∈ A) := by
    intro p hp
    rw [hpairs, Finset.mem_product] at hp
    obtain ⟨hw, hc⟩ := hp
    obtain ⟨hlo, hhi, hwA⟩ := hmem𝒵 p.1 hw
    have h16 : (16 : ℝ) < p.1 := by linarith only [hαZ, hlo]
    have h16' : 16 < p.1 := by exact_mod_cast h16
    have hc' := h𝒞 p.2 hc
    exact ⟨h16', hc'.2.1, hlo, hhi, hc'.2.2 p.1 hwA ((by decide : 14 < 16).trans h16')⟩
  have hQle : ((Inp.q ^ n : ℕ) : ℝ) ≤ α * X / 4 := by
    have h4X : 4 * t ^ 2 ≤ α * X := by
      calc 4 * t ^ 2 ≤ (α * t) * t ^ 2 := mul_le_mul_of_nonneg_right h4α (sq_nonneg t)
        _ = α * X := by rw [← hX3]; ring
    linarith only [hQhi, h4X]
  have hcardG : (pairs.filter fun p => (S p).Coprime Pc).card ≤
      (rough9 (min 1 (10 * (6 : ℝ) ^ k * α)) (84 * (6 : ℝ) ^ k) X ρ).card := by
    rw [hS]
    exact sieveSurvivorsCardLe pairs hpf ho hAk hmod hdivP hPc hα hXpos hQpos hQZ hQle hzN hz
  -- assemble: main term ≥ ακX/2 · cB/2 · (100 log K0 / (CM log X))
  have hlX' : Real.log X ≠ 0 := hlogX.ne'
  have hfinal_eq : 25 * cB * α * κ * Real.log K0 / CM * X / Real.log X =
      (α * κ * X / 2) * (cB / 2) * (100 * Real.log K0 / (CM * Real.log X)) := by
    field_simp
    ring
  have hK0one : (1 : ℝ) ≤ K0 := by linarith
  have hYnn : 0 ≤ 100 * Real.log K0 / (CM * Real.log X) :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hK0one)) (mul_nonneg hCM.le hlogX.le)
  calc 25 * cB * α * κ * Real.log K0 / CM * X / Real.log X
      = (α * κ * X / 2) * (cB / 2) * (100 * Real.log K0 / (CM * Real.log X)) := hfinal_eq
    _ ≤ ((𝒵.card : ℝ) * 𝒞.card) * (cB / 2) * V :=
        mul_le_mul (mul_le_mul_of_nonneg_right hMz_lo (by linarith)) hVlow' hYnn
          (mul_nonneg hMz0 (by linarith))
    _ = ((𝒵.card : ℝ) * 𝒞.card) * V * (cB / 2) := by ring
    _ ≤ ((pairs.filter fun p => (S p).Coprime Pc).card : ℝ) := hGlow
    _ ≤ ((rough9 (min 1 (10 * (6 : ℝ) ^ k * α)) (84 * (6 : ℝ) ^ k) X ρ).card : ℝ) := by
        exact_mod_cast hcardG
