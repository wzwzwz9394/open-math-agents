import OMAReductions.R_oeis_a091590_R1_H2_R1
import Mathlib

open Filter Topology Real OMA.S_oeis_a091590

private def oddPart (k : ℕ) : ℕ := k / 2 ^ (k.factorization 2)

private lemma two_pow_mul_oddPart (k : ℕ) : 2 ^ (k.factorization 2) * oddPart k = k :=
  Nat.mul_div_cancel' (Nat.ordProj_dvd k 2)

private lemma not_two_dvd_oddPart {k : ℕ} (hk : k ≠ 0) : ¬ (2 ∣ oddPart k) := by
  intro hd
  have hd_succ : 2 ^ (k.factorization 2 + 1) ∣ k := by
    conv_rhs => rw [← two_pow_mul_oddPart k]
    rw [pow_succ]
    exact mul_dvd_mul_left _ hd
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hk).mp hd_succ
  omega

private lemma two_pow_le_H_den {N m : ℕ} (hm : 1 ≤ m) (hlo : 2 ^ m ≤ N) (hhi : N < 2 ^ (m + 1)) :
    2 ^ m ≤ (H N).den := by
  set S : Finset ℕ := (Finset.Icc 1 N).erase (2 ^ m)
  set B : ℕ := ∏ j ∈ S, oddPart j
  have hB_odd : ¬ (2 ∣ B) := by
    have hcop : Nat.Coprime 2 B := by
      apply Nat.Coprime.prod_right
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)).1
      exact Nat.prime_two.coprime_iff_not_dvd.mpr (not_two_dvd_oddPart (by omega))
    exact Nat.prime_two.coprime_iff_not_dvd.mp hcop
  have hdvd_other : ∀ j ∈ S, j ∣ 2 ^ (m - 1) * B := by
    intro j hj
    have hj_ne : j ≠ 2 ^ m := (Finset.mem_erase.mp hj).1
    have hj_icc := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)
    have hfac_lt : j.factorization 2 < m := by
      by_contra! hge
      have hd1 : 2 ^ m ∣ 2 ^ (j.factorization 2) := Nat.pow_dvd_pow 2 hge
      have hd2 : 2 ^ (j.factorization 2) ∣ j := Nat.ordProj_dvd j 2
      obtain ⟨c, hc⟩ := dvd_trans hd1 hd2
      have hc1 : 1 ≤ c := by
        rcases eq_or_ne c 0 with rfl | hne
        · simp at hc; omega
        · omega
      have hc2 : c < 2 := by
        have : 2 ^ m * c < 2 ^ m * 2 := by
          simpa [pow_succ, ← hc] using lt_of_le_of_lt hj_icc.2 hhi
        exact lt_of_mul_lt_mul_left this (by positivity)
      have : c = 1 := by omega
      subst this
      exact hj_ne (by omega)
    have hpow_dvd : 2 ^ (j.factorization 2) ∣ 2 ^ (m - 1) :=
      Nat.pow_dvd_pow 2 (by omega)
    have hord_dvd : oddPart j ∣ B := Finset.dvd_prod_of_mem _ hj
    simpa [two_pow_mul_oddPart j] using mul_dvd_mul hpow_dvd hord_dvd
  have hpow_dvd_den : 2 ^ m ∣ (H N).den := by
    by_contra hnot
    have hden_pos : 0 < (H N).den := Rat.den_pos (H N)
    have hden_fac_lt : ((H N).den).factorization 2 < m := by
      by_contra! hge
      exact hnot (dvd_trans (Nat.pow_dvd_pow 2 hge) (Nat.ordProj_dvd _ 2))
    set D_odd := oddPart (H N).den
    have hD_odd : ¬ (2 ∣ D_odd) := not_two_dvd_oddPart hden_pos.ne'
    set M : ℕ := B * D_odd
    have hM_odd : ¬ (2 ∣ M) := by
      intro hd
      rcases Nat.prime_two.dvd_mul.mp hd with h1 | h2
      · exact hB_odd h1
      · exact hD_odd h2
    have hden_dvd : (H N).den ∣ 2 ^ (m - 1) * M := by
      have hp1 : 2 ^ (((H N).den).factorization 2) ∣ 2 ^ (m - 1) :=
        Nat.pow_dvd_pow 2 (by omega)
      have hp2 : oddPart (H N).den ∣ M := dvd_mul_left D_odd B
      rw [← two_pow_mul_oddPart (H N).den]
      exact mul_dvd_mul hp1 hp2
    obtain ⟨q_den, hq_den⟩ := hden_dvd
    have hmul_den : H N * ((H N).den : ℚ) = ((H N).num : ℚ) := Rat.mul_den_eq_num (H N)
    have hlhs_int :
        (((2 ^ (m - 1) * M : ℕ) : ℚ) * H N) = ((H N).num : ℚ) * (q_den : ℚ) := by
      calc
        (((2 ^ (m - 1) * M : ℕ) : ℚ) * H N)
            = (H N * ((H N).den : ℚ)) * (q_den : ℚ) := by
                rw [hq_den]
                push_cast
                ring
        _ = ((H N).num : ℚ) * (q_den : ℚ) := by rw [hmul_den]
    have hmem_2m : 2 ^ m ∈ Finset.Icc 1 N :=
      Finset.mem_Icc.mpr ⟨Nat.one_le_pow m 2 (by decide), hlo⟩
    have hrhs_split :
        (((2 ^ (m - 1) * M : ℕ) : ℚ) * H N) =
          (M : ℚ) / 2 + ∑ j ∈ S, (((2 ^ (m - 1) * M / j : ℕ) : ℚ)) := by
      unfold H
      rw [Finset.mul_sum, ← Finset.insert_erase hmem_2m,
        Finset.sum_insert (Finset.notMem_erase _ _)]
      congr 1
      · have hm_eq : 2 ^ m = 2 ^ (m - 1) * 2 := by
          rcases m with _ | m'
          · omega
          · simp [pow_succ]
        have hp_ne : ((2 ^ (m - 1) : ℕ) : ℚ) ≠ 0 := by positivity
        rw [hm_eq]
        push_cast
        field_simp [hp_ne]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj_pos : 0 < j := by
          have := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)).1; omega
        have hj_ne : (j : ℚ) ≠ 0 := by positivity
        obtain ⟨c, hc⟩ := dvd_trans (hdvd_other j hj) ⟨D_odd, (mul_assoc (2 ^ (m - 1)) B D_odd).symm⟩
        have hc' : 2 ^ (m - 1) * M = j * c := by dsimp [M]; linarith [hc]
        have hdiv_c : 2 ^ (m - 1) * M / j = c := by
          rw [hc', Nat.mul_div_right c hj_pos]
        rw [hdiv_c, hc']
        push_cast
        rw [mul_right_comm, mul_one_div_cancel hj_ne, one_mul]
    set Z : ℤ := (H N).num * (q_den : ℤ) - ∑ j ∈ S, ((2 ^ (m - 1) * M / j : ℕ) : ℤ)
    have hZ_cast :
        (Z : ℚ) = ((H N).num : ℚ) * (q_den : ℚ) - ∑ j ∈ S, (((2 ^ (m - 1) * M / j : ℕ) : ℚ)) := by
      dsimp [Z]
      push_cast
      rfl
    have hhalf : (M : ℚ) / 2 = (Z : ℚ) := by linarith [hlhs_int, hrhs_split, hZ_cast]
    have h2Z : (M : ℤ) = 2 * Z := by
      have hq : (M : ℚ) = ((2 * Z : ℤ) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast hq
    exact hM_odd ⟨Z.toNat, by omega⟩
  exact Nat.le_of_dvd (Rat.den_pos (H N)) hpow_dvd_den

theorem OMA.solution : OMA.R_oeis_a091590_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a091590_R1_H2_R1.H1
  have hbound : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * (3 * log 2) ≤ log ((H (10 ^ n)).den : ℝ) := by
    intro n hn
    set m := Nat.log 2 (10 ^ n)
    have h10_pos : 0 < 10 ^ n := by positivity
    have hlo : 2 ^ m ≤ 10 ^ n := Nat.pow_log_le_self 2 h10_pos.ne'
    have hhi : 10 ^ n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (10 ^ n)
    have h3n : 3 * n ≤ m := by
      apply Nat.le_log_of_pow_le (by decide : 1 < 2)
      calc
        2 ^ (3 * n) = (2 ^ 3) ^ n := pow_mul 2 3 n
        _ ≤ 10 ^ n := Nat.pow_le_pow_left (by decide : 2 ^ 3 ≤ 10) n
    have hm1 : 1 ≤ m := by omega
    have hden_ge : 2 ^ (3 * n) ≤ (H (10 ^ n)).den :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) h3n) (two_pow_le_H_den hm1 hlo hhi)
    have hlog_le : log ((2 ^ (3 * n) : ℕ) : ℝ) ≤ log ((H (10 ^ n)).den : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hden_ge)
    simpa [Nat.cast_pow, Real.log_pow, mul_comm, mul_left_comm, mul_assoc] using hlog_le
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h3log2 : 0 < 3 * log 2 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (ε * (3 * log 2)))
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hlog_ge : (n : ℝ) * (3 * log 2) ≤ log ((H (10 ^ n)).den : ℝ) := hbound n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlog_pos : 0 < log ((H (10 ^ n)).den : ℝ) :=
    lt_of_lt_of_le (mul_pos hn_pos h3log2) hlog_ge
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos one_pos hlog_pos)]
  have hlt1 : 1 / ((n : ℝ) * (3 * log 2)) < ε := by
    have hN_lt : 1 / (ε * (3 * log 2)) < (n : ℝ) :=
      lt_of_lt_of_le hN (by exact_mod_cast hnN)
    rw [div_lt_iff₀ (mul_pos hε h3log2)] at hN_lt
    rw [div_lt_iff₀ (mul_pos hn_pos h3log2)]
    linarith
  exact lt_of_le_of_lt (one_div_le_one_div_of_le (mul_pos hn_pos h3log2) hlog_ge) hlt1
