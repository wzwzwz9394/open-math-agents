import OMAReductions.R_Erdos244_erdos_244_R1_H2_R1

open Finset Real

theorem OMA.solution : OMA.R_Erdos244_erdos_244_R1_H2_R1.H1 := by
  intro C hC
  obtain ⟨A, hA⟩ := exists_nat_gt (12 * (log C + 1) / log 2)
  refine ⟨A, 6, ?_⟩
  intro N hN
  let n := N / 2 - 1
  have hn : 2 ≤ n := by omega
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  let I := (range N).filter (fun k => ⌊C ^ k⌋₊ ≤ N / 2)
  have hs : log n ≤ I.card * (log C + 1) := by
    by_cases h : I.card < N
    · have hp : (n : ℝ) < C ^ I.card := by
        by_contra! he
        have sub : range (I.card + 1) ⊆ I := by
          intro k hk
          have hk' : k ≤ I.card := Nat.le_of_lt_succ (mem_range.mp hk)
          refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
          have hb := (pow_le_pow_right₀ hC.le hk').trans he
          exact (Nat.floor_le_floor hb).trans (by rw [Nat.floor_natCast]; omega)
        have := card_le_card sub
        rw [card_range] at this
        omega
      have hl := log_le_log hn0 hp.le
      rw [log_pow] at hl
      exact hl.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    · have hj : (n : ℝ) ≤ I.card := by exact_mod_cast (show n ≤ I.card by omega)
      nlinarith [log_le_sub_one_of_pos hn0, mul_nonneg (Nat.cast_nonneg (α := ℝ) I.card) (log_pos hC).le]
  have ep : ((range (N / 2)).filter Nat.Prime).card = Nat.primeCounting n := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range,
      show n + 1 = N / 2 by omega]
  have hp : (1 : ℝ) ≤ Nat.primeCounting n := by
    rw [← ep]
    exact_mod_cast (show 1 ≤ ((range (N / 2)).filter Nat.Prime).card from
      card_pos.mpr ⟨2, mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_two⟩⟩)
  have hl := log_pos (show (1 : ℝ) < n by linarith)
  have he : log (n + 1 : ℝ) ≤ 2 * log n := by
    have hb := log_le_log (show (0 : ℝ) < n + 1 by linarith)
      (show (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 by nlinarith)
    rw [log_pow] at hb
    norm_num at hb
    exact hb
  have ht := log_pos (show (1 : ℝ) < 2 by norm_num)
  have hb : (N : ℝ) * log 2 ≤ 12 * (Nat.primeCounting n * log n : ℝ) := by
    have hN' : (N : ℝ) ≤ 4 * n := by exact_mod_cast (show N ≤ 4 * n by omega)
    linarith [mul_le_mul_of_nonneg_right hN' ht.le,
      (div_le_iff₀ hl).mp (Chebyshev.pi_ge n), mul_le_mul_of_nonneg_right hp hl.le]
  rw [ep]
  change N ≤ A * (I.card * Nat.primeCounting n)
  suffices (N : ℝ) ≤ A * (I.card * Nat.primeCounting n : ℝ) by exact_mod_cast this
  apply le_of_mul_le_mul_right _ ht
  calc
    _ ≤ _ := hb
    _ ≤ 12 * (Nat.primeCounting n * (I.card * (log C + 1)) : ℝ) := by gcongr
    _ = 12 * (log C + 1) * (I.card * Nat.primeCounting n : ℝ) := by ring
    _ ≤ (A * log 2) * (I.card * Nat.primeCounting n : ℝ) :=
      mul_le_mul_of_nonneg_right ((div_lt_iff₀ ht).mp hA).le (by positivity)
    _ = _ := by ring
