import OMAReductions.R_oeis_a382261_R1

-- Credit: @longvvy

open Filter Real Chebyshev

-- The main terms in the Chebyshev bounds leave a gap of y * log 2 / 2.
private theorem prime_band_weight {y : ℝ} (hy : 4 ≤ y)
    (hlog : log y ≤ log 2 / 20 * y ^ (1 / 10 : ℝ)) :
    y ^ (9 / 10 : ℝ) * log y ≤ theta y - theta (y / 4) := by
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hl := log_nonneg hy1
  have hscale : y ^ (9 / 10 : ℝ) * log y ≤ log 2 / 20 * y := by
    calc
      _ ≤ y ^ (9 / 10 : ℝ) * (log 2 / 20 * y ^ (1 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by
        rw [mul_left_comm, ← Real.rpow_add hy0, show (9 / 10 + 1 / 10 : ℝ) = 1 by norm_num,
          Real.rpow_one]
  have hs : √y ≤ y ^ (9 / 10 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
  have he : log (y + 2) ≤ 2 * log y := by
    have h := log_le_log (by positivity : 0 < y + 2) (show y + 2 ≤ y ^ 2 by nlinarith)
    simpa only [log_pow, Nat.cast_ofNat] using h
  have hu := theta_le_log4_mul_x (show 0 ≤ y / 4 by positivity)
  rw [show log 4 = 2 * log 2 by
    simpa only [Nat.cast_ofNat, show (2 : ℝ) ^ 2 = 4 by norm_num] using log_pow (2 : ℝ) 2] at hu
  linarith only [theta_ge' hy1, hu, he, hscale, mul_le_mul_of_nonneg_right hs hl,
    mul_le_mul_of_nonneg_right (Real.one_le_rpow hy1 (by norm_num : (0 : ℝ) ≤ 9 / 10)) hl,
    mul_le_mul_of_nonneg_right hy (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]

theorem OMA.solution : OMA.R_oeis_a382261_R1.H1 := by
  intro T
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).bound
    (show 0 < log 2 / 20 by positivity)
  obtain ⟨y, hy, hT, hlog⟩ := ((eventually_ge_atTop (4 : ℝ)).and
    ((eventually_ge_atTop (4 * T)).and hsmall)).exists
  have hy0 : 0 < y := by linarith
  have hl : 0 < log y := log_pos (by linarith)
  rw [Real.norm_of_nonneg hl.le, Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _)] at hlog
  let s := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊y / 4⌋₊
  have hmem (p : ℕ) (hp : p ∈ s) : p.Prime ∧ y / 4 ≤ p ∧ (p : ℝ) ≤ y := by
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp₁
    refine ⟨hprime, ?_, (Nat.le_floor_iff hy0.le).mp hle⟩
    exact le_of_not_ge fun h => hp₂ (Nat.mem_primesLE.mpr ⟨Nat.le_floor h, hprime⟩)
  have hcard : y ^ (9 / 10 : ℝ) ≤ s.card := by
    apply le_of_mul_le_mul_right _ hl
    calc
      _ ≤ theta y - theta (y / 4) := prime_band_weight hy hlog
      _ = ∑ p ∈ s, log p := by
        rw [theta_eq_sum_primesLE, theta_eq_sum_primesLE]
        exact (Finset.sum_sdiff_eq_sub (Nat.primesLE_mono
          (Nat.floor_mono (show y / 4 ≤ y by linarith)))).symm
      _ ≤ ∑ _p ∈ s, log y := Finset.sum_le_sum fun p hp =>
        log_le_log (by exact_mod_cast (hmem p hp).1.pos) (hmem p hp).2.2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  refine ⟨y / 4, by linarith, s, Finset.card_pos.mp ?_, ?_, ?_⟩
  · exact_mod_cast (Real.rpow_pos_of_pos hy0 (9 / 10 : ℝ)).trans_le hcard
  · exact (Real.rpow_le_rpow (by positivity) (by linarith : y / 4 ≤ y) (by norm_num)).trans hcard
  · intro p hp
    obtain ⟨hprime, hlo, hhi⟩ := hmem p hp
    exact ⟨hprime, hlo, by linarith⟩
