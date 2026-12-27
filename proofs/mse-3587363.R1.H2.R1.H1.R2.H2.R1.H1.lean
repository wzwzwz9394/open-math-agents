import OMAReductions.R_mse_3587363_R1_H2_R1_H1_R2_H2_R1

-- Credit: @damred
-- Source: https://math.stackexchange.com/questions/3587363
-- The fifth power already gives a uniform obstruction, even for composite p.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem fifthPowerCheck :
    ∀ i : Fin 44, ∀ t : Fin 300,
      let p := 257 + i.val
      0 < t.val → t.val < p → ¬ p ^ 5 ∣ (p + t.val).factorial + p := by
  decide +kernel

theorem OMA.solution : OMA.R_mse_3587363_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro p j a q hu _ hl hj hjp _ _ hq hd
  have no := fifthPowerCheck ⟨p - 257, by omega⟩ ⟨j, by omega⟩
  change 0 < j → j < 257 + (p - 257) →
    ¬ (257 + (p - 257)) ^ 5 ∣ (257 + (p - 257) + j).factorial + (257 + (p - 257)) at no
  rw [show 257 + (p - 257) = p by omega] at no
  have hpow : p ^ 5 ∣ p ^ q := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hq
    rw [hr, Nat.pow_add]
    exact Nat.dvd_mul_right _ _
  exact (no hj hjp (Nat.dvd_trans hpow hd)).elim
