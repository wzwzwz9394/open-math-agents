import OMAReductions.R_oeis_a005809_R1_H2_R1_H3_R1_H1_R1

private theorem residue (a p : ℕ) (ha : 5 ≤ a) (hb : a ≤ 6)
    (hl : 5 ≤ p) (hu : p ≤ 12) :
    ¬ Nat.choose (3 * 2^a) (2^a) ≡ 3 [MOD p^3] := by
  rw [Nat.choose_eq_factorial_div_factorial (Nat.le_mul_of_pos_left _ (by decide : 0 < 3))]
  interval_cases a <;> interval_cases p <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a005809_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro n _ hn _ _ _ _ congruence _ factor
  obtain ⟨a, p, e, ha, hp, h3, he⟩ := factor
  have hl : 5 ≤ p := by
    have h4 : p ≠ 4 := by
      intro h
      subst p
      exact (by decide : ¬ Nat.Prime 4) hp
    omega
  have h32 : 32 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have hpow : p ≤ p^(e+1) := by
    simpa using Nat.pow_le_pow_right hp.pos (Nat.le_add_left 1 e)
  have hu : p ≤ 12 := by
    have h := (Nat.mul_le_mul h32 hpow).trans (he.symm.trans_le hn)
    omega
  have hb : a ≤ 6 := by
    by_contra h
    have h128 : 128 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ a)
    have hbig := (Nat.mul_le_mul h128 (hl.trans hpow)).trans (he.symm.trans_le hn)
    omega
  exact (residue a p ha hb hl hu (congruence p hp h3 e (2^a) he)).elim
