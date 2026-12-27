import OMAReductions.R_oeis_a237414_R1

open OMA.S_oeis_a237414

private lemma nth_prime_at {k p : ℕ} (hp : p.Prime)
    (hcnt : ((Finset.range p).filter Nat.Prime).card = k) :
    Nat.nth Nat.Prime k = p := by
  rw [← hcnt, ← Nat.count_eq_card_filter_range, Nat.nth_count hp]

private lemma mod7_obstruction (p : ℕ) (hp3 : 3 < p) (hr7 : p % 7 = 3 ∨ p % 7 = 4) :
    ¬ (p ^ 2 - 2).Prime := by
  intro hpr
  have hp4 : 4 ≤ p := by omega
  have hsq16 : 16 ≤ p ^ 2 := by nlinarith
  have hgt7 : 7 < p ^ 2 - 2 := by omega
  have hdiv := (Nat.div_add_mod p 7).symm
  set q := p / 7
  have hd7 : 7 ∣ p ^ 2 - 2 := by
    rcases hr7 with hr3 | hr4
    · rw [hr3] at hdiv
      have h1 : (7 * q + 3) ^ 2 = 7 * (7 * q ^ 2 + 6 * q + 1) + 2 := by ring
      rw [hdiv]
      exact ⟨7 * q ^ 2 + 6 * q + 1, by omega⟩
    · rw [hr4] at hdiv
      have h1 : (7 * q + 4) ^ 2 = 7 * (7 * q ^ 2 + 8 * q + 2) + 2 := by ring
      rw [hdiv]
      exact ⟨7 * q ^ 2 + 8 * q + 2, by omega⟩
  rcases hpr.eq_one_or_self_of_dvd 7 hd7 with h | h <;> omega

theorem OMA.solution : OMA.R_oeis_a237414_R1.H1 := by
  have p1 : Nat.nth Nat.Prime 1 = 3 := nth_prime_at (by norm_num) (by decide)
  have p2 : Nat.nth Nat.Prime 2 = 5 := nth_prime_at (by norm_num) (by decide)
  have p4 : Nat.nth Nat.Prime 4 = 11 := nth_prime_at (by norm_num) (by decide)
  have p6 : Nat.nth Nat.Prime 6 = 17 := nth_prime_at (by norm_num) (by decide)
  refine ⟨mod7_obstruction, fun p hp7 => ?_, fun hunb => Set.infinite_of_forall_exists_gt (fun N => ?_)⟩
  · have hc : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · simp [p1]; norm_num
    · simp [p2]; norm_num
    · simp; norm_num
    · simp [p4]; norm_num
    · simp; norm_num
    · simp [p6]; norm_num
  · obtain ⟨p, hgt, _, _, h1, h2, h3⟩ := hunb (max N 11) (Nat.le_max_right N 11)
    exact ⟨p, ⟨h1, h2, h3⟩, lt_of_le_of_lt (Nat.le_max_left N 11) hgt⟩
