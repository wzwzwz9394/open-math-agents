import OMAReductions.R_Erdos242_erdos_242_R1_H1_R2_H1_R1

-- Step Erdos242.erdos_242.R1.H1.R2.H1.R1.H1: hypothesis H1 of reduction Erdos242.erdos_242.R1.H1.R2.H1.R1
-- Credit: @MattGaiser
-- H1 := ∀ p : ℕ, p ≤ 300 → p.Prime → p % 24 = 1 → p % 5 = 1 →     (∀ q : ℕ, q % 4 = 3 → ¬ q ∣ p + 1 ∧ ¬ q ∣ p + 4) →     (∃ a c d : ℕ, 0 < a ∧ 0 < c ∧ 0 < d ∧ 4 * a * c * d - 1 ∣ c * p + a) ∨     (∃ c d k s : ℕ, 0 < c ∧ 0 < d ∧ k * s = 4 * c * c * d + 1 ∧ 4 * c * d ∣ p + s)

theorem OMA.solution : OMA.R_Erdos242_erdos_242_R1_H1_R2_H1_R1.H1 := by
  intro p hp hprime h24 h5 hq
  have h : p = 1 ∨ p = 121 ∨ p = 241 := by omega
  rcases h with rfl|rfl|rfl
  · exact (hprime.ne_one rfl).elim
  · exact ((by decide +kernel : ¬ Nat.Prime 121) hprime).elim
  · exact ((hq 7 (by decide)).2 (by decide)).elim
