import OMAReductions.R_oeis_a117846_R1_H2_R1
import Mathlib

/-! Along a run on which `w` is constant, `u` doubles at every step, so `2 ^ d ≤ u k ≤ k` where
`d` is the length of the current run; hence each run has at most `Nat.log 2 K + 1` indices, and
every new run increases `w`. The invariant below records this. -/

theorem OMA.solution : OMA.R_oeis_a117846_R1_H2_R1.H1 := by
  intro m u w hu hw K hK
  set M := Nat.log 2 K + 1 with hM
  have inv : ∀ k, m ≤ k → k ≤ K →
      ∃ d, 2 ^ d ≤ u k ∧ k + w m * M ≤ m + w k * M + d := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; exact ⟨0, by have := (hu m le_rfl).1; rw [pow_zero]; omega, by omega⟩
    | succ k hk ih =>
      intro hkK
      obtain ⟨d, hd, hb⟩ := ih (by omega)
      rcases hw k hk with ⟨h2, he⟩ | hlt
      · refine ⟨d + 1, ?_, ?_⟩
        · rw [h2, pow_succ]; omega
        · rw [← he]; omega
      · refine ⟨0, by have := (hu (k + 1) (by omega)).1; rw [pow_zero]; omega, ?_⟩
        have hdk : 2 ^ d ≤ K := le_trans hd (le_trans (hu k hk).2 (by omega))
        have hdL : d ≤ Nat.log 2 K := Nat.le_log_of_pow_le (by norm_num) hdk
        have hmul : (w k + 1) * M ≤ w (k + 1) * M := Nat.mul_le_mul_right M hlt
        rw [add_mul, one_mul] at hmul
        omega
  obtain ⟨d, hd, hb⟩ := inv K hK le_rfl
  have hdk : 2 ^ d ≤ K := le_trans hd (hu K hK).2
  have hdL : d ≤ Nat.log 2 K := Nat.le_log_of_pow_le (by norm_num) hdk
  have hexp : (w K + 1) * M = w K * M + M := by rw [add_mul, one_mul]
  rw [hexp]
  omega
