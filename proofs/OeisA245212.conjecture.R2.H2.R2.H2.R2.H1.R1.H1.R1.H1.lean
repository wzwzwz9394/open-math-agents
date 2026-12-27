import OMAReductions.R_OeisA245212_conjecture_R2_H2_R2_H2_R2_H1_R1_H1_R1

-- Step OeisA245212.conjecture.R2.H2.R2.H2.R2.H1.R1.H1.R1.H1: vacuous window: m = k^4 <= 300 forces k <= 4, and none of 0, 1, 16, 81, 256 is odd, greater than 1 and has two prime factors.

theorem OMA.solution : OMA.R_OeisA245212_conjecture_R2_H2_R2_H2_R2_H1_R1_H1_R1.H1 := by
  intro m hm hodd h1 hnp hsq hk h2
  intros
  exfalso
  obtain ⟨k, rfl⟩ := hk
  have hk4 : k ≤ 4 := by
    by_contra hc
    have h5 : 5 ^ 4 ≤ k ^ 4 := Nat.pow_le_pow_left (by omega) 4
    norm_num at h5
    omega
  interval_cases k <;> revert h2 hodd h1 <;> decide +kernel
