import OMAReductions.R_mse_5097283_R1_H2_R1_H2_R1

private def test (n : ℕ) : Bool :=
  let a := 3 ^ (n+1)
  let b := 2 ^ (n+1)
  let y := 3 * (a % b)
  decide (y < b) || decide (2*b ≤ y) || decide (a ≤ (2*b-y)*b)

private def verify : ℕ → Bool
  | 0 => true
  | i+1 => test (5001+i) && verify i

private theorem checked : verify 1001 = true := by decide +kernel

private theorem get (n i : ℕ) (hi : i < n) (h : verify n = true) : test (5001+i) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [verify, Bool.and_eq_true] at h
    by_cases e : i = n
    · subst i; exact h.1
    · exact ih (by omega) h.2

theorem OMA.solution : OMA.R_mse_5097283_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi b r hr hr'
  have h := get 1001 (n-5001) (by omega) checked
  rw [show 5001+(n-5001)=n by omega] at h
  simp only [test, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.resolve_left (not_or.mpr ⟨Nat.not_lt.mpr hr, Nat.not_le.mpr hr'⟩)
