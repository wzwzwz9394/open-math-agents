import OMAReductions.R_oeis_a087596_R1

namespace OMA.R_oeis_a087596_R1_H2_R1

/-- Base-10 digit-length characterization: every integer in `[10^(n - 1), 10^n)` with `n > 100` has decimal digit length `n`. -/
def H1 : Prop :=
  ∀ n p : ℕ, 100 < n → 10 ^ (n - 1) ≤ p → p < 10 ^ n →
    (Nat.digits 10 p).length = n

/-- Remaining prime existence in `[10^(n - 1), 10^n)` with prime adjacent-digit-difference value `dd p` for `n > 100`. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n →
    ∃ p : ℕ, p.Prime ∧ 10 ^ (n - 1) ≤ p ∧ p < 10 ^ n ∧
      (OMA.S_oeis_a087596.dd p).Prime

theorem main : H1 → H2 → OMA.R_oeis_a087596_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨p, hp, hlo, hhi, hdd⟩ := h2 n hn
  exact ⟨p, hp, h1 n p hn hlo hhi, hdd⟩

end OMA.R_oeis_a087596_R1_H2_R1
