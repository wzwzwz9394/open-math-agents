import OMAReductions.R_oeis_a243888_R1

namespace OMA.R_oeis_a243888_R1_H2_R1

open OMA.S_oeis_a243888

/-- Initial range `1 ≤ n ≤ 7`, discharging `f(2) = 71` via `228479 ∣ 2^71 - 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 7 → (f n).Prime → f n ≠ 107 → f n % 3 = 2 → ¬ (2 * f n + 1).Prime →
    ¬ (2 ^ f n - 1).Prime

/-- Remaining range `8 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → (f n).Prime → f n ≠ 107 → f n % 3 = 2 → ¬ (2 * f n + 1).Prime →
    ¬ (2 ^ f n - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a243888_R1.H2 := by
  intro h1 h2 n hn1 hp hne hmod hnsg
  by_cases hle : n ≤ 7
  · exact h1 n hn1 hle hp hne hmod hnsg
  · exact h2 n (by omega) hp hne hmod hnsg

end OMA.R_oeis_a243888_R1_H2_R1
