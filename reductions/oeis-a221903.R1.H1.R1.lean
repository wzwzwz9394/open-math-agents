import OMAReductions.R_oeis_a221903_R1

namespace OMA.R_oeis_a221903_R1_H1_R1

open OMA.S_oeis_a221903

/-- Initial range `1 ≤ n ≤ 19`, discharging `f(3) = 163`, `f(12) = 811`, and `f(18) = 1423` via explicit Mersenne prime divisors. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 19 → (f n).Prime → f n % 3 = 1 → ¬ (2 ^ f n - 1).Prime

/-- Remaining range `20 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 20 ≤ n → (f n).Prime → f n % 3 = 1 → ¬ (2 ^ f n - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a221903_R1.H1 := by
  intro h1 h2 n hn1 hp hmod
  by_cases hle : n ≤ 19
  · exact h1 n hn1 hle hp hmod
  · exact h2 n (by omega) hp hmod

end OMA.R_oeis_a221903_R1_H1_R1
