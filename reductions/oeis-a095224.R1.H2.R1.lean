import OMAReductions.R_oeis_a095224_R1

namespace OMA.R_oeis_a095224_R1_H2_R1

/-- Discharges `n = 5` and `n = 6` via squarefree Fibonacci numbers `F(44) = 701408733` (`5` prime factors) and `F(40) = 102334155` (`6` prime factors). -/
def H1 : Prop :=
  ∀ n : ℕ, 4 < n → n ≤ 6 →
    ∃ k : ℕ, 1 ≤ Nat.fib k ∧ Squarefree (Nat.fib k) ∧ (Nat.fib k).primeFactors.card = n

/-- Remaining open prime-factor counts `6 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 < n →
    ∃ k : ℕ, 1 ≤ Nat.fib k ∧ Squarefree (Nat.fib k) ∧ (Nat.fib k).primeFactors.card = n

theorem main : H1 → H2 → OMA.R_oeis_a095224_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 6
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a095224_R1_H2_R1
