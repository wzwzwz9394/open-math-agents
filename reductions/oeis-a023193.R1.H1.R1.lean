import OMAReductions.R_oeis_a023193_R1

namespace OMA.R_oeis_a023193_R1_H1_R1

open OMA.S_oeis_a023193

def H1 : Prop :=
  ∀ n : ℕ, n = 1 → (a n) ∈
    {k : ℕ | {x : ℕ | k ≤ Nat.primeCounting (x + n) - Nat.primeCounting x}.Infinite}

def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → (a n) ∈
    {k : ℕ | {x : ℕ | k ≤ Nat.primeCounting (x + n) - Nat.primeCounting x}.Infinite}

theorem main : H1 → H2 → OMA.R_oeis_a023193_R1.H1 := by
  intro h1 h2 n hn
  by_cases hn1 : n = 1
  · exact h1 n hn1
  · exact h2 n (by omega)

end OMA.R_oeis_a023193_R1_H1_R1
