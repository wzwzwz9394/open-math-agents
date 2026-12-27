import OMAReductions.R_oeis_a267124_R2

namespace OMA.R_oeis_a267124_R2_H2_R1

/-- Odd integers `5 ≤ n ≤ 63`, certified by explicit prime-plus-primitive-practical decompositions `p + 2^a * r = n`. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 5 ≤ n → n ≤ 63 → ∃ p a r : ℕ, p.Prime ∧ 1 ≤ a ∧ Odd r ∧ Squarefree r ∧
    (2 ≤ a → 1 < r ∧ ∀ q : ℕ, q.Prime → q ∣ r → 2 ^ a < q) ∧
    (∀ q : ℕ, q.Prime → q ∣ r →
      q ≤ (∑ d ∈ (2 ^ a * ∏ s ∈ r.primeFactors.filter (· < q), s).divisors, d) + 1) ∧
    p + 2 ^ a * r = n

/-- Remaining odd integers `64 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 64 ≤ n → ∃ p a r : ℕ, p.Prime ∧ 1 ≤ a ∧ Odd r ∧ Squarefree r ∧
    (2 ≤ a → 1 < r ∧ ∀ q : ℕ, q.Prime → q ∣ r → 2 ^ a < q) ∧
    (∀ q : ℕ, q.Prime → q ∣ r →
      q ≤ (∑ d ∈ (2 ^ a * ∏ s ∈ r.primeFactors.filter (· < q), s).divisors, d) + 1) ∧
    p + 2 ^ a * r = n

theorem main : H1 → H2 → OMA.R_oeis_a267124_R2.H2 := by
  intro h1 h2 n hodd hn5
  by_cases hle : n ≤ 63
  · exact h1 n hodd hn5 hle
  · exact h2 n hodd (by omega)

end OMA.R_oeis_a267124_R2_H2_R1
