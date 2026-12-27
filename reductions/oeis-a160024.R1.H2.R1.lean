import OMAReductions.R_oeis_a160024_R1

namespace OMA.R_oeis_a160024_R1_H2_R1

/-- Fermat modulo-30 invariance: for every prime `p > 5`, `(p^4 + 11^4 + 3^4) % 30 = 23`, eliminating prime divisors `2, 3, 5` unconditionally and reducing primality to trial division by primes `7 ≤ q ≤ √(p^4 + 11^4 + 3^4)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p →
    (p ^ 4 + 11 ^ 4 + 3 ^ 4) % 30 = 23 ∧
    ((∀ q : ℕ, q.Prime → 7 ≤ q → q ^ 2 ≤ p ^ 4 + 11 ^ 4 + 3 ^ 4 →
        ¬ q ∣ p ^ 4 + 11 ^ 4 + 3 ^ 4) →
      (p ^ 4 + 11 ^ 4 + 3 ^ 4).Prime)

/-- Existence of primes `p > M` (`25 ≤ M`) such that `p^4 + 11^4 + 3^4` has no prime divisor `7 ≤ q` up to its square root. -/
def H2 : Prop :=
  ∀ M : ℕ, 25 ≤ M →
    ∃ p : ℕ, M < p ∧ p.Prime ∧
      (∀ q : ℕ, q.Prime → 7 ≤ q → q ^ 2 ≤ p ^ 4 + 11 ^ 4 + 3 ^ 4 →
        ¬ q ∣ p ^ 4 + 11 ^ 4 + 3 ^ 4)

theorem main : H1 → H2 → OMA.R_oeis_a160024_R1.H2 := by
  intro h1 h2 M hM
  obtain ⟨p, hgt, hp, hsieve⟩ := h2 M hM
  exact ⟨p, hgt, hp, (h1 p hp (by omega)).2 hsieve⟩

end OMA.R_oeis_a160024_R1_H2_R1
