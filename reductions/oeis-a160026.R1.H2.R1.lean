import OMAReductions.R_oeis_a160026_R1

namespace OMA.R_oeis_a160026_R1_H2_R1

/-- Fermat modulo-30 and modulo-13 sieve for `p^4 + 17^4 + 3^4` (`p > 5` prime): `(p^4 + 17^4 + 3^4) % 30 = 23` identically, while `p % 13 ∉ {1, 5, 8, 12}` excludes `13` as a divisor, reducing primality to primes `7 ≤ q` (`q ≠ 13`) up to `√(p^4 + 17^4 + 3^4)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p → p % 13 ∉ ({1, 5, 8, 12} : Finset ℕ) →
    (p ^ 4 + 17 ^ 4 + 3 ^ 4) % 30 = 23 ∧
    ((∀ q : ℕ, q.Prime → 7 ≤ q → q ≠ 13 → q ^ 2 ≤ p ^ 4 + 17 ^ 4 + 3 ^ 4 →
        ¬ q ∣ p ^ 4 + 17 ^ 4 + 3 ^ 4) →
      (p ^ 4 + 17 ^ 4 + 3 ^ 4).Prime)

/-- Existence of primes `p > M` (`25 ≤ M`) with `p % 13 ∉ {1, 5, 8, 12}` avoiding prime divisors `7 ≤ q ≤ √(p^4 + 17^4 + 3^4)` (`q ≠ 13`). -/
def H2 : Prop :=
  ∀ M : ℕ, 25 ≤ M →
    ∃ p : ℕ, M < p ∧ p.Prime ∧ p % 13 ∉ ({1, 5, 8, 12} : Finset ℕ) ∧
      (∀ q : ℕ, q.Prime → 7 ≤ q → q ≠ 13 → q ^ 2 ≤ p ^ 4 + 17 ^ 4 + 3 ^ 4 →
        ¬ q ∣ p ^ 4 + 17 ^ 4 + 3 ^ 4)

theorem main : H1 → H2 → OMA.R_oeis_a160026_R1.H2 := by
  intro h1 h2 M hM
  obtain ⟨p, hgt, hp, h13, hsieve⟩ := h2 M hM
  exact ⟨p, hgt, hp, (h1 p hp (by omega) h13).2 hsieve⟩

end OMA.R_oeis_a160026_R1_H2_R1
