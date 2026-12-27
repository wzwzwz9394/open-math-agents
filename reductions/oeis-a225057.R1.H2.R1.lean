import OMAReductions.R_oeis_a225057_R1

/-!
# Reduction of oeis-a225057.R1.H2 via the modulo-35 wheel and `{2, 3, 5, 7}` trial-division sieve

For `n ≥ 1`, `6 ^ n ≡ 0 (mod 6)`, `6 ^ n ≡ 1 (mod 5)`, and `6 ^ n ≡ ±1 (mod 7)`. Whenever a prime
`p` avoids `p % 5 ∈ {1, 4}` and `p % 7 ∈ {1, 6}` (which holds for `p = 2, 3, 5, 7` and every valid
prime witness `p > 7`), neither `p * 6 ^ n - 1` nor `p * 6 ^ n + 1` is divisible by any prime
`q ≤ 7`, so primality reduces to testing prime divisors `q ≥ 11` up to `√(p * 6 ^ n + 1)`.
-/

namespace OMA.R_oeis_a225057_R1_H2_R1

/-- Primality criterion for `p * 6 ^ n ± 1` after unconditionally sieving out `{2, 3, 5, 7}`. -/
def H1 : Prop :=
  ∀ n p : ℕ, 1 ≤ n → 2 ≤ p →
    p % 5 ≠ 1 → p % 5 ≠ 4 → p % 7 ≠ 1 → p % 7 ≠ 6 →
    (∀ q : ℕ, q.Prime → 11 ≤ q → q ^ 2 ≤ p * 6 ^ n + 1 →
      ¬ (q ∣ p * 6 ^ n - 1) ∧ ¬ (q ∣ p * 6 ^ n + 1)) →
    Nat.Prime (p * 6 ^ n - 1) ∧ Nat.Prime (p * 6 ^ n + 1)

/-- Existence of a modulo-35 admissible prime `p` free of prime divisors `q ≥ 11` on `p * 6^n ± 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 50 < n → ∃ p : ℕ, Nat.Prime p ∧
    p % 5 ≠ 1 ∧ p % 5 ≠ 4 ∧ p % 7 ≠ 1 ∧ p % 7 ≠ 6 ∧
    ∀ q : ℕ, q.Prime → 11 ≤ q → q ^ 2 ≤ p * 6 ^ n + 1 →
      ¬ (q ∣ p * 6 ^ n - 1) ∧ ¬ (q ∣ p * 6 ^ n + 1)

theorem main : H1 → H2 → OMA.R_oeis_a225057_R1.H2 := by
  intro hsieve hsearch n hn
  obtain ⟨p, hp, h5a, h5b, h7a, h7b, hrough⟩ := hsearch n hn
  exact ⟨p, hp, hsieve n p (by omega) hp.two_le h5a h5b h7a h7b hrough⟩

end OMA.R_oeis_a225057_R1_H2_R1
