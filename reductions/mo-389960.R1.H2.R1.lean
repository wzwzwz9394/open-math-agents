import OMAReductions.R_mo_389960_R1

/-
# Reduction of `mo-389960.R1.H2` by Fermat two-square and cubic-pair families

Splits `mo-389960.R1.H2` into:
- `H1`: three explicit infinite families resolved via Fermat's sum-of-two-squares theorem
  and symmetric cubic-pair identities:
  (1) even-center Fermat family `n = 10 * m^3 + 3 * m * k` (`1 ≤ m`, `k ≤ 2 * m^2`,
      even valuation of `k` at every prime `p ≡ 3 (mod 4)`),
  (2) odd-center Fermat family `n = (5 * s^3 + 3 * s * k) / 4` (`3 ≤ s`, `Odd s`,
      `k % 4 = 1`, `k ≤ s^2`, even valuation of `k` at every prime `p ≡ 3 (mod 4)`),
  (3) shifted cubic-quadratic families `n = m^3 + 3 * m * u^2 + r` (`1 ≤ m`, `u ≤ m`,
      `r ∈ {0, 1, 2, 4, 5}`).
- `H2`: all remaining `n > 180` outside these three infinite families.
-/

namespace OMA.R_mo_389960_R1_H2_R1

open OMA.R_mo_389960_R1

/-- Infinite arithmetic families covered by Fermat two-square decompositions and cubic pairs. -/
def H1 : Prop :=
  ∀ n : ℕ, 180 < n →
    ((∃ m k : ℕ, 1 ≤ m ∧ k ≤ 2 * m ^ 2 ∧
        (∀ p : ℕ, p.Prime → p % 4 = 3 → Even (k.factorization p)) ∧
        n = 10 * m ^ 3 + 3 * m * k) ∨
     (∃ s k : ℕ, 3 ≤ s ∧ Odd s ∧ k % 4 = 1 ∧ k ≤ s ^ 2 ∧
        (∀ p : ℕ, p.Prime → p % 4 = 3 → Even (k.factorization p)) ∧
        n = (5 * s ^ 3 + 3 * s * k) / 4) ∨
     (∃ m u : ℕ, 1 ≤ m ∧ u ≤ m ∧
        (n = m ^ 3 + 3 * m * u ^ 2 ∨
         n = m ^ 3 + 3 * m * u ^ 2 + 1 ∨
         n = m ^ 3 + 3 * m * u ^ 2 + 2 ∨
         n = m ^ 3 + 3 * m * u ^ 2 + 4 ∨
         n = m ^ 3 + 3 * m * u ^ 2 + 5))) →
    ∃ a b c d : ℕ, max b 1 ≤ a ∧ max d 1 ≤ c ∧
      n = (3 * (a ^ 3 + b ^ 3) + (c ^ 3 + d ^ 3)) / 6

/-- Remaining `n > 180` outside the Fermat two-square and shifted cubic-quadratic families. -/
def H2 : Prop :=
  ∀ n : ℕ, 180 < n →
    ¬ ((∃ m k : ℕ, 1 ≤ m ∧ k ≤ 2 * m ^ 2 ∧
          (∀ p : ℕ, p.Prime → p % 4 = 3 → Even (k.factorization p)) ∧
          n = 10 * m ^ 3 + 3 * m * k) ∨
       (∃ s k : ℕ, 3 ≤ s ∧ Odd s ∧ k % 4 = 1 ∧ k ≤ s ^ 2 ∧
          (∀ p : ℕ, p.Prime → p % 4 = 3 → Even (k.factorization p)) ∧
          n = (5 * s ^ 3 + 3 * s * k) / 4) ∨
       (∃ m u : ℕ, 1 ≤ m ∧ u ≤ m ∧
          (n = m ^ 3 + 3 * m * u ^ 2 ∨
           n = m ^ 3 + 3 * m * u ^ 2 + 1 ∨
           n = m ^ 3 + 3 * m * u ^ 2 + 2 ∨
           n = m ^ 3 + 3 * m * u ^ 2 + 4 ∨
           n = m ^ 3 + 3 * m * u ^ 2 + 5))) →
    ∃ a b c d : ℕ, max b 1 ≤ a ∧ max d 1 ≤ c ∧
      n = (3 * (a ^ 3 + b ^ 3) + (c ^ 3 + d ^ 3)) / 6

theorem main : H1 → H2 → OMA.R_mo_389960_R1.H2 := by
  intro h1 h2 n hn
  by_cases hc :
      (∃ m k : ℕ, 1 ≤ m ∧ k ≤ 2 * m ^ 2 ∧
        (∀ p : ℕ, p.Prime → p % 4 = 3 → Even (k.factorization p)) ∧
        n = 10 * m ^ 3 + 3 * m * k) ∨
      (∃ s k : ℕ, 3 ≤ s ∧ Odd s ∧ k % 4 = 1 ∧ k ≤ s ^ 2 ∧
        (∀ p : ℕ, p.Prime → p % 4 = 3 → Even (k.factorization p)) ∧
        n = (5 * s ^ 3 + 3 * s * k) / 4) ∨
      (∃ m u : ℕ, 1 ≤ m ∧ u ≤ m ∧
        (n = m ^ 3 + 3 * m * u ^ 2 ∨
         n = m ^ 3 + 3 * m * u ^ 2 + 1 ∨
         n = m ^ 3 + 3 * m * u ^ 2 + 2 ∨
         n = m ^ 3 + 3 * m * u ^ 2 + 4 ∨
         n = m ^ 3 + 3 * m * u ^ 2 + 5))
  · exact h1 n hn hc
  · exact h2 n hn hc

end OMA.R_mo_389960_R1_H2_R1
