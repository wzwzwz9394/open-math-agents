import OMAReductions.R_oeis_a263171_R1

/-!
# Reduction of oeis-a263171.R1.H2 by eliminating `Nat.nth` in favor of gap-free prime quadruples

Four primes `(p, p + 2*m, p + 2*m + 2*n, p + 4*m + 2*n)` with `5 ≤ p` and `1 ≤ m` whose open gaps
contain no primes correspond via `i = Nat.count Nat.Prime p ≥ 2` to four consecutive odd primes
`Nat.nth Nat.Prime i, ..., Nat.nth Nat.Prime (i + 3)` with gaps `(2*m, 2*n, 2*m)`.
-/

namespace OMA.R_oeis_a263171_R1_H2_R1

/-- Gap-free prime quadruple `(p, p + 2*m, p + 2*m + 2*n, p + 4*m + 2*n)` implies the `Nat.nth` identity. -/
def H1 : Prop :=
  ∀ n p m : ℕ, 1 ≤ n → 5 ≤ p → 1 ≤ m →
    p.Prime → (p + 2 * m).Prime → (p + 2 * m + 2 * n).Prime → (p + 4 * m + 2 * n).Prime →
    (∀ k : ℕ, p < k → k < p + 2 * m → ¬ k.Prime) →
    (∀ k : ℕ, p + 2 * m < k → k < p + 2 * m + 2 * n → ¬ k.Prime) →
    (∀ k : ℕ, p + 2 * m + 2 * n < k → k < p + 4 * m + 2 * n → ¬ k.Prime) →
    ∃ i : ℕ, 1 ≤ i ∧
      Nat.nth Nat.Prime (i + 2) - Nat.nth Nat.Prime (i + 1) = 2 * n ∧
      Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i =
        Nat.nth Nat.Prime (i + 3) - Nat.nth Nat.Prime (i + 2)

/-- Existence of a gap-free prime quadruple `(p, p + 2*m, p + 2*m + 2*n, p + 4*m + 2*n)` for every `n > 35`. -/
def H2 : Prop :=
  ∀ n : ℕ, 35 < n → ∃ p m : ℕ, 5 ≤ p ∧ 1 ≤ m ∧
    p.Prime ∧ (p + 2 * m).Prime ∧ (p + 2 * m + 2 * n).Prime ∧ (p + 4 * m + 2 * n).Prime ∧
    (∀ k : ℕ, p < k → k < p + 2 * m → ¬ k.Prime) ∧
    (∀ k : ℕ, p + 2 * m < k → k < p + 2 * m + 2 * n → ¬ k.Prime) ∧
    (∀ k : ℕ, p + 2 * m + 2 * n < k → k < p + 4 * m + 2 * n → ¬ k.Prime)

theorem main : H1 → H2 → OMA.R_oeis_a263171_R1.H2 := by
  intro hbridge hquad n hn
  obtain ⟨p, m, hp5, hm1, hp0, hp1, hp2, hp3, hg1, hg2, hg3⟩ := hquad n hn
  exact hbridge n p m (by omega) hp5 hm1 hp0 hp1 hp2 hp3 hg1 hg2 hg3

end OMA.R_oeis_a263171_R1_H2_R1
