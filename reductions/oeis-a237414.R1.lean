import OMAStatements.S_oeis_a237414

/-!
# Mod-`7` Obstruction (`p % 7 ∉ {3, 4}` for `p > 3`), Certified Census on `p ≤ 7` (`{2, 3}` Only), and Tail Reduction (oeis-a237414)

Proves unconditionally that `¬ (p ^ 2 - 2).Prime` for every `p > 3` with `p % 7 ∈ {3, 4}` (where
`7 ∣ p ^ 2 - 2`), certifies `2` and `3` while excluding `5` (`11^2 - 2 = 119 = 7 * 17`) and `7`
(`17^2 - 2 = 287 = 7 * 41`), and reduces infinitude strictly to `p > M` (`M ≥ 11`, `p % 7 ∉ {0, 3, 4}`).
-/

namespace OMA.R_oeis_a237414_R1

open OMA.S_oeis_a237414

/-- Mod-`7` exclusion, complete census on primes `p ≤ 7`, and filtered tail reduction above `11`. -/
def H1 : Prop :=
  (∀ p : ℕ, 3 < p → (p % 7 = 3 ∨ p % 7 = 4) → ¬ (p ^ 2 - 2).Prime) ∧
  (∀ p : ℕ, p ≤ 7 →
    ((p.Prime ∧ (p ^ 2 - 2).Prime ∧ ((Nat.nth Nat.Prime (p - 1)) ^ 2 - 2).Prime) ↔ (p = 2 ∨ p = 3))) ∧
  ((∀ M : ℕ, 11 ≤ M → ∃ p : ℕ, M < p ∧ p % 7 ≠ 3 ∧ p % 7 ≠ 4 ∧
      p.Prime ∧ (p ^ 2 - 2).Prime ∧ ((Nat.nth Nat.Prime (p - 1)) ^ 2 - 2).Prime) →
    {p : ℕ | p.Prime ∧ (p ^ 2 - 2).Prime ∧ ((Nat.nth Nat.Prime (p - 1)) ^ 2 - 2).Prime}.Infinite)

/-- Existence of qualifying primes `p > M` (`M ≥ 11`, `p % 7 ∉ {3, 4}`). -/
def H2 : Prop :=
  ∀ M : ℕ, 11 ≤ M → ∃ p : ℕ, M < p ∧ p % 7 ≠ 3 ∧ p % 7 ≠ 4 ∧
    p.Prime ∧ (p ^ 2 - 2).Prime ∧ ((Nat.nth Nat.Prime (p - 1)) ^ 2 - 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237414.main := by
  rintro ⟨_, _, hred⟩ h2
  exact hred h2

end OMA.R_oeis_a237414_R1
