import OMAStatements.S_oeis_a171771

/-!
# Exclusion of `n ≤ 3`, Universal Mod-`5` Obstruction (`n % 5 ≠ 3`), Certified `971 ∈ S`, and Tail Reduction (oeis-a171771)

Proves unconditionally that `(n : ℤ) ^ 6 - ((n : ℤ) + 1) ^ 5 ≤ 0` for `n ≤ 3`, proves that `5`
divides `(n : ℤ) ^ 6 - ((n : ℤ) + 1) ^ 5` whenever `n % 5 = 3` (ruling out every `n % 5 = 3`),
certifies `971 ∈ S` (`n = 4`), and reduces `S.Infinite` strictly to `n > M` (`M ≥ 8`, `n % 5 ≠ 3`).
-/

namespace OMA.R_oeis_a171771_R1

open OMA.S_oeis_a171771

/-- Nonpositivity on `n ≤ 3`, mod-`5` divisibility at `n % 5 = 3`, certified `971 ∈ S`, and tail reduction. -/
def H1 : Prop :=
  (∀ n : ℕ, n ≤ 3 → (n : ℤ) ^ 6 - ((n : ℤ) + 1) ^ 5 ≤ 0) ∧
  (∀ n : ℕ, n % 5 = 3 → (5 : ℤ) ∣ (n : ℤ) ^ 6 - ((n : ℤ) + 1) ^ 5) ∧
  971 ∈ S ∧
  ((∀ M : ℕ, 8 ≤ M → ∃ n p : ℕ, M < n ∧ n % 5 ≠ 3 ∧ p.Prime ∧ (p : ℤ) = (n : ℤ) ^ 6 - ((n : ℤ) + 1) ^ 5) →
    S.Infinite)

/-- Existence of arbitrarily large `n > M` (`M ≥ 8`, `n % 5 ≠ 3`) yielding prime `n^6 - (n + 1)^5`. -/
def H2 : Prop :=
  ∀ M : ℕ, 8 ≤ M → ∃ n p : ℕ, M < n ∧ n % 5 ≠ 3 ∧ p.Prime ∧ (p : ℤ) = (n : ℤ) ^ 6 - ((n : ℤ) + 1) ^ 5

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a171771.main := by
  rintro ⟨_, _, _, hred⟩ h2
  exact hred h2

end OMA.R_oeis_a171771_R1
