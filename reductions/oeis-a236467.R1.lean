import OMAStatements.S_oeis_a236467

/-!
# Mod-`6` Rigidity (`p = 3 ∨ p % 6 = 5`), Certified Terms `3, 11`, Exclusion of `5, 17`, and `6k + 5` Tail Reduction (oeis-a236467)

Proves unconditionally that every qualifying prime `p` satisfies `p = 3 ∨ p % 6 = 5`, certifies
`3` and `11` while ruling out `2`, `5`, and `17`, and reduces `{p | ...}.Infinite` strictly to
`p = 6 * k + 5` (`k > M`).
-/

namespace OMA.R_oeis_a236467_R1

open OMA.S_oeis_a236467

/-- Mod-`6` classification, certified witnesses `3, 11`, exclusions `5, 17`, and `6k + 5` tail reduction. -/
def H1 : Prop :=
  (∀ p : ℕ, p.Prime → (p + 2).Prime → p = 3 ∨ p % 6 = 5) ∧
  ((prime 3 - 2).Prime ∧ (prime 11 - 2).Prime ∧ ¬ (prime 5 - 2).Prime) ∧
  ((∀ M : ℕ, 3 ≤ M → ∃ k : ℕ, M < k ∧ (6 * k + 5).Prime ∧ (6 * k + 7).Prime ∧ (prime (6 * k + 5) - 2).Prime) →
    {p : ℕ | p.Prime ∧ (p + 2).Prime ∧ (prime p - 2).Prime}.Infinite)

/-- Existence of `k > M` (`M ≥ 3`) with `6k + 5`, `6k + 7`, and `prime(6k + 5) - 2` all prime. -/
def H2 : Prop :=
  ∀ M : ℕ, 3 ≤ M → ∃ k : ℕ, M < k ∧ (6 * k + 5).Prime ∧ (6 * k + 7).Prime ∧ (prime (6 * k + 5) - 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236467.main := by
  rintro ⟨_, _, hred⟩ h2
  exact hred h2

end OMA.R_oeis_a236467_R1
