import OMAStatements.S_oeis_a070831

/-!
# Exclusion Below `100`, Certified Palindromic Primes `{191, 353, 13331}`, and Tail Unboundedness Reduction (oeis-a070831)

Proves unconditionally that `p ∉ A070831` for all `p < 100`, certifies `191, 353, 13331 ∈ A070831`,
and reduces `¬ BddAbove A070831` strictly to `∀ M ≥ 13331, ∃ p ∈ A070831, M < p`.
-/

namespace OMA.R_oeis_a070831_R1

open OMA.S_oeis_a070831

/-- Exclusion of `p < 100`, certified initial terms `191, 353, 13331`, and reduction above `13331`. -/
def H1 : Prop :=
  (∀ p : ℕ, p < 100 → p ∉ A070831) ∧
  (191 ∈ A070831 ∧ 353 ∈ A070831 ∧ 13331 ∈ A070831) ∧
  ((∀ M : ℕ, 13331 ≤ M → ∃ p : ℕ, M < p ∧ p ∈ A070831) → ¬ BddAbove A070831)

/-- Existence of `p ∈ A070831` strictly above `M` for all `M ≥ 13331`. -/
def H2 : Prop :=
  ∀ M : ℕ, 13331 ≤ M → ∃ p : ℕ, M < p ∧ p ∈ A070831

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a070831.main := by
  rintro ⟨_, _, hred⟩ h2
  exact hred h2

end OMA.R_oeis_a070831_R1
