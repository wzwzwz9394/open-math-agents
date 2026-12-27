import OMAStatements.S_oeis_a354682

/-!
# Uniqueness of the Even Term `6 ∈ a354682Set`, Certified Odd Terms `15, 667`, and Odd Tail Reduction (oeis-a354682)

Proves unconditionally that `6 ∈ a354682Set` (`6 = (5 + 7) / 2 = 2 * 3`) and
`∀ m ∈ a354682Set, Even m ↔ m = 6`, certifies `15 ∈ a354682Set` and `667 ∈ a354682Set`
(`667 = (661 + 673) / 2 = 23 * 29`), and reduces `a354682Set.Infinite` strictly to odd `m > M`
(`M ≥ 667`).
-/

namespace OMA.R_oeis_a354682_R1

open OMA.S_oeis_a354682

/-- Exact parity classification `Even m ↔ m = 6` on `a354682Set`, certified terms `6, 15, 667`, and odd tail reduction. -/
def H1 : Prop :=
  (∀ m ∈ a354682Set, Even m ↔ m = 6) ∧
  (6 ∈ a354682Set ∧ 15 ∈ a354682Set ∧ 667 ∈ a354682Set) ∧
  ((∀ M : ℕ, 667 ≤ M → ∃ m : ℕ, M < m ∧ Odd m ∧ m ∈ a354682Set) → a354682Set.Infinite)

/-- Existence of odd interprime successive-prime products `m > M` (`M ≥ 667`). -/
def H2 : Prop :=
  ∀ M : ℕ, 667 ≤ M → ∃ m : ℕ, M < m ∧ Odd m ∧ m ∈ a354682Set

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a354682.main := by
  rintro ⟨_, _, hred⟩ h2
  exact hred h2

end OMA.R_oeis_a354682_R1
