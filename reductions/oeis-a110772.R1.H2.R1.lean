import OMAReductions.R_oeis_a110772_R1

namespace OMA.R_oeis_a110772_R1_H2_R1

open OMA.S_oeis_a110772

/-- Unconditionally evaluates the first three greedy concatenation steps `state 1 = some ([2, 3], 23)`, `state 2 = some ([2, 3, 9], 239)`, and `state 3 = some ([2, 3, 9, 11], 23911)`, discharging `m ∈ {3, 9, 11}`. -/
def H1 : Prop :=
  ∀ m : ℕ, m ∈ ({3, 9, 11} : Finset ℕ) → Odd m → ¬ 5 ∣ m →
    (∀ k, ∃ L c, state k = some (L, c) ∧ m ∉ L) →
    ∀ b : ℕ, ∃ k L c, b ≤ k ∧ state k = some (L, c) ∧ (concat c m).Prime

/-- Remaining open odd non-multiples of 5 outside `{3, 9, 11}`. -/
def H2 : Prop :=
  ∀ m : ℕ, m ∉ ({3, 9, 11} : Finset ℕ) → Odd m → ¬ 5 ∣ m →
    (∀ k, ∃ L c, state k = some (L, c) ∧ m ∉ L) →
    ∀ b : ℕ, ∃ k L c, b ≤ k ∧ state k = some (L, c) ∧ (concat c m).Prime

theorem main : H1 → H2 → OMA.R_oeis_a110772_R1.H2 := by
  intro h1 h2 m ho h5 hav
  by_cases hmem : m ∈ ({3, 9, 11} : Finset ℕ)
  · exact h1 m hmem ho h5 hav
  · exact h2 m hmem ho h5 hav

end OMA.R_oeis_a110772_R1_H2_R1
