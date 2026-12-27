import OMAReductions.R_oeis_a347770_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a347770_R1_H2_R1

def H1 : Prop :=
  ∀ n k j : ℕ, n ≤ 300 → 1 ≤ k → OMA.S_oeis_a347770.s^[k] n = n →
    OMA.S_oeis_a347770.s (OMA.S_oeis_a347770.s n) ≠ n → Odd n → IsSquare n →
    Even (OMA.S_oeis_a347770.s^[j] n) →
    ¬ (IsSquare (OMA.S_oeis_a347770.s^[j] n) ∨ ∃ q : ℕ, OMA.S_oeis_a347770.s^[j] n = 2 * q ^ 2)

def H2 : Prop :=
  ∀ n k j : ℕ, 300 < n → 1 ≤ k → OMA.S_oeis_a347770.s^[k] n = n →
    OMA.S_oeis_a347770.s (OMA.S_oeis_a347770.s n) ≠ n → Odd n → IsSquare n →
    Even (OMA.S_oeis_a347770.s^[j] n) →
    ¬ (IsSquare (OMA.S_oeis_a347770.s^[j] n) ∨ ∃ q : ℕ, OMA.S_oeis_a347770.s^[j] n = 2 * q ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a347770_R1.H2 := by
  intro h1 h2 n k j
  by_cases h : n ≤ 300
  · exact h1 n k j h
  · exact h2 n k j (Nat.lt_of_not_ge h)

end OMA.R_oeis_a347770_R1_H2_R1
