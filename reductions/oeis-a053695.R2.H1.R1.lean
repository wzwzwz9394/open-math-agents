import OMAReductions.R_oeis_a053695_R2

/-!
Split H1 at m = 321.
-/

namespace OMA.R_oeis_a053695_R2_H1_R1

open OMA.S_oeis_a053695

def H1 : Prop :=
  ∀ m : ℕ, 21 ≤ m → m ≤ 321 → ∀ x : ℕ, 2 ^ (m + 3) ≤ x → x < 2 ^ (m + 4) →
    ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 2 * ((m ^ 2 + 2) / 3)

def H2 : Prop :=
  ∀ m : ℕ, 321 < m → ∀ x : ℕ, 2 ^ (m + 3) ≤ x → x < 2 ^ (m + 4) →
    ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 2 * ((m ^ 2 + 2) / 3)

theorem main : H1 → H2 → OMA.R_oeis_a053695_R2.H1 := by
  intro h1 h2 m hn
  by_cases h : m ≤ 321
  · exact h1 m hn h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a053695_R2_H1_R1
