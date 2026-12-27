import OMAReductions.R_oeis_a335654_R1_H2_R2

/-!
Split H1 at m = 300.
-/

namespace OMA.R_oeis_a335654_R1_H2_R2_H1_R1

open OMA.S_oeis_a335654

def H1 : Prop :=
  ∀ m w z p q : ℕ, m ≤ 300 → 0 < m → 3 ∣ m → ¬ 9 ∣ m →
    w ∣ m → ¬ 3 ∣ w → (w % 8 = 5 ∨ w % 8 = 7) →
    p.Prime → 3 < p → p ∣ w → (p % 8 = 5 ∨ p % 8 = 7) →
    (∃ u v : ℕ, 0 < u ∧ u < v ∧ 2 ∣ u ∧ 2 ∣ v ∧ u ∣ m ∧ v ∣ m ∧ w ^ 2 = 3 ^ 2 + u ^ 2 + v ^ 2) →
    z ∣ m → (∀ r n : ℕ, 0 < n → z = r ^ n → r % 8 = 1 ∨ r % 8 = 3) →
    q.Prime → 3 < q → q ∣ z → q ≠ p →
    (∃ x y : ℕ, 0 < x ∧ x < y ∧ 2 ∣ x ∧ 2 ∣ y ∧ x ∣ m ∧ y ∣ m ∧ z ^ 2 = 1 ^ 2 + x ^ 2 + y ^ 2) →
    ∃ e ∈ quadElems m, ∃ f : ℕ, f ∣ m ∧ f < e ∧ f ∉ quadElems m

def H2 : Prop :=
  ∀ m w z p q : ℕ, 300 < m → 0 < m → 3 ∣ m → ¬ 9 ∣ m →
    w ∣ m → ¬ 3 ∣ w → (w % 8 = 5 ∨ w % 8 = 7) →
    p.Prime → 3 < p → p ∣ w → (p % 8 = 5 ∨ p % 8 = 7) →
    (∃ u v : ℕ, 0 < u ∧ u < v ∧ 2 ∣ u ∧ 2 ∣ v ∧ u ∣ m ∧ v ∣ m ∧ w ^ 2 = 3 ^ 2 + u ^ 2 + v ^ 2) →
    z ∣ m → (∀ r n : ℕ, 0 < n → z = r ^ n → r % 8 = 1 ∨ r % 8 = 3) →
    q.Prime → 3 < q → q ∣ z → q ≠ p →
    (∃ x y : ℕ, 0 < x ∧ x < y ∧ 2 ∣ x ∧ 2 ∣ y ∧ x ∣ m ∧ y ∣ m ∧ z ^ 2 = 1 ^ 2 + x ^ 2 + y ^ 2) →
    ∃ e ∈ quadElems m, ∃ f : ℕ, f ∣ m ∧ f < e ∧ f ∉ quadElems m

theorem main : H1 → H2 → OMA.R_oeis_a335654_R1_H2_R2.H1 := by
  intro h1 h2 m w z p q
  by_cases h : m ≤ 300
  · exact h1 m w z p q h
  · exact h2 m w z p q (Nat.lt_of_not_ge h)

end OMA.R_oeis_a335654_R1_H2_R2_H1_R1
