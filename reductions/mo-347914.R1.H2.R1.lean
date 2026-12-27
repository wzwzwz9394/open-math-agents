import OMAReductions.R_mo_347914_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_mo_347914_R1_H2_R1

def H1 : Prop :=
  ∀ (m : ℕ), m ≤ 300 → ∀ (hm : 0 < m), 3 ≤ m → ∀ (q : Fin m → ℕ), Function.Injective q → (∀ i, 2 ≤ q i) →
    ∃ A : Fin m → ℤ, (∀ i, A i ≠ 0) ∧
      {p : ℕ | p.Prime ∧ ∀ n : ℕ, ¬ (p : ℤ) ∣ ∑ i, A i * (q i : ℤ) ^ n}.Infinite

def H2 : Prop :=
  ∀ (m : ℕ), 300 < m → ∀ (hm : 0 < m), 3 ≤ m → ∀ (q : Fin m → ℕ), Function.Injective q → (∀ i, 2 ≤ q i) →
    ∃ A : Fin m → ℤ, (∀ i, A i ≠ 0) ∧
      {p : ℕ | p.Prime ∧ ∀ n : ℕ, ¬ (p : ℤ) ∣ ∑ i, A i * (q i : ℤ) ^ n}.Infinite

theorem main : H1 → H2 → OMA.R_mo_347914_R1.H2 := by
  intro h1 h2 m
  by_cases h : m ≤ 300
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_mo_347914_R1_H2_R1
