import OMAReductions.R_oeis_a075127_R1_H2_R1

/-!
Split H4 at p = 300.
-/

namespace OMA.R_oeis_a075127_R1_H2_R1_H4_R1

open QuadraticAlgebra
open QuadraticAlgebra
open QuadraticAlgebra
open QuadraticAlgebra
open Finset

def H1 : Prop :=
  ∀ p q m a b : ℕ, p ≤ 300 → p.Prime → Odd p → q.Prime → Odd q → p ≠ q → 5 ≤ p →
    1 ≤ a → 2 ≤ b → Nat.Coprime p b → Nat.Coprime a b →
    (∀ l : ℕ, l.Prime → l ∣ b → p ∣ l-1) →
    m = 2*(p^(q-1)*a^q)+1 → (∑ i ∈ range p, m^i) ≠ p*b^q

def H2 : Prop :=
  ∀ p q m a b : ℕ, 300 < p → p.Prime → Odd p → q.Prime → Odd q → p ≠ q → 5 ≤ p →
    1 ≤ a → 2 ≤ b → Nat.Coprime p b → Nat.Coprime a b →
    (∀ l : ℕ, l.Prime → l ∣ b → p ∣ l-1) →
    m = 2*(p^(q-1)*a^q)+1 → (∑ i ∈ range p, m^i) ≠ p*b^q

theorem main : H1 → H2 → OMA.R_oeis_a075127_R1_H2_R1.H4 := by
  intro h1 h2 p q m a b
  by_cases h : p ≤ 300
  · exact h1 p q m a b h
  · exact h2 p q m a b (Nat.lt_of_not_ge h)

end OMA.R_oeis_a075127_R1_H2_R1_H4_R1
