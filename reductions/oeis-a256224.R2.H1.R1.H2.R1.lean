import OMAReductions.R_oeis_a256224_R2_H1_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a256224_R2_H1_R1_H2_R1

open OMA.S_oeis_a256224
open Filter OMA.S_oeis_a256224

def H1 : Prop :=
  ∀ p x y z : ℕ, p ≤ 300 → p.Prime → x.Prime → y.Prime → z.Prime → p < x → x < y → y < z →
    (∀ m : ℕ, 0 < m → m.primeFactors = {p,y,z} → ∃ n : ℕ, 1 ≤ n ∧ a n = m) →
    ∀ n : ℕ, 1 ≤ n → (a n).primeFactors = {p,x,y} →
      ∃ j : ℕ, n < j ∧ (a j).primeFactors = {p,x,y}

def H2 : Prop :=
  ∀ p x y z : ℕ, 300 < p → p.Prime → x.Prime → y.Prime → z.Prime → p < x → x < y → y < z →
    (∀ m : ℕ, 0 < m → m.primeFactors = {p,y,z} → ∃ n : ℕ, 1 ≤ n ∧ a n = m) →
    ∀ n : ℕ, 1 ≤ n → (a n).primeFactors = {p,x,y} →
      ∃ j : ℕ, n < j ∧ (a j).primeFactors = {p,x,y}

theorem main : H1 → H2 → OMA.R_oeis_a256224_R2_H1_R1.H2 := by
  intro h1 h2 p x y z
  by_cases h : p ≤ 300
  · exact h1 p x y z h
  · exact h2 p x y z (Nat.lt_of_not_ge h)

end OMA.R_oeis_a256224_R2_H1_R1_H2_R1
