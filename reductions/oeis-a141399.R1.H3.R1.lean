import OMAReductions.R_oeis_a141399_R1

/-!
Split H3 at r = 330.
-/

namespace OMA.R_oeis_a141399_R1_H3_R1

open OMA.S_oeis_a141399
open Pell

def H1 : Prop :=
  ∀ r : ℕ, 30 ≤ r → r ≤ 330 → ∀ D : ℕ, D ∣ 6*(S_oeis_a141399.primorial r)^2 →
    ∀ u : Solution₁ (D : ℤ), IsFundamental u → Odd u.x →
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ u.y → (p : ℤ) ∣ D) →
      u.x^2 < 4*(S_oeis_a141399.primorial r : ℤ)+1

def H2 : Prop :=
  ∀ r : ℕ, 330 < r → ∀ D : ℕ, D ∣ 6*(S_oeis_a141399.primorial r)^2 →
    ∀ u : Solution₁ (D : ℤ), IsFundamental u → Odd u.x →
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ u.y → (p : ℤ) ∣ D) →
      u.x^2 < 4*(S_oeis_a141399.primorial r : ℤ)+1

theorem main : H1 → H2 → OMA.R_oeis_a141399_R1.H3 := by
  intro h1 h2 r hn
  by_cases h : r ≤ 330
  · exact h1 r hn h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a141399_R1_H3_R1
