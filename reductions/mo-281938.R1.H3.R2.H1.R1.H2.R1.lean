import OMAReductions.R_mo_281938_R1_H3_R2_H1_R1

/-!
Split H2 at q = 300.
-/

namespace OMA.R_mo_281938_R1_H3_R2_H1_R1_H2_R1

open Set

def H1 : Prop :=
  ∀ q a b : ℕ, q ≤ 300 → q.Prime → 2 < q → 2 ≤ b → b < a →
    q^b < 2^a → 2^(2*a+1) < q^(2*b+1) → (19 < q ∨ 16 < a) →
    2^(((fun a : ℕ => 3*(((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^2+1) : ℕ → ℕ) b * ((fun a : ℕ => ((fun a : ℕ => 2*a+1) : ℕ → ℕ) a * ((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a) : ℕ → ℕ) a) < q^(((fun a : ℕ => (((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^3) : ℕ → ℕ) b * ((fun a : ℕ => 3*(((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a)+1) : ℕ → ℕ) a) →
    q^(((fun a : ℕ => 3*(((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^2+1) : ℕ → ℕ) a * ((fun a : ℕ => ((fun a : ℕ => 2*a+1) : ℕ → ℕ) a * ((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a) : ℕ → ℕ) b) < 2^(((fun a : ℕ => (((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^3) : ℕ → ℕ) a * ((fun a : ℕ => 3*(((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a)+1) : ℕ → ℕ) b) →
    ∃ u v : ℕ, 0 < v ∧
      ((2^u * a^v < (a+1)^v ∧ (b+1)^v < q^u * b^v) ∨
       ((a+1)^v < 2^u * a^v ∧ q^u * b^v < (b+1)^v))

def H2 : Prop :=
  ∀ q a b : ℕ, 300 < q → q.Prime → 2 < q → 2 ≤ b → b < a →
    q^b < 2^a → 2^(2*a+1) < q^(2*b+1) → (19 < q ∨ 16 < a) →
    2^(((fun a : ℕ => 3*(((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^2+1) : ℕ → ℕ) b * ((fun a : ℕ => ((fun a : ℕ => 2*a+1) : ℕ → ℕ) a * ((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a) : ℕ → ℕ) a) < q^(((fun a : ℕ => (((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^3) : ℕ → ℕ) b * ((fun a : ℕ => 3*(((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a)+1) : ℕ → ℕ) a) →
    q^(((fun a : ℕ => 3*(((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^2+1) : ℕ → ℕ) a * ((fun a : ℕ => ((fun a : ℕ => 2*a+1) : ℕ → ℕ) a * ((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a) : ℕ → ℕ) b) < 2^(((fun a : ℕ => (((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^3) : ℕ → ℕ) a * ((fun a : ℕ => 3*(((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a)+1) : ℕ → ℕ) b) →
    ∃ u v : ℕ, 0 < v ∧
      ((2^u * a^v < (a+1)^v ∧ (b+1)^v < q^u * b^v) ∨
       ((a+1)^v < 2^u * a^v ∧ q^u * b^v < (b+1)^v))

theorem main : H1 → H2 → OMA.R_mo_281938_R1_H3_R2_H1_R1.H2 := by
  intro h1 h2 q a b
  by_cases h : q ≤ 300
  · exact h1 q a b h
  · exact h2 q a b (Nat.lt_of_not_ge h)

end OMA.R_mo_281938_R1_H3_R2_H1_R1_H2_R1
