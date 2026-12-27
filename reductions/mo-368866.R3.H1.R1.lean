import OMAReductions.R_mo_368866_R3

/-!
Split H1 at z = 300.
-/

namespace OMA.R_mo_368866_R3_H1_R1

def H1 : Prop :=
  ∀ z p x b : ℕ, z ≤ 300 → 21 < z → p.Prime → z < p → 0 < b →
    x ^ 2 + (p * b) ^ 3 ≠ z.factorial

def H2 : Prop :=
  ∀ z p x b : ℕ, 300 < z → 21 < z → p.Prime → z < p → 0 < b →
    x ^ 2 + (p * b) ^ 3 ≠ z.factorial

theorem main : H1 → H2 → OMA.R_mo_368866_R3.H1 := by
  intro h1 h2 z p x b
  by_cases h : z ≤ 300
  · exact h1 z p x b h
  · exact h2 z p x b (Nat.lt_of_not_ge h)

end OMA.R_mo_368866_R3_H1_R1
