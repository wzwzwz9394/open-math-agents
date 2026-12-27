import OMAReductions.R_oeis_a290015_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a290015_R1_H1_R1

def H1 : Prop :=
  ∀ p b c l : ℕ, p ≤ 300 → p.Prime → 2 ≤ b → 2 ≤ c → l.Prime → 5 ≤ l →
    p = ∑ i ∈ Finset.range 3, b ^ i → p = ∑ i ∈ Finset.range l, c ^ i → p = 31 ∨ p = 8191

def H2 : Prop :=
  ∀ p b c l : ℕ, 300 < p → p.Prime → 2 ≤ b → 2 ≤ c → l.Prime → 5 ≤ l →
    p = ∑ i ∈ Finset.range 3, b ^ i → p = ∑ i ∈ Finset.range l, c ^ i → p = 31 ∨ p = 8191

theorem main : H1 → H2 → OMA.R_oeis_a290015_R1.H1 := by
  intro h1 h2 p b c l
  by_cases h : p ≤ 300
  · exact h1 p b c l h
  · exact h2 p b c l (Nat.lt_of_not_ge h)

end OMA.R_oeis_a290015_R1_H1_R1
