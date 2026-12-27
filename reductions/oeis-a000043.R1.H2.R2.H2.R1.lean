import OMAReductions.R_oeis_a000043_R1_H2_R2

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a000043_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 300 → (¬ ∃ t : ℕ, p-1 = 2^t) →
    (p-1) ^ (2^p - 2) ≡ 1 [MOD 2^p - 1] → (2^p-1).Prime

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 300 < p → (¬ ∃ t : ℕ, p-1 = 2^t) →
    (p-1) ^ (2^p - 2) ≡ 1 [MOD 2^p - 1] → (2^p-1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a000043_R1_H2_R2.H2 := by
  intro h1 h2 p hg
  by_cases h : p ≤ 300
  · exact h1 p hg h
  · exact h2 p hg (Nat.lt_of_not_ge h)

end OMA.R_oeis_a000043_R1_H2_R2_H2_R1
