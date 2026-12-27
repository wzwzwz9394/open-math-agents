import OMAReductions.R_mse_3587363_R1_H2_R1_H1_R2

/-!
Split H2 at p = 300.
-/

namespace OMA.R_mse_3587363_R1_H2_R1_H1_R2_H2_R1

def H1 : Prop :=
  ∀ p j a q : ℕ, p ≤ 300 → p.Prime → 257 ≤ p → 0 < j → j < p →
    (j.factorial : ZMod p) = 1 → q.Prime → 5 ≤ q →
    p ^ q ∣ (p+j).factorial + p → q ∣ ((p+j).factorial + p).factorization p →
    (p+j).factorial + p ≠ a ^ q

def H2 : Prop :=
  ∀ p j a q : ℕ, 300 < p → p.Prime → 257 ≤ p → 0 < j → j < p →
    (j.factorial : ZMod p) = 1 → q.Prime → 5 ≤ q →
    p ^ q ∣ (p+j).factorial + p → q ∣ ((p+j).factorial + p).factorization p →
    (p+j).factorial + p ≠ a ^ q

theorem main : H1 → H2 → OMA.R_mse_3587363_R1_H2_R1_H1_R2.H2 := by
  intro h1 h2 p j a q
  by_cases h : p ≤ 300
  · exact h1 p j a q h
  · exact h2 p j a q (Nat.lt_of_not_ge h)

end OMA.R_mse_3587363_R1_H2_R1_H1_R2_H2_R1
