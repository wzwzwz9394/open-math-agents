import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R3_H2_R1

/-!
Split H1 at L = 306.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R3_H2_R1_H1_R1

def H1 : Prop :=
  ∀ L : ℕ, 6 ≤ L → L ≤ 306 → ∃ D : ℕ, 0 < D ∧ ∀ Y : ℕ, ∃ X ≥ Y,
    X < D * ((Finset.range X).filter fun a =>
      L < (2 * L).factorial * a ∧
      ∀ i ∈ Finset.Icc 1 L, ∀ p ∈ (((2 * L).factorial * a - i).primeFactors),
        2 * L < p → p ∣ ((2 * L).factorial * a - i).centralBinom).card

def H2 : Prop :=
  ∀ L : ℕ, 306 < L → ∃ D : ℕ, 0 < D ∧ ∀ Y : ℕ, ∃ X ≥ Y,
    X < D * ((Finset.range X).filter fun a =>
      L < (2 * L).factorial * a ∧
      ∀ i ∈ Finset.Icc 1 L, ∀ p ∈ (((2 * L).factorial * a - i).primeFactors),
        2 * L < p → p ∣ ((2 * L).factorial * a - i).centralBinom).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R3_H2_R1.H1 := by
  intro h1 h2 L hn
  by_cases h : L ≤ 306
  · exact h1 L hn h
  · exact h2 L (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R3_H2_R1_H1_R1
