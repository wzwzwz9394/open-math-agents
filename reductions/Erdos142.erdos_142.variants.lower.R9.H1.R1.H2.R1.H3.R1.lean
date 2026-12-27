import OMAReductions.R_Erdos142_erdos_142_variants_lower_R9_H1_R1_H2_R1

/-!
Split H3 at k = 305.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R1_H2_R1_H3_R1

open Erdos142 Filter Real Finset
open scoped Topology

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 305 → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ p : ℕ in Filter.atTop,
    p.Prime → ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A)

def H2 : Prop :=
  ∀ k : ℕ, 305 < k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ p : ℕ in Filter.atTop,
    p.Prime → ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R1_H2_R1.H3 := by
  intro h1 h2 k hn
  by_cases h : k ≤ 305
  · exact h1 k hn h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R1_H2_R1_H3_R1
