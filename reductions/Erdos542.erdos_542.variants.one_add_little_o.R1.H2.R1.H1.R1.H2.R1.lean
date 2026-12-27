import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H1_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 300 → 11 ≤ p → ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
    ∀ (n : ℕ) (A : Finset ℕ), Erdos542.IsLcmFree n A → p ∈ A →
      ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + o n

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 300 < p → 11 ≤ p → ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
    ∀ (n : ℕ) (A : Finset ℕ), Erdos542.IsLcmFree n A → p ∈ A →
      ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + o n

theorem main : H1 → H2 → OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 p hg
  by_cases h : p ≤ 300
  · exact h1 p hg h
  · exact h2 p hg (Nat.lt_of_not_ge h)

end OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H1_R1_H2_R1
