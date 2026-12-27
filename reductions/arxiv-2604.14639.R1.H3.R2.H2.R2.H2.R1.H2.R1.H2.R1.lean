import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1

/-!
Split H2 at l = 300.
-/

namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H2_R1

open Finset OMA.S_arxiv_2604_14639

def H1 : Prop :=
  ∀ l m r s : ℕ, l ≤ 300 → 0 < l → l < 6*((m+3)/3) → 5 ≤ m →
    (m+3)/3 ≤ r+1 → r ≤ (m+3)/3+1 → (m+3)/3 ≤ s+1 → s ≤ (m+3)/3+1 → r < s →
    x m l 1 r = x m l 1 s →
    ∃ t : ℕ, (m+3)/3 ≤ t+1 ∧ t ≤ (m+3)/3+1 ∧ x m l 1 r < x m l 1 t

def H2 : Prop :=
  ∀ l m r s : ℕ, 300 < l → 0 < l → l < 6*((m+3)/3) → 5 ≤ m →
    (m+3)/3 ≤ r+1 → r ≤ (m+3)/3+1 → (m+3)/3 ≤ s+1 → s ≤ (m+3)/3+1 → r < s →
    x m l 1 r = x m l 1 s →
    ∃ t : ℕ, (m+3)/3 ≤ t+1 ∧ t ≤ (m+3)/3+1 ∧ x m l 1 r < x m l 1 t

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 l m r s
  by_cases h : l ≤ 300
  · exact h1 l m r s h
  · exact h2 l m r s (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H2_R1
