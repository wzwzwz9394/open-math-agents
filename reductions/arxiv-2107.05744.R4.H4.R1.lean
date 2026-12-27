import OMAReductions.R_arxiv_2107_05744_R4

/-!
Split H4 at p = 300.
-/

namespace OMA.R_arxiv_2107_05744_R4_H4_R1

open Finset OMA.S_arxiv_2107_05744

def H1 : Prop :=
  ∀ (p : ℕ), p ≤ 300 → ∀ [Fact p.Prime] (S : Finset (GroupPoints p)), S.card = p → IsSidon S →
    (p ≤ 100000 ∨ ∃ i j : ℕ, i+j ≤ p/8+10 ∧ ∑ z ∈ S, z.1^i * z.2^j ≠ 0) →
    ∃ H : AddSubgroup (GroupPoints p), (H : Set (GroupPoints p)) = missingDifferences S

def H2 : Prop :=
  ∀ (p : ℕ), 300 < p → ∀ [Fact p.Prime] (S : Finset (GroupPoints p)), S.card = p → IsSidon S →
    (p ≤ 100000 ∨ ∃ i j : ℕ, i+j ≤ p/8+10 ∧ ∑ z ∈ S, z.1^i * z.2^j ≠ 0) →
    ∃ H : AddSubgroup (GroupPoints p), (H : Set (GroupPoints p)) = missingDifferences S

theorem main : H1 → H2 → OMA.R_arxiv_2107_05744_R4.H4 := by
  intro h1 h2 p
  by_cases h : p ≤ 300
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2107_05744_R4_H4_R1
