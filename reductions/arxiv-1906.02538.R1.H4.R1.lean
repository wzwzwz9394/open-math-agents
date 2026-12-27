import OMAReductions.R_arxiv_1906_02538_R1

/-!
Split H4 at p = 300.
-/

namespace OMA.R_arxiv_1906_02538_R1_H4_R1

open OMA.S_arxiv_1906_02538

def H1 : Prop :=
  ∀ p l a b c : ℕ, p ≤ 300 → (p, l, a, b, c) ∈ table → 5 < p → IsUniversal p l a b c

def H2 : Prop :=
  ∀ p l a b c : ℕ, 300 < p → (p, l, a, b, c) ∈ table → 5 < p → IsUniversal p l a b c

theorem main : H1 → H2 → OMA.R_arxiv_1906_02538_R1.H4 := by
  intro h1 h2 p l a b c
  by_cases h : p ≤ 300
  · exact h1 p l a b c h
  · exact h2 p l a b c (Nat.lt_of_not_ge h)

end OMA.R_arxiv_1906_02538_R1_H4_R1
