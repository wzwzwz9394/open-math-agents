import OMAReductions.R_arxiv_2006_11634_R1_H1_R1

/-!
Split H2 at x = 0.
-/

namespace OMA.R_arxiv_2006_11634_R1_H1_R1_H2_R1

open OMA.S_arxiv_2006_11634

def H1 : Prop :=
  ∀ x : ℝ, x ≤ 0 → 52 ≤ x → 1/2 ≤ Int.fract x → 1/2 ≤ Int.fract (step x) →
    (∀ t : ℕ, t ≤ 12 → x-1 < step^[t] x) →
    ∃ k : ℕ, 0 < k ∧
      (∑ i ∈ Finset.range (8*k), if 1/2 ≤ Int.fract (step^[i] x) then 1 else 0) ≤ 5*k

def H2 : Prop :=
  ∀ x : ℝ, 0 < x → 52 ≤ x → 1/2 ≤ Int.fract x → 1/2 ≤ Int.fract (step x) →
    (∀ t : ℕ, t ≤ 12 → x-1 < step^[t] x) →
    ∃ k : ℕ, 0 < k ∧
      (∑ i ∈ Finset.range (8*k), if 1/2 ≤ Int.fract (step^[i] x) then 1 else 0) ≤ 5*k

theorem main : H1 → H2 → OMA.R_arxiv_2006_11634_R1_H1_R1.H2 := by
  intro h1 h2 x
  rcases le_or_gt x 0 with hle | hgt
  · exact h1 x hle
  · exact h2 x hgt

end OMA.R_arxiv_2006_11634_R1_H1_R1_H2_R1
