import OMAReductions.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy


namespace OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 196608 < n → n ≤ 262144 → ∃ p : ℕ, p.Prime ∧ p.sqrt = n

def H2 : Prop :=
  ∀ n : ℕ, 262144 < n → n ≤ 327680 → ∃ p : ℕ, p.Prime ∧ p.sqrt = n

def H3 : Prop :=
  ∀ n : ℕ, 327680 < n → n ≤ 393216 → ∃ p : ℕ, p.Prime ∧ p.sqrt = n

def H4 : Prop :=
  ∀ n : ℕ, 393216 < n →
    2 ≤ ((Finset.Ioo ((n + 1) ^ 2) ((n + 2) ^ 2)).filter Nat.Prime).card →
    ∃ p : ℕ, p.Prime ∧ p.sqrt = n

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n hn hnext
  by_cases hfirst : n ≤ 262144
  · exact h1 n hn hfirst
  by_cases hsecond : n ≤ 327680
  · exact h2 n (by omega) hsecond
  by_cases hthird : n ≤ 393216
  · exact h3 n (by omega) hthird
  exact h4 n (by omega) hnext

end OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
