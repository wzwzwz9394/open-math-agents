import OMAReductions.R_Arxiv_2607_08366_min_modulus_R1_H1_R2

namespace OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2_H2_R1

open Finset Arxiv.«2607.08366»

def H1 : Prop :=
  ∀ n N : ℕ, 11 ≤ n → N % 2 = 1 → ∀ A : Finset (ZMod N), #A = n →
    (0 ∈ A ∧ ∃ x ∈ A, x ≠ 0 ∧ -x ∈ A) → IsValidMod A → 2 ^ n ≤ N + 1

def H2 : Prop :=
  ∀ n N : ℕ, 11 ≤ n → N % 2 = 1 → ∀ A : Finset (ZMod N), #A = n →
    ¬ (0 ∈ A ∧ ∃ x ∈ A, x ≠ 0 ∧ -x ∈ A) → IsValidMod A → 2 ^ n ≤ N + 1

theorem main :
    H1 → H2 → OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2.H2 := by
  intro h1 h2 n N hn hN A hA hval
  by_cases hopp : 0 ∈ A ∧ ∃ x ∈ A, x ≠ 0 ∧ -x ∈ A
  · exact h1 n N hn hN A hA hopp hval
  · exact h2 n N hn hN A hA hopp hval

end OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2_H2_R1
