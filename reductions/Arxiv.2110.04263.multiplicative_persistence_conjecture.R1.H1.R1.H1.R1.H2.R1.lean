import OMAReductions.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H1_R1_H1_R1

namespace OMA.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H1_R1_H1_R1_H2_R1

open Arxiv.«2110.04263»

def H1 : Prop :=
  ∀ b c : ℕ, b + c ≤ 11 →
    let n := 3^b * 7^c
    let r := (3^((b + 420 * (c / 4)) % 500) * 7^(c % 4)) % 10000
    let ds := [r % 10, r / 10 % 10, r / 100 % 10, r / 1000 % 10]
    let m := digitProduct (digitProduct n)
    10000 ≤ n → 1000 ≤ m →
    ¬ (0 ∈ ds ∨ (5 ∈ ds ∧ ∃ d ∈ ds, 2 ∣ d)) →
    2 ∣ m → ¬ 5 ∣ m → (digitProduct^[8]) m < 10

def H2 : Prop :=
  ∀ b c : ℕ, 11 < b + c →
    let n := 3^b * 7^c
    let r := (3^((b + 420 * (c / 4)) % 500) * 7^(c % 4)) % 10000
    let ds := [r % 10, r / 10 % 10, r / 100 % 10, r / 1000 % 10]
    let m := digitProduct (digitProduct n)
    10000 ≤ n → 1000 ≤ m →
    ¬ (0 ∈ ds ∨ (5 ∈ ds ∧ ∃ d ∈ ds, 2 ∣ d)) →
    2 ∣ m → ¬ 5 ∣ m → (digitProduct^[8]) m < 10

theorem main :
    H1 → H2 →
      OMA.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 b c
  by_cases hbc : b + c ≤ 11
  · exact h1 b c hbc
  · exact h2 b c (by omega)

end OMA.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H1_R1_H1_R1_H2_R1
