import OMAReductions.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R1

namespace OMA.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R1_H3_R1

open Polynomial

def H1 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (s : Multiset K),
    s.card ≤ 4 →
    s.sum = 0 → 0 ∈ s →
    (∃ a ∈ s, ∃ b ∈ s, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b) →
    (¬ s.Nodup ∧
      ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) →
    ∃ i < s.card, ((s.map (fun r => X - C r)).prod : K[X]).coeff i ≠ 0 ∧
      ∀ z ∈ s, z ≠ 0 → ((s.map (fun r => X + C (z - r))).prod : K[X]).coeff i ≠ 0

def H2 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (s : Multiset K),
    5 ≤ s.card →
    s.sum = 0 → 0 ∈ s →
    (∃ a ∈ s, ∃ b ∈ s, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b) →
    (¬ s.Nodup ∧
      ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) →
    ∃ i < s.card, ((s.map (fun r => X - C r)).prod : K[X]).coeff i ≠ 0 ∧
      ∀ z ∈ s, z ≠ 0 → ((s.map (fun r => X + C (z - r))).prod : K[X]).coeff i ≠ 0

theorem main :
    H1 → H2 → OMA.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R1.H3 := by
  intro h1 h2 K _ _ s hsum h0 hab h3
  by_cases hcard : s.card ≤ 4
  · exact h1 s hcard hsum h0 hab h3
  · exact h2 s (by omega) hsum h0 hab h3

end OMA.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R1_H3_R1
