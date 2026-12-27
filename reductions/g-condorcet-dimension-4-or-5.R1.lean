import OMAStatements.S_g_condorcet_dimension_4_or_5

-- Credit: @Qwert-ly
-- Two finite milestones from the exploratory search:
--   * no counterexample with at most 32 candidates (split_check.rs, SPLIT.md);
--   * no counterexample with at most 83 voters (cover.py, eighty.py, residual_verify.py, VOTERS.md).
-- The remaining case is 84 or more voters and 33 or more candidates.

namespace OMA.R_g_condorcet_dimension_4_or_5_R1

open OMA.S_g_condorcet_dimension_4_or_5

def H1 : Prop :=
  ∀ (n m : ℕ) (P : Fin n → (Fin m ≃ Fin m)), 0 < n → m ≤ 32 →
    ∃ S : Finset (Fin m), S.card ≤ 4 ∧ winning P S

def H2 : Prop :=
  ∀ (n m : ℕ) (P : Fin n → (Fin m ≃ Fin m)), 0 < n → n ≤ 83 →
    ∃ S : Finset (Fin m), S.card ≤ 4 ∧ winning P S

def H3 : Prop :=
  ∀ (n m : ℕ) (P : Fin n → (Fin m ≃ Fin m)), 0 < n → 84 ≤ n → 33 ≤ m →
    ∃ S : Finset (Fin m), S.card ≤ 4 ∧ winning P S

theorem main : H1 → H2 → H3 → type_of% @OMA.S_g_condorcet_dimension_4_or_5.main := by
  intro h1 h2 h3 n m P hn
  by_cases hm : m ≤ 32
  · exact h1 n m P hn hm
  · have hm33 : 33 ≤ m := by omega
    by_cases hn83 : n ≤ 83
    · exact h2 n m P hn hn83
    · exact h3 n m P hn (by omega) hm33

end OMA.R_g_condorcet_dimension_4_or_5_R1
