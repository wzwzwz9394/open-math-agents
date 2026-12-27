import OMAReductions.R_arxiv_2104_12281_R1_H2_R1


private lemma isCyclic_of_card_le_one {Q : Type*} [Group Q] [Finite Q] (hc : Nat.card Q ≤ 1) :
    IsCyclic Q := by
  have hpos : 0 < Nat.card Q := Nat.card_pos
  have hc1 : Nat.card Q = 1 := by omega
  haveI : Subsingleton Q := Finite.card_le_one_iff_subsingleton.mp (by omega)
  refine ⟨⟨1, fun x => ⟨0, Subsingleton.elim _ _⟩⟩⟩

theorem OMA.solution : OMA.R_arxiv_2104_12281_R1_H2_R1.H1 := by
  intro Q _ _ hcase H
  haveI : Finite H := inferInstance
  haveI : Group.FG H := Group.fg_of_finite
  have hcycQ : IsCyclic Q := by
    rcases hcase with hcyc | hpr | hlt4
    · exact hcyc
    · haveI : Fact (Nat.card Q).Prime := ⟨hpr⟩
      exact isCyclic_of_prime_card rfl
    · have hpos : 0 < Nat.card Q := Nat.card_pos
      have hcases : Nat.card Q ≤ 1 ∨ Nat.card Q = 2 ∨ Nat.card Q = 3 := by omega
      rcases hcases with h1 | h2 | h3
      · exact isCyclic_of_card_le_one h1
      · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        exact isCyclic_of_prime_card h2
      · haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        exact isCyclic_of_prime_card h3
  haveI : IsCyclic H := Subgroup.isCyclic H
  exact OMA.R_arxiv_2104_12281_R1.group_rank_le_one_of_isCyclic
