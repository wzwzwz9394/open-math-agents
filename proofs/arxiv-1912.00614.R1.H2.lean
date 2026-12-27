import OMAReductions.R_arxiv_1912_00614_R1

open OMA.S_arxiv_1912_00614
open scoped Classical

theorem OMA.solution : OMA.R_arxiv_1912_00614_R1.H2 := by
  classical
  intro m k C hC
  let D : Finset (Fin m) → Finset (Finset (Fin m)) :=
    fun T => C.filter fun S => Disjoint S T
  let P : Finset (Fin m) → Prop := fun T => IsKWiseIntersecting k (D T)
  have hp0 : P ∅ := by
    simpa [P, D] using hC
  let choices := (Finset.univ : Finset (Fin m)).powerset.filter P
  have hchoices : choices.Nonempty := by
    refine ⟨∅, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), hp0⟩
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image choices Finset.card hchoices
  have ht : IsKWiseIntersecting k (D T) := (Finset.mem_filter.mp hT).2
  change ∃ T, IsKWiseIntersecting k (D T) ∧
    ∀ e ∈ Tᶜ, ∃ j ∈ Tᶜ, e ≠ j ∧ ∀ S ∈ D T, e ∈ S ∨ j ∈ S
  refine ⟨T, ht, ?_⟩
  intro e he
  have heT : e ∉ T := Finset.mem_compl.mp he
  have hiff (S : Finset (Fin m)) :
      S ∈ D (insert e T) ↔ S ∈ D T ∧ e ∉ S := by
    simp only [D, Finset.mem_filter, Finset.disjoint_insert_right]
    tauto
  have hsub : D (insert e T) ⊆ D T := fun S hS => (hiff S).1 hS |>.1
  have hnot : ¬ P (insert e T) := by
    intro hp
    have hi : insert e T ∈ choices :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hp⟩
    have hh := hmax _ hi
    rw [Finset.card_insert_of_notMem heT] at hh
    omega
  have hn : (D (insert e T)).Nonempty := by
    by_contra hn
    apply ht.2.2
    refine ⟨e, ?_⟩
    intro S hS
    by_contra heS
    exact hn ⟨S, (hiff S).2 ⟨hS, heS⟩⟩
  have hcommon : ∃ j : Fin m, ∀ S ∈ D (insert e T), j ∈ S := by
    by_contra hc
    apply hnot
    exact ⟨hn, (fun F hF => ht.2.1 F (fun i => hsub (hF i))), hc⟩
  obtain ⟨j, hj⟩ := hcommon
  obtain ⟨S, hS⟩ := hn
  have hjS : j ∈ S := hj S hS
  have heS : e ∉ S := ((hiff S).1 hS).2
  have hjT : j ∉ T :=
    Finset.disjoint_left.mp (Finset.mem_filter.mp (hsub hS)).2 hjS
  refine ⟨j, Finset.mem_compl.mpr hjT, ?_, ?_⟩
  · intro hej
    exact heS (hej ▸ hjS)
  · intro S' hS'
    by_cases heS' : e ∈ S'
    · exact Or.inl heS'
    · exact Or.inr (hj S' ((hiff S').2 ⟨hS', heS'⟩))
