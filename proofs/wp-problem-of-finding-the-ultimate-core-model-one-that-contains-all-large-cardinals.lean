import OMAStatements.S_wp_problem_of_finding_the_ultimate_core_model_one_that_contains_all_large_cardinals

open OMA.S_wp_problem_of_finding_the_ultimate_core_model_one_that_contains_all_large_cardinals

theorem OMA.solution : type_of% @OMA.S_wp_problem_of_finding_the_ultimate_core_model_one_that_contains_all_large_cardinals.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro α Core LC M₁ M₂ h₁ h₂ x
    exact ⟨h₁.2.2 M₂ h₂.1 h₂.2.1 x, h₂.2.2 M₁ h₁.1 h₁.2.1 x⟩
  · intro α Core LC M h x
    exact ⟨fun hx N hN hLC => h.2.2 N hN hLC x hx,
      fun hx => hx M h.1 h.2.1⟩
  · intro α Core LC₁ LC₂ M₁ M₂ hLC h₁ h₂ x hx
    exact h₁.2.2 M₂ h₂.1 (fun C hC => h₂.2.1 C (hLC C hC)) x hx
