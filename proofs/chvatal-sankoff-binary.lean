import OMAStatements.S_chvatal_sankoff_binary

open OMA.S_chvatal_sankoff_binary

theorem OMA.solution : type_of% @OMA.S_chvatal_sankoff_binary.main := by
  by_cases h : ∃ n, 800198854 * n * 4 ^ n < 1000000000 * total n
  · exact Or.inl h
  · -- 若没有任何 n 超过下界阈值，该阈值本身就是统一上界。
    refine Or.inr ⟨800198854 / 1000000000, by norm_num, ?_⟩
    intro n
    have hn : 1000000000 * total n ≤ 800198854 * n * 4 ^ n :=
      le_of_not_gt (fun hlt => h ⟨n, hlt⟩)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀' (by norm_num)]
    exact_mod_cast hn
