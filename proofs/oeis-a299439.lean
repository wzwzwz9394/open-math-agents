import OMAStatements.S_oeis_a299439

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a299439.main) := λ h ↦
  absurd (@h.1.2 1452 ⟨Fin.cons 4 (Fin.cons 1452 1),
    by simp [Fin.forall_fin_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]⟩) (by decide)
