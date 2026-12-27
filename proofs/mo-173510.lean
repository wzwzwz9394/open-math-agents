import OMAStatements.S_mo_173510

-- @MBimrose’s counterexample (#29149). The two indices must add to 360.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_173510.main) := λ h ↦ by
  have a : ∀ i < 361, (4 + i * 13).Prime → ¬ (4 + (360 - i) * 13).Prime := by
    simp_rw [Nat.prime_def_le_sqrt]
    decide +kernel
  specialize h 4 13 ?_ ?_ ?_ 180 ?_ <;> try decide
  norm_num at h
  grind
