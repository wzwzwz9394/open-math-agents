import OMAStatements.S_mo_115880
-- Evaluate the functional identity at the vector m and simplify.
theorem OMA.solution : type_of% @OMA.S_mo_115880.main := by
  simp +contextual [LinearMap.ext_iff]
  refine fun _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ _ m _ _ _ c _ => ?_, fun _ _ _ m _ _ c _ => ?_⟩ <;> specialize c m <;> simp_all <;> grind
