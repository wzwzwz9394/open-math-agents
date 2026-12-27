import OMAStatements.S_mo_160324

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_160324.main := by
  intro A _ f g M hf hg
  have e : f * f - g * g = f * (f - g) + (f - g) * g := by noncomm_ring
  rw [e]
  calc ‖f * (f - g) + (f - g) * g‖ ≤ ‖f * (f - g)‖ + ‖(f - g) * g‖ := norm_add_le _ _
    _ ≤ ‖f‖ * ‖f - g‖ + ‖f - g‖ * ‖g‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ M * ‖f - g‖ + ‖f - g‖ * M := by
        gcongr
    _ = 2 * M * ‖f - g‖ := by ring
