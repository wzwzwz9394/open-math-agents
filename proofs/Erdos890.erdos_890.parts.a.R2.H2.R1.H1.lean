import OMAReductions.R_Erdos890_erdos_890_parts_a_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos890_erdos_890_parts_a_R2_H2_R1.H1 := by
  intro k j t hj hjk
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc,
    Nat.mul_div_cancel' (Nat.dvd_factorial hj hjk)]
