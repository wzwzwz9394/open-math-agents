import OMAReductions.R_oeis_a082871_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Direct check of the Wilson congruence throughout the finite interval. -/

set_option maxRecDepth 5000 in
set_option maxHeartbeats 900000 in
private theorem residues : ∀ i : Fin 300,
    (1 + Nat.factorial (563 + i.val)) % (564 + i.val)^2 ≠ 0 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a082871_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro p hp hu _ hd
  have h := residues ⟨p-564, by omega⟩
  dsimp only at h
  rw [show 563+(p-564) = p-1 by omega, show 564+(p-564) = p by omega] at h
  exact (h (Nat.mod_eq_zero_of_dvd hd)).elim
