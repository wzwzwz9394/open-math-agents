import OMAReductions.R_oeis_a401737_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
open OMA.S_oeis_a401737

-- No positive side length fits at a point on either coordinate axis.
private theorem axis_zero {T : ℕ → ℕ → ℕ} (h : Good T)
    {x y : ℕ} (hxy : x = 0 ∨ y = 0) : T x y = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply (h x y).2
  rintro ⟨d, hd, hx, hy, _⟩
  omega

theorem OMA.solution : OMA.R_oeis_a401737_R1_H2_R1_H2_R1.H2 := by
  intro T hlarge hT
  rw [axis_zero hT (.inl rfl)] at hlarge
  omega
