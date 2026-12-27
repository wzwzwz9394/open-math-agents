import OMAReductions.R_oeis_a319036_R1

-- Reduction oeis-a319036.R1.H2.R2 of step oeis-a319036.R1.H2
-- Credit: @para1lel

namespace OMA.R_oeis_a319036_R1_H2_R2

/-- A single cubic-trace certificate for simultaneous primality, at all exponents at least two. -/
def H1 : Prop := ∀ k : ℕ, 1 ≤ k → let d := 3^(k+1)
  ((2*d-1).Prime ∧ (2*d+1).Prime) ↔
    ∃ z : ZMod ((2*d-1)*(2*d+1)), (fun x => x^3-3*x)^[k] z = -1

/-- Exclude preimages of the terminal trace in the single product ring at prime indices. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p % 12 = 7 → let d := 3^(p-1)
  ∀ z : ZMod ((2*d-1)*(2*d+1)), (fun x => x^3-3*x)^[p-2] z ≠ -1

theorem main : H1 → H2 → OMA.R_oeis_a319036_R1.H2 := by
  intro cert exclude p hp hmod hm hp'
  have hlarge : 7 ≤ p := by omega
  have h := cert (p-2) (by omega)
  rw [show p-2+1=p-1 by omega] at h
  obtain ⟨z,hz⟩ := h.mp ⟨hm,hp'⟩
  exact exclude p hp hmod z hz

end OMA.R_oeis_a319036_R1_H2_R2
