import OMAReductions.R_mo_404618_R2_H1_R1

-- PROVENANCE by Rocky, source team/rollercoaster/rocky/dec26_batch/mo-404618.R2.H1.R1.H1.R1.lean, 2026-12-26
-- Reduction mo-404618.R2.H1.R1.H1.R1 of step mo-404618.R2.H1.R1.H1

/-!
Split the finite box of mo-404618.R2.H1.R1.H1 by the horizontal separation x.
H1 is the half x ≤ 11 (odd x in {1, 3, 5, 7, 9, 11}).
H2 is the half 11 < x (so 13 ≤ x ≤ 23, since x is odd and x ≤ 23).
Every x with 0 < x ≤ 23 falls in exactly one half, so together they give the step.
-/

namespace OMA.R_mo_404618_R2_H1_R1_H1_R1

open OMA.S_mo_404618

/-- The lower half of the box: 0 < x ≤ 11. -/
def H1 : Prop :=
  ∀ x y : ℤ, 0 < x → x ≤ 11 → -44 ≤ y → y ≤ 44 →
    -81 ≤ x-y → x-y ≤ 81 → Odd x.natAbs → Even y.natAbs →
    ∀ T : ℕ, IsLeast {t | 0 < t ∧ Returns 0 (x,y) t} T → ∃ k : ℕ, T=4*(2*k+1)

/-- The upper half of the box: 11 < x ≤ 23. -/
def H2 : Prop :=
  ∀ x y : ℤ, 11 < x → x ≤ 23 → -44 ≤ y → y ≤ 44 →
    -81 ≤ x-y → x-y ≤ 81 → Odd x.natAbs → Even y.natAbs →
    ∀ T : ℕ, IsLeast {t | 0 < t ∧ Returns 0 (x,y) t} T → ∃ k : ℕ, T=4*(2*k+1)

theorem main : H1 → H2 → OMA.R_mo_404618_R2_H1_R1.H1 := by
  intro h1 h2 x y hx hx23 hy1 hy2 hd1 hd2 ho he T hT
  by_cases hle : x ≤ 11
  · exact h1 x y hx hle hy1 hy2 hd1 hd2 ho he T hT
  · exact h2 x y (by omega) hx23 hy1 hy2 hd1 hd2 ho he T hT

end OMA.R_mo_404618_R2_H1_R1_H1_R1
