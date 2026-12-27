import OMAReductions.R_mo_245688_R1

/-!
# Reduction of mo-245688.R1.H2 to homogeneous integer square equations

Setting `r = (a : ℚ) / b` and `x = (u : ℚ) / b^2` (`b > 0`) scales `c = x (x - 1) (x - r^2)` by
`1 / b^6 = (1 / b^3)^2` and both `d^2 - 4 (1 ± r)^2 c` by `1 / b^8 = (1 / b^4)^2`, clearing all
rational denominators into pure integer square conditions over `ℤ`.
-/

namespace OMA.R_mo_245688_R1_H2_R1

/-- Homogeneous rational reconstruction of `(r, x)` from integer square witnesses `(a, b, u)`. -/
def H1 : Prop :=
  ∀ (a b u : ℤ), a ≠ 0 → 0 < b → u ^ 2 - a ^ 2 * b ^ 2 ≠ 0 →
    let C : ℤ := u * (u - b ^ 2) * (u - a ^ 2)
    let D : ℤ := u ^ 2 - a ^ 2 * b ^ 2
    C ≠ 0 → IsSquare C →
    IsSquare (D ^ 2 - 4 * (b + a) ^ 2 * C) →
    IsSquare (D ^ 2 - 4 * (b - a) ^ 2 * C) →
    let r : ℚ := (a : ℚ) / (b : ℚ)
    let x : ℚ := (u : ℚ) / ((b : ℚ) ^ 2)
    r ≠ 0 ∧ x ^ 2 - r ^ 2 ≠ 0 ∧
    let c := x * (x - 1) * (x - r ^ 2)
    let d := x ^ 2 - r ^ 2
    c ≠ 0 ∧ IsSquare c ∧ IsSquare (d ^ 2 - 4 * (1 + r) ^ 2 * c) ∧
      IsSquare (d ^ 2 - 4 * (1 - r) ^ 2 * c)

/-- Existence of an integer triple `(a, b, u)` satisfying the cleared three-square system. -/
def H2 : Prop :=
  ∃ (a b u : ℤ), a ≠ 0 ∧ 0 < b ∧ u ^ 2 - a ^ 2 * b ^ 2 ≠ 0 ∧
    let C : ℤ := u * (u - b ^ 2) * (u - a ^ 2)
    let D : ℤ := u ^ 2 - a ^ 2 * b ^ 2
    C ≠ 0 ∧ IsSquare C ∧
    IsSquare (D ^ 2 - 4 * (b + a) ^ 2 * C) ∧
    IsSquare (D ^ 2 - 4 * (b - a) ^ 2 * C)

theorem main : H1 → H2 → OMA.R_mo_245688_R1.H2 := by
  rintro h1 ⟨a, b, u, ha, hb, hD, hCne, hsqC, hsq1, hsq2⟩
  exact ⟨(a : ℚ) / (b : ℚ), (u : ℚ) / ((b : ℚ) ^ 2),
    h1 a b u ha hb hD hCne hsqC hsq1 hsq2⟩

end OMA.R_mo_245688_R1_H2_R1
