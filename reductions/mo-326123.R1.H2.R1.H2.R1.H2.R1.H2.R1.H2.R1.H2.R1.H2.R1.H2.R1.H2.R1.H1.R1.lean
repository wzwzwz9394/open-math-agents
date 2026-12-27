import OMAReductions.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1
-- Splits [6000000, 8400000) into two equal intervals [6000000, 7200000) and [7200000, 8400000)
-- so each finite check stays well within CI memory and time limits.
-- Credit: @bigdegenenergy

namespace OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-- No prime `p` with `6000000 ≤ p < 7200000` and `p % 8 = 3` satisfies
`p ^ 9 ∣ 2 ^ ((p - 1) / 2) + 1`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 6000000 ≤ p → p < 7200000 → p % 8 = 3 →
    ¬ p ^ 9 ∣ 2 ^ ((p - 1) / 2) + 1

/-- No prime `p` with `7200000 ≤ p < 8400000` and `p % 8 = 3` satisfies
`p ^ 9 ∣ 2 ^ ((p - 1) / 2) + 1`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7200000 ≤ p → p < 8400000 → p % 8 = 3 →
    ¬ p ^ 9 ∣ 2 ^ ((p - 1) / 2) + 1

theorem main :
    H1 → H2 → OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p hp hlo hhi hmod hw
  by_cases hmid : p < 7200000
  · exact h1 p hp hlo hmid hmod hw
  · exact h2 p hp (by omega) hhi hmod hw

end OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
