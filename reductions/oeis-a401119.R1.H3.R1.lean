import OMAReductions.R_oeis_a401119_R1

/-!
The inverse map supplies one orbit with differential uniformity four.
Only uniqueness of that orbit is needed when eight divides the degree.
-/

namespace OMA.R_oeis_a401119_R1_H3_R1

open OMA.S_oeis_a401119

def H1 : Prop := ∀ n : ℕ, 3 ≤ n → Even n → 0 < a n

def H2 : Prop := ∀ n : ℕ, 12 ≤ n → n % 8 = 0 → a n ≤ 1

theorem main : H1 → H2 → OMA.R_oeis_a401119_R1.H3 := by
  intro inverse unique n hn he h8
  have hlo := inverse n (by omega) he
  have hhi := unique n hn h8
  omega

end OMA.R_oeis_a401119_R1_H3_R1
