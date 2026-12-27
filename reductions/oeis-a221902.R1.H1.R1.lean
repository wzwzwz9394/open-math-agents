import OMAReductions.R_oeis_a221902_R1

namespace OMA.R_oeis_a221902_R1_H1_R1

open OMA.S_oeis_a221902

/-- Initial range `1 ≤ n ≤ 16`, discharging `f(5) = 103` (`2550183799 ∣ 2^103 - 1`) and `f(8) = 211` (`15193 ∣ 2^211 - 1`). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 16 → (f n).Prime → f n ≠ 31 → f n % 3 = 1 → ¬ (2 ^ f n - 1).Prime

/-- Remaining range `17 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 17 ≤ n → (f n).Prime → f n ≠ 31 → f n % 3 = 1 → ¬ (2 ^ f n - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a221902_R1.H1 := by
  intro h1 h2 n hn1 hp hne hmod
  by_cases hle : n ≤ 16
  · exact h1 n hn1 hle hp hne hmod
  · exact h2 n (by omega) hp hne hmod

end OMA.R_oeis_a221902_R1_H1_R1
