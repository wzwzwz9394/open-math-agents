import OMAReductions.R_oeis_a386928_R1_H2_R1

/-!
Split H1 at n = 329.
-/

namespace OMA.R_oeis_a386928_R1_H2_R1_H1_R1

open OMA.S_oeis_a386928

def H1 : Prop :=
  ∀ n : ℕ, 29 ≤ n → n ≤ 329 → n ≤ 58 → vals.getD (n - 29) 0 = 1 →
    Module.rank ℤ (E n).toAffine.Point ≤ 1

def H2 : Prop :=
  ∀ n : ℕ, 329 < n → n ≤ 58 → vals.getD (n - 29) 0 = 1 →
    Module.rank ℤ (E n).toAffine.Point ≤ 1

theorem main : H1 → H2 → OMA.R_oeis_a386928_R1_H2_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 329
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a386928_R1_H2_R1_H1_R1
