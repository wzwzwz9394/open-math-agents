import OMAReductions.R_oeis_a124168_R1

/-!
Split H1 at m = 300.
-/

namespace OMA.R_oeis_a124168_R1_H1_R1

open OMA.S_oeis_a124168

def H1 : Prop :=
  ∀ m r e : ℕ, m ≤ 300 → 2 ≤ m → m ≤ r → nb m (m + r) = 2 ^ e → m = 2 ∧ nb m (m + r) = 8

def H2 : Prop :=
  ∀ m r e : ℕ, 300 < m → 2 ≤ m → m ≤ r → nb m (m + r) = 2 ^ e → m = 2 ∧ nb m (m + r) = 8

theorem main : H1 → H2 → OMA.R_oeis_a124168_R1.H1 := by
  intro h1 h2 m r e
  by_cases h : m ≤ 300
  · exact h1 m r e h
  · exact h2 m r e (Nat.lt_of_not_ge h)

end OMA.R_oeis_a124168_R1_H1_R1
