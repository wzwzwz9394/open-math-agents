import OMAReductions.R_oeis_a352148_R1_H2_R1

/-!
Split H1 at d = 300.
-/

namespace OMA.R_oeis_a352148_R1_H2_R1_H1_R1

open OMA.S_oeis_a352148 (P)
open OMA.S_oeis_a352148
open OMA.S_oeis_a352148
open A352148 OMA.S_oeis_a352148

def H1 : Prop :=
  ∀ d M root : ℕ, d ≤ 300 → 1 ≤ d → d ≤ 9 →
    (∀ z ∈ Nat.digits 10 M, z = 0 ∨ z = 1) → 10^14 ≤ d*M →
    root % 4 = 3 → root^2 ≠ 1+8*d*M

def H2 : Prop :=
  ∀ d M root : ℕ, 300 < d → 1 ≤ d → d ≤ 9 →
    (∀ z ∈ Nat.digits 10 M, z = 0 ∨ z = 1) → 10^14 ≤ d*M →
    root % 4 = 3 → root^2 ≠ 1+8*d*M

theorem main : H1 → H2 → OMA.R_oeis_a352148_R1_H2_R1.H1 := by
  intro h1 h2 d M root
  by_cases h : d ≤ 300
  · exact h1 d M root h
  · exact h2 d M root (Nat.lt_of_not_ge h)

end OMA.R_oeis_a352148_R1_H2_R1_H1_R1
