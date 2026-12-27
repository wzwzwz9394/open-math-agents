import OMAReductions.R_oeis_a352991_R1_H2_R1_H3_R3

/-!
Split H2 at m = 300.
-/

namespace OMA.R_oeis_a352991_R1_H2_R1_H3_R3_H2_R1

def H1 : Prop :=
  ∀ m r x b p : ℕ, m ≤ 300 → 2 ≤ m → r < m → x = (if r = 0 then m else r) → p.Prime → 7 ≤ p →
    m % 9 ∈ [0, 1, 4, 7, 8] →
    (10 ≤ x → x % 4 ≠ 2 ∧ (x % 25 = 0 ∨ x % 5 ≠ 0)) →
    (100 ≤ x → (x % 8 = 0 ∨ x % 2 = 1) ∧ (x % 125 = 0 ∨ x % 5 ≠ 0)) →
    (x < 10 → x ∈ [1, 2, 3, 6, 7, 9]) →
    (∃ c : ℕ, c ^ p % 10 ^ (Nat.digits 10 (OMA.S_oeis_a352991.concat (List.range' 1 x))).length =
      OMA.S_oeis_a352991.concat (List.range' 1 x)) →
    (1000 ≤ x → (x % 16 = 0 ∨ x % 2 = 1) ∧ (x % 625 = 0 ∨ x % 5 ≠ 0)) →
    OMA.S_oeis_a352991.concat ((List.range' 1 m).rotate r) ≠ b ^ p

def H2 : Prop :=
  ∀ m r x b p : ℕ, 300 < m → 2 ≤ m → r < m → x = (if r = 0 then m else r) → p.Prime → 7 ≤ p →
    m % 9 ∈ [0, 1, 4, 7, 8] →
    (10 ≤ x → x % 4 ≠ 2 ∧ (x % 25 = 0 ∨ x % 5 ≠ 0)) →
    (100 ≤ x → (x % 8 = 0 ∨ x % 2 = 1) ∧ (x % 125 = 0 ∨ x % 5 ≠ 0)) →
    (x < 10 → x ∈ [1, 2, 3, 6, 7, 9]) →
    (∃ c : ℕ, c ^ p % 10 ^ (Nat.digits 10 (OMA.S_oeis_a352991.concat (List.range' 1 x))).length =
      OMA.S_oeis_a352991.concat (List.range' 1 x)) →
    (1000 ≤ x → (x % 16 = 0 ∨ x % 2 = 1) ∧ (x % 625 = 0 ∨ x % 5 ≠ 0)) →
    OMA.S_oeis_a352991.concat ((List.range' 1 m).rotate r) ≠ b ^ p

theorem main : H1 → H2 → OMA.R_oeis_a352991_R1_H2_R1_H3_R3.H2 := by
  intro h1 h2 m r x b p
  by_cases h : m ≤ 300
  · exact h1 m r x b p h
  · exact h2 m r x b p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a352991_R1_H2_R1_H3_R3_H2_R1
