import OMAReductions.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Split of the upper half of the band `[3 ^ 23, 3 ^ 24)` in the binary-ternary square case of
Z.-W. Sun's perfect-power conjecture on central trinomial coefficients (`mo-491563`).

An index `n` of the band without a ternary digit `2` is read as a binary number
`m = Nat.ofDigits 2 (Nat.digits 3 n)` with `2 ^ 23 + 2 ^ 22 ≤ m < 2 ^ 24`.
- `H1`: every `n` with `m < 2 ^ 23 + 2 ^ 22 + 2 ^ 21` fails the local Lucas square test at some
  prime `p ≤ n`. A Python mirror of the packed Lucas sieve finds a witness among the 28 primes
  `5 ≤ p ≤ 113` for all indices of this quarter but one, `n = 130618343217`, whose first
  witness is `p = 139`.
- `H2`: the same for `2 ^ 23 + 2 ^ 22 + 2 ^ 21 ≤ m`. The same mirror finds a witness among the
  28 primes for every index of this quarter.
-/

namespace OMA.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1

open OMA.S_mo_491563

/-- Every index `3 ^ 23 ≤ n < 3 ^ 24` with no ternary digit `2` whose ternary digits, read in
base `2`, give a number in `[2 ^ 23 + 2 ^ 22, 2 ^ 23 + 2 ^ 22 + 2 ^ 21)`, fails the local Lucas
square test at some prime `p ≤ n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ^ 23 ≤ n → n < 3 ^ 24 → 2 ∉ Nat.digits 3 n →
    2 ^ 23 + 2 ^ 22 ≤ Nat.ofDigits 2 (Nat.digits 3 n) →
    Nat.ofDigits 2 (Nat.digits 3 n) < 2 ^ 23 + 2 ^ 22 + 2 ^ 21 →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)

/-- The same for the indices whose ternary digits, read in base `2`, give a number at least
`2 ^ 23 + 2 ^ 22 + 2 ^ 21`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ^ 23 ≤ n → n < 3 ^ 24 → 2 ∉ Nat.digits 3 n →
    2 ^ 23 + 2 ^ 22 + 2 ^ 21 ≤ Nat.ofDigits 2 (Nat.digits 3 n) →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)

theorem main : H1 → H2 →
    OMA.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 n hlo hhi h2n hm
  by_cases hm' : Nat.ofDigits 2 (Nat.digits 3 n) < 2 ^ 23 + 2 ^ 22 + 2 ^ 21
  · exact h1 n hlo hhi h2n hm hm'
  · exact h2 n hlo hhi h2n (by omega)

end OMA.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1
