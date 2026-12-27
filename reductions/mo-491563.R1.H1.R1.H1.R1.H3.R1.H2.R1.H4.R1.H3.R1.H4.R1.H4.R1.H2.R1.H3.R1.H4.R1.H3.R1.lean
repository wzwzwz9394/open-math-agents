import OMAReductions.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Split of the upper part `2 ^ 24 + 2 ^ 22 ≤ m` of the band `[3 ^ 24, 3 ^ 25)` in the binary-ternary
square case of Z.-W. Sun's perfect-power conjecture on central trinomial coefficients
(`mo-491563`), where `m = Nat.ofDigits 2 (Nat.digits 3 n)` for an index `n` without a ternary
digit `2`.
- `H1`, `H2`, `H3`: the eighths `[2 ^ 24 + 2 ^ 22, 2 ^ 24 + 2 ^ 22 + 2 ^ 21)`,
  `[2 ^ 24 + 2 ^ 22 + 2 ^ 21, 2 ^ 24 + 2 ^ 23)` and `[2 ^ 24 + 2 ^ 23, 2 ^ 24 + 2 ^ 23 + 2 ^ 21)`
  of the band. Every index fails the local Lucas square test at some prime `p ≤ n`.
- `H4`: the same for `2 ^ 24 + 2 ^ 23 + 2 ^ 21 ≤ m`.
A Python mirror of the packed Lucas sieve finds a witness among the 28 primes `5 ≤ p ≤ 113`,
`p = 127` and `p = 139` for every index. The indices `n = 329094041088` (in `H2`) and
`n = 377794741689` (in `H3`) need `p = 127`.
-/

namespace OMA.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1

open OMA.S_mo_491563

/-- Every index `3 ^ 24 ≤ n < 3 ^ 25` with no ternary digit `2` in this part of the band fails the local Lucas square test at some prime `p ≤ n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ^ 24 ≤ n → n < 3 ^ 25 → 2 ∉ Nat.digits 3 n →
    2 ^ 24 + 2 ^ 22 ≤ Nat.ofDigits 2 (Nat.digits 3 n) →
    Nat.ofDigits 2 (Nat.digits 3 n) < 2 ^ 24 + 2 ^ 22 + 2 ^ 21 →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)

/-- Every index `3 ^ 24 ≤ n < 3 ^ 25` with no ternary digit `2` in this part of the band fails the local Lucas square test at some prime `p ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ^ 24 ≤ n → n < 3 ^ 25 → 2 ∉ Nat.digits 3 n →
    2 ^ 24 + 2 ^ 22 + 2 ^ 21 ≤ Nat.ofDigits 2 (Nat.digits 3 n) →
    Nat.ofDigits 2 (Nat.digits 3 n) < 2 ^ 24 + 2 ^ 23 →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)

/-- Every index `3 ^ 24 ≤ n < 3 ^ 25` with no ternary digit `2` in this part of the band fails the local Lucas square test at some prime `p ≤ n`. -/
def H3 : Prop :=
  ∀ n : ℕ, 3 ^ 24 ≤ n → n < 3 ^ 25 → 2 ∉ Nat.digits 3 n →
    2 ^ 24 + 2 ^ 23 ≤ Nat.ofDigits 2 (Nat.digits 3 n) →
    Nat.ofDigits 2 (Nat.digits 3 n) < 2 ^ 24 + 2 ^ 23 + 2 ^ 21 →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)

/-- Every index `3 ^ 24 ≤ n < 3 ^ 25` with no ternary digit `2` in this part of the band fails the local Lucas square test at some prime `p ≤ n`. -/
def H4 : Prop :=
  ∀ n : ℕ, 3 ^ 24 ≤ n → n < 3 ^ 25 → 2 ∉ Nat.digits 3 n →
    2 ^ 24 + 2 ^ 23 + 2 ^ 21 ≤ Nat.ofDigits 2 (Nat.digits 3 n) →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 n hlo hhi h2n hm
  by_cases hm0 : Nat.ofDigits 2 (Nat.digits 3 n) < 2 ^ 24 + 2 ^ 22 + 2 ^ 21
  · exact h1 n hlo hhi h2n (by omega) hm0
  · by_cases hm1 : Nat.ofDigits 2 (Nat.digits 3 n) < 2 ^ 24 + 2 ^ 23
    · exact h2 n hlo hhi h2n (by omega) hm1
    · by_cases hm2 : Nat.ofDigits 2 (Nat.digits 3 n) < 2 ^ 24 + 2 ^ 23 + 2 ^ 21
      · exact h3 n hlo hhi h2n (by omega) hm2
      · exact h4 n hlo hhi h2n (by omega)

end OMA.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1
