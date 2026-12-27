import OMAReductions.R_mo_491563_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Split of the step `H3` (indices `3 ^ 22 + 24 * 3 ^ 19 ≤ n < 3 ^ 23`, local Lucas square test)
of the `3 ∣ b` square case of `mo-491563` into 4 parts (two parts of `12 * 3 ^ 19` and two of `3 * 3 ^ 19` indices). Each part is a finite
kernel check with the packed Lucas sieve (primes `5 ≤ p ≤ 251`).
-/

namespace OMA.R_mo_491563_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1

open OMA.S_mo_491563

/-- Every index of part 1 of this step fails the local Lucas square test. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ^ 22 + 24 * 3 ^ 19 ≤ n → n < 3 ^ 22 + 36 * 3 ^ 19 →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)

/-- Every index of part 2 of this step fails the local Lucas square test. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ^ 22 + 36 * 3 ^ 19 ≤ n → n < 3 ^ 22 + 48 * 3 ^ 19 →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)

/-- Every index of part 3 of this step fails the local Lucas square test. -/
def H3 : Prop :=
  ∀ n : ℕ, 3 ^ 22 + 48 * 3 ^ 19 ≤ n → n < 3 ^ 22 + 51 * 3 ^ 19 →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)

/-- Every index of part 4 of this step fails the local Lucas square test. -/
def H4 : Prop :=
  ∀ n : ℕ, 3 ^ 22 + 51 * 3 ^ 19 ≤ n → n < 3 ^ 23 →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_491563_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 n hlo hhi
  have e22 : (3 : ℕ) ^ 22 = 31381059609 := by norm_num
  have e19 : (3 : ℕ) ^ 19 = 1162261467 := by norm_num
  have e23 : (3 : ℕ) ^ 23 = 94143178827 := by norm_num
  by_cases hlt1 : n < 3 ^ 22 + 36 * 3 ^ 19
  · exact h1 n hlo hlt1
  · by_cases hlt2 : n < 3 ^ 22 + 48 * 3 ^ 19
    · exact h2 n (by omega) hlt2
    · by_cases hlt3 : n < 3 ^ 22 + 51 * 3 ^ 19
      · exact h3 n (by omega) hlt3
      · exact h4 n (by omega) (by omega)

end OMA.R_mo_491563_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
