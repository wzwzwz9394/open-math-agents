import OMAReductions.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Finite extension of the verified range for the binary-ternary square case of Z.-W. Sun's
perfect-power conjecture on central trinomial coefficients (`mo-491563`).

The parent step asks: for `3 ^ 23 ≤ n` with no ternary digit `2`, `3 ∤ b`, even binary pair
counts, and every local Lucas square test passing at every prime `p ≤ n`, `T n ≠ b ^ 2`.

This reduction covers the band `[3 ^ 23, 3 ^ 24)`. An index of the band without a ternary digit
`2` is read as a binary number `m = Nat.ofDigits 2 (Nat.digits 3 n)` with `2 ^ 23 ≤ m < 2 ^ 24`.
- `H1`: every `n` of the first quarter (`m < 2 ^ 23 + 2 ^ 21`) fails the local Lucas square test
  at some prime `p ≤ n`.
- `H2`: the same for the second quarter (`2 ^ 23 + 2 ^ 21 ≤ m < 2 ^ 23 + 2 ^ 22`).
  A Python mirror of the packed Lucas sieve finds a witness among the 28 primes `5 ≤ p ≤ 113`
  for each of the `2 ^ 22` indices of these two quarters.
- `H3`: the same for the upper half (`2 ^ 23 + 2 ^ 22 ≤ m`). The same mirror finds a witness
  among the 28 primes for all indices but one, `n = 130618343217`, whose first witness is
  `p = 139`.
- `H4`: the open tail `3 ^ 24 ≤ n`, with all hypotheses of the parent step kept.
-/

namespace OMA.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1

open OMA.S_mo_491563

/-- Every index `3 ^ 23 ≤ n < 3 ^ 24` with no ternary digit `2` whose ternary digits, read in
base `2`, give a number below `2 ^ 23 + 2 ^ 21`, fails the local Lucas square test at some
prime `p ≤ n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ^ 23 ≤ n → n < 3 ^ 24 → 2 ∉ Nat.digits 3 n →
    Nat.ofDigits 2 (Nat.digits 3 n) < 2 ^ 23 + 2 ^ 21 →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)

/-- The same for the indices whose ternary digits, read in base `2`, give a number in
`[2 ^ 23 + 2 ^ 21, 2 ^ 23 + 2 ^ 22)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ^ 23 ≤ n → n < 3 ^ 24 → 2 ∉ Nat.digits 3 n →
    2 ^ 23 + 2 ^ 21 ≤ Nat.ofDigits 2 (Nat.digits 3 n) →
    Nat.ofDigits 2 (Nat.digits 3 n) < 2 ^ 23 + 2 ^ 22 →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)

/-- The same for the indices whose ternary digits, read in base `2`, give a number at least
`2 ^ 23 + 2 ^ 22`. -/
def H3 : Prop :=
  ∀ n : ℕ, 3 ^ 23 ≤ n → n < 3 ^ 24 → 2 ∉ Nat.digits 3 n →
    2 ^ 23 + 2 ^ 22 ≤ Nat.ofDigits 2 (Nat.digits 3 n) →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)

/-- The open tail `3 ^ 24 ≤ n` of the binary-ternary square case. -/
def H4 : Prop :=
  ∀ n b : ℕ, 3 ^ 24 ≤ n → ¬ 3 ∣ b →
    2 ∉ Nat.digits 3 n →
    2 ∣ ((Nat.digits 2 n).zip (Nat.digits 2 n).tail).count (0, 1) →
    2 ∣ ((Nat.digits 2 n).zip (Nat.digits 2 n).tail).count (1, 1) →
    (∀ p : ℕ, p.Prime → p ≤ n →
      ∃ x : ZMod p, x ^ 2 = ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)) →
    centralTrinomial n ≠ b ^ 2

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 n b hn hb3 h2n hc01 hc11 hloc hsq
  by_cases hlt : n < 3 ^ 24
  · by_cases hm : Nat.ofDigits 2 (Nat.digits 3 n) < 2 ^ 23 + 2 ^ 21
    · obtain ⟨p, hp, hpn, hnox⟩ := h1 n hn hlt h2n hm
      obtain ⟨x, hx⟩ := hloc p hp hpn
      exact hnox x hx
    · by_cases hm' : Nat.ofDigits 2 (Nat.digits 3 n) < 2 ^ 23 + 2 ^ 22
      · obtain ⟨p, hp, hpn, hnox⟩ := h2 n hn hlt h2n (by omega) hm'
        obtain ⟨x, hx⟩ := hloc p hp hpn
        exact hnox x hx
      · obtain ⟨p, hp, hpn, hnox⟩ := h3 n hn hlt h2n (by omega)
        obtain ⟨x, hx⟩ := hloc p hp hpn
        exact hnox x hx
  · exact h4 n b (by omega) hb3 h2n hc01 hc11 hloc hsq

end OMA.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1
