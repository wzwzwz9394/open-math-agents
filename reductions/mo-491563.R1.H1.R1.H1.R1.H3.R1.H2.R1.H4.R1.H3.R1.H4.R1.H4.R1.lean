import OMAReductions.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Finite extension of the verified range for the binary-ternary square case of Z.-W. Sun's
perfect-power conjecture on central trinomial coefficients (`mo-491563`).

The parent step asks: for `3 ^ 21 ≤ n` with no ternary digit `2`, `3 ∤ b`, even binary pair
counts, and every local Lucas square test passing at every prime `p ≤ n`, `T n ≠ b ^ 2`.

This reduction covers the band `[3 ^ 21, 3 ^ 22)`:
- `H1`: every `n` in the band with no ternary digit `2` fails the local Lucas square test at
  some prime `p ≤ n`. This is a finite statement about `2 ^ 21` indices. A Python mirror of the
  packed Lucas sieve finds a witness among the 28 primes `5 ≤ p ≤ 113` for every index.
- `H2`: the open tail `3 ^ 22 ≤ n`, with all hypotheses of the parent step kept.
-/

namespace OMA.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1

open OMA.S_mo_491563

/-- Every index `3 ^ 21 ≤ n < 3 ^ 22` with no ternary digit `2` fails the local Lucas square test
at some prime `p ≤ n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ^ 21 ≤ n → n < 3 ^ 22 → 2 ∉ Nat.digits 3 n →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)

/-- The open tail `3 ^ 22 ≤ n` of the binary-ternary square case. -/
def H2 : Prop :=
  ∀ n b : ℕ, 3 ^ 22 ≤ n → ¬ 3 ∣ b →
    2 ∉ Nat.digits 3 n →
    2 ∣ ((Nat.digits 2 n).zip (Nat.digits 2 n).tail).count (0, 1) →
    2 ∣ ((Nat.digits 2 n).zip (Nat.digits 2 n).tail).count (1, 1) →
    (∀ p : ℕ, p.Prime → p ≤ n →
      ∃ x : ZMod p, x ^ 2 = ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)) →
    centralTrinomial n ≠ b ^ 2

theorem main : H1 → H2 → OMA.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1.H4 := by
  intro h1 h2 n b hn hb3 h2n hc01 hc11 hloc hsq
  by_cases hlt : n < 3 ^ 22
  · obtain ⟨p, hp, hpn, hnox⟩ := h1 n hn hlt h2n
    obtain ⟨x, hx⟩ := hloc p hp hpn
    exact hnox x hx
  · exact h2 n b (by omega) hb3 h2n hc01 hc11 hloc hsq

end OMA.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1
