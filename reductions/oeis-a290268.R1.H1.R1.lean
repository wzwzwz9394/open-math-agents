import OMAReductions.R_oeis_a290268_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a290268_R1_H1_R1

open Polynomial Finset OMA.S_oeis_a290268
open scoped fwdDiff
open Finset
open OMA.S_oeis_a290268 Finset
open OMA.S_oeis_a290268
open PowerSeries in
open PowerSeries in
open OMA.S_oeis_a290268

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (i : ℤ) (k : ℕ), i ≤ -2 → ((n : ℤ) + i) % 2 = 0 →
    2 * (k : ℤ) ≤ (n : ℤ) + i - 2 →
    ¬((n : ℤ) % 2 = 1 ∧ (-i) % 4 = (n : ℤ) % 4 ∧ 3 ≤ -i ∧
      2*(-i)-1 ≤ (n:ℤ) ∧ 2*(k:ℤ) = (n:ℤ)+2*i+1) → c n i k ≠ 0

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (i : ℤ) (k : ℕ), i ≤ -2 → ((n : ℤ) + i) % 2 = 0 →
    2 * (k : ℤ) ≤ (n : ℤ) + i - 2 →
    ¬((n : ℤ) % 2 = 1 ∧ (-i) % 4 = (n : ℤ) % 4 ∧ 3 ≤ -i ∧
      2*(-i)-1 ≤ (n:ℤ) ∧ 2*(k:ℤ) = (n:ℤ)+2*i+1) → c n i k ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a290268_R1.H1 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a290268_R1_H1_R1
