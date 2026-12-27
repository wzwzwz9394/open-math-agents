import OMAStatements.S_oeis_a362463
import Mathlib

-- Reduction oeis-a362463.R1: the leading entries of Gilbreath's difference array.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- THIS IS GILBREATH'S CONJECTURE, AND IT IS A STATEMENT ABOUT THE SECOND COLUMN, NOT THE FIRST. The
-- target asks that the leading entries of the iterated absolute-difference rows of `1, 2, 3, 5, 7, …`
-- be `1, 1, 0, 1, 0, 1, 0, …`. That alternation is NOT the content: the recursion gives
-- `row (k+1) 0 = |row k 1 - row k 0|`, so once the second column is known the first column is
-- determined. Concretely, if `row k 1 = 1` then `row k 0 = 1` forces `row (k+1) 0 = 0` and `row k 0 = 0`
-- forces `row (k+1) 0 = 1` - the alternation propagates by itself. THE WHOLE PROBLEM IS THAT THE
-- SECOND COLUMN IS CONSTANTLY `1`, and my glue proves the reduction of one to the other, including the
-- two base values.
--
-- WHAT THE GLUE DOES, precisely. It establishes `row 0 0 = 1` from the definition, computes
-- `row 1 0 = |p 1 - p 0| = |2 - 1| = 1` - which needs the value of the first prime, obtained through
-- `Nat.nth_count` since `Nat.nth Nat.Prime` does not reduce - and then runs the parity induction above,
-- using only the second-column hypothesis. So the steps never mention the first column, the
-- conditional in the target, or the primes.
--
-- THE SPLIT IS THE TWO HALVES OF `row k 1 = 1`: at most one, and at least one. That is not a cosmetic
-- division. The upper bound says the second column never grows - the differences stay small - which is
-- the regularity phenomenon that Odlyzko's verification exploits, and in that direction one has real
-- leverage: once a row consists of `1` followed by entries in `{0, 2}`, every later row does too, since
-- differences of `0`s and `2`s are `0`s and `2`s and `|0-1| = |2-1| = 1`. The lower bound says the
-- second column never VANISHES, which is where the difficulty concentrates: a single `0` appearing at
-- position one would break the alternation forever after.
--
-- WHAT I VERIFIED. Building the array from the primes below 200000 and iterating 600 times: the first
-- column is `1, 1, 0, 1, 0, 1, 0, …` exactly as claimed, and the SECOND COLUMN IS `1` IN EVERY ROW
-- FROM THE FIRST ON - no exception in 599 rows. I also measured when the `0`/`2` regime sets in, which
-- is what makes the upper bound plausible: beyond the leading entry, row `1` already has entries above
-- `2` at positions 4, 6, 8, 9; row `10` at positions 60, 98, 99; row `20` at positions 292, 293; and
-- rows `50`, `100`, `200`, `400` have NO entry above `2` anywhere in their first two thousand places.
-- So the array becomes a `0`/`2` array quickly, and the open content is to prove that it does, not to
-- observe it. Note that Gilbreath's conjecture has been verified by Odlyzko far beyond this - to rows
-- numbering in the hundreds of billions - so no computation will settle it.

namespace OMA.R_oeis_a362463_R1

open OMA.S_oeis_a362463

/-- **The second column never exceeds one.** From the first row on, the entry in column one is at most
`1`.

The regularity half. It is the direction with leverage: if some row is `1` followed by entries in
`{0, 2}`, then so is every later row, because differences of `0`s and `2`s are `0`s and `2`s and both
`|0 - 1|` and `|2 - 1|` equal `1`. My measurements show the array enters that regime fast - rows 50 and
beyond have no entry above `2` in their first two thousand places - so the task is to prove the regime
is entered and never left. -/
def H1 : Prop := ∀ k : ℕ, 1 ≤ k → row k 1 ≤ 1

/-- **The second column never vanishes.** From the first row on, the entry in column one is at least
`1`.

Where the difficulty concentrates. A single `0` in column one would destroy the alternation of the
leading column from that row onward, so this is the half that carries Gilbreath's conjecture. Nothing
in the difference construction prevents a zero a priori - zeros are abundant elsewhere in the array -
and no argument is known that excludes them from this one position. -/
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → 1 ≤ row k 1

/-- The first prime, which `Nat.nth` does not compute on its own. -/
private lemma nth_prime_zero : Nat.nth Nat.Prime 0 = 2 := by
  have hc : Nat.count Nat.Prime 2 = 0 := by decide
  have h := Nat.nth_count (p := Nat.Prime) (n := 2) Nat.prime_two
  rwa [hc] at h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a362463.main := by
  intro h1 h2
  have hcol : ∀ k : ℕ, 1 ≤ k → row k 1 = 1 := fun k hk =>
    le_antisymm (h1 k hk) (h2 k hk)
  -- the leading column alternates, by induction from `row 1 0 = 1`
  have hone : row 1 0 = 1 := by
    simp only [row, p, nth_prime_zero]
    decide
  have halt : ∀ k : ℕ, 1 ≤ k → row k 0 = if k % 2 = 1 then 1 else 0 := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hk with h1m | h1m
      · simpa [← h1m] using hone
      · have hm : 1 ≤ m := by omega
        have hprev := ih hm
        have hrec : row (m + 1) 0 = Int.natAbs ((row m 1 : ℤ) - (row m 0 : ℤ)) := rfl
        rcases Nat.mod_two_eq_zero_or_one m with hme | hmo
        · have hR : row m 0 = 0 := by rw [hprev, if_neg (by omega)]
          rw [hrec, hcol m hm, hR, if_pos (by omega : (m + 1) % 2 = 1)]
          decide
        · have hR : row m 0 = 1 := by rw [hprev, if_pos hmo]
          rw [hrec, hcol m hm, hR, if_neg (by omega : ¬ (m + 1) % 2 = 1)]
          decide
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [row, p]
  · rw [halt k hk]
    have : ¬ (k = 0) := by omega
    simp [this]

end OMA.R_oeis_a362463_R1
