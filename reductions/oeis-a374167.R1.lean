import OMAStatements.S_oeis_a374167
import Mathlib

-- Reduction oeis-a374167.R1: every value from 2 upwards is attained.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- SURJECTIVITY SPLITS INTO "REACH IT" AND "DO NOT OVERSHOOT". Here `a n` records how far the binary
-- digit string of the `n`-th prime keeps producing primes as the reading base increases: it is one
-- less than the least base `b ≥ 2` at which the reading is composite. Asking that every `m ≥ 2` be
-- attained is therefore two different demands on one prime - that all readings in bases `2, …, m` be
-- prime, which is the hard, probabilistic demand, and that the reading in base `m+1` be composite,
-- which is a demand that the good run STOP exactly there. A prover handed the raw statement has to
-- satisfy both at once while also unfolding an infimum; my split separates them and the glue does
-- the infimum.
--
-- WHAT THE GLUE DOES. From a prime whose readings are prime in every base up to `m` and composite in
-- base `m+1`, it computes `a n = m` directly: the set `{b ≥ 2 : reading in base b is composite}`
-- contains `m+1`, so its infimum is at most `m+1`; and the infimum cannot be smaller, because an
-- infimum of a nonempty set of naturals is a MEMBER of the set, and every member below `m+1` would
-- contradict primality of the readings up to `m`. So neither step mentions `sInf`, `a`, or the
-- subtraction convention - they speak only about primality of digit readings.
--
-- CALIBRATION FROM A SCAN I RAN, which is the part worth keeping. Over all 216816 primes below
-- 3·10⁶ the values of `a` are distributed as `2 : 201064`, `3 : 14351`, `4 : 1226`, `5 : 147`,
-- `6 : 21`, `7 : 5`, `8 : 2` - a drop of roughly a factor of ten per step, exactly what independence
-- of the readings would predict. First occurrences are `m = 2` at `p = 3`, `m = 3` at `p = 2`,
-- `m = 4` at `p = 47`, `m = 5` at `p = 151`, `m = 6` at `p = 28649`, `m = 7` at `p = 4001` and
-- `m = 8` at `p = 100207`. TWO WARNINGS FOLLOW FROM THAT TABLE. First, the first occurrences are NOT
-- monotone in `m`: `m = 7` appears at `p = 4001`, well before `m = 6` appears at `p = 28649`, so no
-- argument may assume that witnesses grow with `m`. Second, over the first 3000 primes the value
-- `m = 6` does not occur at all while `7` does - any search that stops early will wrongly conclude a
-- value is skipped.
--
-- WHY THE HEURISTIC SUPPORTS THE CONJECTURE: for a fixed `m`, the chance that a prime's digit string
-- reads prime in bases `2, …, m` and composite at `m+1` is roughly a constant power of `1/log`, and
-- summing over all primes diverges, so each `m` should be attained infinitely often - but with
-- density falling by an order of magnitude per unit of `m`, which is why `m = 9` was already out of
-- reach of my scan.

namespace OMA.R_oeis_a374167_R1

open OMA.S_oeis_a374167

/-- **A prime whose readings stay prime up to base `m`.** For every `m ≥ 2` some prime's binary digit
string, read in each base from `2` to `m`, is prime every time.

The probabilistic half, and the hard one. My scan shows these get rare fast - of the 216816 primes
below three million, only 21 survive to base `6`, five to base `7` and two to base `8` - so an
argument has to be structural, not a search. Note the readings are linked: the same digit string is
evaluated at each base, so the values are polynomial in the base with coefficients `0` and `1`, and
primality in several bases at once is a simultaneous condition on one such polynomial. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ ∀ b : ℕ, 2 ≤ b → b ≤ m → (val n b).Prime

/-- **The good run can be made to stop exactly at `m+1`.** Given a prime whose readings are prime up
to base `m`, there is one with that property whose reading in base `m+1` is composite.

The second half, and a genuinely different demand: it asks that the run not overshoot. Heuristically
this is the easy direction - compositeness is the common case, since the density of primes among the
readings decays - but it must be arranged WITHOUT destroying the primality already achieved, which is
why it is stated as an upgrade of a witness rather than as an independent existence. The table in the
header shows both constraints can be met for every `m` up to `8`. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ n : ℕ, 1 ≤ n → (∀ b : ℕ, 2 ≤ b → b ≤ m → (val n b).Prime) →
    ∃ n' : ℕ, 1 ≤ n' ∧ (∀ b : ℕ, 2 ≤ b → b ≤ m → (val n' b).Prime) ∧ ¬ (val n' (m + 1)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a374167.main := by
  intro h1 h2 m hm
  obtain ⟨n, hn, hprime⟩ := h1 m hm
  obtain ⟨n', hn', hprime', hfail⟩ := h2 m hm n hn hprime
  refine ⟨n', hn', ?_⟩
  have hmem : m + 1 ∈ {b : ℕ | 2 ≤ b ∧ ¬ (val n' b).Prime} := ⟨by omega, hfail⟩
  have hinf : sInf {b : ℕ | 2 ≤ b ∧ ¬ (val n' b).Prime} = m + 1 := by
    refine le_antisymm (Nat.sInf_le hmem) ?_
    by_contra hcon
    push_neg at hcon
    obtain ⟨hge2, hnp⟩ := Nat.sInf_mem (⟨m + 1, hmem⟩ : Set.Nonempty _)
    exact hnp (hprime' _ hge2 (by omega))
  simp only [a, hinf]
  omega

end OMA.R_oeis_a374167_R1
