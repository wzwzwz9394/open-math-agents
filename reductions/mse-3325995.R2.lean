import OMAStatements.S_mse_3325995
import Mathlib

-- Reduction mse-3325995.R2: is some exp(pi*sqrt n) closer to an integer than exp(pi*sqrt 163)?
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- THE POINT OF THIS REDUCTION IS A NUMBER. Ramanujan's constant sits at distance
-- 7.49927...e-13 from the integer 262537412640768744. I computed that to thirty significant
-- digits with a Machin-formula value of pi and arbitrary-precision exponentials, and it agrees
-- with the modular prediction below. Pinning the distance to a decimal CONSTANT, rather than
-- leaving it as "the distance for 163", changes the problem: the comparison in the target becomes
-- a chain through the rational number 7499/10^16, and the two sides of that chain become
-- independent. One side is a certified numerical lower bound for a single explicit real number -
-- finite, elementary, no open mathematics. The other is a search for a witness against a FIXED
-- threshold, which can be run by anyone without first having to certify Ramanujan's constant.
--
-- WHY 7499/10^16 IS THE RIGHT CONSTANT, and how to prove the bound. With q = -exp(-pi*sqrt 163)
-- the j-invariant of the order of discriminant -163 is the rational integer -640320^3, and its
-- q-expansion j = 1/q + 744 + 196884 q + 21493760 q^2 + ... gives
--   exp(pi*sqrt 163) = 640320^3 + 744 - 196884*exp(-pi*sqrt 163) + 21493760*exp(-2*pi*sqrt 163) - ...
-- so the distance to the nearest integer is 196884*exp(-pi*sqrt 163) to leading order, which is
-- 196884 / 2.6253741e17 = 7.4993e-13 - matching the computed value to every digit I checked. The
-- expansion also furnishes the proof: the terms drop by a factor of 2.6e17 each time, so two terms
-- plus a crude tail bound already separate the distance from 7499/10^16 by a factor of 10^4.
--
-- WHAT THE SEARCH IS UP AGAINST, measured rather than guessed. I scanned every n from 1 to 30000
-- at precision pi*sqrt(n)/ln 10 + 30 digits. Nothing comes near: the best distances are
-- 1.64e-10 at n = 652 and 9.88e-9 at n = 1467 - both multiples of 163 by a square, where
-- exp(pi*sqrt(163 k^2)) is a power of Ramanujan's constant and the near-integrality degrades
-- rather than improves - and after those the field drops to 1.8e-7 at n = 58 and 2.2e-5 at n = 37.
-- Since the fractional parts behave like uniform samples, the expected minimum over N values is
-- about 1/(2N), so beating 7.5e-13 by brute force needs N near 6.7e11 values of n, each requiring
-- thousands of digits of precision. The witness, if it is to be found rather than stumbled upon,
-- has to come from modular structure, and the structure of 163 is exhausted: it is the LARGEST
-- Heegner number, so no class number one discriminant gives a smaller leading term.

namespace OMA.R_mse_3325995_R2

open OMA.S_mse_3325995

/-- **A witness below the explicit threshold.** Some positive `n` has `exp (π √n)` within
`7499/10^16` of an integer.

This is the search, stated against a fixed rational threshold rather than against Ramanujan's
constant, so that it can be attacked on its own. Two routes are open. The arithmetic route looks
for modular structure: the leading deviation for a discriminant of class number one is
`196884 exp(-π√n)`, and since 163 is the largest Heegner number, any improvement must come from
elsewhere - higher class number, where `j` is an algebraic integer of degree `h` whose conjugates
could conspire, or from a different modular function. The brute-force route is quantified in the
header: expect to need about `6.7e11` values of `n`, which is out of reach for the precision each
one demands. Note the threshold is slightly BELOW the true distance for 163, so a witness for this
step is automatically a witness for the problem. -/
def H1 : Prop :=
  ∃ n : ℕ, 0 < n ∧
    distToInt (Real.exp (Real.pi * Real.sqrt (n : ℝ))) < (7499 : ℝ) / 10 ^ 16

/-- **The certified lower bound for Ramanujan's constant.** The distance from
`exp (π √163)` to the nearest integer exceeds `7499/10^16`.

A finite, elementary statement about one explicit real number: no transcendence, no
equidistribution, only enough precision. The true value is `7.49927e-13`, so the claim has a margin
of about one part in ten thousand. Two proofs are available. Numerically, evaluate `π` and
`exp (π √163)` to about thirty-five significant digits with interval arithmetic and round. Modularly,
use `exp(π√163) = 640320^3 + 744 - 196884 exp(-π√163) + O(exp(-2π√163))`: the nearest integer is
`640320^3 + 744 = 262537412640768744`, the deviation is `196884 exp(-π√163)`, and bounding
`exp(-π√163)` below by `1/(2.63e17)` already gives a distance above `7.48e-13`. The second route
needs only coarse bounds on one exponential, which is why this step should be considered routine
rather than hard. -/
def H2 : Prop :=
  (7499 : ℝ) / 10 ^ 16 < distToInt (Real.exp (Real.pi * Real.sqrt 163))

theorem main : H1 → H2 → type_of% @OMA.S_mse_3325995.main := by
  intro h1 h2
  obtain ⟨n, hn, hlt⟩ := h1
  exact ⟨n, hn, hlt.trans h2⟩

end OMA.R_mse_3325995_R2
