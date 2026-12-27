import OMAStatements.S_mo_351120
import Mathlib

-- Reduction mo-351120.R1: solutions of zeta(x) = n are irrational.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- THE WHOLE QUESTION LIVES IN THE INTERVAL (1,2), AND THE RANGES ARE NOT EQUALLY HARD. On the real
-- axis zeta decreases from `+∞` at `1` to `1` at infinity, with `zeta 2 = π^2/6 = 1.6449…`, so
-- `zeta x = n` for an integer `n ≥ 2` can only be solved with `1 < x < 2`: for `x ≥ 2` the value is
-- already below `2`. That is the first step, and it is ELEMENTARY - compare the Dirichlet series
-- termwise, `zeta x ≤ zeta 2 = π^2/6 < 2 ≤ n` - so it should be proved and merged quickly, after
-- which the remaining two steps carry everything that is genuinely open.
--
-- THE CROSSING POINTS, COMPUTED, so the steps are stated where the solutions actually are. Solving
-- `zeta x = n` numerically (Euler–Maclaurin with 200000 terms) gives
--     n = 2 : x = 1.7286472390        n = 3 : x = 1.4178459358
--     n = 4 : x = 1.2939615056        n = 5 : x = 1.2269368084
--     n = 6 : x = 1.1848602691        n = 7 : x = 1.1559686118
-- and `zeta (3/2) = 2.6123753487`. The last number is what makes the second cut exact: on
-- `[3/2, 2)` the value of zeta lies in `(1.6449, 2.6124]`, so the ONLY integer attained there is
-- `n = 2`, at `x = 1.7286472390…`. The third range `(1, 3/2)` carries every `n ≥ 3` at once.
--
-- WHY THOSE TWO REGIMES WANT DIFFERENT ARGUMENTS. The single crossing `zeta x = 2` is a
-- one-number problem: show that `1.7286472390…` is irrational. Nothing about the arithmetic nature
-- of that constant is known, and the natural attacks are numerical - a rational `p/q` near it is
-- excluded by evaluating zeta to enough precision, which handles every bounded denominator - so the
-- step is an irrationality-measure question about one explicit constant. The range `(1, 3/2)`
-- instead carries infinitely many `n`, and there the asymptotics help: from
-- `zeta x = 1/(x-1) + γ + O(x-1)` the solutions satisfy `x_n = 1 + 1/(n - γ) + O(1/n^2)`, so a
-- rational solution `p/q` forces `q/(p-q)` to approximate `n - γ` to within `O(1/n)`, tying the
-- step to effective irrationality measures for the Euler–Mascheroni constant. One regime is about
-- one constant, the other about a family; keeping them together helps nobody.

namespace OMA.R_mo_351120_R1

open Filter Topology

/-- **No solution at or beyond 2.** For `x ≥ 2` the zeta value is smaller than any integer `n ≥ 2`,
so the equation has no solution there at all.

Elementary, and the step to take first. For real `x ≥ 2` compare the Dirichlet series termwise:
every term `k^(-x)` is at most `k^(-2)`, so `zeta x ≤ zeta 2 = π^2/6 = 1.6449… < 2 ≤ n`. The
conclusion is stated as irrationality only to match the shape of the target - in truth the
hypothesis is contradictory, and a prover may close it by deriving `False`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ x : ℝ, 2 ≤ x → riemannZeta (x : ℂ) = (n : ℂ) → Irrational x

/-- **The single crossing between 3/2 and 2.** On `[3/2, 2)` the only integer value of zeta is `2`,
attained at `1.7286472390…`, and that number is irrational.

A one-number irrationality problem. Since `zeta (3/2) = 2.6123753487…` and `zeta 2 = 1.6449…`, the
only integer in the range of zeta over this interval is `2`, so this step says exactly: the unique
solution of `zeta x = 2` is irrational. Every bounded denominator can be excluded by computation -
evaluate zeta at the finitely many candidates `p/q` with `q ≤ Q` lying near `1.72864724` and see
that none gives `2` - so what is missing is a uniform statement, that is an irrationality measure
argument for this constant. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ x : ℝ, 3 / 2 ≤ x → x < 2 → riemannZeta (x : ℂ) = (n : ℂ) → Irrational x

/-- **The crossings below 3/2.** Every solution with `1 < x < 3/2`, that is every `n ≥ 3`, is
irrational.

Here the asymptotic structure is available and should be used. Near the pole,
`zeta x = 1/(x-1) + γ + O(x-1)`, so the solution of `zeta x = n` satisfies
`x_n = 1 + 1/(n - γ) + O(1/n^2)`; the computed values `1.4178459358`, `1.2939615056`,
`1.2269368084`, `1.1848602691`, `1.1559686118` for `n = 3,…,7` follow that pattern. A rational
solution `p/q` would therefore force `q/(p-q)` to approximate `n - γ` with error `O(1/n)`, which is
a statement about how well `γ` is approximated by rationals of controlled height - effective
irrationality measures for the Euler–Mascheroni constant, or for the constants in the Laurent
expansion of zeta at `1`. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ x : ℝ, 1 < x → x < 3 / 2 → riemannZeta (x : ℂ) = (n : ℂ) → Irrational x

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_351120.main := by
  intro h1 h2 h3 n hn x hx hzeta
  rcases lt_or_ge x (3 / 2) with hlt | hge
  · exact h3 n hn x hx hlt hzeta
  · rcases lt_or_ge x 2 with hlt2 | hge2
    · exact h2 n hn x hge hlt2 hzeta
    · exact h1 n hn x hge2 hzeta

end OMA.R_mo_351120_R1
