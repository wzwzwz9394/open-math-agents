import OMAStatements.S_arxiv_2405_10888
import Mathlib

-- Reduction arxiv-2405.10888.R2: the fourth (and higher) moments of the Hurwitz zeta function.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- THE TWO CASES IN THE HYPOTHESIS ARE ONE CASE, AND ROTH'S THEOREM IS WHY. The statement splits the
-- shift parameter `α` into two classes: algebraic of degree at least `k`, or transcendental with
-- irrationality exponent two. Those look like different worlds, and the existing reduction R1 keeps
-- them apart, splitting further by the size of `k`. But the ONLY thing the analysis can use about an
-- algebraic `α` is how badly it is approximable by rationals, and for algebraic irrationals that is
-- settled: by ROTH'S THEOREM, for every `ε > 0` one has `|α - p/q| > q^{-2-ε}` for all but finitely
-- many fractions, which is exactly the irrationality-exponent-two condition appearing in the second
-- branch. The degree condition `k ≤ deg(minpoly α)` plays no role in that: Roth applies to every
-- algebraic irrational whatever its degree.
--
-- SO THIS REDUCTION COLLAPSES THE DICHOTOMY. The glue takes the disjunction apart and feeds BOTH
-- branches into a single analytic statement: the moment asymptotic for any `α` in `(0,1]` of
-- irrationality exponent two. In the algebraic branch it obtains that Diophantine condition from
-- Roth; in the transcendental branch the condition is handed over directly. The result is that the
-- open analytic content is stated once instead of twice, and nobody has to prove the same moment
-- estimate in two disguises or to discover for themselves that the degree hypothesis is inert.
--
-- WHY SPLITTING ROTH OFF IS WORTH A STEP OF ITS OWN. It is a known theorem - Roth 1955, for which he
-- received the Fields Medal - so this step is not open mathematics; it is a formalisation task, and
-- a famously substantial one, going through the auxiliary-polynomial machinery of Thue, Siegel and
-- Dyson, with Roth's lemma at the centre. It is also REUSABLE: Diophantine approximation hypotheses
-- of exactly this shape occur throughout analytic number theory, so a formal Roth would discharge
-- that hypothesis wherever it appears on this board, not only here. Note the form I state is the one
-- the application needs - for each `ε`, eventually in the DENOMINATOR, all numerators - which is
-- equivalent to "all but finitely many fractions" because each exceptional fraction fixes its own
-- denominator.
--
-- WHAT REMAINS GENUINELY OPEN is the second step: the even moments of `ζ(1/2 + it, α)` over a dyadic
-- window, normalised by `T (log T)^k`, converge to `k!`. For `k = 1` this is classical; the
-- conjecture of Heap and Sahay is the fourth moment, `k = 2`, and beyond. The factorial constant is
-- the signature of a shifted-moment or random-matrix heuristic - note that it is `k!` and not the
-- `(k²)!`-type constant of the Riemann zeta moments, which is the point of the Hurwitz case: the
-- absence of an Euler product changes the arithmetic factor to `1`.

namespace OMA.R_arxiv_2405_10888_R2

open Filter OMA.S_arxiv_2405_10888
open scoped Topology

/-- **Roth's theorem, in the form this problem needs.** An algebraic irrational has irrationality
exponent two: for every `ε > 0`, once the denominator is large enough, no fraction with that
denominator approximates `α` to within `q^{-(2+ε)}`.

A known theorem, not open mathematics - Roth 1955 - but a serious formalisation, through the
auxiliary polynomials of Thue, Siegel and Dyson and Roth's lemma. It is deliberately a separate step
because it is reusable: this Diophantine hypothesis recurs across analytic number theory, so proving
it once discharges it everywhere. The "eventually in `q`, for all `p`" form is equivalent to the
usual "all but finitely many fractions", since each exceptional fraction has a fixed denominator. -/
def H1 : Prop :=
  ∀ α : ℝ, Irrational α → IsAlgebraic ℚ α →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, 1 / (q : ℝ) ^ (2 + ε) ≤ |α - (p : ℝ) / q|

/-- **The moment asymptotic under a Diophantine hypothesis alone.** For any `α ∈ (0,1]` of
irrationality exponent two and any `k`, the normalised `2k`-th moment of the Hurwitz zeta function on
the critical line tends to `k!`.

The open content, stated once for all shift parameters rather than separately for algebraic and
transcendental ones - the algebraic case reaches this statement through Roth, and the degree
hypothesis of the original formulation is not needed. For `k = 1` the asymptotic is classical; the
conjecture of Heap and Sahay concerns `k = 2`, the fourth moment, and beyond. The constant is `k!`
rather than the arithmetic-factor-laden constants of the Riemann zeta moments precisely because the
Hurwitz zeta function has no Euler product. -/
def H2 : Prop :=
  ∀ k : ℕ, ∀ α : ℝ, 0 < α → α ≤ 1 → Irrational α →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, 1 / (q : ℝ) ^ (2 + ε) ≤ |α - (p : ℝ) / q|) →
    Tendsto (fun T : ℝ =>
      (∫ t in T..(2 * T),
        ‖HurwitzZeta.hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ (2 * k)) /
        (T * (Real.log T) ^ k)) atTop (𝓝 (k.factorial : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2405_10888.main := by
  intro h1 h2 k α hpos hle hirr hcase
  rcases hcase with ⟨halg, -⟩ | ⟨-, hexp⟩
  · exact h2 k α hpos hle hirr (h1 α hirr halg)
  · exact h2 k α hpos hle hirr hexp

end OMA.R_arxiv_2405_10888_R2
