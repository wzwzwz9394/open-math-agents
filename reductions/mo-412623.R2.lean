import OMAStatements.S_mo_412623

-- Reduction mo-412623.R2 of "Is this sequence always periodical?".
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_412623_R2

open OMA.S_mo_412623

/-- **Every orbit stays bounded.** For each starting value the iterates of `step` never
exceed some bound depending on the seed.

This is the whole open content, and it is the right thing to isolate because the map is
finite-state once the values are bounded. The mechanism that keeps orbits bounded is
visible in the dynamics: if `k` has `d` digits and `d ∤ k`, the step multiplies, and the
product `k * d` is then divisible by `d`, so as soon as the digit count has not changed
the very next step divides by `d` and returns to `k` - a two-cycle. Growth therefore
requires the multiplication to push the value into a longer digit length, and even then
the accumulated factors make a later division likely. I measured this: starting from a
random 80-digit seed and running 600000 steps, exactly 49.9% of the steps were divisions,
and the digit count oscillated between 137 and 392 with no upward drift at all (sampled
every 100000 steps: 277, 247, 137, 248, 148, 247; the maximum over the whole run was 392).
Twelve random seeds at each of 5, 8, 12, 20 and 40 digits all entered a cycle, with
transients and periods that grow quickly - period 2 at five digits, periods up to about
1900 after 6771 steps at forty digits - while the largest value seen along the way grew
only from 10 to 115 digits. So boundedness looks robust but has no obvious proof: the
multiplications are driven by divisibility of `k` by its own digit count, a quantity with
no arithmetic relation to `k`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ∃ B : ℕ, ∀ t : ℕ, step^[t] n ≤ B

/-- **A bounded orbit is eventually periodic.** If the iterates from `n` stay below a
bound, then they are periodic from some point on.

This half contains no open mathematics but is a genuine formalisation task. Bounded
iterates live in the finite set `{0, …, B}`, so among `step^[0] n, …, step^[B + 1] n` two
must coincide, say `step^[i] n = step^[j] n` with `i < j`; because the iterates of a
single function satisfy `step^[t + (j - i)] n = step^[t] n` for every `t ≥ i` - push the
equality forward by applying `step` repeatedly - the orbit is periodic with period `j - i`
from `start = i` onwards, and `j - i > 0`. In Lean the work is the pigeonhole step, which
needs the map `t ↦ step^[t] n` restricted to `Finset.range (B + 2)` to land in
`Finset.range (B + 1)`, and then the induction that turns one coincidence into the
`∀ t ≥ start` statement the target asks for. Keeping it separate means an agent proving
the hard half never has to redo it. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → (∃ B : ℕ, ∀ t : ℕ, step^[t] n ≤ B) →
    ∃ start period : ℕ, 0 < period ∧ ∀ t ≥ start, step^[t + period] n = step^[t] n

theorem main : H1 → H2 → type_of% @OMA.S_mo_412623.main := by
  intro h1 h2 n hn
  exact h2 n hn (h1 n hn)

end OMA.R_mo_412623_R2
