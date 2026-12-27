import Mathlib

/-!
# Exponential blow-up for complementing unambiguous automata?

Source: https://arxiv.org/abs/2612.32138
Reference: M. Göös, S. Kiefer, W. Yuan, "Lower Bounds for Unambiguous Automata via
Communication Complexity", ICALP 2022.
Credit: @sbkoth

Open problem: does there exist a constant `c > 0` such that for infinitely many `n`, there
is an `n`-state unambiguous finite automaton (UFA) `A` over the binary alphabet `Bool`
whose complement language `(A.accepts)ᶜ` cannot be accepted by any nondeterministic finite
automaton (NFA) with fewer than `2^{c n}` states?

Conventions:
* Automata are Mathlib `NFA Bool (Fin n)` (no `ε`-transitions; arbitrary start and accept
  state sets).
* A run of `A` on word `w : List Bool` is a list of states `rs : List (Fin n)` of length
  `w.length + 1` starting in `A.start`, ending in `A.accept`, and following `A.step` on
  each input letter.
* `IsUFA A` requires that every word `w : List Bool` has at most one accepting run (so
  distinct start states yielding accepting runs are also forbidden).
* Complement language equality is `B.accepts = (A.accepts)ᶜ` using Mathlib's `NFA.accepts`.
* `main` states the affirmative answer (existence of `c > 0` with infinitely many `n`).
  (A proof of either `main` or its negation resolves the problem.)
-/

namespace OMA.S_ufa_complement_exponential

/-- `rs` is an accepting run of `A` on input word `w`. -/
def IsAcceptingRun {n : ℕ} (A : NFA Bool (Fin n)) (w : List Bool) (rs : List (Fin n)) : Prop :=
  ∃ (h : rs.length = w.length + 1),
    rs[0]'(by omega) ∈ A.start ∧
    rs[w.length]'(by omega) ∈ A.accept ∧
    ∀ i : ℕ, ∀ hi : i < w.length,
      rs[i + 1]'(by omega) ∈ A.step (rs[i]'(by omega)) (w[i]'hi)

/-- An NFA is unambiguous (UFA) if every word admits at most one accepting run. -/
def IsUFA {n : ℕ} (A : NFA Bool (Fin n)) : Prop :=
  ∀ (w : List Bool) (r₁ r₂ : List (Fin n)),
    IsAcceptingRun A w r₁ → IsAcceptingRun A w r₂ → r₁ = r₂

/-- Is there `c > 0` such that infinitely often some `n`-state binary UFA requires at least
`2^{c n}` states in any NFA accepting its complement? (A proof of either this statement or
its negation resolves the problem.) -/
theorem main :
    ∃ c : ℝ, 0 < c ∧
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        ∃ A : NFA Bool (Fin n),
          IsUFA A ∧
          ∀ (m : ℕ) (B : NFA Bool (Fin m)),
            B.accepts = A.acceptsᶜ →
            (2 : ℝ) ^ (c * (n : ℝ)) ≤ (m : ℝ) := by
  sorry

end OMA.S_ufa_complement_exponential
