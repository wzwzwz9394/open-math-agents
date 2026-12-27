import OMAStatements.S_oeis_a300286
import Mathlib

-- Reduction oeis-a300286.R2: generalized Syracuse orbits repeat a term.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- THE CONCLUSION IS PIGEONHOLE AND NOTHING ELSE, SO THE GLUE OWNS IT. "Some term repeats" is not a
-- dynamical statement: for a map on the naturals, an orbit repeats a term precisely when it is
-- BOUNDED, because an injective orbit inside a finite initial segment cannot exist. My glue proves
-- that implication - it builds the map from ℕ into Fin (M+1) and applies finite pigeonhole - so
-- neither step below mentions a repetition, an index pair, or the orbit's eventual cycle. What is
-- left is the real question: why is the orbit bounded at all?
--
-- WHERE THE GROWTH COMES FROM, AND HENCE WHERE THE CUT GOES. The map sends even `x` to `x/2`, an
-- odd PRIME `x` to `p*x+1`, and an odd composite `x` to `3*x+1`. There are therefore two separate
-- engines of growth, and they are not the same difficulty. The `3*x+1` branch is the Collatz
-- engine: hard, but with a century of heuristics and the familiar `3/4` drift per two steps. The
-- `p*x+1` branch is unique to this problem and unbounded in strength - taking `p` enormous makes a
-- single prime visit multiply the value by as much as one likes - so no drift argument can survive
-- a prime visit. Any proof must therefore first show that prime visits STOP, and then control a
-- prime-free orbit. That is exactly the split: H1 says the visits stop, H2 says what happens after.
--
-- WHY H1 IS PLAUSIBLE EVEN THOUGH IT LOOKS LIKE THE WHOLE PROBLEM. After a prime visit the value
-- `p*x+1` is even (both `p` and `x` are odd), so the orbit immediately halves, and for the
-- numbers that actually occur the chance of landing on a prime again falls like `1/log`: the
-- expected number of further prime visits from height `H` is on the order of the number of odd
-- values visited divided by `log H`, which is finite as soon as the orbit does not grow
-- geometrically. H1 is the statement that this heuristic is right; it is the step where the
-- special structure of this sequence lives, and it is genuinely weaker than boundedness.
--
-- NOTE ON THE SMALL CASES, so a prover does not waste time: `1` is odd and composite, giving
-- `1 → 4 → 2 → 1`, so every orbit that reaches `1` is already periodic with no primes in it, and
-- `0` is fixed. The hard orbits are those that keep meeting primes, and `p = 2` is the one
-- parameter where `p*x+1` is odd, so the halving after a prime visit does not happen there - that
-- case deserves separate attention inside H1.

namespace OMA.R_oeis_a300286_R2

open OMA.S_oeis_a300286

/-- **Prime visits stop.** For every prime parameter `p` and every odd starting value, the orbit
meets only finitely many primes: past some index, no term is prime.

This is where the special structure of the map lives. A prime term is multiplied by `p`, which for
large `p` destroys any averaging argument, so a proof of boundedness must first know that such
visits are finite in number. For odd `p` the value `p*x+1` is even and the orbit halves at once,
and the density of primes among the visited values decays like `1/log`, so finitely many visits is
what one expects; the parameter `p = 2` is the exception, since there `p*x+1 = 2*x+1` is odd again,
and that case is the sharp end of this step. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ n : ℕ, ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ¬ ((step p)^[t] (2 * n + 1)).Prime

/-- **Prime-free orbits are bounded.** If no term of the orbit of `x` is prime, the orbit stays
below some bound.

With primes excluded the map is `x ↦ x/2` on even numbers and `x ↦ 3*x+1` on odd ones: this is the
Collatz map restricted to composite odd values, and the claim is the Collatz-style boundedness
statement for it, not the full convergence to `1`. Boundedness is strictly weaker than convergence
and is all the glue needs. The orbit of `1` is `1 → 4 → 2 → 1`, prime-free and bounded, which is
the model case; the content is that no prime-free orbit escapes to infinity. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ x : ℕ, (∀ t : ℕ, ¬ ((step p)^[t] x).Prime) →
    ∃ B : ℕ, ∀ t : ℕ, (step p)^[t] x ≤ B

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a300286.main := by
  intro h1 h2 p hp n
  obtain ⟨T, hT⟩ := h1 p hp n
  set x := 2 * n + 1 with hx
  -- the orbit from index `T` meets no prime, so H2 bounds it
  have hfree : ∀ t : ℕ, ¬ ((step p)^[t] ((step p)^[T] x)).Prime := by
    intro t
    rw [← Function.iterate_add_apply]
    exact hT (t + T) (Nat.le_add_left T t)
  obtain ⟨B, hB⟩ := h2 p hp ((step p)^[T] x) hfree
  -- the first `T` terms are finitely many, so the whole orbit is bounded
  set C : ℕ := ((Finset.range T).image fun t => (step p)^[t] x).sup id with hC
  have hsmall : ∀ t : ℕ, t < T → (step p)^[t] x ≤ C := by
    intro t ht
    exact Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (Finset.mem_range.mpr ht))
  have hall : ∀ t : ℕ, (step p)^[t] x ≤ max B C := by
    intro t
    rcases lt_or_ge t T with ht | ht
    · exact le_max_of_le_right (hsmall t ht)
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + T := ⟨t - T, by omega⟩
      rw [Function.iterate_add_apply]
      exact le_max_of_le_left (hB s)
  -- pigeonhole: an orbit inside a finite set repeats
  set M := max B C with hM
  obtain ⟨i, j, hij, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun t : ℕ => (⟨(step p)^[t] x, Nat.lt_succ_of_le (hall t)⟩ : Fin (M + 1)))
  have hval : (step p)^[i] x = (step p)^[j] x := congrArg Fin.val heq
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, h, hval⟩
  · exact ⟨j, i, h, hval.symm⟩

end OMA.R_oeis_a300286_R2
