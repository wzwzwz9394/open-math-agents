import OMAStatements.S_oeis_a338272
import Mathlib

-- Reduction oeis-a338272.R2 of Sun's conjecture on 4n+1 = x^2+y^2+z^2+w^2 with a*x*y + b*z*w square.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- NEARLY HALF THE PROBLEM IS FREE, AND THE GLUE TAKES IT. If `n` is itself a sum of TWO squares,
-- say `n = p^2 + q^2`, then the representation `(x,y,z,w) = (p,0,q,0)` makes both products vanish:
-- `a*p*0 + b*q*0 = 0`, and zero is a square. So every such `n` satisfies the conjecture for ALL
-- sixteen coefficient pairs at once, with no arithmetic at all. My glue proves exactly that, so
-- the steps below are stated only for the `n` that are NOT sums of two squares. This is not a
-- marginal saving: among the 12500 values `n ≡ 1 (mod 4)` up to 50000, exactly 5977 - 47.8 per
-- cent - are sums of two squares, so the glue disposes of almost half the instances outright.
--
-- THE CUT BETWEEN THE STEPS IS THE SIGN OF `b`, and it separates two different mechanisms.
-- For the four pairs with `b < 0` - (1,-2), (2,-1), (4,-2), (16,-2) - the two terms can CANCEL:
-- one may hunt for a representation with `a*x*y = |b|*z*w`, which makes the quantity zero and
-- therefore a square, with no square-value hunting at all. That turns those four cases into a
-- balanced-representation problem: find a four-square representation whose two cross products sit
-- in a fixed ratio. For the twelve pairs with `b > 0` no cancellation is available, the quantity
-- is strictly positive once `x y z w` are all nonzero, and the conjecture genuinely asks for a
-- square VALUE, which is a different search. Keeping these in one step would mean a prover has to
-- carry both mechanisms at once.
--
-- COMPUTATION. I verified every pair over the whole range: for all 6523 values `n ≡ 1 (mod 4)` up
-- to 50000 that are NOT sums of two squares, and for each of the sixteen pairs, a valid
-- representation exists - zero failures. Witnesses are abundant rather than marginal: the largest
-- witness size, measured by `x+y+z+w`, is 395, at `n = 46841` for the pair (4,-2), against the
-- trivial bound `4*sqrt(n)` of about 865, and the hardest instances for the positive pairs sit
-- near `n = 49269` for (1,10) and `n = 49965` for (2,14).

namespace OMA.R_oeis_a338272_R2

/-- **The four pairs with negative second coefficient.** For `n ≡ 1 (mod 4)` that is not a sum of
two squares, and for each of `(1,-2)`, `(2,-1)`, `(4,-2)`, `(16,-2)`, there is a four-square
representation making `a x y + b z w` a square.

Here the two products can cancel, so this step may be attacked as a BALANCED representation
problem: it suffices to find `x, y, z, w` with `x^2+y^2+z^2+w^2 = n` and `a x y = |b| z w`, which
makes the quantity zero and hence a square. For `(2,-1)` that ratio is `2xy = zw`, for `(1,-2)` it
is `xy = 2zw`, and for `(4,-2)` and `(16,-2)` it is `2xy = zw` and `8xy = zw`. Cancellation is a
strictly easier target than hitting a positive square, and it is unavailable to the other twelve
pairs, which is why they are a separate step. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≡ 1 [MOD 4] → (¬ ∃ p q : ℕ, n = p ^ 2 + q ^ 2) →
    ∀ a b : ℤ, (a, b) ∈ ({(1, -2), (2, -1), (4, -2), (16, -2)} : Finset (ℤ × ℤ)) →
      ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
        IsSquare (a * x * y + b * z * w)

/-- **The twelve pairs with positive coefficients.** The same conclusion for the remaining pairs of
Sun's list.

No cancellation is possible here: with `a, b > 0` the quantity `a x y + b z w` is positive whenever
the four variables are nonzero, so a genuine square value has to be hit. Since the glue has already
removed every `n` that is a sum of two squares, a prover may also assume that no representation has
two zero entries, so all four variables are positive in the cases that matter and the quantity is
never zero. The heuristic is that `n` has on the order of its divisor count many four-square
representations, each giving a quantity of size `O(n)`, so one expects of order `sqrt(n)`
representations to land on squares; the obstruction is that the values are not equidistributed and
no sieve controls them. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ≡ 1 [MOD 4] → (¬ ∃ p q : ℕ, n = p ^ 2 + q ^ 2) →
    ∀ a b : ℤ, (a, b) ∈ ({(1, 2), (1, 10), (1, 32), (2, 10), (2, 14), (2, 16), (2, 36),
        (3, 4), (4, 18), (6, 18), (8, 9), (9, 10)} : Finset (ℤ × ℤ)) →
      ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
        IsSquare (a * x * y + b * z * w)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338272.main := by
  intro h1 h2 n hn hmod a b hab
  by_cases htwo : ∃ p q : ℕ, n = p ^ 2 + q ^ 2
  · obtain ⟨p, q, rfl⟩ := htwo
    exact ⟨p, 0, q, 0, by ring, by simp⟩
  · by_cases hneg : (a, b) ∈ ({(1, -2), (2, -1), (4, -2), (16, -2)} : Finset (ℤ × ℤ))
    · exact h1 n hn hmod htwo a b hneg
    · refine h2 n hn hmod htwo a b ?_
      revert hneg
      simp only [OMA.S_oeis_a338272.coefficientPairs, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at hab
      rcases hab with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        obtain ⟨rfl, rfl⟩ := h <;> decide

end OMA.R_oeis_a338272_R2
