import Mathlib

/-!
# Schafer's theorem in characteristic 2: isotopic alternative division rings are isomorphic

Source: https://mathoverflow.net/questions/508118
-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

Question (MathOverflow 508118, 2026). Schafer's theorem says that two isotopic alternative division
rings are isomorphic. The standard proof (Construction 14.3.5 of Stevenson, Projective planes)
picks elements `b, c` with `f(b) = 1` and `g(c) = 1` and uses a quaternion subring containing
both. In characteristic `2` such a subring need not exist, so the asker asks whether the theorem
has a proof for alternative division rings of characteristic `2`. The answer says that the proof
can be repaired, by first changing the isotopy so that `g(1) = 1`, and that the theorem holds in
characteristic `2`.

`main` states the theorem in characteristic `2`: if `R` and `R'` are alternative division rings,
`2 = 0` in `R`, and `(f, g, h)` is an isotopy from `R` to `R'`, then `R` and `R'` are isomorphic
rings. A disproof is a pair of isotopic alternative division rings of characteristic `2` that are
not isomorphic.

Conventions:
* An alternative division ring is a ring that need not be associative: `[NonAssocRing R]` gives
  an abelian group with a biadditive multiplication and a two-sided identity `1`. On top of this
  `R` satisfies the left and right alternative laws `(x x) y = x (x y)` and `(y x) x = y (x x)`,
  has `1 ≠ 0`, and for every `a ≠ 0` and every `b` each of the equations `a x = b` and `y a = b`
  has exactly one solution.
* An isotopy from `R` to `R'` is a triple of additive bijections `f g h : R ≃+ R'` with
  `f x * g y = h (x * y)` for all `x, y`.
* `R ≃+* R'` is a bijection preserving addition and multiplication, so `Nonempty (R ≃+* R')` says
  that `R` and `R'` are isomorphic.
* Characteristic `2` is `(2 : R) = 0`. Then also `(2 : R') = 0`, because `h` is an additive
  bijection with `h 1 = f 1 * g 1`, so this is imposed only on `R`.
-/

namespace OMA.S_mo_508118

universe u

theorem main :
    ∀ (R R' : Type u) [NonAssocRing R] [NonAssocRing R'],
      (1 : R) ≠ 0 →
      (∀ x y : R, x * x * y = x * (x * y)) →
      (∀ x y : R, y * x * x = y * (x * x)) →
      (∀ a b : R, a ≠ 0 → (∃! x : R, a * x = b) ∧ ∃! y : R, y * a = b) →
      (1 : R') ≠ 0 →
      (∀ x y : R', x * x * y = x * (x * y)) →
      (∀ x y : R', y * x * x = y * (x * x)) →
      (∀ a b : R', a ≠ 0 → (∃! x : R', a * x = b) ∧ ∃! y : R', y * a = b) →
      (2 : R) = 0 →
      ∀ f g h : R ≃+ R', (∀ x y : R, f x * g y = h (x * y)) →
        Nonempty (R ≃+* R') := by
  sorry

end OMA.S_mo_508118
