import FormalConjectures.Wikipedia.Bunyakovsky

-- Reduction Bunyakovsky.bunyakovsky_conjecture.R2 of the Bunyakovsky conjecture
-- (Schinzel-Sierpinski shift-invariance and existence-to-infinitude reduction):
-- Eliminates Infinite and .natAbs by shifting f to g(X) = f(X + N) for arbitrarily large N
-- where g preserves BunyakovskyCondition and SchinzelCondition and is strictly positive on ℕ.

namespace OMA.R_Bunyakovsky_bunyakovsky_conjecture_R2

open Polynomial

/-- **Schinzel-Sierpinski shift-invariance and eventual strict positivity.**
For every integer polynomial `f` satisfying `BunyakovskyCondition f` and `SchinzelCondition {f}`
and every threshold `K : ℕ`, there exist a shift `N ≥ K` and a polynomial `g : ℤ[X]` (namely
`f.comp (X + C (N : ℤ))`) such that:
1. `BunyakovskyCondition g` (degree, irreducibility, and positive leading coefficient are preserved
   by the translation automorphism `X ↦ X + N`);
2. `SchinzelCondition {g}` (admissibility modulo every prime `p` is preserved by shifting);
3. `g` is strictly positive on all of `ℕ` (`∀ m : ℕ, 0 < g.eval (m : ℤ)`); and
4. `g.eval (m : ℤ) = f.eval ((m + N : ℕ) : ℤ)` for all `m : ℕ`. -/
def H1 : Prop :=
  ∀ (f : ℤ[X]), BunyakovskyCondition f → SchinzelCondition {f} →
    ∀ K : ℕ, ∃ (N : ℕ) (g : ℤ[X]),
      K ≤ N ∧
      BunyakovskyCondition g ∧
      SchinzelCondition {g} ∧
      (∀ m : ℕ, 0 < g.eval (m : ℤ)) ∧
      (∀ m : ℕ, g.eval (m : ℤ) = f.eval ((m + N : ℕ) : ℤ))

/-- **Single-prime existence for strictly positive Bunyakovsky-Schinzel polynomials.**
Every integer polynomial `g` satisfying `BunyakovskyCondition g`, `SchinzelCondition {g}`, and
`∀ m : ℕ, 0 < g.eval (m : ℤ)` takes at least one positive prime value on `ℕ`.

Given `H1`, this hypothesis is logically equivalent to the full Bunyakovsky conjecture while
completely eliminating both `Infinite` and `.natAbs`. -/
def H2 : Prop :=
  ∀ (g : ℤ[X]), BunyakovskyCondition g → SchinzelCondition {g} →
    (∀ m : ℕ, 0 < g.eval (m : ℤ)) →
    ∃ m q : ℕ, q.Prime ∧ g.eval (m : ℤ) = (q : ℤ)

theorem main : H1 → H2 → type_of% @Bunyakovsky.bunyakovsky_conjecture := by
  intro h1 h2 f hf
  obtain ⟨hb, hs⟩ := hf
  apply Set.infinite_coe_iff.mpr
  apply Set.infinite_of_forall_exists_gt
  intro K
  obtain ⟨N, g, hKN, hgb, hgs, hgpos, hgeval⟩ := h1 f hb hs (K + 1)
  obtain ⟨m, q, hqprime, hqeq⟩ := h2 g hgb hgs hgpos
  refine ⟨m + N, ?_, by omega⟩
  change (f.eval ((m + N : ℕ) : ℤ)).natAbs.Prime
  rw [← hgeval m, hqeq, Int.natAbs_natCast]
  exact hqprime

end OMA.R_Bunyakovsky_bunyakovsky_conjecture_R2
