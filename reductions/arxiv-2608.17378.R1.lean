import OMAStatements.S_arxiv_2608_17378
import Mathlib

-- Reduction arxiv-2608.17378.R1 of the non-vanishing criterion for double Schubert structure
-- constants.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- THE EASY HALF OF THE EQUIVALENCE IS PROVED HERE, not assumed. Two elementary observations do it.
-- First, single support implies double support: the ordinary coefficient is the constant term of
-- the equivariant one, so a nonzero constant term forces a nonzero polynomial. Second, when
-- single support holds, the right-hand side of the conjecture is witnessed by the trivial reduced
-- factorisations u = 1 · u and v = 1 · v, which are reduced because the identity permutation has
-- no inversions: taking a = c = 1, b = u, d = v turns both required single-support conditions
-- into the one we already have. So on the locus where the ordinary structure constant is nonzero
-- the equivalence holds outright, in BOTH directions, and the glue below proves it.
--
-- WHAT REMAINS. The conjecture's content is entirely about triples (u, v, w) whose ORDINARY
-- structure constant vanishes while the equivariant one need not: that is where a nonzero
-- equivariant coefficient has to be explained by reduced factorisations of u and v producing two
-- genuinely different ordinary non-vanishings. Both steps below are therefore stated with the
-- extra hypothesis that single support fails, which is strictly weaker than the corresponding
-- half of the conjecture and removes the entire generic case from each of them. H1 is the
-- forward direction on that locus and H2 the backward direction; neither is vacuous, since the
-- vanishing of the ordinary constant is exactly the interesting combinatorial situation - for
-- Grassmannian u, v it is governed by the Littlewood-Richardson rule and happens whenever the
-- corresponding skew tableau count is zero while the equivariant Knutson-Tao puzzle count is not.

namespace OMA.R_arxiv_2608_17378_R1

open OMA.S_arxiv_2608_17378

/-- **The forward direction, where the ordinary constant vanishes.** If the ordinary structure
constant of `u · v` at `w` is zero but the equivariant one is not, then `u` and `v` admit reduced
factorisations `u = a b` and `v = c d` for which both `u · d` and `b · v` have nonzero ordinary
constant at `w`.

This is the substantive half: it asserts that an equivariant non-vanishing is always certified by
a pair of ordinary non-vanishings after peeling reduced factors off `u` and `v`. The generic case,
where the ordinary constant of `u · v` itself is nonzero, is excluded because the glue settles it
with the trivial factorisations. -/
def H1 : Prop :=
  ∀ (n : ℕ) (u v w : Perm n), ¬ singleSupport u v w → doubleSupport u v w →
    ∃ a b c d : Perm n,
      IsReducedProduct a b u ∧ IsReducedProduct c d v ∧
        singleSupport u d w ∧ singleSupport b v w

/-- **The backward direction, where the ordinary constant vanishes.** If the ordinary structure
constant of `u · v` at `w` is zero, and `u = a b`, `v = c d` are reduced factorisations with both
`u · d` and `b · v` having nonzero ordinary constant at `w`, then the equivariant structure
constant of `u · v` at `w` is nonzero.

This is the converse on the same locus. It is the direction that must produce an equivariant
coefficient out of two ordinary ones, so a proof has to exhibit the coefficient rather than merely
bound a support; again the generic case is excluded, since there single support already gives
double support. -/
def H2 : Prop :=
  ∀ (n : ℕ) (u v w : Perm n), ¬ singleSupport u v w →
    (∃ a b c d : Perm n,
      IsReducedProduct a b u ∧ IsReducedProduct c d v ∧
        singleSupport u d w ∧ singleSupport b v w) →
    doubleSupport u v w

private lemma double_of_single {n : ℕ} {u v w : Perm n} (h : singleSupport u v w) :
    doubleSupport u v w := by
  obtain ⟨c, hexp, hne⟩ := h
  refine ⟨c, hexp, ?_⟩
  intro hc
  apply hne
  rw [hc]
  simp

private lemma inversionLength_one {n : ℕ} : inversionLength (1 : Perm n) = 0 := by
  unfold inversionLength
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨a, b⟩ -
  simp only [Equiv.Perm.coe_one, id_eq, not_and, not_lt]
  intro hab
  exact hab.le

private lemma isReducedProduct_one_left {n : ℕ} (u : Perm n) : IsReducedProduct 1 u u := by
  refine ⟨one_mul u, ?_⟩
  rw [inversionLength_one, Nat.zero_add]

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2608_17378.main := by
  intro h1 h2 n u v w
  by_cases hs : singleSupport u v w
  · refine ⟨fun _ => ⟨1, u, 1, v, isReducedProduct_one_left u, isReducedProduct_one_left v, hs, hs⟩,
      fun _ => double_of_single hs⟩
  · exact ⟨h1 n u v w hs, h2 n u v w hs⟩

end OMA.R_arxiv_2608_17378_R1
