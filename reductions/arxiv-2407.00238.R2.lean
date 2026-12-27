import OMAStatements.S_arxiv_2407_00238
import Mathlib

-- Reduction arxiv-2407.00238.R2: Conjecture 7.2 split into upper and lower braid-index bounds.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- A BRAID INDEX IS AN INFIMUM, AND THE TWO INEQUALITIES ARE DIFFERENT MATHEMATICS. Here
-- `braidIndex` is Yamada's characterisation: the infimum of the number of Seifert circles over all
-- diagrams oriented-isotopic to the link. An equality `braidIndex = b` therefore packages two
-- statements that are proved by entirely unrelated means, and every paper in this area proves them
-- separately:
--   * `braidIndex ≤ b` is a CONSTRUCTION. One exhibits one diagram with exactly `b` Seifert
--     circles, by Vogel's algorithm or by braiding the standard pretzel diagram strip by strip. It
--     is finite, explicit work and needs no invariant at all.
--   * `b ≤ braidIndex` is an OBSTRUCTION. One rules out every diagram with fewer circles, which no
--     construction can do; in practice it comes from the Morton-Franks-Williams inequality, that
--     the breadth of the HOMFLY polynomial in its framing variable bounds the braid index from
--     below, together with a computation of the HOMFLY polynomial of the family. The conjecture is
--     interesting precisely because MFW is not always sharp, and these families are claimed to be
--     cases where it is.
-- Splitting an equality into `≤` and `≥` is not bookkeeping when the two directions are proved by
-- construction and by obstruction respectively: it separates a finite diagram manipulation from a
-- polynomial-invariant estimate.
--
-- THE SPLIT ALSO KEEPS THE TWO FAMILIES APART, since they are different claims: the larger family
-- `(m, -(m+1), 2a₁, …, 2a_r)` with `1 < m` and some `aᵢ ≤ m`, whose index is `2 + Σaᵢ`, and the
-- exceptional family `(1, -3, 2a₁, …, 2a_r, 4, 2)` with index `1 + Σ(a ++ [2,1])`. Note the
-- exceptional family's index is ONE more than the sum pattern of the larger family, which is why
-- it is listed as exceptional and why no uniform argument covers both.
--
-- EACH STEP COVERS A FAMILY AND ITS MIRROR TOGETHER, deliberately. Mirroring a pretzel link
-- negates every strip's crossing count, and the braid index is invariant under mirror image - the
-- mirror of a closed braid on `k` strands is a closed braid on `k` strands - so the mirrored case
-- is not a separate difficulty, only a separate diagram. Keeping it in the same step avoids
-- creating a step whose content duplicates its sibling's.

namespace OMA.R_arxiv_2407_00238_R2

open OMA.S_arxiv_2407_00238

/-- **Upper bound for the larger family.** Every oriented standard pretzel diagram of
`(m, -(m+1), 2a₁, …, 2a_r)`, or of its mirror, admits a diagram with at most `2 + Σaᵢ` Seifert
circles.

This is the constructive half: braid the standard diagram and count. The two half-twisted strips
`m` and `-(m+1)` contribute the `2`, and each even strip `2aᵢ` contributes `aᵢ` circles. No
invariant is needed; the work is to produce one explicit oriented-isotopic diagram and compute
`seifertCircles` for it, which is a finite computation once the diagram is written down. -/
def H1 : Prop :=
  ∀ (m : ℕ) (a : List ℕ), 1 < m → (∀ k ∈ a, 1 < k) → (∃ k ∈ a, k ≤ m) →
    ∀ (v c : ℕ) (D : Diagram v c),
      (IsPretzelDiagram D (largerFamily m a) ∨
        IsPretzelDiagram D (mirrorStrips (largerFamily m a))) →
      braidIndex D.link ≤ 2 + a.sum

/-- **Lower bound for the larger family.** No diagram of `(m, -(m+1), 2a₁, …, 2a_r)`, or of its
mirror, has fewer than `2 + Σaᵢ` Seifert circles.

This is the obstruction half, and the real content. A lower bound on an infimum over ALL isotopic
diagrams cannot be obtained by exhibiting diagrams; it needs an invariant. The standard tool is the
Morton-Franks-Williams inequality - the `v`-breadth of the HOMFLY polynomial plus one bounds the
braid index below - so a proof factors through a computation of the HOMFLY polynomial of this
family and a verification that MFW is sharp on it. Sharpness is exactly what makes the conjecture
nontrivial, since MFW fails to be sharp for many links. -/
def H2 : Prop :=
  ∀ (m : ℕ) (a : List ℕ), 1 < m → (∀ k ∈ a, 1 < k) → (∃ k ∈ a, k ≤ m) →
    ∀ (v c : ℕ) (D : Diagram v c),
      (IsPretzelDiagram D (largerFamily m a) ∨
        IsPretzelDiagram D (mirrorStrips (largerFamily m a))) →
      2 + a.sum ≤ braidIndex D.link

/-- **Upper bound for the exceptional family.** Every oriented standard pretzel diagram of
`(1, -3, 2a₁, …, 2a_r, 4, 2)`, or of its mirror, admits a diagram with at most
`1 + Σ(a ++ [2,1])` Seifert circles.

The constructive half again, for the family the paper singles out. The index here is one larger
than the pattern of the larger family, so the braiding that works there must be modified; this is
why the family is exceptional rather than a special case. -/
def H3 : Prop :=
  ∀ a : List ℕ, (∀ k ∈ a, 2 ≤ k) →
    ∀ (v c : ℕ) (D : Diagram v c),
      (IsPretzelDiagram D (exceptionalFamily a) ∨
        IsPretzelDiagram D (mirrorStrips (exceptionalFamily a))) →
      braidIndex D.link ≤ 1 + (a ++ [2, 1]).sum

/-- **Lower bound for the exceptional family.** No diagram of `(1, -3, 2a₁, …, 2a_r, 4, 2)`, or of
its mirror, has fewer than `1 + Σ(a ++ [2,1])` Seifert circles.

The obstruction half for the exceptional family, again via Morton-Franks-Williams in practice. It
is separated from the larger family's lower bound because the HOMFLY computation differs: the
strips `(1, -3)` do not cancel in the way `(m, -(m+1))` does, which is the source of the extra
one in the index. -/
def H4 : Prop :=
  ∀ a : List ℕ, (∀ k ∈ a, 2 ≤ k) →
    ∀ (v c : ℕ) (D : Diagram v c),
      (IsPretzelDiagram D (exceptionalFamily a) ∨
        IsPretzelDiagram D (mirrorStrips (exceptionalFamily a))) →
      1 + (a ++ [2, 1]).sum ≤ braidIndex D.link

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2407_00238.main := by
  intro h1 h2 h3 h4
  refine ⟨?_, ?_⟩
  · intro m a hm hk hex
    refine ⟨?_, ?_⟩
    · intro v c D hD
      exact le_antisymm (h1 m a hm hk hex v c D (Or.inl hD)) (h2 m a hm hk hex v c D (Or.inl hD))
    · intro v c D hD
      exact le_antisymm (h1 m a hm hk hex v c D (Or.inr hD)) (h2 m a hm hk hex v c D (Or.inr hD))
  · intro a hk
    refine ⟨?_, ?_⟩
    · intro v c D hD
      exact le_antisymm (h3 a hk v c D (Or.inl hD)) (h4 a hk v c D (Or.inl hD))
    · intro v c D hD
      exact le_antisymm (h3 a hk v c D (Or.inr hD)) (h4 a hk v c D (Or.inr hD))

end OMA.R_arxiv_2407_00238_R2
