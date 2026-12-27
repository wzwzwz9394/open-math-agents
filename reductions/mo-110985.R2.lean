import OMAStatements.S_mo_110985
import Mathlib

-- Reduction mo-110985.R2: is there an exotic `S² × S²`?
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- YOU NEVER HAVE TO KNOW WHICH COPY IS THE STANDARD ONE. Every construction in this subject produces
-- a FAMILY of smooth four-manifolds that are pairwise non-diffeomorphic and all homeomorphic to the
-- same topological manifold; it does not produce a manifold labelled "exotic". Identifying which
-- member is the standard `S² × S²` is a separate and often harder matter than showing the members
-- differ. The pigeonhole in my glue removes that burden entirely: if two manifolds are homeomorphic to
-- `S² × S²` and NOT diffeomorphic to each other, then at least one of them is not diffeomorphic to
-- `S² × S²` - because diffeomorphisms compose, so if both were standard they would be diffeomorphic to
-- one another. The glue does exactly this case analysis and hands back whichever copy is exotic.
--
-- THAT MATCHES THE LITERATURE'S OUTPUT FORMAT. The claimed constructions - Akhmedov and Park's
-- preprint on exotic `S² × S²` is the best known - assert an infinite family of mutually
-- non-diffeomorphic irreducible smooth structures on the topological manifold `S² × S²`. Their output
-- is precisely "pairwise non-diffeomorphic family", never "this one is not the standard one". A
-- reduction phrased in terms of a single exotic manifold therefore asks a prover for something no
-- construction delivers, while the pairwise form asks for what they actually produce.
--
-- THE SPLIT, AND WHAT IS KNOWN VERSUS OPEN. The first step asks only that SOME exotic pair exist in
-- this dimension and chart model: two smooth structures on one topological four-manifold that are not
-- diffeomorphic. That is established mathematics - exotic four-manifolds have been known since
-- Donaldson and Freedman - so the step is a formalisation task, though a very heavy one, since none of
-- the gauge-theoretic invariants that detect such pairs exist in Mathlib. The second step is the open
-- content: that such a pair can be realised with BOTH members homeomorphic to `S² × S²`. This is the
-- smallest-Euler-characteristic question - `S² × S²` has Euler characteristic four, the smallest for
-- which more than one smooth structure might exist - and it is listed as a major open problem; the
-- Akhmedov-Park claim remains an unpublished preprint whose status is disputed, and recent work
-- discusses candidate manifolds that turn out to be standard.
--
-- WHY NOT USE AN INVARIANT, as the existing R1 does with smooth torus actions: that route needs the
-- invariant to be both expressible and computable on the candidate, and for `S² × S²` the only
-- invariants known to distinguish smooth structures are Seiberg-Witten-theoretic. R1's choice of
-- effective smooth `T²`-actions is a clever expressible surrogate, but it commits the prover to
-- constructing a manifold with no such action, which no published construction provides. This
-- reduction asks for nothing beyond what the constructions already output.

namespace OMA.R_mo_110985_R2

open OMA.S_mo_110985
open scoped Manifold ContDiff

/-- **Some exotic pair exists in this dimension.** There are two smooth four-manifolds on this chart
model that are homeomorphic to each other but not diffeomorphic.

Established mathematics, not an open problem: exotic smooth structures on four-manifolds have been
known since the work of Donaldson and Freedman, and infinite families are standard. It is a step here
only because formalising one requires gauge-theoretic invariants that Mathlib does not have - so this
is a formalisation task of real size, and it is stated in the weakest useful form, with no constraint
on the underlying topological type. -/
def H1 : Prop :=
  ∃ (M₁ : Type) (t₁ : TopologicalSpace M₁),
    letI := t₁
    ∃ a₁ : ChartedSpace ChartModel M₁,
      letI := a₁
      ∃ (M₂ : Type) (t₂ : TopologicalSpace M₂),
        letI := t₂
        ∃ a₂ : ChartedSpace ChartModel M₂,
          letI := a₂
          IsManifold SmoothModel ∞ M₁ ∧ IsManifold SmoothModel ∞ M₂ ∧
            Nonempty (M₁ ≃ₜ M₂) ∧
            ¬ Nonempty (Diffeomorph SmoothModel SmoothModel M₁ M₂ ∞)

/-- **Realising an exotic pair on `S² × S²`.** If an exotic pair exists at all, one exists whose two
members are both homeomorphic to `S² × S²`.

The open content, and the whole difficulty: pushing an exotic pair down to Euler characteristic four.
Note what is NOT asked - neither member need be identified as the standard `S² × S²`; only that they
are homeomorphic to it and not diffeomorphic to each other, which is exactly the form in which the
constructions in the literature state their conclusions. My glue converts that into the target. -/
def H2 : Prop :=
  (∃ (M₁ : Type) (t₁ : TopologicalSpace M₁),
      letI := t₁
      ∃ a₁ : ChartedSpace ChartModel M₁,
        letI := a₁
        ∃ (M₂ : Type) (t₂ : TopologicalSpace M₂),
          letI := t₂
          ∃ a₂ : ChartedSpace ChartModel M₂,
            letI := a₂
            IsManifold SmoothModel ∞ M₁ ∧ IsManifold SmoothModel ∞ M₂ ∧
              Nonempty (M₁ ≃ₜ M₂) ∧
              ¬ Nonempty (Diffeomorph SmoothModel SmoothModel M₁ M₂ ∞)) →
    ∃ (M₁ : Type) (t₁ : TopologicalSpace M₁),
      letI := t₁
      ∃ a₁ : ChartedSpace ChartModel M₁,
        letI := a₁
        ∃ (M₂ : Type) (t₂ : TopologicalSpace M₂),
          letI := t₂
          ∃ a₂ : ChartedSpace ChartModel M₂,
            letI := a₂
            IsManifold SmoothModel ∞ M₁ ∧ IsManifold SmoothModel ∞ M₂ ∧
              Nonempty (M₁ ≃ₜ (SphereTwo × SphereTwo)) ∧
              Nonempty (M₂ ≃ₜ (SphereTwo × SphereTwo)) ∧
              ¬ Nonempty (Diffeomorph SmoothModel SmoothModel M₁ M₂ ∞)

theorem main : H1 → H2 → type_of% @OMA.S_mo_110985.main := by
  intro h1 h2
  obtain ⟨M₁, t₁, a₁, M₂, t₂, a₂, s₁, s₂, hh₁, hh₂, hnd⟩ := h2 h1
  by_cases hstd : Nonempty (Diffeomorph SmoothModel SmoothModel M₁ (SphereTwo × SphereTwo) ∞)
  · -- `M₁` is standard, so `M₂` must be the exotic one
    refine ⟨M₂, t₂, a₂, s₂, hh₂, ?_⟩
    rintro ⟨d₂⟩
    exact hnd ⟨hstd.some.trans d₂.symm⟩
  · exact ⟨M₁, t₁, a₁, s₁, hh₁, hstd⟩

end OMA.R_mo_110985_R2
