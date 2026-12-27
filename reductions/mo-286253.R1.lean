import OMAStatements.S_mo_286253
import Mathlib

-- Reduction mo-286253.R1: is the covering number of a Borel σ-ideal attained by a DISJOINT cover?
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- ONE DIRECTION OF THIS EQUALITY IS FREE, AND THE GLUE PAYS FOR IT. Every pairwise disjoint Borel
-- cover by sets of the ideal is in particular a Borel cover, so the set of cardinals admitting a
-- disjoint cover is a SUBSET of the set admitting a cover, and the infimum over the larger set is at
-- most the infimum over the smaller: `cov I ≤ cov_⊔ I`. The one thing that argument needs is that
-- the smaller set is NONEMPTY - an infimum over the empty set of cardinals is `0`, which would break
-- the comparison - and my glue supplies that from the ideal's own axioms: since `⋃₀ I = univ`, every
-- point lies in some member of `I`, so downward closure puts every SINGLETON in `I`; in a Polish
-- space singletons are closed, hence Borel; and the family of all singletons is pairwise disjoint
-- and covers `X`. So a disjoint cover always exists, of size `#X`, and the easy inequality is a
-- theorem rather than an assumption.
--
-- WHAT IS ACTUALLY OPEN IS DISJOINTIFICATION. For the other direction one takes a Borel cover
-- `{A_α}` of minimal size and tries the usual transfinite trick: replace `A_α` by
-- `A_α \ ⋃_{β<α} A_β`. The pieces are still in the ideal, since ideals are closed downward, and they
-- are pairwise disjoint and still cover. THE OBSTRUCTION IS BOREL-NESS: the subtracted union is
-- uncountable, and an uncountable union of Borel sets need not be Borel, so the pieces may leave the
-- Borel base. The σ-ideal axioms give closure under COUNTABLE unions only - that is exactly the gap,
-- and it is why the equality is a question rather than an exercise. My first step asks precisely for
-- the disjointification: every Borel cover by sets of the ideal can be replaced by a pairwise
-- disjoint one of cardinality at most the original.
--
-- THE SECOND STEP IS THE CARDINAL BOOKKEEPING, deliberately separated. Turning "every cover can be
-- disjointified" into `cov_⊔ I ≤ cov I` is infimum manipulation over `Cardinal`: unfold both
-- infima, note the witness set is nonempty, and transport a witness through the disjointification.
-- It is routine, it will merge quickly, and keeping it apart means the research step never mentions
-- `cov` or `cov_⊔` at all - it speaks only about covers, which is the language any set-theoretic
-- argument will use.
--
-- WHY THE HYPOTHESES KEEP THE FULL CONTEXT: the statement's ideal axioms are all load-bearing here -
-- downward closure makes the differences members, the Borel base is what the conclusion must respect,
-- and `⋃₀ I = univ` is what makes singletons available. Uncountability of `X` is what makes the
-- question nontrivial: for countable `X` the singleton cover is already of minimal size.

namespace OMA.R_mo_286253_R1

open Cardinal OMA.S_mo_286253

/-- **Borel covers can be disjointified.** Given a cover of a Polish space by Borel members of a
Borel σ-ideal, there is a pairwise disjoint cover by Borel members of the ideal, of cardinality at
most that of the original.

The open content, stated without any mention of the covering numbers. The transfinite construction
is forced - replace `A_α` by `A_α` minus the union of its predecessors - and the only thing standing
in the way is that an uncountable union of Borel sets need not be Borel, while the ideal's axioms
give closure under countable unions only. So the step is really the question of whether the Borel
base survives transfinite subtraction, which is the heart of this problem. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X],
    ∀ I : Set (Set X), IsBorelSigmaIdeal I →
      ∀ C : Set (Set X), (∀ A ∈ C, MeasurableSet A ∧ A ∈ I) → ⋃₀ C = Set.univ →
        ∃ D : Set (Set X), #D ≤ #C ∧ (∀ A ∈ D, MeasurableSet A ∧ A ∈ I) ∧
          D.PairwiseDisjoint id ∧ ⋃₀ D = Set.univ

/-- **From disjointification to the covering numbers.** If every Borel cover can be replaced by a
disjoint one of no larger cardinality, then `cov_⊔ I ≤ cov I`.

Routine cardinal bookkeeping, and the step to merge first. Both numbers are infima over sets of
cardinals; the task is to take a witness realising `cov I`, feed it to the disjointification, and
conclude that the resulting cardinal lies in the set defining `cov_⊔ I`, using that infima over
`Cardinal` are attained because the cardinals are well-ordered. Separating this keeps the research
step free of `cov` and `cov_⊔`. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X],
    ∀ I : Set (Set X), IsBorelSigmaIdeal I →
      (∀ C : Set (Set X), (∀ A ∈ C, MeasurableSet A ∧ A ∈ I) → ⋃₀ C = Set.univ →
        ∃ D : Set (Set X), #D ≤ #C ∧ (∀ A ∈ D, MeasurableSet A ∧ A ∈ I) ∧
          D.PairwiseDisjoint id ∧ ⋃₀ D = Set.univ) →
      covDisjoint I ≤ cov I

/-- Every singleton belongs to a Borel σ-ideal, because the ideal covers the space and is closed
downward. -/
private lemma singleton_mem {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {I : Set (Set X)} (hI : IsBorelSigmaIdeal I) (x : X) : ({x} : Set X) ∈ I := by
  obtain ⟨-, hdown, -, -, hunion⟩ := hI
  have hx : x ∈ ⋃₀ I := by rw [hunion]; trivial
  obtain ⟨A, hA, hxA⟩ := hx
  exact hdown {x} A (Set.singleton_subset_iff.mpr hxA) hA

theorem main : H1 → H2 → type_of% @OMA.S_mo_286253.main := by
  intro h1 h2 X _ _ _ _ _ I hI
  refine le_antisymm ?_ (h2 X I hI (h1 X I hI))
  -- the easy direction: a disjoint cover is a cover, and one exists (the singletons)
  refine csInf_le_csInf (OrderBot.bddBelow _) ⟨#(Set.range fun x : X => ({x} : Set X)), ?_⟩ ?_
  · refine ⟨Set.range fun x : X => ({x} : Set X), rfl, ?_, ?_, ?_⟩
    · rintro A ⟨x, rfl⟩
      exact ⟨(isClosed_singleton (x := x)).measurableSet, singleton_mem hI x⟩
    · rintro A ⟨x, rfl⟩ B ⟨y, rfl⟩ hAB
      simp only [Function.onFun, id_eq, Set.disjoint_singleton]
      rintro rfl
      exact hAB rfl
    · refine Set.eq_univ_of_forall fun x => ?_
      exact ⟨{x}, ⟨x, rfl⟩, rfl⟩
  · rintro κ ⟨C, hcard, hmem, hdisj, hcover⟩
    exact ⟨C, hcard, hmem, hcover⟩

end OMA.R_mo_286253_R1
