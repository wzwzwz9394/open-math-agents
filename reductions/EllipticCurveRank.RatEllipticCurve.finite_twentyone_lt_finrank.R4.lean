import FormalConjectures.Wikipedia.EllipticCurveRank
import Mathlib

-- Reduction EllipticCurveRank.RatEllipticCurve.finite_twentyone_lt_finrank.R4 of the rank
-- boundedness conjecture (only finitely many rational elliptic curves have rank above 21).
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- WHY A THIRD REDUCTION. Both existing reductions carry the SAME second hypothesis, that
-- heightLE H is finite for every H - R1 calls it Northcott finiteness, R2 states it verbatim.
-- That hypothesis is not conjectural at all: a curve in this formalisation is a pair of integers
-- A, B carrying only proof fields, and the naive height max (4|A|^3, 27 B^2) bounds both |A| and
-- |B|, so the bounded-height set injects into a box in Z x Z. Leaving it as a step means one of
-- the two branches of those trees is pure formalisation work that pays nothing, and worse, the
-- tree cannot close until somebody does it. This reduction PROVES that finiteness in the glue
-- instead, from the injection E -> (E.A, E.B) - injective because the remaining fields are
-- propositions - into the finite box Icc (-M, -M) (M, M). What is left is then only the
-- arithmetic of ranks: the two hypotheses bound the two Weierstrass coefficients of a curve of
-- rank above 21, and nothing else is assumed.
--
-- CONTEXT FOR THE STEPS. The bound is believed for the reason given in [PPVW2016]: the number of
-- curves of height at most H with rank at least r should grow like H^((21-r)/24), which is
-- bounded for r = 22 and decaying beyond, so the total count over all heights converges. The
-- record is Elkies' curve of rank at least 28, and only a few dozen curves of rank above 21 are
-- known, all found by construction rather than search, which is consistent with the set being
-- finite but gives no bound on the coefficients.

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_finite_twentyone_lt_finrank_R4

open EllipticCurveRank

/-- **The first Weierstrass coefficient is bounded on curves of rank above 21.** There is an `M`
with `|A| ≤ M` for every rational elliptic curve `y² = x³ + A x + B` of rank greater than 21.

Together with the companion bound on `B` this is exactly the assertion that such curves have
bounded naive height, split into its two coordinates; the glue needs no height hypothesis, only
these two. Note that bounding `A` alone does not bound the family: for fixed `A` there are
infinitely many admissible `B`, so neither half is vacuous. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ E : RatEllipticCurve, 21 < E.rank → E.A.natAbs ≤ M

/-- **The second Weierstrass coefficient is bounded on curves of rank above 21.** There is an `M`
with `|B| ≤ M` for every rational elliptic curve `y² = x³ + A x + B` of rank greater than 21.

This is the other coordinate of the height bound. Which of the two coordinates is harder is not
clear from the heuristic, since the height weights them as `|A|³` against `B²`, so a proof of one
need not give the other; a prover who obtains a height bound gets both at once. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ E : RatEllipticCurve, 21 < E.rank → E.B.natAbs ≤ M

private lemma coeff_injective :
    Function.Injective (fun E : RatEllipticCurve => (E.A, E.B)) := by
  rintro ⟨A₁, B₁, r₁, d₁⟩ ⟨A₂, B₂, r₂, d₂⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem main : H1 → H2 → type_of% @EllipticCurveRank.RatEllipticCurve.finite_twentyone_lt_finrank := by
  rintro ⟨M₁, h₁⟩ ⟨M₂, h₂⟩
  refine Set.Finite.of_finite_image ?_ coeff_injective.injOn
  refine Set.Finite.subset (Set.finite_Icc ((-(M₁ : ℤ), -(M₂ : ℤ))) (((M₁ : ℤ), (M₂ : ℤ)))) ?_
  rintro ⟨a, b⟩ ⟨E, hE, heq⟩
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  have hA := h₁ E hE
  have hB := h₂ E hE
  have hA' : E.A.natAbs ≤ M₁ := hA
  have hB' : E.B.natAbs ≤ M₂ := hB
  have hA2 : |E.A| ≤ (M₁ : ℤ) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hA'
  have hB2 : |E.B| ≤ (M₂ : ℤ) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hB'
  have hA3 := abs_le.mp hA2
  have hB3 := abs_le.mp hB2
  exact ⟨⟨hA3.1, hB3.1⟩, ⟨hA3.2, hB3.2⟩⟩

end OMA.R_EllipticCurveRank_RatEllipticCurve_finite_twentyone_lt_finrank_R4
