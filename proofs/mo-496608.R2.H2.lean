import OMAReductions.R_mo_496608_R2
import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed
import Mathlib.ModelTheory.Algebra.Ring.FreeCommRing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

-- Credit: @cenyejinxi
-- Credit: @xterLeVrai (shortening)

open FirstOrder Language Ring Field FreeCommRing

instance (K : Type) [Field K] : CompatibleRing K := compatibleRingOfRing K

private theorem transfer {φ} (h : Theory.ACF 0 ⊨ᵇ φ) :
    ∃ B, ∀ (K : Type) [Field K] [IsAlgClosed K], ringChar K = 0 ∨ B < ringChar K → K ⊨ φ := by
  obtain ⟨B, hB⟩ := ((finite_ACF_prime_not_realize_of_ACF_zero_realize φ h).image (·.1)).bddAbove
  refine ⟨B, fun K _ _ hK ↦ ?_⟩
  have hp := CharP.char_is_prime_or_zero K (ringChar K)
  rw [(ACF_isComplete hp).realize_sentence_iff]
  obtain hp | hp := hp
  · by_contra hb
    have : ringChar K ≤ B := hB ⟨⟨_, hp⟩, hb, rfl⟩
    have := hp.pos
    omega
  · rwa [hp]

theorem OMA.solution : OMA.R_mo_496608_R2.H2 := by
  intro n m
  let φ : ring.Sentence :=
    ((Formula.iInf fun q : {q : Fin m × Fin m // q.1 ≠ q.2} ↦
      (termOfFreeCommRing ((∏ k : Fin n, (of (q.1.1, k) - of (q.1.2, k))) ^ 2)).equal 1).relabel
        Sum.inr).iExs (Fin m × Fin n)
  obtain h | h := (ACF_isComplete (.inr rfl)).2 φ <;>
    refine (transfer h).imp fun B hB K _ _ hK => ?_
  all_goals
    have eq : K ⊨ φ ↔ AlgebraicClosure ℚ ⊨ φ := by simp_all
    simpa [φ, Sentence.Realize, (Equiv.curry _ _ _).exists_congr_left] using eq
