import OMAStatements.S_mo_421025
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

-- Problem: mo-421025
-- Upstream: formal-conjectures statements/mo-421025.lean:0 (declaration OMA.S_mo_421025.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://mathoverflow.net/questions/421025 (Ilk)
-- Higher-categorical input to the written proof: Nikolaus and Scholze,
-- On topological cyclic homology, Example IV.1.2(i), arXiv:1707.01799.
-- Crux: compute one polynomial coefficient before and after the power map.

open Polynomial OMA.S_mo_421025

namespace RollCounts

lemma expand {d : ℕ} (a : Fin d → ℕ) (n : ℕ) (R : Type) [CommSemiring R] :
    (∑ j, (X : R[X]) ^ a j) ^ n =
      ∑ f : Fin n → Fin d, (X : R[X]) ^ (∑ i, a (f i)) := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum] using
    (Fintype.prod_sum (κ := fun _ : Fin n => Fin d)
      (fun (_ : Fin n) (j : Fin d) => (X : R[X]) ^ a j))

lemma compareCoeff {d p n : ℕ} (a : Fin d → ℕ) (t : ℕ)
    (F : (ZMod p)[X] →+* (ZMod p)[X]) (h : ∀ x, F x = x ^ n) :
    outcomes a n t ≡ constantOutcomes a n t [MOD p] := by
  have e := map_sum F (fun j => (X : (ZMod p)[X]) ^ a j) Finset.univ
  simp only [h, ← pow_mul] at e
  rw [expand a n (ZMod p)] at e
  have c := congrArg (fun P : (ZMod p)[X] => P.coeff t) e
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [outcomes, constantOutcomes, finsetSum_coeff, coeff_X_pow,
    Nat.mul_comm n, Finset.sum_boole] using c

end RollCounts

theorem OMA.solution : type_of% @OMA.S_mo_421025.main := by
  intro p hp r d a t
  letI : Fact p.Prime := ⟨hp⟩
  exact RollCounts.compareCoeff a t (iterateFrobenius (ZMod p)[X] p r) (fun _ => rfl)
