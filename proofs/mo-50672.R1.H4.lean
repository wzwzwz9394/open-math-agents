import OMAReductions.R_mo_50672_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.R_mo_50672_R1

theorem OMA.solution : OMA.R_mo_50672_R1.H4 := by
  classical
  intro p hp S hS
  let K := AlgebraicClosure (ZMod p)
  let T : Set K := Prod.fst '' S ∪ Prod.snd '' S
  have hT : T.Finite := (hS.image Prod.fst).union (hS.image Prod.snd)
  let L := IntermediateField.adjoin (ZMod p) T
  let : Finite T := hT.to_subtype
  let : FiniteDimensional (ZMod p) L := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral (R := ZMod p) x)
  let : Finite L := Module.finite_of_finite (ZMod p)
  let : Fintype L := Fintype.ofFinite L
  let d := Module.finrank (ZMod p) L
  have hcard : Fintype.card L = p ^ d := by
    rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have hd : d ≠ 0 := Module.finrank_pos.ne'
  refine ⟨d, ?_, ?_⟩
  · intro z hz
    have hf (x : K) (hx : x ∈ T) : x ^ (p ^ d) = x := by
      let y : L := ⟨x, IntermediateField.subset_adjoin (ZMod p) T hx⟩
      have hy := FiniteField.pow_card y
      rw [hcard] at hy
      exact congrArg (fun t : L => (t : K)) hy
    exact ⟨hf z.1 (Or.inl ⟨z, hz, rfl⟩), hf z.2 (Or.inr ⟨z, hz, rfl⟩)⟩
  · have hroots : {x : K | x ^ (p ^ d) = x}.Finite := by
      let q : Polynomial K := Polynomial.X ^ (p ^ d) - Polynomial.X
      have hq : q ≠ 0 :=
        FiniteField.X_pow_card_pow_sub_X_ne_zero K hd (Fact.out : p.Prime).one_lt
      simpa [q, Polynomial.IsRoot, sub_eq_zero] using Polynomial.finite_setOfPred_isRoot hq
    exact hroots.prod hroots
