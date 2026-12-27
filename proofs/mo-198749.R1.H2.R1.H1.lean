import OMAReductions.R_mo_198749_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_mo_198749_R1_H2_R1.H1`:
Any pretransitive subgroup `G ≤ Equiv.Perm (Fin n)` containing a prime `p`-cycle
with `n / 2 < p` acts preprimitively on `Fin n`.
-/

open MulAction SubMulAction

theorem OMA.solution : OMA.R_mo_198749_R1_H2_R1.H1 := by
  classical
  intro n p hp hhalf G htrans ⟨g, hgG, hgc, hgp⟩
  -- The pointwise stabilizer of the complement acts transitively on the support.
  let s := (g.support : Set (Fin n))ᶜ
  have ht := Equiv.Perm.isPretransitive_of_isCycle_mem hgc hgG
  have hc : Nat.card (ofFixingSubgroup G s) = p := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← hgp]
    apply congr_arg
    ext x
    simp [mem_ofFixingSubgroup_iff, s]
  have hprim : IsPreprimitive (fixingSubgroup G s) (ofFixingSubgroup G s) :=
    IsPreprimitive.of_prime_card (by rwa [hc])
  apply IsPreprimitive.of_card_lt (f := ofFixingSubgroup_equivariantMap G s)
  rw [Set.ncard_range_of_injective ofFixingSubgroup_equivariantMap_injective,
    hc, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega
