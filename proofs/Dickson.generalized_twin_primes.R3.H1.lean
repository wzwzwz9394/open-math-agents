import OMAReductions.R_Dickson_generalized_twin_primes_R3
import Mathlib

-- Credit: @jmillertasirio
/-! Admissible residues for even gaps, and unboundedness along a progression. -/

set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
private theorem residues : ∀ t : Fin 210, ∃ r : Fin 210,
    Nat.Coprime r.val 210 ∧ Nat.Coprime (r.val + 2 * t.val) 210 := by
  decide +kernel

theorem OMA.solution : OMA.R_Dickson_generalized_twin_primes_R3.H1 := by
  constructor
  · intro k _
    obtain ⟨r, hr, h⟩ := residues ⟨k % 210, Nat.mod_lt k (by decide)⟩
    refine ⟨r, r.isLt, hr, ?_⟩
    have he : k ≡ k % 210 [MOD 210] := by simp [Nat.ModEq]
    exact (((Nat.ModEq.refl r.val).add (he.mul_left 2)).gcd_eq).trans h
  · intro k r h
    apply Set.infinite_coe_iff.mpr
    apply Set.infinite_of_forall_exists_gt
    intro b
    obtain ⟨m, hm, hp, hq⟩ := h (b + 1)
    exact ⟨210 * m + r, ⟨hp, hq⟩, by omega⟩
