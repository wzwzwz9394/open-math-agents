import OMAReductions.R_mo_337954_R1_H2_R1
-- Credit: @bigdegenenergy
import Mathlib

-- Credit: @xterLeVrai
-- Original proof: @bigdegenenergy

theorem OMA.solution : OMA.R_mo_337954_R1_H2_R1.H1 := by
  intro a b d m htr hn
  have h : 243 * d * b ^ 2 + d ^ 3 + 12 = 32 * m ^ 3 := by
    zify
    linear_combination 4 * hn - (d : ℤ) * (2 * a + b + d) * htr
  refine ⟨?_, ?_, h⟩
  · rw [Nat.odd_iff]
    by_contra he
    obtain ⟨k, hk⟩ : (2 : ℤ) ∣ d := by omega
    rw [hk, mul_assoc] at hn
    omega
  · rintro ⟨k, rfl⟩
    -- If 3 divides d, the equation would require an impossible cubic residue.
    have h9 := congrArg (Nat.cast : ℕ → ZMod 9) h
    push_cast at h9
    apply (show ∀ x : ZMod 9, 32 * x ^ 3 ≠ 3 by decide) m
    rw [← h9, mul_pow]
    rw [show (243 : ZMod 9) = 0 by decide, show (3 : ZMod 9) ^ 3 = 0 by decide]
    simp only [zero_mul, zero_add]
    decide
