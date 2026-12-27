import OMAReductions.R_oeis_a271169_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Bitset certificate: `step c B` is the bitmask of all `r + c * k ^ 5` with `r` in `B` and
`k < 13`. Applying it for the seven coefficients to the mask `{0}` gives a mask of representable
numbers, and the kernel checks that all bits in `(150000, 300000]` are set. -/

namespace A271169Cert

def step (c B : ℕ) : ℕ :=
  (List.range 13).foldl (fun acc k => acc ||| (B <<< (c * k ^ 5))) 0

theorem foldl_sound (c B m : ℕ) : ∀ (l : List ℕ) (acc : ℕ),
    (l.foldl (fun acc k => acc ||| (B <<< (c * k ^ 5))) acc).testBit m = true →
    acc.testBit m = true ∨ ∃ k r : ℕ, m = r + c * k ^ 5 ∧ B.testBit r = true := by
  intro l
  induction l with
  | nil => intro acc h; exact Or.inl h
  | cons a l ih =>
    intro acc h
    rw [List.foldl_cons] at h
    rcases ih _ h with h' | h'
    · rw [Nat.testBit_lor, Bool.or_eq_true] at h'
      rcases h' with h' | h'
      · exact Or.inl h'
      · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h'
        exact Or.inr ⟨a, m - c * a ^ 5, by omega, h'.2⟩
    · exact Or.inr h'

theorem step_sound (c B m : ℕ) (h : (step c B).testBit m = true) :
    ∃ k r : ℕ, m = r + c * k ^ 5 ∧ B.testBit r = true := by
  rcases foldl_sound c B m _ 0 h with h' | h'
  · simp at h'
  · exact h'

def mask : ℕ := step 14 (step 7 (step 5 (step 4 (step 3 (step 2 (step 1 1))))))

theorem mask_full : (mask >>> 150001) % 2 ^ 150000 = 2 ^ 150000 - 1 := by decide +kernel

end A271169Cert

open A271169Cert in
theorem OMA.solution : OMA.R_oeis_a271169_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi
  have hb : mask.testBit m = true := by
    have h := congrArg (fun x => x.testBit (m - 150001)) mask_full
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one] at h
    have e : 150001 + (m - 150001) = m := by omega
    rw [e] at h
    have hd : decide (m - 150001 < 150000) = true := by
      rw [decide_eq_true_eq]; omega
    rw [hd] at h
    simpa using h
  obtain ⟨z, r6, e6, h6⟩ := step_sound _ _ _ hb
  obtain ⟨y, r5, e5, h5⟩ := step_sound _ _ _ h6
  obtain ⟨x, r4, e4, h4⟩ := step_sound _ _ _ h5
  obtain ⟨w, r3, e3, h3⟩ := step_sound _ _ _ h4
  obtain ⟨v, r2, e2, h2⟩ := step_sound _ _ _ h3
  obtain ⟨u, r1, e1, h1⟩ := step_sound _ _ _ h2
  obtain ⟨t, r0, e0, h0⟩ := step_sound _ _ _ h1
  have hr0 : r0 = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h0
  refine ⟨t, u, v, w, x, y, z, ?_⟩
  subst hr0 e0 e1 e2 e3 e4 e5 e6
  ring
