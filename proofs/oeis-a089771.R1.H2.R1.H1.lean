import OMAReductions.R_oeis_a089771_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a089771_R1_H2_R1.H1 := by
  intro n x hn ⟨L', hlen, hdig, hmem⟩
  have hxlen : (Nat.digits 10 x).length = n := by
    rw [hdig]
    simp [hlen]
    omega
  refine ⟨hxlen, ⟨6 :: L', by simpa using hdig, ?_⟩, ?_⟩
  · intro d hd
    simp only [List.mem_cons] at hd
    rcases hd with rfl | hd'
    · right; rfl
    · exact hmem d hd'
  · have hge1 : 1 ≤ L'.length := by omega
    cases L' with
    | nil => simp at hge1
    | cons d₂ T =>
        have hd₂ : d₂ = 0 ∨ d₂ = 6 := hmem d₂ (by simp)
        have hval : x = 9 + 10 * (6 + 10 * (d₂ + 10 * Nat.ofDigits 10 (T ++ [4]))) := by
          calc
            x = Nat.ofDigits 10 (Nat.digits 10 x) := (Nat.ofDigits_digits 10 x).symm
            _ = Nat.ofDigits 10 (9 :: 6 :: d₂ :: (T ++ [4])) := by simpa using congrArg (Nat.ofDigits 10) hdig
            _ = 9 + 10 * (6 + 10 * (d₂ + 10 * Nat.ofDigits 10 (T ++ [4]))) := by simp [Nat.ofDigits]
        rcases hd₂ with rfl | rfl <;> omega
