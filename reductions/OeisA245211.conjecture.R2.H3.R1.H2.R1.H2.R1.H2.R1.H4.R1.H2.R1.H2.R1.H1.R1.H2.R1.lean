import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Threshold split of H2 of OeisA245211.conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1 at n = 325; the finite range is checked by computation. -/

namespace OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1

open OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 325 → Squarefree n → (n.primeFactors.card = 265 ∨ n.primeFactors.card = 299 ∨ n.primeFactors.card = 305 ∨ n.primeFactors.card = 335 ∨ n.primeFactors.card = 355) → OeisA245211.a n ≠ n

def H2 : Prop := ∀ n : ℕ, 325 < n → Squarefree n → (n.primeFactors.card = 265 ∨ n.primeFactors.card = 299 ∨ n.primeFactors.card = 305 ∨ n.primeFactors.card = 335 ∨ n.primeFactors.card = 355) → OeisA245211.a n ≠ n

theorem H1_holds : H1 := by
  intro n hlo hhi
  interval_cases n <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro hA hB n hlo
  by_cases hle : n ≤ 325
  · exact hA n (by omega) hle
  · exact hB n (by omega)

end OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
