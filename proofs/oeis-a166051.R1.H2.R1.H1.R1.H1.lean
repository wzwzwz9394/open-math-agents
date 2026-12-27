import OMAReductions.R_oeis_a166051_R1_H2_R1_H1_R1
import Mathlib

/-!
# Proof of `oeis-a166051.R1.H2.R1.H1.R1.H1`

Among the 12 integers `k ∈ (165, 465]` with `k % 24 = 13`, three (`325, 349, 397`) fail
the Jacobi-sum hypotheses and each of the remaining nine (`181, 205, 229, 253, 277, 301,
373, 421, 445`) admits an explicit `u ≤ 79` with `∑ i ∈ Finset.Icc 1 u, jacobiSym i k < 0`.
-/

theorem OMA.solution : OMA.R_oeis_a166051_R1_H2_R1_H1_R1.H1 := by
  intro k hlo hhi hmod _ h57 h711
  have hk : k = 181 ∨ k = 205 ∨ k = 229 ∨ k = 253 ∨ k = 277 ∨ k = 301 ∨
      k = 325 ∨ k = 349 ∨ k = 373 ∨ k = 397 ∨ k = 421 ∨ k = 445 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨31, by omega, by omega, by decide +kernel⟩
  · exact ⟨44, by omega, by omega, by decide +kernel⟩
  · exact ⟨35, by omega, by omega, by decide +kernel⟩
  · exact ⟨56, by omega, by omega, by decide +kernel⟩
  · exact ⟨61, by omega, by omega, by decide +kernel⟩
  · exact ⟨51, by omega, by omega, by decide +kernel⟩
  · exact False.elim ((by decide +kernel : ¬ (0 ≤ jacobiSym 5 325 + jacobiSym 7 325)) h57)
  · exact False.elim ((by decide +kernel : ¬ (0 ≤ 1 + jacobiSym 7 349 + jacobiSym 11 349)) h711)
  · exact ⟨79, by omega, by omega, by decide +kernel⟩
  · exact False.elim ((by decide +kernel : ¬ (0 ≤ jacobiSym 5 397 + jacobiSym 7 397)) h57)
  · exact ⟨71, by omega, by omega, by decide +kernel⟩
  · exact ⟨76, by omega, by omega, by decide +kernel⟩
