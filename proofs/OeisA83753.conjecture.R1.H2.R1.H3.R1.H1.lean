import OMAReductions.R_OeisA83753_conjecture_R1_H2_R1_H3_R1
open OeisA83753

private theorem verified : ∀ i : Fin 200,
    (Nat.digits 10 ((i.val+101)^6)).reverse ≠ Nat.digits 10 ((i.val+101)^6) ∧
    (Nat.digits 10 ((i.val+101)^8)).reverse ≠ Nat.digits 10 ((i.val+101)^8) ∧
    (Nat.digits 10 ((i.val+101)^9)).reverse ≠ Nat.digits 10 ((i.val+101)^9) := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA83753_conjecture_R1_H2_R1_H3_R1.H1 := by
  intro x e hx hx' he _ hp
  let i : Fin 200 := ⟨x-101, by omega⟩
  have h := verified i
  rw [show i.val + 101 = x by dsimp [i]; omega] at h
  unfold IsDecimalPalindrome at hp
  symm at hp
  rcases he with rfl|rfl|rfl
  · exact h.1 hp
  · exact h.2.1 hp
  · exact h.2.2 hp
