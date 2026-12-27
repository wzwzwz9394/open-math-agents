import OMAReductions.R_oeis_a091508_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a091508
private def hit3 : List ℕ := [7, 9, 9, 110, 110, 135, 8, 8, 14, 8, 10, 14, 8, 12, 16, 21, 14, 10, 9, 135, 14, 15, 10, 21, 135, 9, 24, 21, 7, 44, 8, 10, 9, 24, 18, 20, 12, 14, 110, 110, 21, 9, 24, 110, 23, 7, 16, 8, 15, 14]
private theorem check3 : ∀ i : Fin 50, b (153+6*i.val)
    (hit3.getD i.val 0) = 1 := by
  decide +kernel

private def hit5 : List ℕ := [9, 18, 44, 21, 24, 8, 14, 14, 9, 10, 7, 8, 14, 16, 21, 8, 18, 9, 23, 24, 14, 6, 110, 110, 18, 24, 16, 7, 9, 8, 10, 9, 16, 18, 44, 110, 15, 110, 110, 8, 24, 15, 16, 14, 21, 16, 9, 10, 9, 21, 18]
private theorem check5 : ∀ i : Fin 51, b (149+6*i.val)
    (hit5.getD i.val 0) = 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a091508_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro m lo hi hm
  rcases hm with h | h
  · let i : Fin 50 := ⟨(m-153)/6, by omega⟩
    have e : 153+6*i.val = m := by dsimp [i]; omega
    exact ⟨_, e ▸ check3 i⟩
  · let i : Fin 51 := ⟨(m-149)/6, by omega⟩
    have e : 149+6*i.val = m := by dsimp [i]; omega
    exact ⟨_, e ▸ check5 i⟩
