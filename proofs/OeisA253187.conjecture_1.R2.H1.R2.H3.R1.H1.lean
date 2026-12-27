import OMAReductions.R_OeisA253187_conjecture_1_R2_H1_R2_H3_R1

private def triples : List (ℕ × ℕ × ℕ) :=
  [(0,0,0), (0,0,0), (5,1,1), (5,1,3), (0,0,0), (5,1,5), (5,7,1),
   (0,0,0), (5,1,7), (5,7,5), (11,1,1), (11,1,3), (5,1,9)]

private theorem cert : ∀ i : Fin 13,
    let d := 24*i.val+7
    let t := triples.getD i.val (0,0,0)
    d ≠ 7 → d ≠ 31 → d ≠ 103 → d ≠ 175 →
    t.1 % 6 = 5 ∧ t.2.1 % 6 = 1 ∧ 2*t.1^2 + 2*t.2.1^2 + 3*t.2.2^2 = d := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA253187_conjecture_1_R2_H1_R2_H3_R1.H1 := by
  intro d hd hs h hm _
  let i : Fin 13 := ⟨d/24, by omega⟩
  have he : 24*i.val+7 = d := by dsimp [i]; omega
  have hc := cert i
  dsimp only at hc
  rw [he] at hc
  have h175 : d ≠ 175 := by
    intro e
    exact Nat.squarefree_iff_prime_squarefree.mp hs 5 (by decide) (by rw [e]; decide)
  exact ⟨_, _, _, hc (by intro e; apply hm; simp [e]) (by intro e; apply hm; simp [e])
    (by intro e; apply hm; simp [e]) h175⟩
