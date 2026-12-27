import OMAReductions.R_mse_2049089_R1_H1_R1


private lemma chain_bound (p : Fin 37 → ℕ) (hp : ∀ i : Fin 37, p i + (i.val + 2) ≤ 138) :
    ∀ (rest : List (Fin 37)) (v : Fin 37),
      (v :: rest).IsChain (fun i j : Fin 37 => p i + (i.val + 2) ≤ p j) →
      p v + ((v :: rest).map (fun i : Fin 37 => i.val + 2)).sum ≤ 138
  | [], v, _ => by simpa using hp v
  | u :: tl, v, hc => by
      rw [List.isChain_cons_cons] at hc
      have ih := chain_bound p hp tl u hc.2
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      have hstep : p v + (v.val + 2) ≤ p u := hc.1
      omega

theorem OMA.solution : OMA.R_mse_2049089_R1_H1_R1.H1 := by
  intro p hp v rest hc
  exact chain_bound p hp rest v hc

