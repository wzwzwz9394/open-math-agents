import OMAReductions.R_mo_242896_R1

open Filter OMA.S_mo_242896

theorem OMA.solution : OMA.R_mo_242896_R1.H1 := by
  intro G _ hfin
  let _ : Fintype G := Fintype.ofFinite G
  refine ⟨Finset.univ, fun _ => 0, by simp, fun g h => ?_⟩
  have hl : ¬ Tendsto (fun n : ℕ => ‖(0 : lp (fun _ : ℕ => ℝ) 2) - 0‖) atTop atTop := by
    intro ht
    obtain ⟨n, hn⟩ := (ht.eventually_ge_atTop 1).exists
    simp at hn
    linarith
  have hr : ¬ Tendsto (fun n : ℕ => wordDist (Finset.univ : Finset G) (g n) (h n)) atTop atTop := by
    intro ht
    obtain ⟨n, hn⟩ := (ht.eventually_ge_atTop 2).exists
    have hle1 : wordDist (Finset.univ : Finset G) (g n) (h n) ≤ 1 := by
      unfold wordDist
      refine Nat.sInf_le ?_
      refine ⟨[(g n)⁻¹ * h n], rfl, fun a _ => Or.inl (Finset.mem_univ a), by simp⟩
    omega
  exact ⟨fun h1 => absurd h1 hl, fun h2 => absurd h2 hr⟩
