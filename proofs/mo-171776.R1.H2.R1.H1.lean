import OMAReductions.R_mo_171776_R1_H2_R1


theorem OMA.solution : OMA.R_mo_171776_R1_H2_R1.H1 := by
  intro m cutoff orders hp hinj hgt
  refine ⟨?_, ?_⟩
  · intro i
    have hgt3 : 3 < orders i := lt_of_le_of_lt (le_max_right cutoff 3) (hgt i)
    have hne4 : orders i ≠ 4 := by
      intro h4
      have := hp i
      rw [h4] at this
      exact absurd this (by decide)
    have hodd : Odd (orders i) := (hp i).odd_of_ne_two (by omega)
    exact ⟨by omega, hodd⟩
  · intro i j hij
    exact (Nat.coprime_primes (hp i) (hp j)).mpr (fun heq => hij (hinj heq))
