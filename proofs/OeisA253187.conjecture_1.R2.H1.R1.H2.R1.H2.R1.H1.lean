import OMAReductions.R_OeisA253187_conjecture_1_R2_H1_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA253187_conjecture_1_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro d hd hs h hp _ h'
  have hd' : d = 31 ∨ d = 79 ∨ d = 127 ∨ d = 175 ∨ d = 223 ∨ d = 271 := by omega
  rcases hd' with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (hp (Nat.prime_def_minFac.mpr (by decide +kernel))).elim
  · exact (hp (Nat.prime_def_minFac.mpr (by decide +kernel))).elim
  · exact (hp (Nat.prime_def_minFac.mpr (by decide +kernel))).elim
  · exact (Nat.squarefree_iff_prime_squarefree.mp hs 5 (by decide) (by decide)).elim
  · exact (hp (Nat.prime_def_minFac.mpr (by decide +kernel))).elim
  · exact (hp (Nat.prime_def_minFac.mpr (by decide +kernel))).elim
