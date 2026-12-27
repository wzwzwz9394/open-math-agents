import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1

/-- Every block of fourteen integers starting just after a natural number
at most 300 contains a prime. The offset ranges from 1 through 14. -/
private theorem prime_in_block (m : ℕ) (hm : m ≤ 300) :
    ∃ p : ℕ, m < p ∧ p ≤ m + 14 ∧ p.Prime := by
  have cover : ∀ a : Fin 301, ∃ d : Fin 14, (a.val + d.val + 1).Prime := by
    decide +kernel
  obtain ⟨d, hd⟩ := cover ⟨m, by omega⟩
  exact ⟨m + d.val + 1, by omega, by omega, hd⟩

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1.H1 := by
  intro m n k hm hk _ hsep hsmooth
  obtain ⟨p, hmp, hp, hprime⟩ := prime_in_block m hm
  have hmem : p ∈ Finset.Ioc m (m + k) :=
    Finset.mem_Ioc.mpr ⟨hmp, hp.trans (Nat.add_le_add_left (by omega) m)⟩
  have hdvd : p ∣ Finset.lcmInterval m k := Finset.dvd_lcm (f := id) hmem
  exact (hmp.not_ge ((hsmooth p hprime hdvd).trans hsep)).elim
