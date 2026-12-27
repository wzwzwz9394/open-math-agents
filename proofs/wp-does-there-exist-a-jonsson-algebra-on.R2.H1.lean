import OMAReductions.R_wp_does_there_exist_a_jonsson_algebra_on_R2

open Cardinal

theorem OMA.solution : OMA.R_wp_does_there_exist_a_jonsson_algebra_on_R2.H1 := by
  refine ⟨Σ n : ℕ, (Cardinal.aleph.{0} (n : Ordinal)).out,
    fun n => Set.range (@Sigma.mk ℕ (fun m : ℕ => (Cardinal.aleph.{0} (m : Ordinal)).out) n),
    ?_, ?_, ?_⟩
  · rw [Cardinal.mk_sigma]
    simp only [Cardinal.mk_out]
    refine le_antisymm ?_ ?_
    · refine (Cardinal.sum_le_mk_mul_iSup _).trans ?_
      refine Cardinal.mul_le_of_le (Cardinal.aleph0_le_aleph _) ?_ ?_
      · rw [Cardinal.mk_nat]
        exact Cardinal.aleph0_le_aleph _
      · exact ciSup_le' fun n =>
          (Cardinal.aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 n)).le
    · rw [Cardinal.aleph_limit Ordinal.isSuccLimit_omega0]
      refine ciSup_le' ?_
      rintro ⟨a, ha⟩
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ha
      exact Cardinal.le_sum (fun m : ℕ => Cardinal.aleph.{0} (m : Ordinal)) n
  · ext ⟨n, y⟩
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨n, y, rfl⟩
  · intro n
    have hinj : Function.Injective
        (@Sigma.mk ℕ (fun m : ℕ => (Cardinal.aleph.{0} (m : Ordinal)).out) n) := by
      intro x y h
      injection h with _ hxy
    rw [Cardinal.mk_range_eq _ hinj, Cardinal.mk_out, Cardinal.aleph_lt_aleph]
    exact Ordinal.natCast_lt_omega0 n
