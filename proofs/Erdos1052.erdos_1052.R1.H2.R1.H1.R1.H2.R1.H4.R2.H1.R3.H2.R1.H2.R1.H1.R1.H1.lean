import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1_H2_R1_H1_R1

private theorem exponent_budget {e E : ℕ} (he : 0 < e)
    (hdiv : 524288 ∣ e) (hmax : e ≤ E) : 524288 ≤ E :=
  Nat.le_trans (Nat.le_of_dvd he hdiv) hmax

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1_H2_R1_H1_R1.H1 := by
  intro E k hE
  refine ⟨0, ?_⟩
  intro n p _ _ hdata _ _ _ _
  obtain ⟨hn, hrepeated, _, _, hmax, hd, _⟩ := hdata
  -- The repeated prime condition excludes exponent zero.
  obtain ⟨hp, _, hsq⟩ := (hrepeated 257).mpr rfl
  have hlow : 2 ≤ n.factorization 257 :=
    (hp.pow_dvd_iff_le_factorization hn.2.ne').mp hsq
  have he := Nat.lt_of_lt_of_le (by decide : 0 < 2) hlow
  have h := Nat.le_trans (exponent_budget he hd hmax) hE
  exact False.elim ((by decide : ¬ (524288 : ℕ) ≤ 300) h)
