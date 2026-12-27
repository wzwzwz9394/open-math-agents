import OMAStatements.S_oeis_a203298

open OMA.S_oeis_a203298 Finset Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a203298.main := by
  have v (n : ℕ) : (∑ i ∈ Ico 1 (n+1), t i : ℚ) = (n*(n+4) - ↑(n%2))/4 ∧
      (a n : ℚ) = n*(3*n^3 + 20*n^2 + 24*n - 56)/96 - ↑(n%2)*(2*n^2 + 4*n - 9)/32 := by
    induction' n with n h
    · simp [a]
    rw [sum_Ico_succ_top, a, sum_Icc_succ_top, ← a, ← sum_mul]
    push_cast [h]
    obtain ⟨j, rfl | rfl⟩ := n.even_or_odd' <;> simp [t,add_assoc,mul_add_div] <;> grind
    simp
    simp
  and_intros
  iterate 2
    intros
    simp_all [even_iff,odd_iff]
    ring
  rintro (_|_|_|_|_|_|_|_|_|_|k) h <;> try omega
  qify
  obtain ⟨i, rfl | rfl⟩ := k.even_or_odd' <;> simp [v, add_assoc] <;> ring
