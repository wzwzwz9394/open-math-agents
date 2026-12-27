import OMAReductions.R_oeis_a324245_R2

open OMA.S_oeis_a324245

private lemma a_odd {n : ℕ} (h : n % 2 = 1) : a n = (3 * n + 1) / 2 := by
  unfold a; rw [if_pos h]

private lemma a_mod4_zero {n : ℕ} (h : n % 4 = 0) : a n = 3 * n / 4 := by
  unfold a; rw [if_neg (by omega), if_pos h]

private lemma a_mod4_two {n : ℕ} (h : n % 4 = 2) : a n = (n - 2) / 4 := by
  unfold a; rw [if_neg (by omega), if_neg (by omega)]

theorem OMA.solution : OMA.R_oeis_a324245_R2.H1 := by
  intro n hn hnot
  have hcases :
      n % 2 = 0 ∨ n % 8 = 1 ∨ n % 16 = 5 ∨ n % 16 = 11 ∨
      n % 64 = 3 ∨ n % 64 = 7 ∨ n % 64 = 29 ∨ n % 64 = 39 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    omega
  rcases hcases with h | h | h | h | h | h | h | h
  · refine ⟨1, by omega, ?_⟩
    simp only [Function.iterate_one, a]
    split_ifs <;> omega
  · refine ⟨2, by omega, ?_⟩
    have h1 : a n = (3 * n + 1) / 2 := a_odd (by omega)
    have h2 : a (a n) = (a n - 2) / 4 := a_mod4_two (by omega)
    change a (a n) < n
    omega
  · refine ⟨3, by omega, ?_⟩
    have h1 : a n = (3 * n + 1) / 2 := a_odd (by omega)
    have h2 : a (a n) = 3 * a n / 4 := a_mod4_zero (by omega)
    have h3 : a (a (a n)) = 3 * a (a n) / 4 ∨ a (a (a n)) = (a (a n) - 2) / 4 := by
      unfold a; split_ifs <;> omega
    change a (a (a n)) < n
    omega
  · refine ⟨3, by omega, ?_⟩
    have h1 : a n = (3 * n + 1) / 2 := a_odd (by omega)
    have h2 : a (a n) = (3 * a n + 1) / 2 := a_odd (by omega)
    have h3 : a (a (a n)) = (a (a n) - 2) / 4 := a_mod4_two (by omega)
    change a (a (a n)) < n
    omega
  · refine ⟨4, by omega, ?_⟩
    have h1 : a n = (3 * n + 1) / 2 := a_odd (by omega)
    have h2 : a (a n) = (3 * a n + 1) / 2 := a_odd (by omega)
    have h3 : a (a (a n)) = 3 * a (a n) / 4 := a_mod4_zero (by omega)
    have h4 : a (a (a (a n))) = (a (a (a n)) - 2) / 4 := a_mod4_two (by omega)
    change a (a (a (a n))) < n
    omega
  · refine ⟨4, by omega, ?_⟩
    have h1 : a n = (3 * n + 1) / 2 := a_odd (by omega)
    have h2 : a (a n) = (3 * a n + 1) / 2 := a_odd (by omega)
    have h3 : a (a (a n)) = (3 * a (a n) + 1) / 2 := a_odd (by omega)
    have h4 : a (a (a (a n))) = (a (a (a n)) - 2) / 4 := a_mod4_two (by omega)
    change a (a (a (a n))) < n
    omega
  · refine ⟨4, by omega, ?_⟩
    have h1 : a n = (3 * n + 1) / 2 := a_odd (by omega)
    have h2 : a (a n) = 3 * a n / 4 := a_mod4_zero (by omega)
    have h3 : a (a (a n)) = (3 * a (a n) + 1) / 2 := a_odd (by omega)
    have h4 : a (a (a (a n))) = (a (a (a n)) - 2) / 4 := a_mod4_two (by omega)
    change a (a (a (a n))) < n
    omega
  · refine ⟨4, by omega, ?_⟩
    have h1 : a n = (3 * n + 1) / 2 := a_odd (by omega)
    have h2 : a (a n) = (3 * a n + 1) / 2 := a_odd (by omega)
    have h3 : a (a (a n)) = (3 * a (a n) + 1) / 2 := a_odd (by omega)
    have h4 : a (a (a (a n))) = (a (a (a n)) - 2) / 4 := a_mod4_two (by omega)
    change a (a (a (a n))) < n
    omega
