import OMAReductions.R_oeis_a359945_R2_H1_R1

-- Credit: @damred
-- If n! = k! m! with k ≤ m, then n! divides (m!)². This first check
-- rules out every m ≤ n - 14 at once.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem noLargeGap :
    ∀ i : Fin 301, 14 ≤ i.val →
      ¬ i.val.factorial ∣ (i.val - 14).factorial * (i.val - 14).factorial := by
  decide +kernel

-- For the remaining gaps of at least two, bracket the quotient by
-- consecutive factorials. Multiplying through by m! avoids division.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem shortGaps :
    ∀ i : Fin 301, ∀ d : Fin 14, 2 ≤ d.val → d.val + 4 ≤ i.val → i.val ≠ 10 →
      i.val.factorial ∣ (i.val - d.val).factorial * (i.val - d.val).factorial →
      ∃ t : Fin 27, t.val.factorial * (i.val - d.val).factorial < i.val.factorial ∧
        i.val.factorial < (t.val + 1).factorial * (i.val - d.val).factorial := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a359945_R2_H1_R1.H1 := by
  intro n k m hn hk hkm hmn hten hfac he
  by_cases hs : n = m + 1
  · subst n
    rw [Nat.factorial_succ] at he
    exact hfac ⟨k, Nat.mul_right_cancel (Nat.factorial_pos m) he⟩
  have hdvd : n.factorial ∣ m.factorial * m.factorial := by
    rw [he]
    exact Nat.mul_dvd_mul (Nat.factorial_dvd_factorial (by omega)) (Nat.dvd_refl _)
  have hg : n - m < 14 := by
    apply Nat.lt_of_not_ge
    intro h
    have hm := Nat.factorial_dvd_factorial (show m ≤ n - 14 by omega)
    exact noLargeGap ⟨n, Nat.lt_succ_of_le hn⟩ (show 14 ≤ n by omega)
      (Nat.dvd_trans hdvd (Nat.mul_dvd_mul hm hm))
  rw [show m = n - (n - m) by omega] at hdvd he
  obtain ⟨t, hl, hu⟩ := shortGaps ⟨n, Nat.lt_succ_of_le hn⟩ ⟨n - m, hg⟩
    (show 2 ≤ n - m by omega) (show n - m + 4 ≤ n by omega) hten hdvd
  rcases Nat.lt_or_ge t.val k with h | h
  · exact Nat.not_le_of_lt hu
      (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.factorial_le (show t.val + 1 ≤ k from h)))
        (Nat.le_of_eq he.symm))
  · exact Nat.not_le_of_lt hl
      (Nat.le_trans (Nat.le_of_eq he) (Nat.mul_le_mul_right _ (Nat.factorial_le h)))
