import OMAReductions.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1_H2_R1_H1_R1

-- Step Erdos11.erdos_11.variants.not_four_dvd.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos11.erdos_11.variants.not_four_dvd.R1.H2.R1.H2.R1.H1.R1
-- Credit: @SultanovIlnur
-- Finite check: for each odd multiple m of 3 in (500, 800] take j = 1 or 2 (found by a computer
-- search) with m - 2^j not divisible by p^2 for any prime p >= 5. Such p satisfy p * p <= m - 2^j,
-- so p <= 28 and the bounded statement is decided. The squarefree hypothesis is not needed.

private theorem no_sq5 (N : ℕ) (hN : 0 < N) (hN' : N ≤ 800)
    (h : ∀ p, p ≤ 28 → p.Prime → 5 ≤ p → ¬ p * p ∣ N) :
    ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ p * p ∣ N := by
  intro p hp h5 hd
  have h1 : p * p ≤ N := Nat.le_of_dvd hN hd
  have h2 : p ≤ 28 := by nlinarith
  exact h p h2 hp h5 hd

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro m h1 h2 h3 h4 _
  interval_cases m
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num, no_sq5 _ (by norm_num) (by norm_num) (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
