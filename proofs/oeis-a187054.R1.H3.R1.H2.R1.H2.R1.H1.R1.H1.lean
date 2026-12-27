import OMAReductions.R_oeis_a187054_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Choose an odd z so that the residual quotient is the sum of two squares.
This ensures even valuation at every prime congruent to 3 modulo 4. -/

private def Good (n : ℕ) : Prop :=
  ∃ z : ℕ, Odd z ∧ 25*z^2 < n ∧
    ∀ p : ℕ, p.Prime → p%4 = 3 → Even (padicValNat p ((n-25*z^2)/2))

private theorem fromSquares (n j x y : ℕ)
    (h : 25 * (2*j+1)^2 < n ∧ (n - 25 * (2*j+1)^2) / 2 = x^2 + y^2 :=
      by decide +kernel) : Good n := by
  refine ⟨2*j+1, ⟨j, rfl⟩, h.1, ?_⟩
  intro p hp hp4
  by_cases hd : p ∣ (n - 25 * (2*j+1)^2) / 2
  · by_cases hz : (n - 25 * (2*j+1)^2) / 2 = 0
    · rw [hz, padicValNat_zero_right]
      exact Even.zero
    exact Nat.eq_sq_add_sq_iff.mp ⟨x, y, h.2⟩ p (Nat.mem_primeFactors.mpr ⟨hp, hd, hz⟩) hp4
  · rw [padicValNat.eq_zero_of_not_dvd hd]
    exact Even.zero

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_oeis_a187054_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n lo hi _ hr h5
  suffices Good n by
    obtain ⟨z, odd, lt, even⟩ := this
    exact ⟨z, odd, lt, fun p hp hq _ => even p hp hq⟩
  obtain ⟨i, bound, hn⟩ : ∃ i : ℕ, i ≤ 36 ∧ n = 252731 + 8 * i :=
    ⟨n / 8 - 31591, by omega, by omega⟩
  subst n
  interval_cases i
  · exact fromSquares 252731 0 127 332
  · exact fromSquares 252739 1 89 344
  · exact fromSquares 252747 0 144 325
  · exact False.elim (h5 (by decide))
  · exact fromSquares 252763 7 100 337
  · exact fromSquares 252771 0 42 353
  · exact fromSquares 252779 1 31 354
  · exact fromSquares 252787 1 16 355
  · exact False.elim (h5 (by decide))
  · exact fromSquares 252803 2 8 355
  · exact fromSquares 252811 3 207 288
  · exact fromSquares 252819 0 181 306
  · exact fromSquares 252827 3 101 340
  · exact False.elim (h5 (by decide))
  · exact fromSquares 252843 3 135 328
  · exact fromSquares 252851 2 47 352
  · exact fromSquares 252859 1 211 286
  · exact fromSquares 252867 0 86 345
  · exact False.elim (h5 (by decide))
  · exact fromSquares 252883 4 185 302
  · exact fromSquares 252891 0 73 348
  · exact fromSquares 252899 1 56 351
  · exact fromSquares 252907 1 230 271
  · exact False.elim (h5 (by decide))
  · exact fromSquares 252923 1 18 355
  · exact fromSquares 252931 1 127 332
  · exact fromSquares 252939 0 176 309
  · exact fromSquares 252947 0 130 331
  · exact False.elim (h5 (by decide))
  · exact fromSquares 252963 0 63 350
  · exact fromSquares 252971 0 203 292
  · exact fromSquares 252979 4 154 319
  · exact fromSquares 252987 0 191 300
  · exact False.elim (h5 (by decide))
  · exact fromSquares 253003 4 175 308
  · exact fromSquares 253011 0 78 347
  · exact fromSquares 253019 1 181 306
