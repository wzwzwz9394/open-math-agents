import OMAReductions.R_oeis_a187054_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Choose an odd z so that the residual quotient is the sum of two squares.
This ensures even valuation at every prime congruent to 3 modulo 4. -/

private def Good (n : ℕ) : Prop :=
  ∃ z : ℕ, Odd z ∧ 125*z^2 < n ∧
    ∀ p : ℕ, p.Prime → p%4 = 3 → Even (padicValNat p ((n-125*z^2)/2))

private theorem fromSquares (n j x y : ℕ)
    (h : 125 * (2*j+1)^2 < n ∧ (n - 125 * (2*j+1)^2) / 2 = x^2 + y^2 :=
      by decide +kernel) : Good n := by
  refine ⟨2*j+1, ⟨j, rfl⟩, h.1, ?_⟩
  intro p hp hp4
  by_cases hd : p ∣ (n - 125 * (2*j+1)^2) / 2
  · by_cases hz : (n - 125 * (2*j+1)^2) / 2 = 0
    · rw [hz, padicValNat_zero_right]
      exact Even.zero
    exact Nat.eq_sq_add_sq_iff.mp ⟨x, y, h.2⟩ p (Nat.mem_primeFactors.mpr ⟨hp, hd, hz⟩) hp4
  · rw [padicValNat.eq_zero_of_not_dvd hd]
    exact Even.zero

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_oeis_a187054_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _ hr h5
  suffices Good n by
    obtain ⟨z, odd, lt, even⟩ := this
    exact ⟨z, odd, lt, fun p hp hq _ => even p hp hq⟩
  obtain ⟨i, bound, hn⟩ : ∃ i : ℕ, i ≤ 36 ∧ n = 1263639 + 8 * i :=
    ⟨n / 8 - 157954, by omega, by omega⟩
  subst n
  interval_cases i
  · exact fromSquares 1263639 0 266 749
  · exact fromSquares 1263647 4 235 756
  · exact False.elim (h5 (by decide))
  · exact fromSquares 1263663 1 225 762
  · exact fromSquares 1263671 1 488 627
  · exact fromSquares 1263679 0 236 759
  · exact fromSquares 1263687 0 305 734
  · exact False.elim (h5 (by decide))
  · exact fromSquares 1263703 0 285 742
  · exact fromSquares 1263711 2 38 793
  · exact fromSquares 1263719 1 129 784
  · exact fromSquares 1263727 3 545 576
  · exact False.elim (h5 (by decide))
  · exact fromSquares 1263743 0 153 780
  · exact fromSquares 1263751 2 328 723
  · exact fromSquares 1263759 0 131 784
  · exact fromSquares 1263767 1 411 680
  · exact False.elim (h5 (by decide))
  · exact fromSquares 1263783 5 277 740
  · exact fromSquares 1263791 4 152 777
  · exact fromSquares 1263799 0 181 774
  · exact fromSquares 1263807 2 79 790
  · exact False.elim (h5 (by decide))
  · exact fromSquares 1263823 0 205 768
  · exact fromSquares 1263831 0 163 778
  · exact fromSquares 1263839 1 94 789
  · exact fromSquares 1263847 0 410 681
  · exact False.elim (h5 (by decide))
  · exact fromSquares 1263863 4 162 775
  · exact fromSquares 1263871 2 223 762
  · exact fromSquares 1263879 1 279 744
  · exact fromSquares 1263887 0 216 765
  · exact False.elim (h5 (by decide))
  · exact fromSquares 1263903 0 233 760
  · exact fromSquares 1263911 3 522 597
  · exact fromSquares 1263919 1 31 794
  · exact fromSquares 1263927 0 326 725
