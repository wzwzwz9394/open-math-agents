import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/- The two windows already spend all six ternary units. Each search closes
   with an empty frontier, so no continuation needs a separate hypothesis. -/
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p prime high mod3 far T allowed balance
  have above : (2 : ℕ)^66 < p := lt_of_le_of_lt (by decide) far
  have normalized :
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-12)*3^8*(∏ r ∈ T,r) := by
    simpa only [show 3*4 = 12 by decide, show (9 : ℕ)^4 = 3^8 by decide] using balance
  have profile := BalanceProfile.extract prime high mod3 (by omega : 12 ≤ p)
    above allowed normalized
  have steps := BalanceProfile.steps (bits := 66) (by decide : 2 ≤ 8) profile
  have gap := BalanceProfile.search_gap (bits := 66) profile
    (BalanceProfile.gap (by decide : 1 ≤ 8) profile)
  have close := TernarySound.closed_sound steps gap [] (by simp)
  have tops (ts : List ℕ) {K : Finset ℕ} (w : T.filter (· ≤ 127) = K)
      (h : ts.toFinset = K.filter (fun t ↦ ∀ u ∈ K, ¬ t ∣ u+1)) :
      ∀ t, t ∈ ts ↔ t ∈ (T.filter (· ≤ 127)).filter
        (fun q ↦ ∀ u ∈ T.filter (· ≤ 127), ¬ q ∣ u+1) := by
    rw [w, ← h]
    simp
  constructor
  · intro w
    refine close 4 191102976 121378981 [107,43,37,31,23] 127 6 (by decide +kernel) ?_
    refine ⟨by decide, ?_, by decide, tops [107,43,37,31,23] w (by decide +kernel), ?_⟩
    · change (191102976 : ℚ) / 121378981 = ∏ r ∈ T.filter (· ≤ 127), (1 + 1/(r : ℚ))
      rw [w]
      decide +kernel
    · change 6 ≤ ∑ r ∈ T.filter (· ≤ 127), (r+1).factorization 3
      rw [w]
      decide +kernel
  · intro w
    refine close 5 24461180928 15415130587 [127,107,43,37,31,23] 127 6 (by decide +kernel) ?_
    refine ⟨by decide, ?_, by decide, tops [127,107,43,37,31,23] w (by decide +kernel), ?_⟩
    · change (24461180928 : ℚ) / 15415130587 = ∏ r ∈ T.filter (· ≤ 127), (1 + 1/(r : ℚ))
      rw [w]
      decide +kernel
    · change 6 ≤ ∑ r ∈ T.filter (· ≤ 127), (r+1).factorization 3
      rw [w]
      decide +kernel
