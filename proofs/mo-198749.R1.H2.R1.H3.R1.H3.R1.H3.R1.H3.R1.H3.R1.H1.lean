import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

-- Step mo-198749.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H1: if p ≥ 2 were composite, its least prime factor q would satisfy
-- 2 ≤ q ≤ sqrt p and p % q = 0, which the trial-division test rules out.

theorem OMA.solution : OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro p h
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hnp
  have hq := Nat.minFac_prime (show p ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (show 0 < p by omega) hnp
  have hle : p.minFac ≤ p.sqrt := Nat.le_sqrt'.mpr hsq
  have hmem : p.minFac ∈ List.range (p.sqrt + 1) := List.mem_range.mpr (by omega)
  have h3 := hall _ hmem
  rw [decide_eq_true_eq] at h3
  rcases h3 with h3 | h3
  · have := hq.two_le
    omega
  · exact h3 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))
