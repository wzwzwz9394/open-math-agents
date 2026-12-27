import OMAReductions.R_mse_2700254_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of mse-2700254.R1.H2.R1.H2.R1.H2.R1.H2.R1 at M = 2464 with explicit witnesses. -/

namespace OMA.R_mse_2700254_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1


private theorem block_2165 (M : ℕ) (hlo : 2165 ≤ M) (hhi : M ≤ 2189) :
    ∃ n : ℕ, M < n ∧ (0 < n ∧ (n ^ 2 + n + 1).Prime) := by
  interval_cases M
  · exact ⟨2168, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2168, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2168, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2171, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2171, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2171, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2183, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2183, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2183, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2183, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2183, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2183, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2183, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2183, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2183, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2183, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2183, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2183, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2201, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2201, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2201, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2201, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2201, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2201, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2201, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_2190 (M : ℕ) (hlo : 2190 ≤ M) (hhi : M ≤ 2214) :
    ∃ n : ℕ, M < n ∧ (0 < n ∧ (n ^ 2 + n + 1).Prime) := by
  interval_cases M
  · exact ⟨2201, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2201, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2201, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2201, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2201, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2201, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2201, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2201, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2201, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2201, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2201, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2204, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2204, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2204, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2205, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_2215 (M : ℕ) (hlo : 2215 ≤ M) (hhi : M ≤ 2239) :
    ∃ n : ℕ, M < n ∧ (0 < n ∧ (n ^ 2 + n + 1).Prime) := by
  interval_cases M
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2238, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2241, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2241, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_2240 (M : ℕ) (hlo : 2240 ≤ M) (hhi : M ≤ 2264) :
    ∃ n : ℕ, M < n ∧ (0 < n ∧ (n ^ 2 + n + 1).Prime) := by
  interval_cases M
  · exact ⟨2241, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2247, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2247, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2247, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2247, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2247, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2247, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2255, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2255, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2255, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2255, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2255, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2255, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2255, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2255, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2259, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2259, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2259, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2259, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2262, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2262, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2262, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2264, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2264, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2273, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_2265 (M : ℕ) (hlo : 2265 ≤ M) (hhi : M ≤ 2289) :
    ∃ n : ℕ, M < n ∧ (0 < n ∧ (n ^ 2 + n + 1).Prime) := by
  interval_cases M
  · exact ⟨2273, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2273, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2273, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2273, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2273, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2273, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2273, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2273, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2276, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2276, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2276, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2280, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2280, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2280, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2280, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2301, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2301, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2301, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2301, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2301, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2301, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2301, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2301, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2301, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2301, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_2290 (M : ℕ) (hlo : 2290 ≤ M) (hhi : M ≤ 2314) :
    ∃ n : ℕ, M < n ∧ (0 < n ∧ (n ^ 2 + n + 1).Prime) := by
  interval_cases M
  · exact ⟨2301, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2301, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2301, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2301, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2301, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2301, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2301, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2301, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2301, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2301, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2301, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2303, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2303, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2309, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2309, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2309, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2309, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2309, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2309, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2313, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2313, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2313, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2313, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2318, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2318, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_2315 (M : ℕ) (hlo : 2315 ≤ M) (hhi : M ≤ 2339) :
    ∃ n : ℕ, M < n ∧ (0 < n ∧ (n ^ 2 + n + 1).Prime) := by
  interval_cases M
  · exact ⟨2318, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2318, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2318, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2324, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2324, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2324, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2324, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2324, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2324, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2339, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2339, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2339, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2339, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2339, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2339, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2339, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2339, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2339, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2339, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2339, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2339, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2339, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2339, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2339, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2345, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_2340 (M : ℕ) (hlo : 2340 ≤ M) (hhi : M ≤ 2364) :
    ∃ n : ℕ, M < n ∧ (0 < n ∧ (n ^ 2 + n + 1).Prime) := by
  interval_cases M
  · exact ⟨2345, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2345, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2345, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2345, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2345, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2360, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2360, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2360, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2360, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2360, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2360, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2360, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2360, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2360, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2360, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2360, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2360, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2360, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2360, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2360, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2364, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2364, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2364, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2364, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2372, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_2365 (M : ℕ) (hlo : 2365 ≤ M) (hhi : M ≤ 2389) :
    ∃ n : ℕ, M < n ∧ (0 < n ∧ (n ^ 2 + n + 1).Prime) := by
  interval_cases M
  · exact ⟨2372, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2372, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2372, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2372, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2372, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2372, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2372, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2373, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2385, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2385, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2385, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2385, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2385, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2385, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2385, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2385, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2385, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2385, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2385, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2385, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2387, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2387, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2390, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2390, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2390, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_2390 (M : ℕ) (hlo : 2390 ≤ M) (hhi : M ≤ 2414) :
    ∃ n : ℕ, M < n ∧ (0 < n ∧ (n ^ 2 + n + 1).Prime) := by
  interval_cases M
  · exact ⟨2397, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2397, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2397, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2397, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2397, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2397, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2397, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2402, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2402, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2402, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2402, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2402, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2409, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2409, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2409, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2409, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2409, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2409, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2409, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2411, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2411, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2429, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2429, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2429, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2429, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_2415 (M : ℕ) (hlo : 2415 ≤ M) (hhi : M ≤ 2439) :
    ∃ n : ℕ, M < n ∧ (0 < n ∧ (n ^ 2 + n + 1).Prime) := by
  interval_cases M
  · exact ⟨2429, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2429, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2429, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2429, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2429, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2429, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2429, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2429, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2429, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2429, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2429, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2429, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2429, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2429, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2430, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2435, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2435, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2435, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2435, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2435, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2442, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2442, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2442, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2442, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2442, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_2440 (M : ℕ) (hlo : 2440 ≤ M) (hhi : M ≤ 2464) :
    ∃ n : ℕ, M < n ∧ (0 < n ∧ (n ^ 2 + n + 1).Prime) := by
  interval_cases M
  · exact ⟨2442, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2442, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2450, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2450, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2450, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2450, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2450, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2450, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2450, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2450, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2451, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2456, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2456, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2456, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2456, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2456, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2463, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2463, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2463, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2463, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2463, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2463, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2463, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2465, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2465, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

def H1 : Prop := ∀ M : ℕ, 2164 < M → M ≤ 2464 → ∃ n : ℕ, M < n ∧ (0 < n ∧ (n ^ 2 + n + 1).Prime)

def H2 : Prop := ∀ M : ℕ, 2464 < M → ∃ n : ℕ, M < n ∧ (0 < n ∧ (n ^ 2 + n + 1).Prime)

theorem H1_holds : H1 := by
  intro M hlo hhi
  rcases Nat.lt_or_ge M 2190 with g2189 | g2189
  · exact block_2165 M (by omega) (by omega)
  rcases Nat.lt_or_ge M 2215 with g2214 | g2214
  · exact block_2190 M (by omega) (by omega)
  rcases Nat.lt_or_ge M 2240 with g2239 | g2239
  · exact block_2215 M (by omega) (by omega)
  rcases Nat.lt_or_ge M 2265 with g2264 | g2264
  · exact block_2240 M (by omega) (by omega)
  rcases Nat.lt_or_ge M 2290 with g2289 | g2289
  · exact block_2265 M (by omega) (by omega)
  rcases Nat.lt_or_ge M 2315 with g2314 | g2314
  · exact block_2290 M (by omega) (by omega)
  rcases Nat.lt_or_ge M 2340 with g2339 | g2339
  · exact block_2315 M (by omega) (by omega)
  rcases Nat.lt_or_ge M 2365 with g2364 | g2364
  · exact block_2340 M (by omega) (by omega)
  rcases Nat.lt_or_ge M 2390 with g2389 | g2389
  · exact block_2365 M (by omega) (by omega)
  rcases Nat.lt_or_ge M 2415 with g2414 | g2414
  · exact block_2390 M (by omega) (by omega)
  rcases Nat.lt_or_ge M 2440 with g2439 | g2439
  · exact block_2415 M (by omega) (by omega)
  exact block_2440 M (by omega) (by omega)

theorem main : H1 → H2 → OMA.R_mse_2700254_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hA hB M hlo
  by_cases hle : M ≤ 2464
  · exact hA M (by omega) hle
  · exact hB M (by omega)

end OMA.R_mse_2700254_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
