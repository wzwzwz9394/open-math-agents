import OMAReductions.R_oeis_a220272_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! H2 of oeis-a220272.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1: explicit witnesses for n up to 1153. -/

namespace OMA.R_oeis_a220272_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.R_oeis_a220272_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem block_904 (n : ℕ) (hlo : 904 ≤ n) (hhi : n ≤ 928) :
    n % 3 = 0 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 902, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 900, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 908, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 911, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨5, 893, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 912, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨8, 860, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 923, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_929 (n : ℕ) (hlo : 929 ≤ n) (hhi : n ≤ 953) :
    n % 3 = 0 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨5, 905, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨8, 869, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 932, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 935, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨9, 861, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨5, 920, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨8, 884, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 942, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_954 (n : ℕ) (hlo : 954 ≤ n) (hhi : n ≤ 978) :
    n % 3 = 0 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · intro h0; exact ⟨3, 945, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨5, 932, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 956, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨11, 842, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 962, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨5, 944, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨14, 776, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨9, 894, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 969, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_979 (n : ℕ) (hlo : 979 ≤ n) (hhi : n ≤ 1003) :
    n % 3 = 0 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 977, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 980, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 983, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 986, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 984, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 992, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 990, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨5, 977, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_1004 (n : ℕ) (hlo : 1004 ≤ n) (hhi : n ≤ 1028) :
    n % 3 = 0 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 1001, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨5, 983, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 1007, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 1005, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 1013, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨5, 995, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨11, 902, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 1017, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_1029 (n : ℕ) (hlo : 1029 ≤ n) (hhi : n ≤ 1053) :
    n % 3 = 0 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · intro h0; exact ⟨2, 1025, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 1028, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨5, 1010, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 1029, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨5, 1016, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 1040, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨8, 983, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨14, 854, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 1044, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_1054 (n : ℕ) (hlo : 1054 ≤ n) (hhi : n ≤ 1078) :
    n % 3 = 0 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨6, 1020, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 1055, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 1058, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 1061, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 1059, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨5, 1046, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 1065, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨6, 1041, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_1079 (n : ℕ) (hlo : 1079 ≤ n) (hhi : n ≤ 1103) :
    n % 3 = 0 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨6, 1044, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨11, 962, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 1082, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 1085, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨6, 1056, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 1091, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨5, 1073, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 1092, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_1104 (n : ℕ) (hlo : 1104 ≤ n) (hhi : n ≤ 1128) :
    n % 3 = 0 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · intro h0; exact ⟨3, 1095, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨15, 882, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 1106, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨6, 1077, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 1112, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 1110, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨8, 1058, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 1121, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨6, 1092, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_1129 (n : ℕ) (hlo : 1129 ≤ n) (hhi : n ≤ 1153) :
    n % 3 = 0 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 1127, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 1130, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨5, 1112, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨5, 1115, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 1134, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 1142, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨5, 1124, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 1148, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

def H1 : Prop := ∀ n : ℕ, 903 < n → n ≤ 1153 → n % 3 = 0 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime

def H2 : Prop := ∀ n : ℕ, 1153 < n → n % 3 = 0 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  rcases Nat.lt_or_ge n 929 with g928 | g928
  · exact block_904 n (by omega) (by omega) h0
  rcases Nat.lt_or_ge n 954 with g953 | g953
  · exact block_929 n (by omega) (by omega) h0
  rcases Nat.lt_or_ge n 979 with g978 | g978
  · exact block_954 n (by omega) (by omega) h0
  rcases Nat.lt_or_ge n 1004 with g1003 | g1003
  · exact block_979 n (by omega) (by omega) h0
  rcases Nat.lt_or_ge n 1029 with g1028 | g1028
  · exact block_1004 n (by omega) (by omega) h0
  rcases Nat.lt_or_ge n 1054 with g1053 | g1053
  · exact block_1029 n (by omega) (by omega) h0
  rcases Nat.lt_or_ge n 1079 with g1078 | g1078
  · exact block_1054 n (by omega) (by omega) h0
  rcases Nat.lt_or_ge n 1104 with g1103 | g1103
  · exact block_1079 n (by omega) (by omega) h0
  rcases Nat.lt_or_ge n 1129 with g1128 | g1128
  · exact block_1104 n (by omega) (by omega) h0
  exact block_1129 n (by omega) (by omega) h0

theorem main : H1 → H2 → OMA.R_oeis_a220272_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hA hB n s0 s1
  by_cases hle : n ≤ 1153
  · exact hA n (by omega) hle s1
  · exact hB n (by omega) s1

end OMA.R_oeis_a220272_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
