import OMAReductions.R_oeis_a086920_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a086920

theorem OMA.solution : OMA.R_oeis_a086920_R1_H2_R1_H2_R1.H1 := by
  intro n d hn
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have hmem : 0 ∈ range n := mem_range.mpr hn
    have hpos : 0 < ∑ i ∈ range n, 10 ^ ((d + 1) * i) :=
      Finset.sum_pos (fun i _ => by positivity) ⟨0, hmem⟩
    omega
  · have hle : ∑ i ∈ range n, 10 ^ ((d + 1) * i) ≤ n * 10 ^ ((d + 1) * n) := by
      calc ∑ i ∈ range n, 10 ^ ((d + 1) * i)
          ≤ ∑ _i ∈ range n, 10 ^ ((d + 1) * n) := by
            refine Finset.sum_le_sum fun i hi => Nat.pow_le_pow_right (by norm_num) ?_
            exact Nat.mul_le_mul_left (d + 1) (le_of_lt (mem_range.mp hi))
        _ = n * 10 ^ ((d + 1) * n) := by simp
    have hmul := Nat.mul_le_mul_left 10 hle
    simpa [Nat.mul_assoc] using hmul
  · intro k hk
    rw [mem_Ico] at hk
    have hkpos : k ≠ 0 := by
      have : 0 < 10 ^ d := by positivity
      omega
    have hlog : Nat.log 10 k = d := by
      rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, hkpos⟩)]
      exact hk
    have hlen : (Nat.digits 10 k).length = d + 1 := by
      rw [Nat.digits_len 10 k (by norm_num) hkpos, hlog]
    simp only [followedByOne, repeated, hlen]
    ring
