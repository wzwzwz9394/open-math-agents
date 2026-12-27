import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

private lemma div_lt_ceil_div {i n B : ℕ} (hi : i < n) (hB : 0 < B) :
    i / B < (n + B - 1) / B := by
  have h1 : i / B * B ≤ i := Nat.div_mul_le_self i B
  have h2 : i / B * B + B ≤ n + B - 1 := by omega
  have h3 : (i / B + 1) * B ≤ n + B - 1 := by
    rw [Nat.add_mul, Nat.one_mul]
    exact h2
  have h4 : i / B + 1 ≤ (n + B - 1) / B := (Nat.le_div_iff_mul_le hB).mpr h3
  omega

private lemma chunk_all_sound (n B : ℕ) (f : ℕ → Bool) (hB : 0 < B)
    (hchunks : ∀ c < (n + B - 1) / B,
      (List.range B).all (fun r => decide (n ≤ c * B + r) || f (c * B + r)) = true) :
    (List.range n).all f = true := by
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  have hc : i / B < (n + B - 1) / B := div_lt_ceil_div hi hB
  have hchunk := hchunks (i / B) hc
  rw [List.all_eq_true] at hchunk
  have hr : i % B ∈ List.range B := List.mem_range.mpr (Nat.mod_lt i hB)
  have hres := hchunk (i % B) hr
  have hmul : i / B * B + i % B = i := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod i B
  rw [hmul] at hres
  have hnot : ¬ (n ≤ i) := by omega
  simp [hnot] at hres
  exact hres

private lemma trial_div_prime (p : ℕ)
    (h : (decide (2 ≤ p) &&
      (List.range (Nat.sqrt p + 1)).all (fun d => decide (d < 2 ∨ p % d ≠ 0))) = true) :
    Nat.Prime p := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  rcases h with ⟨hp2, hall⟩
  rw [Nat.prime_def_le_sqrt]
  refine ⟨hp2, ?_⟩
  intro m hm2 hmsq hdvd
  rcases hall m (by omega) with hlt | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

end OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 :=
  ⟨OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.chunk_all_sound,
   OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.trial_div_prime⟩
