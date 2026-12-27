import OMAReductions.R_oeis_a087790_R1_H2_R1
import Mathlib

private lemma card_multiples_three (n : ℕ) :
    ((Finset.range (n + 1)).filter (fun k => 3 ∣ k)).card = n / 3 + 1 := by
  have hinj : Function.Injective (fun q : ℕ => 3 * q) := by
    intro a b h
    dsimp at h
    omega
  apply le_antisymm
  · have hsub : (Finset.range (n + 1)).filter (fun k => 3 ∣ k) ⊆
        (Finset.range (n / 3 + 1)).image (fun q => 3 * q) := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      rcases hk with ⟨hlt, ⟨q, rfl⟩⟩
      exact Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr (by omega), rfl⟩
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard
  · have hsub : (Finset.range (n / 3 + 1)).image (fun q => 3 * q) ⊆
        (Finset.range (n + 1)).filter (fun k => 3 ∣ k) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨q, hq, rfl⟩
      rw [Finset.mem_range] at hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨q, rfl⟩⟩
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard

theorem OMA.solution : OMA.R_oeis_a087790_R1_H2_R1.H1 := by
  intro f _ hdiv hrec
  refine ⟨?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hsum :
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 3 ∣ k), (f k : ℝ) =
          ((n / 3 + 1 : ℕ) : ℝ) := by
      have h1 :
          ∀ k ∈ (Finset.range (n + 1)).filter (fun k => 3 ∣ k), (f k : ℝ) = 1 := by
        intro k hk
        rw [hdiv k (Finset.mem_filter.mp hk).2]
        norm_num
      rw [Finset.sum_congr rfl h1, Finset.sum_const, card_multiples_three, nsmul_eq_mul, mul_one]
    rw [hsum]
    have hq_le : 3 * (n / 3) ≤ n := Nat.mul_div_le n 3
    have hq_gt : n < 3 * (n / 3 + 1) := Nat.lt_mul_div_succ n (by decide : 0 < 3)
    have hq_r1 : (3 : ℝ) * ((n / 3 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hq_le
    have hq_r2 : (n : ℝ) < (3 : ℝ) * (((n / 3 + 1 : ℕ) : ℝ)) := by exact_mod_cast hq_gt
    have habs : |(((n / 3 + 1 : ℕ) : ℝ) - (n : ℝ) / 3)| ≤ 1 := by
      rw [abs_le]
      push_cast at hq_r2 ⊢
      constructor <;> linarith
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    simp only [Real.norm_eq_abs, one_mul]
    exact habs.trans (le_trans hsqrt_ge (le_abs_self _))
  · intro m
    constructor
    · have hnd : ¬ (3 ∣ 9 * m + 2) := by omega
      have hstep : (4 * (9 * m + 2) + 2) / 3 = 3 * (4 * m + 1) := by omega
      rw [hrec (9 * m + 2) hnd, hstep, hdiv (3 * (4 * m + 1)) ⟨4 * m + 1, rfl⟩]
      decide
    · have hnd : ¬ (3 ∣ 9 * m + 4) := by omega
      have hstep : (4 * (9 * m + 4) + 2) / 3 = 3 * (4 * m + 2) := by omega
      rw [hrec (9 * m + 4) hnd, hstep, hdiv (3 * (4 * m + 2)) ⟨4 * m + 2, rfl⟩]
      decide
