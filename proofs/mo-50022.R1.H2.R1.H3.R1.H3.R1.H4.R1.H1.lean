import OMAReductions.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

open Finset

namespace OMA.P_mo_50022_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1

-- Every root of 1 - (sum of distinct positive powers) lies in the annulus 1/2 < |z| < 2.
theorem annulus : ∀ (s : Finset ℕ) (z : ℂ), 0 ∉ s → 1 - ∑ n ∈ s, z ^ n = 0 →
    1 / 2 < ‖z‖ ∧ ‖z‖ < 2 := by
  intro s z hz h
  have hsum : ∑ n ∈ s, z ^ n = 1 := (sub_eq_zero.mp h).symm
  have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hle : (1 : ℝ) ≤ ∑ n ∈ s, ‖z‖ ^ n := by
    have h1 : ‖∑ n ∈ s, z ^ n‖ ≤ ∑ n ∈ s, ‖z ^ n‖ := norm_sum_le _ _
    rw [hsum, norm_one] at h1
    simpa [norm_pow] using h1
  constructor
  · by_contra hlow
    push Not at hlow
    have hsub : s ⊆ (range (s.sup id + 1)).erase 0 := by
      intro n hn
      refine mem_erase.mpr ⟨fun e => hz (e ▸ hn), mem_range.mpr ?_⟩
      have := Finset.le_sup (f := id) hn
      simp only [id] at this
      omega
    have hT := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => pow_nonneg hr0 i)
    have hsplit := Finset.sum_erase_add (range (s.sup id + 1)) (fun n => ‖z‖ ^ n)
      (mem_range.mpr (Nat.succ_pos _))
    have hgeom := geom_sum_mul_neg ‖z‖ (s.sup id + 1)
    have hpow0 : 0 ≤ ‖z‖ ^ (s.sup id + 1) := pow_nonneg hr0 _
    simp only [pow_zero] at hsplit
    set T := ∑ i ∈ range (s.sup id + 1), ‖z‖ ^ i
    have hT2 : 2 ≤ T := by linarith
    have hprod : 0 ≤ (T - 2) * (1 - ‖z‖) := mul_nonneg (by linarith) (by linarith)
    rcases eq_or_lt_of_le hr0 with h0 | hpos
    · nlinarith
    · have := pow_pos hpos (s.sup id + 1)
      nlinarith
  · by_contra hup
    push Not at hup
    have hne : s.Nonempty := by
      rcases s.eq_empty_or_nonempty with he | he
      · rw [he, sum_empty] at hsum
        exact absurd hsum zero_ne_one
      · exact he
    set m := s.max' hne with hmdef
    have hm : m ∈ s := s.max'_mem hne
    have hm0 : m ≠ 0 := fun e => hz (e ▸ hm)
    have hsplit := Finset.add_sum_erase s (fun n => z ^ n) hm
    have hzm : z ^ m = 1 - ∑ n ∈ s.erase m, z ^ n := by
      rw [← hsum, ← hsplit]
      ring
    have hnorm : ‖z‖ ^ m ≤ 1 + ∑ n ∈ s.erase m, ‖z‖ ^ n := by
      have h1 := norm_sub_le (1 : ℂ) (∑ n ∈ s.erase m, z ^ n)
      have h2 : ‖∑ n ∈ s.erase m, z ^ n‖ ≤ ∑ n ∈ s.erase m, ‖z ^ n‖ := norm_sum_le _ _
      rw [← hzm, norm_pow, norm_one] at h1
      simp only [norm_pow] at h2
      linarith
    have h0n : 0 ∉ s.erase m := fun h0 => hz (mem_of_mem_erase h0)
    have hins := Finset.sum_insert (f := fun n => ‖z‖ ^ n) h0n
    simp only [pow_zero] at hins
    have hsub : insert 0 (s.erase m) ⊆ range m := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_range.mpr (Nat.pos_of_ne_zero hm0)
      · obtain ⟨hxm, hxs⟩ := mem_erase.mp hx
        have := s.le_max' x hxs
        exact mem_range.mpr (lt_of_le_of_ne (hmdef ▸ this) hxm)
    have hT := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => pow_nonneg hr0 i)
    have hgeom := geom_sum_mul ‖z‖ m
    set T := ∑ i ∈ range m, ‖z‖ ^ i
    have hT0 : 0 ≤ T := Finset.sum_nonneg (fun i _ => pow_nonneg hr0 i)
    have hprod : 0 ≤ T * (‖z‖ - 2) := mul_nonneg hT0 (by linarith)
    nlinarith

end OMA.P_mo_50022_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 :=
  OMA.P_mo_50022_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1.annulus
