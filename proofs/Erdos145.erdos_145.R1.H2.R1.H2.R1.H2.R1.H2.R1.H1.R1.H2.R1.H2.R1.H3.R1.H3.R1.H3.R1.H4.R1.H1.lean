import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1

open Finset
open OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1

private def largeShifts (v L : ℕ) : Finset ℕ :=
  (Icc 1 L).filter fun j => ∃ p ∈ Ioc (L / 8) (v + L), p.Prime ∧ p ^ 2 ∣ v + j

private def multiples (v L d : ℕ) : Finset ℕ :=
  (Icc 1 L).filter fun j => d ^ 2 ∣ v + j

private lemma multiples_card (v L d : ℕ) :
    (multiples v L d).card ≤ L / d ^ 2 + 1 := by
  classical
  let S := multiples v L d
  change S.card ≤ _
  by_cases hS : S.Nonempty
  · let j₀ := S.min' hS
    have hj₀ : j₀ ∈ S := Finset.min'_mem S hS
    let f (j : ℕ) := (j - j₀) / d ^ 2
    have hmul (j : ℕ) (hj : j ∈ S) : j = j₀ + d ^ 2 * f j := by
      have hle : j₀ ≤ j := Finset.min'_le S j hj
      have hd : d ^ 2 ∣ j - j₀ := by
        have hd₀ := (mem_filter.mp hj₀).2
        have hdj := (mem_filter.mp hj).2
        have hdiff : (v + j) - (v + j₀) = j - j₀ := by omega
        rw [← hdiff]
        exact Nat.dvd_sub hdj hd₀
      have heq := Nat.mul_div_cancel' hd
      change d ^ 2 * f j = j - j₀ at heq
      omega
    have hinj : Set.InjOn f S := by
      intro j hj i hi heq
      rw [hmul j hj, hmul i hi, heq]
    have hsub : S.image f ⊆ range (L / d ^ 2 + 1) := by
      intro q hq
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hq
      have hjL := (mem_Icc.mp (mem_filter.mp hj).1).2
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    rw [← card_image_iff.mpr hinj, ← card_range (L / d ^ 2 + 1)]
    exact card_le_card hsub
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

private lemma finite_square_sum (m : ℕ) :
    (∑ i ∈ range m, (1 : ℚ) / ((i : ℚ) + 2) ^ 2) ≤ 3 / 4 := by
  have h (b : ℕ) : (∑ i ∈ range (b + 1), (1 : ℚ) / ((i : ℚ) + 2) ^ 2) ≤
      3 / 4 - 1 / ((b : ℚ) + 2) := by
    induction b with
    | zero => norm_num
    | succ b ih =>
      rw [sum_range_succ]
      push_cast
      have hp : 0 < (b : ℚ) + 2 := by positivity
      have hq : 0 < (b : ℚ) + 1 + 2 := by positivity
      have hterm : (1 : ℚ) / ((b : ℚ) + 1 + 2) ^ 2 ≤
          1 / ((b : ℚ) + 2) - 1 / ((b : ℚ) + 1 + 2) := by
        calc
          _ ≤ 1 / (((b : ℚ) + 2) * ((b : ℚ) + 1 + 2)) := by
            apply one_div_le_one_div_of_le (by positivity)
            nlinarith
          _ = _ := by field_simp; ring
      linarith
  cases m with
  | zero => norm_num
  | succ b => exact (h b).trans (sub_le_self _ (by positivity))

private lemma extraction (v L : ℕ) (hbad : ∀ j ∈ Icc 1 L, ¬ Squarefree (v+j)) :
    L ≤ 8 * (largeShifts v L).card := by
  classical
  let m := L / 8
  let small := (range m).biUnion fun d => multiples v L (d + 2)
  have hcover : Icc 1 L ⊆ small ∪ largeShifts v L := by
    intro j hj
    have hj' := mem_Icc.mp hj
    have hn : ¬ Squarefree (v + j) := hbad j hj
    rw [Nat.squarefree_iff_prime_squarefree] at hn
    push Not at hn
    obtain ⟨p, hp, hd⟩ := hn
    have hd' : p ^ 2 ∣ v + j := by simpa only [pow_two] using hd
    have hp₂ : 2 ≤ p := hp.two_le
    by_cases hpm : p ≤ L / 8
    · apply mem_union_left
      apply mem_biUnion.mpr
      refine ⟨p - 2, mem_range.mpr (by dsimp [m]; omega), ?_⟩
      have he : p - 2 + 2 = p := by omega
      exact mem_filter.mpr ⟨hj, by simpa only [he] using hd'⟩
    · apply mem_union_right
      apply mem_filter.mpr
      refine ⟨hj, p, mem_Ioc.mpr ⟨by omega, ?_⟩, hp, hd'⟩
      have hpp := Nat.le_of_dvd (by omega : 0 < v+j) hd'
      have hp_le : p ≤ p ^ 2 := by nlinarith
      omega
  have hbig : L ≤ small.card + (largeShifts v L).card := by
    have hcard : (Icc 1 L).card = L := by simp
    refine hcard.ge.trans ?_
    exact (card_le_card hcover).trans (card_union_le _ _)
  have hsmall : (small.card : ℚ) ≤ (7 / 8 : ℚ) * L := by
    have hsum : (small.card : ℚ) ≤
        ∑ d ∈ range m, ((multiples v L (d + 2)).card : ℚ) := by
      exact_mod_cast card_biUnion_le
    calc
      _ ≤ ∑ d ∈ range m, ((multiples v L (d + 2)).card : ℚ) := hsum
      _ ≤ ∑ d ∈ range m, ((L : ℚ) * (1 / ((d : ℚ) + 2) ^ 2) + 1) := by
        apply sum_le_sum
        intro d _
        have hc : ((multiples v L (d+2)).card : ℚ) ≤ ((L / (d+2)^2 : ℕ) : ℚ) + 1 := by
          exact_mod_cast multiples_card v L (d+2)
        have hd : ((L / (d+2)^2 : ℕ) : ℚ) ≤ (L : ℚ) / ((d : ℚ)+2)^2 := by
          apply (le_div_iff₀ (by positivity)).2
          exact_mod_cast Nat.div_mul_le_self L ((d+2)^2)
        simpa only [div_eq_mul_inv, one_mul] using hc.trans (add_le_add_left hd 1)
      _ = (L : ℚ) * (∑ d ∈ range m, (1 : ℚ) / ((d : ℚ) + 2) ^ 2) + m := by
        rw [sum_add_distrib, mul_sum]
        simp
      _ ≤ _ := by
        have hw := mul_le_mul_of_nonneg_left (finite_square_sum m) (show (0 : ℚ) ≤ L by positivity)
        have hm : (m : ℚ) * 8 ≤ L := by exact_mod_cast Nat.div_mul_le_self L 8
        linarith
  have hc : (L : ℚ) ≤ (small.card : ℚ) + (largeShifts v L).card := by exact_mod_cast hbig
  have hh : (L : ℚ) ≤ 8 * (largeShifts v L).card := by linarith
  exact_mod_cast hh

end OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 :=
  OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1.extraction
