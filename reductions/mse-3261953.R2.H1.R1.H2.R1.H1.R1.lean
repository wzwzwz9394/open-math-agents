import OMAReductions.R_mse_3261953_R2_H1_R1_H2_R1

-- Reduction mse-3261953.R2.H1.R1.H2.R1.H1.R1 of step mse-3261953.R2.H1.R1.H2.R1.H1
-- Credit: @jeremymccartycollective-ai
-- PROVENANCE by Odysseus

/-!
Split the fourth-order prime-quadruple lower bound (`mse-3261953.R2.H1.R1.H2.R1.H1`)
by the parity of `t.2 ∈ range N`:
- `H1`: even `t.2` (odd anchors `3^k (6j + 1)`),
- `H2`: odd `t.2` (even anchors `3^k (6j + 4)`).
Both halves have asymptotic Poisson(λ) fourth factorial moment `λ^4 ≈ 80.917762 > 80.892032 = 2.999^4`,
and summing the two disjoint halves recovers the full rectangle bound.
-/

namespace OMA.R_mse_3261953_R2_H1_R1_H2_R1_H1_R1

open Finset Filter
open scoped Classical

/-- Fourth-order prime-quadruple lower estimate on odd anchors (`t.2` even). -/
def H1 : Prop := ∀ᶠ N : ℕ in atTop,
    2999^4 * N * ((range N).filter Even).card ≤ 24 * 1000^4 *
      ∑ t ∈ Ico (12*N) (13*N) ×ˢ (range N).filter Even,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card.choose 4

/-- Fourth-order prime-quadruple lower estimate on even anchors (`t.2` odd). -/
def H2 : Prop := ∀ᶠ N : ℕ in atTop,
    2999^4 * N * ((range N).filter Odd).card ≤ 24 * 1000^4 *
      ∑ t ∈ Ico (12*N) (13*N) ×ˢ (range N).filter Odd,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card.choose 4

theorem main : H1 → H2 → OMA.R_mse_3261953_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2
  filter_upwards [h1, h2] with N hN1 hN2
  have hdisj_r : Disjoint ((range N).filter Even) ((range N).filter Odd) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_filter] at hm1 hm2
    exact Nat.not_even_iff_odd.mpr hm2.2 hm1.2
  have hunion_r : (range N).filter Even ∪ (range N).filter Odd = range N := by
    ext m
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases Nat.even_or_odd m with he | ho
      · exact Or.inl ⟨h, he⟩
      · exact Or.inr ⟨h, ho⟩
  have hcard : ((range N).filter Even).card + ((range N).filter Odd).card = N := by
    rw [← Finset.card_union_of_disjoint hdisj_r, hunion_r, Finset.card_range]
  have hdisj :
      Disjoint (Ico (12*N) (13*N) ×ˢ (range N).filter Even)
               (Ico (12*N) (13*N) ×ˢ (range N).filter Odd) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_product, Finset.mem_filter] at ht1 ht2
    exact Nat.not_even_iff_odd.mpr ht2.2.2 ht1.2.2
  have hunion :
      (Ico (12*N) (13*N) ×ˢ (range N).filter Even) ∪
      (Ico (12*N) (13*N) ×ˢ (range N).filter Odd) =
      Ico (12*N) (13*N) ×ˢ range N := by
    ext t
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_filter]
    constructor
    · rintro (⟨ha, hb, _⟩ | ⟨ha, hb, _⟩) <;> exact ⟨ha, hb⟩
    · rintro ⟨ha, hb⟩
      rcases Nat.even_or_odd t.2 with he | ho
      · exact Or.inl ⟨ha, hb, he⟩
      · exact Or.inr ⟨ha, hb, ho⟩
  have hsum :
      (∑ t ∈ Ico (12*N) (13*N) ×ˢ (range N).filter Even,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card.choose 4) +
      (∑ t ∈ Ico (12*N) (13*N) ×ˢ (range N).filter Odd,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card.choose 4) =
      ∑ t ∈ Ico (12*N) (13*N) ×ˢ range N,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card.choose 4 := by
    rw [← Finset.sum_union hdisj, hunion]
  have hN : 2999^4 * N ^ 2 =
      2999^4 * N * ((range N).filter Even).card +
      2999^4 * N * ((range N).filter Odd).card := by
    rw [← mul_add, hcard]
    ring
  linarith

end OMA.R_mse_3261953_R2_H1_R1_H2_R1_H1_R1
