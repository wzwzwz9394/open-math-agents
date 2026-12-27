import OMAReductions.R_mse_3261953_R2_H2_R1

-- PROVENANCE by Marcellus
-- Reduction mse-3261953.R2.H2.R1.H1.R1 of step mse-3261953.R2.H2.R1.H1
-- Credit: @jeremymccartycollective-ai

/-!
Split H1 of mse-3261953.R2.H2.R1 (the linear prime-count upper bound `j = 1`)
by the parity of the second coordinate `t.2 ∈ range N`:
- `H1`: even `t.2`, corresponding to odd anchors `n = 3^k * (6j + 1)` where primes
  in `(n, n + ⌊659k/200⌋)` lie at even offsets from `n`.
- `H2`: odd `t.2`, corresponding to even anchors `n = 3^k * (6j + 4)` where primes
  in `(n, n + ⌊659k/200⌋)` lie at odd offsets from `n`.
Since `(range N).filter Even` and `(range N).filter Odd` partition `range N`,
adding the two eventual bounds yields the full rectangle bound `3001 * N^2`.
-/

namespace OMA.R_mse_3261953_R2_H2_R1_H1_R1

open Finset Filter
open scoped Classical

/-- Upper bound for the linear prime count over even `t.2` (odd anchors `n`). -/
def H1 : Prop := ∀ᶠ N : ℕ in atTop,
    1000 *
      (∑ t ∈ Ico (12*N) (13*N) ×ˢ (range N).filter Even,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card) ≤
      3001 * N * ((range N).filter Even).card

/-- Upper bound for the linear prime count over odd `t.2` (even anchors `n`). -/
def H2 : Prop := ∀ᶠ N : ℕ in atTop,
    1000 *
      (∑ t ∈ Ico (12*N) (13*N) ×ˢ (range N).filter Odd,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card) ≤
      3001 * N * ((range N).filter Odd).card

theorem main : H1 → H2 → OMA.R_mse_3261953_R2_H2_R1.H1 := by
  intro h1 h2
  filter_upwards [h1, h2] with N hN1 hN2
  have hdisj_i : Disjoint ((range N).filter Even) ((range N).filter Odd) := by
    rw [Finset.disjoint_filter]
    intro i _ he ho
    exact (Nat.not_even_iff_odd.mpr ho) he
  have hunion_i : (range N).filter Even ∪ (range N).filter Odd = range N := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    · intro hi
      rcases Nat.even_or_odd i with he | ho
      · exact Or.inl ⟨hi, he⟩
      · exact Or.inr ⟨hi, ho⟩
  have hcard : ((range N).filter Even).card + ((range N).filter Odd).card = N := by
    rw [← Finset.card_union_of_disjoint hdisj_i, hunion_i, Finset.card_range]
  have hdisj_prod : Disjoint
      (Ico (12*N) (13*N) ×ˢ (range N).filter Even)
      (Ico (12*N) (13*N) ×ˢ (range N).filter Odd) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rw [Finset.mem_product] at ht1 ht2
    exact Finset.disjoint_left.mp hdisj_i ht1.2 ht2.2
  have hunion_prod :
      Ico (12*N) (13*N) ×ˢ (range N).filter Even ∪
      Ico (12*N) (13*N) ×ˢ (range N).filter Odd =
      Ico (12*N) (13*N) ×ˢ range N := by
    rw [← Finset.product_union, hunion_i]
  rw [← hunion_prod, Finset.sum_union hdisj_prod, Nat.mul_add]
  have hsum := Nat.add_le_add hN1 hN2
  calc
    1000 * ∑ t ∈ Ico (12 * N) (13 * N) ×ˢ (range N).filter Even,
        ((Ioo (3 ^ t.1 * (3 * t.2 + 1)) (3 ^ t.1 * (3 * t.2 + 1) + 659 * t.1 / 200)).filter Nat.Prime).card +
      1000 * ∑ t ∈ Ico (12 * N) (13 * N) ×ˢ (range N).filter Odd,
        ((Ioo (3 ^ t.1 * (3 * t.2 + 1)) (3 ^ t.1 * (3 * t.2 + 1) + 659 * t.1 / 200)).filter Nat.Prime).card
      ≤ 3001 * N * ((range N).filter Even).card + 3001 * N * ((range N).filter Odd).card := hsum
    _ = 3001 * N * (((range N).filter Even).card + ((range N).filter Odd).card) := by rw [← Nat.mul_add]
    _ = 3001 * N * N := by rw [hcard]
    _ = 3001 * N ^ 2 := by ring

end OMA.R_mse_3261953_R2_H2_R1_H1_R1
