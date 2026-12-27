import OMAReductions.R_mse_3261953_R2_H2_R1_H1_R1

-- Reduction mse-3261953.R2.H2.R1.H1.R1.H2.R1 of step mse-3261953.R2.H2.R1.H1.R1.H2
-- Credit: @jeremymccartycollective-ai
-- PROVENANCE by Aslan

/-!
Split H2 of mse-3261953.R2.H2.R1.H1.R1 (the linear prime-count upper bound over odd
`t.2`, i.e. even anchors `n = 3^k * (6j + 4)`) by the parity of the exponent
`t.1 ∈ Ico (12*N) (13*N)`:
- `H1`: even exponents `t.1`,
- `H2`: odd exponents `t.1`.
The even and odd exponents partition `Ico (12*N) (13*N)`, and their counts add up to
`N`, so adding the two eventual bounds gives the full bound
`3001 * N * ((range N).filter Odd).card`.
-/

namespace OMA.R_mse_3261953_R2_H2_R1_H1_R1_H2_R1

open Finset Filter
open scoped Classical

private lemma card_even_add_card_odd (N : ℕ) :
    ((Ico (12*N) (13*N)).filter Even).card + ((Ico (12*N) (13*N)).filter Odd).card = N := by
  have h := Finset.card_filter_add_card_filter_not (s := Ico (12*N) (13*N)) (p := fun k => Even k)
  have hodd : (Ico (12*N) (13*N)).filter (fun k => ¬ Even k) = (Ico (12*N) (13*N)).filter Odd := by
    apply Finset.filter_congr
    intro k _
    simp [Nat.not_even_iff_odd]
  rw [hodd, Nat.card_Ico, show 13 * N - 12 * N = N by omega] at h
  exact h

/-- Upper bound for the linear prime count over even exponents `t.1` (odd `t.2`). -/
def H1 : Prop := ∀ᶠ N : ℕ in atTop,
    1000 *
      (∑ t ∈ (Ico (12*N) (13*N)).filter Even ×ˢ (range N).filter Odd,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card) ≤
      3001 * ((Ico (12*N) (13*N)).filter Even).card * ((range N).filter Odd).card

/-- Upper bound for the linear prime count over odd exponents `t.1` (odd `t.2`). -/
def H2 : Prop := ∀ᶠ N : ℕ in atTop,
    1000 *
      (∑ t ∈ (Ico (12*N) (13*N)).filter Odd ×ˢ (range N).filter Odd,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card) ≤
      3001 * ((Ico (12*N) (13*N)).filter Odd).card * ((range N).filter Odd).card

theorem main : H1 → H2 → OMA.R_mse_3261953_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2
  filter_upwards [h1, h2] with N hN1 hN2
  have hdisj_k : Disjoint ((Ico (12*N) (13*N)).filter Even) ((Ico (12*N) (13*N)).filter Odd) := by
    rw [Finset.disjoint_filter]
    intro k _ he ho
    exact (Nat.not_even_iff_odd.mpr ho) he
  have hunion_k :
      (Ico (12*N) (13*N)).filter Even ∪ (Ico (12*N) (13*N)).filter Odd = Ico (12*N) (13*N) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    · intro hk
      rcases Nat.even_or_odd k with he | ho
      · exact Or.inl ⟨hk, he⟩
      · exact Or.inr ⟨hk, ho⟩
  have hdisj_prod : Disjoint
      ((Ico (12*N) (13*N)).filter Even ×ˢ (range N).filter Odd)
      ((Ico (12*N) (13*N)).filter Odd ×ˢ (range N).filter Odd) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rw [Finset.mem_product] at ht1 ht2
    exact Finset.disjoint_left.mp hdisj_k ht1.1 ht2.1
  have hunion_prod :
      (Ico (12*N) (13*N)).filter Even ×ˢ (range N).filter Odd ∪
      (Ico (12*N) (13*N)).filter Odd ×ˢ (range N).filter Odd =
      Ico (12*N) (13*N) ×ˢ (range N).filter Odd := by
    rw [← Finset.union_product, hunion_k]
  rw [← hunion_prod, Finset.sum_union hdisj_prod, Nat.mul_add]
  have hsum := Nat.add_le_add hN1 hN2
  calc
    1000 * ∑ t ∈ (Ico (12 * N) (13 * N)).filter Even ×ˢ (range N).filter Odd,
        ((Ioo (3 ^ t.1 * (3 * t.2 + 1)) (3 ^ t.1 * (3 * t.2 + 1) + 659 * t.1 / 200)).filter Nat.Prime).card +
      1000 * ∑ t ∈ (Ico (12 * N) (13 * N)).filter Odd ×ˢ (range N).filter Odd,
        ((Ioo (3 ^ t.1 * (3 * t.2 + 1)) (3 ^ t.1 * (3 * t.2 + 1) + 659 * t.1 / 200)).filter Nat.Prime).card
      ≤ 3001 * ((Ico (12 * N) (13 * N)).filter Even).card * ((range N).filter Odd).card +
        3001 * ((Ico (12 * N) (13 * N)).filter Odd).card * ((range N).filter Odd).card := hsum
    _ = 3001 * (((Ico (12 * N) (13 * N)).filter Even).card +
          ((Ico (12 * N) (13 * N)).filter Odd).card) * ((range N).filter Odd).card := by ring
    _ = 3001 * N * ((range N).filter Odd).card := by rw [card_even_add_card_odd]

end OMA.R_mse_3261953_R2_H2_R1_H1_R1_H2_R1
