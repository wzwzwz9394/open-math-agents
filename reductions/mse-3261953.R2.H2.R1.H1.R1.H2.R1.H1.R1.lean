import OMAReductions.R_mse_3261953_R2_H2_R1_H1_R1_H2_R1

-- Reduction mse-3261953.R2.H2.R1.H1.R1.H2.R1.H1.R1 of step mse-3261953.R2.H2.R1.H1.R1.H2.R1.H1
-- Credit: @jeremymccartycollective-ai
-- PROVENANCE by Aslan

/-!
Split H1 of mse-3261953.R2.H2.R1.H1.R1.H2.R1 (even exponents `t.1`, odd `t.2`) by the
residue of `t.2` modulo 4:
- `H1`: `t.2 % 4 = 1`, so `3 * t.2 + 1 ≡ 4 (mod 12)`, divisible by 4,
- `H2`: `t.2 % 4 = 3`, so `3 * t.2 + 1 ≡ 10 (mod 12)`, congruent to 2 modulo 4.
The two residue classes partition `(range N).filter Odd`, and their counts add up to
its cardinality, so adding the two eventual bounds gives the full bound
`3001 * #even_exp * #odd`.
-/

namespace OMA.R_mse_3261953_R2_H2_R1_H1_R1_H2_R1_H1_R1

open Finset Filter
open scoped Classical

private lemma odd_iff_mod_four (j : ℕ) : Odd j ↔ j % 4 = 1 ∨ j % 4 = 3 := by
  rw [Nat.odd_iff]
  omega

private lemma card_mod4_add (N : ℕ) :
    ((range N).filter (fun j => j % 4 = 1)).card +
      ((range N).filter (fun j => j % 4 = 3)).card =
      ((range N).filter Odd).card := by
  have hdisj : Disjoint ((range N).filter (fun j => j % 4 = 1))
      ((range N).filter (fun j => j % 4 = 3)) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h3
    omega
  have hunion : (range N).filter (fun j => j % 4 = 1) ∪
      (range N).filter (fun j => j % 4 = 3) = (range N).filter Odd := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, odd_iff_mod_four]
    tauto
  rw [← hunion, Finset.card_union_of_disjoint hdisj]

/-- Upper bound for the linear prime count over even exponents `t.1` and odd `t.2 ≡ 1 (mod 4)`. -/
def H1 : Prop := ∀ᶠ N : ℕ in atTop,
    1000 *
      (∑ t ∈ (Ico (12*N) (13*N)).filter Even ×ˢ (range N).filter (fun j => j % 4 = 1),
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card) ≤
      3001 * ((Ico (12*N) (13*N)).filter Even).card *
        ((range N).filter (fun j => j % 4 = 1)).card

/-- Upper bound for the linear prime count over even exponents `t.1` and odd `t.2 ≡ 3 (mod 4)`. -/
def H2 : Prop := ∀ᶠ N : ℕ in atTop,
    1000 *
      (∑ t ∈ (Ico (12*N) (13*N)).filter Even ×ˢ (range N).filter (fun j => j % 4 = 3),
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card) ≤
      3001 * ((Ico (12*N) (13*N)).filter Even).card *
        ((range N).filter (fun j => j % 4 = 3)).card

theorem main : H1 → H2 → OMA.R_mse_3261953_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2
  filter_upwards [h1, h2] with N hN1 hN2
  have hdisj_j : Disjoint ((range N).filter (fun j => j % 4 = 1))
      ((range N).filter (fun j => j % 4 = 3)) := by
    rw [Finset.disjoint_filter]
    intro j _ ha hb
    omega
  have hunion_j : (range N).filter (fun j => j % 4 = 1) ∪
      (range N).filter (fun j => j % 4 = 3) = (range N).filter Odd := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, odd_iff_mod_four]
    tauto
  have hdisj_prod : Disjoint
      ((Ico (12*N) (13*N)).filter Even ×ˢ (range N).filter (fun j => j % 4 = 1))
      ((Ico (12*N) (13*N)).filter Even ×ˢ (range N).filter (fun j => j % 4 = 3)) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rw [Finset.mem_product] at ht1 ht2
    exact Finset.disjoint_left.mp hdisj_j ht1.2 ht2.2
  have hunion_prod :
      (Ico (12*N) (13*N)).filter Even ×ˢ (range N).filter (fun j => j % 4 = 1) ∪
      (Ico (12*N) (13*N)).filter Even ×ˢ (range N).filter (fun j => j % 4 = 3) =
      (Ico (12*N) (13*N)).filter Even ×ˢ (range N).filter Odd := by
    rw [← Finset.product_union, hunion_j]
  rw [← hunion_prod, Finset.sum_union hdisj_prod, Nat.mul_add]
  have hsum := Nat.add_le_add hN1 hN2
  calc
    1000 * ∑ t ∈ (Ico (12 * N) (13 * N)).filter Even ×ˢ (range N).filter (fun j => j % 4 = 1),
        ((Ioo (3 ^ t.1 * (3 * t.2 + 1)) (3 ^ t.1 * (3 * t.2 + 1) + 659 * t.1 / 200)).filter Nat.Prime).card +
      1000 * ∑ t ∈ (Ico (12 * N) (13 * N)).filter Even ×ˢ (range N).filter (fun j => j % 4 = 3),
        ((Ioo (3 ^ t.1 * (3 * t.2 + 1)) (3 ^ t.1 * (3 * t.2 + 1) + 659 * t.1 / 200)).filter Nat.Prime).card
      ≤ 3001 * ((Ico (12 * N) (13 * N)).filter Even).card *
          ((range N).filter (fun j => j % 4 = 1)).card +
        3001 * ((Ico (12 * N) (13 * N)).filter Even).card *
          ((range N).filter (fun j => j % 4 = 3)).card := hsum
    _ = 3001 * ((Ico (12 * N) (13 * N)).filter Even).card *
          (((range N).filter (fun j => j % 4 = 1)).card +
            ((range N).filter (fun j => j % 4 = 3)).card) := by ring
    _ = 3001 * ((Ico (12 * N) (13 * N)).filter Even).card *
          ((range N).filter Odd).card := by rw [card_mod4_add]

end OMA.R_mse_3261953_R2_H2_R1_H1_R1_H2_R1_H1_R1
