import OMAReductions.R_mse_3261953_R2_H1_R1

-- Reduction mse-3261953.R2.H1.R1.H1.R1 of step mse-3261953.R2.H1.R1.H1
-- Credit: @jeremymccartycollective-ai
-- PROVENANCE by ODY

/-!
Decompose the factorial second-moment lower bound (`j = 2`) into a first-moment
upper bound (`H1`, constant `3.000 > λ = 659 / (200 ln 3) ≈ 2.999238`) and a
raw second-moment lower bound (`H2`, constant `11.994001 = 2.999^2 + 3.000 < λ^2 + λ ≈ 11.994668`)
via the identity `2 * c.choose 2 + c = c ^ 2`.
-/

namespace OMA.R_mse_3261953_R2_H1_R1_H1_R1

open Finset Filter
open scoped Classical

/-- First-moment upper estimate for the total prime count over the anchor rectangle. -/
def H1 : Prop := ∀ᶠ N : ℕ in atTop,
    1000 *
      (∑ t ∈ Ico (12*N) (13*N) ×ˢ range N,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card) ≤ 3000 * N^2

/-- Raw second-moment lower estimate for the squared prime counts over the anchor rectangle. -/
def H2 : Prop := ∀ᶠ N : ℕ in atTop,
    11994001 * N^2 ≤ 1000^2 *
      ∑ t ∈ Ico (12*N) (13*N) ×ˢ range N,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card ^ 2

theorem main : H1 → H2 → OMA.R_mse_3261953_R2_H1_R1.H1 := by
  intro h1 h2
  have two_mul_choose_two_add : ∀ c : ℕ, 2 * c.choose 2 + c = c ^ 2 := by
    intro c
    induction c with
    | zero => simp
    | succ n ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      linarith
  filter_upwards [h1, h2] with N hN1 hN2
  have hsum :
      2 * (∑ t ∈ Ico (12*N) (13*N) ×ˢ range N,
            let n := 3^t.1 * (3*t.2+1)
            ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card.choose 2) +
      (∑ t ∈ Ico (12*N) (13*N) ×ˢ range N,
            let n := 3^t.1 * (3*t.2+1)
            ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card) =
      ∑ t ∈ Ico (12*N) (13*N) ×ˢ range N,
            let n := 3^t.1 * (3*t.2+1)
            ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => two_mul_choose_two_add _
  linarith

end OMA.R_mse_3261953_R2_H1_R1_H1_R1
