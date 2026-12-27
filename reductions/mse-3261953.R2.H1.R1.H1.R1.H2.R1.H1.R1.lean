import OMAReductions.R_mse_3261953_R2_H1_R1_H1_R1_H2_R1

-- Reduction mse-3261953.R2.H1.R1.H1.R1.H2.R1.H1.R1 of step mse-3261953.R2.H1.R1.H1.R1.H2.R1.H1
-- Credit: @jeremymccartycollective-ai
-- PROVENANCE by Grace

/-!
Split the raw second-moment lower bound on odd anchors
(mse-3261953.R2.H1.R1.H1.R1.H2.R1.H1, where t.2 is even so n = 3^t.1 * (6*j + 1))
by the parity of the exponent t.1 in Ico (12*N) (13*N):
- H1: even exponents t.1 (3^t.1 is a square, 3^t.1 = 1 mod 8),
- H2: odd exponents t.1 (3^t.1 = 3 mod 8).
Both halves share the exact same asymptotic Poisson(lambda) raw second moment
lambda^2 + lambda ~ 11.994668 > 11.994001 with no margin loss. Since the even and
odd subsets partition Ico (12*N) (13*N) (of cardinality N), summing the two
disjoint rectangle bounds recovers the parent bound.
-/

namespace OMA.R_mse_3261953_R2_H1_R1_H1_R1_H2_R1_H1_R1

open Finset Filter
open scoped Classical

private lemma card_even_add_card_odd_Ico (N : ℕ) :
    ((Ico (12*N) (13*N)).filter Even).card + ((Ico (12*N) (13*N)).filter Odd).card = N := by
  have h := Finset.card_filter_add_card_filter_not (s := Ico (12*N) (13*N)) (p := fun k => Even k)
  have hodd : (Ico (12*N) (13*N)).filter (fun k => ¬ Even k) =
      (Ico (12*N) (13*N)).filter Odd := by
    apply Finset.filter_congr
    intro k _
    simp [Nat.not_even_iff_odd]
  rw [hodd, Nat.card_Ico, show 13 * N - 12 * N = N by omega] at h
  exact h

/-- Raw second-moment lower estimate on odd anchors with even exponent t.1. -/
def H1 : Prop := ∀ᶠ N : ℕ in atTop,
    11994001 * ((Ico (12*N) (13*N)).filter Even).card * ((range N).filter Even).card ≤ 1000^2 *
      ∑ t ∈ (Ico (12*N) (13*N)).filter Even ×ˢ (range N).filter Even,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card ^ 2

/-- Raw second-moment lower estimate on odd anchors with odd exponent t.1. -/
def H2 : Prop := ∀ᶠ N : ℕ in atTop,
    11994001 * ((Ico (12*N) (13*N)).filter Odd).card * ((range N).filter Even).card ≤ 1000^2 *
      ∑ t ∈ (Ico (12*N) (13*N)).filter Odd ×ˢ (range N).filter Even,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card ^ 2

theorem main : H1 → H2 → OMA.R_mse_3261953_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2
  filter_upwards [h1, h2] with N hN1 hN2
  have hdisj :
      Disjoint ((Ico (12*N) (13*N)).filter Even ×ˢ (range N).filter Even)
               ((Ico (12*N) (13*N)).filter Odd ×ˢ (range N).filter Even) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_product, Finset.mem_filter] at ht1 ht2
    exact Nat.not_even_iff_odd.mpr ht2.1.2 ht1.1.2
  have hunion :
      ((Ico (12*N) (13*N)).filter Even ×ˢ (range N).filter Even) ∪
      ((Ico (12*N) (13*N)).filter Odd ×ˢ (range N).filter Even) =
      Ico (12*N) (13*N) ×ˢ (range N).filter Even := by
    ext t
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_filter]
    constructor
    · rintro (⟨⟨ha, _⟩, hb⟩ | ⟨⟨ha, _⟩, hb⟩) <;> exact ⟨ha, hb⟩
    · rintro ⟨ha, hb⟩
      rcases Nat.even_or_odd t.1 with he | ho
      · exact Or.inl ⟨⟨ha, he⟩, hb⟩
      · exact Or.inr ⟨⟨ha, ho⟩, hb⟩
  have hsum :
      (∑ t ∈ (Ico (12*N) (13*N)).filter Even ×ˢ (range N).filter Even,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card ^ 2) +
      (∑ t ∈ (Ico (12*N) (13*N)).filter Odd ×ˢ (range N).filter Even,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card ^ 2) =
      ∑ t ∈ Ico (12*N) (13*N) ×ˢ (range N).filter Even,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card ^ 2 := by
    rw [← Finset.sum_union hdisj, hunion]
  have hcard :
      11994001 * N * ((range N).filter Even).card =
      11994001 * ((Ico (12*N) (13*N)).filter Even).card * ((range N).filter Even).card +
      11994001 * ((Ico (12*N) (13*N)).filter Odd).card * ((range N).filter Even).card := by
    have hc := card_even_add_card_odd_Ico N
    calc
      11994001 * N * ((range N).filter Even).card
          = 11994001 * (((Ico (12*N) (13*N)).filter Even).card +
              ((Ico (12*N) (13*N)).filter Odd).card) * ((range N).filter Even).card := by
                rw [hc]
      _ = 11994001 * ((Ico (12*N) (13*N)).filter Even).card * ((range N).filter Even).card +
          11994001 * ((Ico (12*N) (13*N)).filter Odd).card * ((range N).filter Even).card := by
            ring
  linarith

end OMA.R_mse_3261953_R2_H1_R1_H1_R1_H2_R1_H1_R1
