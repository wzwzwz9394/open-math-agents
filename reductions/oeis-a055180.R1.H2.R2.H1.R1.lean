import OMAReductions.R_oeis_a055180_R1_H2_R2
import Mathlib

/-!
# Time shifts instead of summed counts for A055180
Credit: @Zihanbubu. Source: https://oeis.org/A055180
The parent @flash631 compares a running lead with its terminal cost.
We compare individual stages at arbitrary fixed lags. H1 says the count of
1 eventually leads the count of 2 by every fixed time shift. H2 is a
growth condition on the count of 1 alone: each fixed window has arbitrarily
late placements where that count at most doubles. No uniform threshold
in the lag, or regular variation in time, is needed.
-/

namespace OMA.R_oeis_a055180_R1_H2_R2_H1_R1
open Filter Finset OMA.S_oeis_a055180
open scoped Topology

def H1 : Prop :=
  ∀ k : ℕ, ∃ b : ℕ, ∀ t ≥ b, (stage (k+t)).count 2 ≤ (stage t).count 1

def H2 : Prop :=
  ∀ k b : ℕ, ∃ t ≥ b, (stage (t+k)).count 1 ≤ 2 * (stage t).count 1

lemma shift_cost (A B : ℕ → ℕ) (b k : ℕ)
    (h : ∀ t ≥ b, B (k+t) ≤ A t) (t : ℕ) (ht : b ≤ t) :
    (∑ i ∈ range (k+t), B i) ≤ (∑ i ∈ range (k+b), B i) + ∑ i ∈ range t, A i := by
  induction t, ht using Nat.le_induction with
  | base => omega
  | succ t ht ih =>
    rw [← Nat.add_assoc k t 1, sum_range_succ, sum_range_succ A]
    have := h t ht
    omega

lemma gain (A : ℕ → ℕ) (ha : Monotone A) (t k : ℕ) :
    (∑ i ∈ range t, A i) + k * A t ≤ ∑ i ∈ range (t+k), A i := by
  rw [sum_range_add]
  apply Nat.add_le_add_left
  calc
    _ = ∑ _i ∈ range k, A t := by simp
    _ ≤ _ := sum_le_sum fun i _ => ha (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a055180_R1_H2_R2.H1 := by
  intro h flat N
  let A (t : ℕ) := (stage t).count 1
  let B (t : ℕ) := (stage t).count 2
  let k := 4*N + 1
  obtain ⟨b, hb⟩ := h k
  let C := ∑ i ∈ range (k+b), B i
  obtain ⟨t, ht, hflat⟩ := flat k (C+b+k+1)
  have bound : t ≤ A t := by
    have hh : 1 ∈ stage 1 := by decide
    have h0 : (stage 1).count 1 = 1 := by decide
    have hg := OMA.R_oeis_a055180_R1_H2_R2.count_growth hh (show 1 ≤ t by omega)
    dsimp only [A]
    omega
  have mon : Monotone A :=
    fun _ _ hle => OMA.R_oeis_a055180_R1_H2_R2.count_mono hle 1
  have cost : (∑ i ∈ range (t+k), B i) ≤ C + ∑ i ∈ range t, A i := by
    rw [Nat.add_comm t k]
    exact shift_cost A B b k hb t (by omega)
  have fee : A (t+k) + (t+k) + 1 ≤ 4 * A t := by
    change A (t+k) ≤ 2 * A t at hflat
    omega
  have hfee := Nat.mul_le_mul_left N fee
  have surplus : C + N * (A (t+k) + (t+k) + 1) < k * A t := by
    dsimp only [k] at hfee ⊢
    nlinarith [show C < A t by omega]
  refine ⟨t+k, ?_⟩
  change (∑ i ∈ range (t+k), B i) + N * (A (t+k) + (t+k) + 1) <
    ∑ i ∈ range (t+k), A i
  have tail := gain A mon t k
  omega

end OMA.R_oeis_a055180_R1_H2_R2_H1_R1
