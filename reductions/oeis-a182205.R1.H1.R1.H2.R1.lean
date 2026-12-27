import OMAReductions.R_oeis_a182205_R1_H1_R1

namespace OMA.R_oeis_a182205_R1_H1_R1_H2_R1

open OMA.S_oeis_a182205 Finset

/-- Stride-12 block-checkpoint reduction: because partial even-visit counts are monotone nondecreasing and `5 * (12 * k + r) < 12 * (5 * k + 5)` for all `0 ≤ r < 12`, checking `5 * k + 5 ≤ evenVisits(12 * k)` at multiples of `12` implies `5 * n ≤ 12 * evenVisits(n)` for all `n ≥ 12 * K`. -/
def H1 : Prop :=
  ∀ K : ℕ,
    (∀ k ≥ K, 5 * k + 5 ≤ ∑ i ∈ range (12 * k), if a i % 2 = 0 then 1 else 0) →
    ∀ n ≥ 12 * K, 5 * n ≤ 12 * (∑ i ∈ range n, if a i % 2 = 0 then 1 else 0)

/-- Stride-12 checkpoint bound `5 * k + 5 ≤ ∑_{i < 12k} [a(i) % 2 = 0]` eventually for seed `40`. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    5 * k + 5 ≤ ∑ i ∈ range (12 * k), if a i % 2 = 0 then 1 else 0

theorem main : H1 → H2 → OMA.R_oeis_a182205_R1_H1_R1.H2 := by
  intro h1 ⟨K, hK⟩
  exact OMA.R_oeis_a182205_R1_H1_R1.equivalent.mpr ⟨12 * K, h1 K hK⟩

end OMA.R_oeis_a182205_R1_H1_R1_H2_R1
