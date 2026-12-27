import OMAReductions.R_Erdos950_erdos_950_parts_ii_R2

namespace OMA.R_Erdos950_erdos_950_parts_ii_R2_H2_R1

open Finset

/-- A finite sieve problem. Extend any admissible pattern by a disjoint
block of reciprocal mass at least one, retaining admissibility. -/
def H1 : Prop :=
  ∀ s : Finset ℕ, ((∀ d ∈ s, 0 < d) ∧ (∀ q : ℕ, q.Prime → ∃ a : ℕ, ∀ d ∈ s, d % q ≠ a % q)) → ∃ t : Finset ℕ,
    Disjoint s t ∧ ((∀ d ∈ (s ∪ t), 0 < d) ∧ (∀ q : ℕ, q.Prime → ∃ a : ℕ, ∀ d ∈ (s ∪ t), d % q ≠ a % q)) ∧ 1 ≤ ∑ d ∈ t, (1 : ℚ) / d

/-- The prime tuples conjecture in reflected coordinates. -/
def H2 : Prop :=
  ∀ s : Finset ℕ, ((∀ d ∈ s, 0 < d) ∧ (∀ q : ℕ, q.Prime → ∃ a : ℕ, ∀ d ∈ s, d % q ≠ a % q)) → ∀ N : ℕ, ∃ n ≥ N, ∀ d ∈ s, Nat.Prime (n - d)

/-- A reflected finite pattern contributes its full reciprocal mass. -/
def H3 : Prop :=
  ∀ (s : Finset ℕ) (n : ℕ), (∀ d ∈ s, 0 < d) → (∀ d ∈ s, Nat.Prime (n - d)) →
    (∑ d ∈ s, (1 : ℚ) / d) ≤
      ∑ p ∈ (range n).filter Prime, (1 : ℚ) / ((n : ℚ) - p)

theorem main : H1 → H2 → H3 → OMA.R_Erdos950_erdos_950_parts_ii_R2.H2 := by
  intro extend tuples transfer M N
  have build : ∀ k : ℕ, ∃ s : Finset ℕ, ((∀ d ∈ s, 0 < d) ∧ (∀ q : ℕ, q.Prime → ∃ a : ℕ, ∀ d ∈ s, d % q ≠ a % q)) ∧
      (k : ℚ) ≤ ∑ d ∈ s, (1 : ℚ) / d := by
    intro k
    induction k with
    | zero =>
      refine ⟨∅, ⟨by simp, fun q _ => ⟨0, by simp⟩⟩, by simp⟩
    | succ k ih =>
      obtain ⟨s, hs, hmass⟩ := ih
      obtain ⟨t, hdis, hadm, ht⟩ := extend s hs
      refine ⟨s ∪ t, hadm, ?_⟩
      rw [sum_union hdis, Nat.cast_succ]
      exact add_le_add hmass ht
  obtain ⟨s, hs, hm⟩ := build M
  obtain ⟨n, hn, hp⟩ := tuples s hs N
  exact ⟨n, hn, hm.trans (transfer s n hs.1 hp)⟩

end OMA.R_Erdos950_erdos_950_parts_ii_R2_H2_R1
