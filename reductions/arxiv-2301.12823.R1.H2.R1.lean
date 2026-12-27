import OMAReductions.R_arxiv_2301_12823_R1

/-!
Split H2 at A = 0.
-/

namespace OMA.R_arxiv_2301_12823_R1_H2_R1

open scoped BigOperators Topology Polynomial

def H1 : Prop :=
  ∀ A B : ℤ, A ≤ 0 → OMA.S_arxiv_2301_12823.discriminant A B ≠ 0 →
    OMA.S_arxiv_2301_12823.jInvariant A B ∉ OMA.S_arxiv_2301_12823.cmJInvariants →
    ∀ (s : ℕ) (hs : 2 ≤ s) (m : Fin s → ℕ),
      1 ≤ m ⟨0, by omega⟩ →
      1 ≤ m ⟨s - 1, by omega⟩ →
      Filter.Tendsto
        (fun K : ℕ =>
          (∑ k ∈ Finset.range K,
            ∏ i : Fin s,
              (Polynomial.Chebyshev.U ℝ (m i : ℤ)).eval
                (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B (k + i.val)))) / (K : ℝ))
        Filter.atTop (nhds 0)

def H2 : Prop :=
  ∀ A B : ℤ, 0 < A → OMA.S_arxiv_2301_12823.discriminant A B ≠ 0 →
    OMA.S_arxiv_2301_12823.jInvariant A B ∉ OMA.S_arxiv_2301_12823.cmJInvariants →
    ∀ (s : ℕ) (hs : 2 ≤ s) (m : Fin s → ℕ),
      1 ≤ m ⟨0, by omega⟩ →
      1 ≤ m ⟨s - 1, by omega⟩ →
      Filter.Tendsto
        (fun K : ℕ =>
          (∑ k ∈ Finset.range K,
            ∏ i : Fin s,
              (Polynomial.Chebyshev.U ℝ (m i : ℤ)).eval
                (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B (k + i.val)))) / (K : ℝ))
        Filter.atTop (nhds 0)

theorem main : H1 → H2 → OMA.R_arxiv_2301_12823_R1.H2 := by
  intro h1 h2 A B
  rcases le_or_gt A 0 with hle | hgt
  · exact h1 A B hle
  · exact h2 A B hgt

end OMA.R_arxiv_2301_12823_R1_H2_R1
