import OMAReductions.R_oeis_a276290_R1

namespace OMA.R_oeis_a276290_R1_H2_R1

/-- Short cycles `1 ≤ k ≤ 2`: no odd prime `q` is a fixed point of `T` or `T ∘ T`. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ k : ℕ, 1 ≤ k → k ≤ 2 → OMA.S_oeis_a276290.T^[k] q ≠ q

/-- Remaining cycle lengths `3 ≤ k`. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ k : ℕ, 3 ≤ k → OMA.S_oeis_a276290.T^[k] q ≠ q

theorem main : H1 → H2 → OMA.R_oeis_a276290_R1.H2 := by
  intro h1 h2 q hq hne2 k hk
  by_cases hle : k ≤ 2
  · exact h1 q hq hne2 k hk hle
  · exact h2 q hq hne2 k (by omega)

end OMA.R_oeis_a276290_R1_H2_R1
