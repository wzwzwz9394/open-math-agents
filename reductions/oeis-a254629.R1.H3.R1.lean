import OMAReductions.R_oeis_a254629_R1

namespace OMA.R_oeis_a254629_R1_H3_R1

open OMA.S_oeis_a254629

/-- Every integer through 12000 is represented by each of the six forms. -/
def H1 : Prop := ∀ f ∈ polys, ∀ n : ℕ, n ≤ 12000 →
  ∃ x y z : ℕ, n = x ^ 2 + y * (y + 1) + f z

/-- The six quadratic forms for integers beyond 12000. -/
def H2 : Prop := ∀ f ∈ polys, ∀ n : ℕ, 12000 < n →
  ∃ x y z : ℕ, n = x ^ 2 + y * (y + 1) + f z

theorem main : H1 → H2 → OMA.R_oeis_a254629_R1.H3 := by
  intro h1 h2 f hf n
  exact (le_or_gt n 12000).elim (h1 f hf n) (h2 f hf n)

end OMA.R_oeis_a254629_R1_H3_R1
