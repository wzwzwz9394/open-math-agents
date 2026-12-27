import FormalConjectures.Wikipedia.ChebyshevBias

-- Reduction ChebyshevBias.rubinstein_sarnak_unconditional_chebyshev_bias.R2 of Chebyshev's bias — rubinstein sarnak unconditional chebyshev bias
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_R2

open Filter Topology
open scoped Classical

/-- A right-hand Dirichlet limit strictly between one half and one for the race indicator. -/
def H1 : Prop := ∃ d : ℝ, 1 / 2 < d ∧ d < 1 ∧
  Tendsto (fun s : ℝ => s * ∑' n : ℕ, if n+1 ∈ ChebyshevBias.chebyshevModFourLeadSet then
    ((n+1:ℕ):ℝ)^(-(1+s)) else 0) (𝓝[>] 0) (𝓝 d)

/-- The Tauberian implication from Dirichlet density to logarithmic density. -/
def H2 : Prop := ∀ (A : Set ℕ) (d : ℝ),
  Tendsto (fun s : ℝ => s * ∑' n : ℕ, if n+1 ∈ A then
    ((n+1:ℕ):ℝ)^(-(1+s)) else 0) (𝓝[>] 0) (𝓝 d) → A.HasLogDensity d

theorem main : H1 → H2 → type_of% @ChebyshevBias.rubinstein_sarnak_unconditional_chebyshev_bias := by
  rintro ⟨d,h₁,h₂,hd⟩ h
  exact ⟨d,h₁,h₂,h _ _ hd⟩

end OMA.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_R2
