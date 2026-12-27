import OMAReductions.R_arxiv_2610_37334_R1

/-!
Split H2 into abelian and non-abelian groups.
-/

namespace OMA.R_arxiv_2610_37334_R1_H2_R1

open OMA.S_arxiv_2610_37334

def H1 : Prop :=
  ∀ (G : Type) [Group G], (∀ a b : G, a * b = b * a) → HasFinitePresentation G → ¬ VirtuallyAbelian G →
    ∀ S : Finset G, (∀ a ∈ S, a⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
      ¬ RationalSeries (conjugacyGrowth S)

/-! ### Rational power series -/

def H2 : Prop :=
  ∀ (G : Type) [Group G], ¬ (∀ a b : G, a * b = b * a) → HasFinitePresentation G → ¬ VirtuallyAbelian G →
    ∀ S : Finset G, (∀ a ∈ S, a⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
      ¬ RationalSeries (conjugacyGrowth S)

/-! ### Rational power series -/

theorem main : H1 → H2 → OMA.R_arxiv_2610_37334_R1.H2 := by
  intro h1 h2 G _
  by_cases h : ∀ a b : G, a * b = b * a
  · exact h1 G h
  · exact h2 G h

end OMA.R_arxiv_2610_37334_R1_H2_R1
