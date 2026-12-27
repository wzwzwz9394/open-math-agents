import OMAReductions.R_Erdos643_erdos_643_parts_ii_R4

/-!
Split H1 at ε = 0.
-/

namespace OMA.R_Erdos643_erdos_643_parts_ii_R4_H1_R1

open Filter Asymptotics
open scoped Classical

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = 3) → ¬ H.HasRepeatedDisjointUnion →
      ((H.filter fun e => ∀ p ∈ e.powersetCard 2,
        2 ≤ (H.filter fun e' => p ⊆ e').card).card : ℝ) ≤ ε * (n.choose 2 : ℝ)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = 3) → ¬ H.HasRepeatedDisjointUnion →
      ((H.filter fun e => ∀ p ∈ e.powersetCard 2,
        2 ≤ (H.filter fun e' => p ⊆ e').card).card : ℝ) ≤ ε * (n.choose 2 : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos643_erdos_643_parts_ii_R4.H1 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_Erdos643_erdos_643_parts_ii_R4_H1_R1
