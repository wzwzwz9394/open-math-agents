import OMAReductions.R_Erdos86_erdos_86_R1_H2_R3

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_Erdos86_erdos_86_R1_H2_R3_H2_R1

open Filter SimpleGraph Finset
open scoped Classical BigOperators

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ε < 93 / 1000 → ∀ᶠ m : ℕ in atTop,
    ∀ G : SimpleGraph (Fin m → Bool), G ≤ hypercube m →
      ¬ cycleGraph 4 ⊑ G →
      (∀ J : SimpleGraph (Fin m → Bool), G ≤ J → J ≤ hypercube m → ¬ cycleGraph 4 ⊑ J → J = G) →
      (G.edgeSet.ncard : ℝ) < (1 / 2 + ε) * (m : ℝ) * (2 : ℝ) ^ (m - 1 : ℕ)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ε < 93 / 1000 → ∀ᶠ m : ℕ in atTop,
    ∀ G : SimpleGraph (Fin m → Bool), G ≤ hypercube m →
      ¬ cycleGraph 4 ⊑ G →
      (∀ J : SimpleGraph (Fin m → Bool), G ≤ J → J ≤ hypercube m → ¬ cycleGraph 4 ⊑ J → J = G) →
      (G.edgeSet.ncard : ℝ) < (1 / 2 + ε) * (m : ℝ) * (2 : ℝ) ^ (m - 1 : ℕ)

theorem main : H1 → H2 → OMA.R_Erdos86_erdos_86_R1_H2_R3.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_Erdos86_erdos_86_R1_H2_R3_H2_R1
