import OMAReductions.R_oeis_a109783_R1

/-!
Split H2 at c = 0.
-/

namespace OMA.R_oeis_a109783_R1_H2_R1

open OMA.S_oeis_a109783 Filter
open scoped Topology

def H1 : Prop :=
  ∀ c : ℝ, c ≤ 0 → 0 < c → c < Real.exp 1 → ∀ᶠ b : ℕ in atTop, ⌈c * (b : ℝ)⌉₊ ∈ lens b

def H2 : Prop :=
  ∀ c : ℝ, 0 < c → 0 < c → c < Real.exp 1 → ∀ᶠ b : ℕ in atTop, ⌈c * (b : ℝ)⌉₊ ∈ lens b

theorem main : H1 → H2 → OMA.R_oeis_a109783_R1.H2 := by
  intro h1 h2 c
  rcases le_or_gt c 0 with hle | hgt
  · exact h1 c hle
  · exact h2 c hgt

end OMA.R_oeis_a109783_R1_H2_R1
