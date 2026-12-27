import OMAReductions.R_Erdos393_erdos_393_R1_H1_R1_H1_R1

/-!
Split H1 at δ = 0.
-/

namespace OMA.R_Erdos393_erdos_393_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ δ : ℝ, δ ≤ 0 → 0 < δ → ∃ N : ℕ, ∀ x y : ℕ, N ≤ x → 0 < y → y < x → Nat.Coprime x y →
    (x : ℝ) ^ (2 - δ) < (ABC.radical (x * y * (x - y) * (x + y)) : ℝ)

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → 0 < δ → ∃ N : ℕ, ∀ x y : ℕ, N ≤ x → 0 < y → y < x → Nat.Coprime x y →
    (x : ℝ) ^ (2 - δ) < (ABC.radical (x * y * (x - y) * (x + y)) : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos393_erdos_393_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 δ
  rcases le_or_gt δ 0 with hle | hgt
  · exact h1 δ hle
  · exact h2 δ hgt

end OMA.R_Erdos393_erdos_393_R1_H1_R1_H1_R1_H1_R1
