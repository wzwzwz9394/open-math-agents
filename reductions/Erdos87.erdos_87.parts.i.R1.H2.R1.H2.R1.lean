import OMAReductions.R_Erdos87_erdos_87_parts_i_R1_H2_R1

/-!
# Order Lower Bound (`k ≤ |V|`) and Chromatic-Number Parity Split (`Even k` vs. `Odd k`) for `Erdos87.erdos_87.parts.i.R1.H2.R1.H2`

Unconditionally proves that any finite graph `G` with `G.chromaticNumber = (k : ℕ∞)` satisfies
`k ≤ Fintype.card V` (via `G.chromaticNumber_le_card`), and splits the pure-`ℕ` chromatic Ramsey
bound `Erdos87.erdos_87.parts.i.R1.H2.R1.H2` cleanly by the parity of the chromatic number `k`:
- `H1`: even chromatic numbers `Even k` (with `k ≤ Fintype.card V`);
- `H2`: odd chromatic numbers `Odd k` (with `k ≤ Fintype.card V`).
-/

namespace OMA.R_Erdos87_erdos_87_parts_i_R1_H2_R1_H2_R1

open SimpleGraph

/-- Even chromatic numbers `Even k` with explicit order lower bound `k ≤ Fintype.card V`. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → Even k →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      k ≤ Fintype.card V → G.chromaticNumber = (k : ℕ∞) →
      ¬ completeGraph (Fin (k - 1)) ⊑ G →
      m ^ k * Fintype.card V ≤ (m - 1) ^ k * diagonalRamsey k →
      (m - 1) ^ k * diagonalRamsey k < m ^ k * diagonalGraphRamsey G

/-- Odd chromatic numbers `Odd k` with explicit order lower bound `k ≤ Fintype.card V`. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → Odd k →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      k ≤ Fintype.card V → G.chromaticNumber = (k : ℕ∞) →
      ¬ completeGraph (Fin (k - 1)) ⊑ G →
      m ^ k * Fintype.card V ≤ (m - 1) ^ k * diagonalRamsey k →
      (m - 1) ^ k * diagonalRamsey k < m ^ k * diagonalGraphRamsey G

theorem main : H1 → H2 → OMA.R_Erdos87_erdos_87_parts_i_R1_H2_R1.H2 := by
  intro hev hodd m hm
  obtain ⟨K₁, hK₁⟩ := hev m hm
  obtain ⟨K₂, hK₂⟩ := hodd m hm
  refine ⟨max K₁ K₂, fun k hk V _ G hchi hfree hcard => ?_⟩
  have hk_le : k ≤ Fintype.card V := by
    have hle := G.chromaticNumber_le_card
    rw [hchi] at hle
    exact_mod_cast hle
  rcases Nat.even_or_odd k with hk_ev | hk_odd
  · exact hK₁ k (le_trans (le_max_left K₁ K₂) hk) hk_ev V G hk_le hchi hfree hcard
  · exact hK₂ k (le_trans (le_max_right K₁ K₂) hk) hk_odd V G hk_le hchi hfree hcard

end OMA.R_Erdos87_erdos_87_parts_i_R1_H2_R1_H2_R1
