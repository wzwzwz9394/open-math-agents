import OMAReductions.R_oeis_a091323_R1

namespace OMA.R_oeis_a091323_R1_H2_R1

/-- Unconditional existence of transversals in every Latin square of odd order `1` (`n = 0`) and `3` (`n = 1`). -/
def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 1 →
    ∀ (L : Fin (2 * n + 1) → Fin (2 * n + 1) → Fin (2 * n + 1)),
      OMA.S_oeis_a091323.IsLatin L →
      ∃ σ : Equiv.Perm (Fin (2 * n + 1)), Function.Injective fun i => L i (σ i)

/-- Remaining open non-group-isotopic Latin squares of odd order `2n + 1 ≥ 5` (`1 < n`). -/
def H2 : Prop :=
  ∀ (n : ℕ), 1 < n →
    ∀ (L : Fin (2 * n + 1) → Fin (2 * n + 1) → Fin (2 * n + 1)),
      OMA.S_oeis_a091323.IsLatin L →
      (¬ ∃ (G : Type) (_ : Group G) (α β : Fin (2 * n + 1) ≃ G) (γ : G ≃ Fin (2 * n + 1)),
        ∀ i j, L i j = γ (α i * β j)) →
      ∃ σ : Equiv.Perm (Fin (2 * n + 1)), Function.Injective fun i => L i (σ i)

theorem main : H1 → H2 → OMA.R_oeis_a091323_R1.H2 := by
  intro h1 h2 n L hL hng
  by_cases hle : n ≤ 1
  · exact h1 n hle L hL
  · exact h2 n (by omega) L hL hng

end OMA.R_oeis_a091323_R1_H2_R1
