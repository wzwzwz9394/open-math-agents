import OMAReductions.R_arxiv_2104_12281_R1

/-!
# Reduction of arxiv-2104.12281.R1.H2 to non-cyclic finite quotients of composite order `≥ 4`

Every finite group `Q` that is cyclic, of prime order, or of cardinality at most `3` is cyclic, so
every subgroup `H ≤ Q` has `Group.rank H ≤ 1` unconditionally.
-/

namespace OMA.R_arxiv_2104_12281_R1_H2_R1

/-- Every subgroup of a cyclic, prime-order, or order-`≤ 3` finite group has rank at most `1`. -/
def H1 : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q],
    (IsCyclic Q ∨ (Nat.card Q).Prime ∨ Nat.card Q < 4) →
    ∀ H : Subgroup Q, Group.rank H ≤ 1

/-- Segal Conjecture A restricted to non-cyclic finite quotients `G ⧸ N` of composite order `≥ 4`. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Group.FG G] [Group.IsSolvable G],
    Infinite G → ¬ Group.IsNilpotent G →
    (∀ p : ℕ, p.Prime → ∃ b : ℕ,
      ∀ (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)] (H : Subgroup (G ⧸ N)),
        IsPGroup p H → Group.rank H ≤ b) →
    ∃ r : ℕ, ∀ (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)],
      ¬ IsCyclic (G ⧸ N) → ¬ (Nat.card (G ⧸ N)).Prime → 4 ≤ Nat.card (G ⧸ N) →
      ∀ (H : Subgroup (G ⧸ N)), Group.rank H ≤ r

theorem main : H1 → H2 → OMA.R_arxiv_2104_12281_R1.H2 := by
  intro h1 h2 G _ _ _ hinf hnnil hp
  obtain ⟨r, hr⟩ := h2 G hinf hnnil hp
  refine ⟨max r 1, fun N _ _ H => ?_⟩
  by_cases hcyc : IsCyclic (G ⧸ N)
  · exact (h1 (G ⧸ N) (Or.inl hcyc) H).trans (le_max_right r 1)
  by_cases hpr : (Nat.card (G ⧸ N)).Prime
  · exact (h1 (G ⧸ N) (Or.inr (Or.inl hpr)) H).trans (le_max_right r 1)
  by_cases hlt4 : Nat.card (G ⧸ N) < 4
  · exact (h1 (G ⧸ N) (Or.inr (Or.inr hlt4)) H).trans (le_max_right r 1)
  · exact (hr N hcyc hpr (by omega) H).trans (le_max_left r 1)

end OMA.R_arxiv_2104_12281_R1_H2_R1
