import OMAStatements.S_arxiv_2601_17314

-- Credit: @dynamicwebpaige

namespace OMA.R_arxiv_2601_17314_R1

def H1 : Prop :=
  ∀ (W : Type) [Group W] [Fintype W] (n : ℕ) (M : Matroid (Fin n)),
    M.E = Set.univ →
    (M.eRank.toNat ≤ 2 ∨ M.Indep (Set.univ \ M.closure ∅)) →
    ∀ σ : W →* Equiv.Perm (Fin n),
    (∀ (w : W) (I : Set (Fin n)), M.Indep I ↔ M.Indep (σ w '' I)) →
    ∃ D : W → OMA.S_arxiv_2601_17314.IntervalData n,
      (∀ w : W,
        OMA.S_arxiv_2601_17314.ValidIntervalData M
          (OMA.S_arxiv_2601_17314.fixedFlats M (σ w)) (D w)) ∧
      let C := fun (i : ℕ) (w : W) =>
        (OMA.S_arxiv_2601_17314.inverseZValue M
          (OMA.S_arxiv_2601_17314.fixedFlats M (σ w)) (D w)).coeff i
      ∀ (i j k : ℕ), 1 ≤ k → k ≤ i → i ≤ j → j < M.eRank.toNat →
        OMA.S_arxiv_2601_17314.IsHonestCharacter
          (fun w => C i w * C j w - C (i - k) w * C (j + k) w)

def H2 : Prop :=
  ∀ (W : Type) [Group W] [Fintype W] (n : ℕ) (M : Matroid (Fin n)),
    M.E = Set.univ →
    ¬ (M.eRank.toNat ≤ 2 ∨ M.Indep (Set.univ \ M.closure ∅)) →
    ∀ σ : W →* Equiv.Perm (Fin n),
    (∀ (w : W) (I : Set (Fin n)), M.Indep I ↔ M.Indep (σ w '' I)) →
    ∃ D : W → OMA.S_arxiv_2601_17314.IntervalData n,
      (∀ w : W,
        OMA.S_arxiv_2601_17314.ValidIntervalData M
          (OMA.S_arxiv_2601_17314.fixedFlats M (σ w)) (D w)) ∧
      let C := fun (i : ℕ) (w : W) =>
        (OMA.S_arxiv_2601_17314.inverseZValue M
          (OMA.S_arxiv_2601_17314.fixedFlats M (σ w)) (D w)).coeff i
      ∀ (i j k : ℕ), 1 ≤ k → k ≤ i → i ≤ j → j < M.eRank.toNat →
        OMA.S_arxiv_2601_17314.IsHonestCharacter
          (fun w => C i w * C j w - C (i - k) w * C (j + k) w)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2601_17314.main := by
  intro h1 h2 W _ _ n M hE σ hσ
  by_cases h : M.eRank.toNat ≤ 2 ∨ M.Indep (Set.univ \ M.closure ∅)
  · exact h1 W n M hE h σ hσ
  · exact h2 W n M hE h σ hσ

end OMA.R_arxiv_2601_17314_R1
