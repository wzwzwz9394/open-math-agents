import OMAReductions.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R3

/-! A clique cover bounds the union of independent sets in a rook graph. -/

-- Reduction LatinTableau.SimpleGraph.LatinTableauConjecture.R3.H1.R1
-- Credit: @qixingyiguan

namespace OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R3_H1_R1

open SimpleGraph

/-- Geometry of the diagram alone. Use the first a rows and the first b
columns as cliques, allowing empty cliques and overlap. -/
def H1 : Prop :=
  ∀ (μ : YoungDiagram) (a b : ℕ), ∃ D : Fin (a + b) → Set μ.Cell,
    (∀ i, μ.toSimpleGraph.IsClique (D i)) ∧
    ∀ v : μ.Cell, (a ≤ v.val.fst ∧ b ≤ v.val.snd) ∨ ∃ i, v ∈ D i

/-- Simultaneous attainment of numerical bounds. Each prefix may choose
its own corner. This only refers to the shape and the chosen coloring. -/
def H2 : Prop :=
  ∀ μ : YoungDiagram, ∃ (C : μ.toSimpleGraph.Coloring ℕ) (m : ℕ), (∀ v, C v < m) ∧
    ∀ k ≤ m, ∃ a b : ℕ,
      (a + b) * k + {v : μ.Cell | a ≤ v.val.fst ∧ b ≤ v.val.snd}.ncard ≤
        ∑ i < k, (C.colorClass i).ncard

private lemma bound {V : Type} [Fintype V] (G : SimpleGraph V) (k r : ℕ)
    (D : Fin r → Set V) (L : Set V) (hc : ∀ i, G.IsClique (D i))
    (hu : ∀ v, v ∈ L ∨ ∃ i, v ∈ D i) :
    indepNumK G k ≤ r * k + L.ncard := by
  refine csSup_le ⟨0, ⟨fun _ => (∅ : Set V), fun _ => by simp [SimpleGraph.IsIndepSet],
    by simp⟩⟩ ?_
  rintro n ⟨f, hf, rfl⟩
  let part (i : Fin r) (j : Fin k) := D i ∩ f j
  have one (i : Fin r) (j : Fin k) : (part i j).ncard ≤ 1 := by
    apply (Set.ncard_le_one_iff (Set.toFinite _)).mpr
    intro x y hx hy
    by_contra h
    exact hf j hx.2 hy.2 h (hc i hx.1 hy.1 h)
  have row (i : Fin r) : (⋃ j, part i j).ncard ≤ k := by
    calc
      _ ≤ ∑ j, (part i j).ncard := Set.ncard_iUnion_le_of_fintype (part i)
      _ ≤ ∑ _j : Fin k, 1 := Finset.sum_le_sum fun j _ => one i j
      _ = k := by simp
  have allRows : (⋃ i, ⋃ j, part i j).ncard ≤ r * k := by
    calc
      _ ≤ ∑ i, (⋃ j, part i j).ncard :=
        Set.ncard_iUnion_le_of_fintype (fun i => ⋃ j, part i j)
      _ ≤ ∑ _i : Fin r, k := Finset.sum_le_sum fun i _ => row i
      _ = r * k := by simp
  have sub : (⋃ j, f j) ⊆ (⋃ i, ⋃ j, part i j) ∪ L := by
    intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    rcases hu x with h | ⟨i, hi⟩
    · exact Or.inr h
    · exact Or.inl (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hi, hj⟩⟩)
  exact (Set.ncard_le_ncard sub).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right allRows _))

theorem main : H1 → H2 → OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R3.H1 := by
  intro geometry realize μ
  obtain ⟨C, m, hm, optimal⟩ := realize μ
  refine ⟨C, m, hm, fun k hk => ?_⟩
  obtain ⟨a, b, cost⟩ := optimal k hk
  obtain ⟨D, hc, hu⟩ := geometry μ a b
  exact (bound μ.toSimpleGraph k (a + b) D
    {v : μ.Cell | a ≤ v.val.fst ∧ b ≤ v.val.snd} hc hu).trans cost

end OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R3_H1_R1

