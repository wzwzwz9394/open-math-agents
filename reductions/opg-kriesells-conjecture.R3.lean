import OMAStatements.S_opg_kriesells_conjecture

/- Separate packing covers on a critical edge set from extracting a single tree. -/
namespace OMA.R_opg_kriesells_conjecture_R3

open OMA.S_opg_kriesells_conjecture

private theorem crossing {V : Type} {G : SimpleGraph V} (S : Set V)
    {u v : V} (p : G.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ e ∈ p.edges, e ∈ G.edgeSet ∧ ∃ x ∈ S, ∃ y ∉ S, e = s(x, y) := by
  classical
  revert hu hv
  induction p with
  | nil =>
    intro hu hv
    exact (hv hu).elim
  | @cons a b c hab q ih =>
    intro ha hc
    by_cases hb : b ∈ S
    · obtain ⟨e, he, hG, hcut⟩ := ih hb hc
      refine ⟨e, ?_, hG, hcut⟩
      rw [SimpleGraph.Walk.edges_cons]
      exact List.mem_cons.mpr (Or.inr he)
    · refine ⟨s(a, b), ?_, ?_, a, ha, b, hb, rfl⟩
      · rw [SimpleGraph.Walk.edges_cons]
        exact List.mem_cons.mpr (Or.inl rfl)
      · exact hab

/-- Pack disjoint terminal cut covers in an inclusion-minimal edge set. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (T : Set V) (k : ℕ)
    (E : Set (Sym2 V)), T.Nonempty → E ⊆ G.edgeSet →
    (∀ S : Set V, (∃ u ∈ T, u ∈ S) → (∃ v ∈ T, v ∉ S) →
      ∃ f : Fin (2 * k) → Sym2 V, Function.Injective f ∧
        ∀ i, f i ∈ E ∧ ∃ x ∈ S, ∃ y ∉ S, f i = s(x, y)) →
    (∀ D : Set (Sym2 V), D ⊂ E → ¬ (∀ S : Set V, (∃ u ∈ T, u ∈ S) → (∃ v ∈ T, v ∉ S) →
      ∃ f : Fin (2 * k) → Sym2 V, Function.Injective f ∧
        ∀ i, f i ∈ D ∧ ∃ x ∈ S, ∃ y ∉ S, f i = s(x, y))) →
    ∃ C : Fin k → Set (Sym2 V),
      (∀ i, C i ⊆ E ∧ ∀ S : Set V, (∃ u ∈ T, u ∈ S) → (∃ v ∈ T, v ∉ S) →
      ∃ e ∈ C i, ∃ x ∈ S, ∃ y ∉ S, e = s(x, y)) ∧
      ∀ i j, i ≠ j → Disjoint (C i) (C j)

/-- A single terminal cut cover contains a terminal tree. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (T : Set V)
    (D : Set (Sym2 V)), T.Nonempty → D ⊆ G.edgeSet →
    (∀ S : Set V, (∃ u ∈ T, u ∈ S) → (∃ v ∈ T, v ∉ S) →
      ∃ e ∈ D, ∃ x ∈ S, ∃ y ∉ S, e = s(x, y)) →
    ∃ H : G.Subgraph, H.coe.IsTree ∧ T ⊆ H.verts ∧ H.edgeSet ⊆ D

theorem main : H1 → H2 → type_of% @OMA.S_opg_kriesells_conjecture.main := by
  classical
  intro pack extract V inst G T k nonempty paths
  let good : Set (Sym2 V) → Prop := fun E =>
    ∀ S : Set V, (∃ u ∈ T, u ∈ S) → (∃ v ∈ T, v ∉ S) →
      ∃ f : Fin (2 * k) → Sym2 V, Function.Injective f ∧
        ∀ i, f i ∈ E ∧ ∃ x ∈ S, ∃ y ∉ S, f i = s(x, y)
  have full : good G.edgeSet := by
    intro S left right
    obtain ⟨u, hu, us⟩ := left
    obtain ⟨v, hv, vs⟩ := right
    obtain ⟨P, _, hd⟩ := paths u hu v hv
    have witness := fun i => crossing S (P i) us vs
    let f := fun i => Classical.choose (witness i)
    have hf := fun i => Classical.choose_spec (witness i)
    refine ⟨f, ?_, fun i => (hf i).2⟩
    intro i j eq
    by_contra ne
    have hmem : f i ∈ (P j).edges := eq.symm ▸ (hf j).1
    exact (hd i j ne) (hf i).1 hmem
  let sizeOK : ℕ → Prop := fun n =>
    ∃ E : Set (Sym2 V), E ⊆ G.edgeSet ∧ good E ∧ E.ncard = n
  have existsSize : ∃ n, sizeOK n :=
    ⟨G.edgeSet.ncard, G.edgeSet, Set.Subset.rfl, full, rfl⟩
  obtain ⟨E, sub, many, card⟩ := Nat.find_spec existsSize
  have minimal : ∀ D : Set (Sym2 V), D ⊂ E → ¬ good D := by
    intro D lt ok
    have bound : Nat.find existsSize ≤ D.ncard :=
      Nat.find_min' existsSize (show sizeOK D.ncard from ⟨D, lt.1.trans sub, ok, rfl⟩)
    have smaller : D.ncard < E.ncard := Set.ncard_lt_ncard lt (Set.toFinite E)
    rw [card] at smaller
    exact (not_lt_of_ge bound) smaller
  obtain ⟨C, covers, disj⟩ := pack V G T k E nonempty sub many minimal
  have trees := fun i => extract V G T (C i) nonempty ((covers i).1.trans sub) (covers i).2
  let H := fun i => Classical.choose (trees i)
  have hH := fun i => Classical.choose_spec (trees i)
  refine ⟨H, fun i => ⟨(hH i).1, (hH i).2.1⟩, ?_⟩
  intro i j ne
  exact (disj i j ne).mono (hH i).2.2 (hH j).2.2

end OMA.R_opg_kriesells_conjecture_R3
