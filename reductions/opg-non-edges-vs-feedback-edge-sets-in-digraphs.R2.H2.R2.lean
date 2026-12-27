import OMAReductions.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R2

-- Credit: @para1lel

namespace OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R2_H2_R2

open OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs

/-!
Fix a partition into acyclic blocks, with a topological ranking in each block.
Keep each block's ranking and try the two reverse orders of the blocks. Only
arcs between different blocks can be backward, and each is backward in exactly
one of the two orders. This pays for a feedback set whenever half the number
of crossing arcs, rounded down, fits the original nonedge budget. It strengthens
the singleton-block estimate by omitting every arc inside a block.

The residual graphs fail this count for every acyclic partition. Their two
hypotheses distinguish whether two acyclic blocks are enough to partition the
vertices.
-/

private theorem rankExcludesCycles {V α : Type} [LinearOrder α] (D : Digraph V)
    (rank : V → α) (increases : ∀ u v, D.Adj u v → rank u < rank v) :
    ∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle D c := by
  intro m c hCycle
  let : Nonempty (Fin m) := ⟨⟨0, hCycle.1⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_max (fun j : Fin m => rank (c j))
  exact (not_lt_of_ge (hi (finRotate m i))) (increases _ _ (hCycle.2.2 i))

private theorem feedbackOfBlocks {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (r : V → ℤ) (s : V → ℕ)
    (internal : ∀ u v, G.Adj u v → r u = r v → s u < s v)
    (bound : 4 * ((Finset.univ.filter
      (fun p : V × V => G.Adj p.1 p.2 ∧ r p.1 ≠ r p.2)).card / 2) ≤ orderedNonEdges G) :
    ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs G F) c) ∧
      4 * F.card ≤ orderedNonEdges G := by
  let C := Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ r p.1 ≠ r p.2)
  let F := C.filter (fun p => r p.2 < r p.1)
  let B := C.filter (fun p => ¬ r p.2 < r p.1)
  have hsum : F.card + B.card = C.card :=
    Finset.card_filter_add_card_filter_not (s := C) (fun p => r p.2 < r p.1)
  have inC {u v : V} (h : G.Adj u v) (hne : r u ≠ r v) : (u, v) ∈ C :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hne⟩
  have validF : ∀ p ∈ F, G.Adj p.1 p.2 :=
    fun _ hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
  have validB : ∀ p ∈ B, G.Adj p.1 p.2 :=
    fun _ hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
  change 4 * (C.card / 2) ≤ orderedNonEdges G at bound
  rcases le_total F.card B.card with h | h
  · refine ⟨F, validF, ?_, by omega⟩
    apply rankExcludesCycles _ (fun u => toLex (r u, s u))
    intro u v huv
    change G.Adj u v ∧ (u, v) ∉ F at huv
    apply Prod.Lex.toLex_lt_toLex.mpr
    by_cases same : r u = r v
    · exact Or.inr ⟨same, internal u v huv.1 same⟩
    · left
      have notBack : ¬ r v < r u := fun hlt =>
        huv.2 (Finset.mem_filter.mpr ⟨inC huv.1 same, hlt⟩)
      omega
  · refine ⟨B, validB, ?_, by omega⟩
    apply rankExcludesCycles _ (fun u => toLex (-r u, s u))
    intro u v huv
    change G.Adj u v ∧ (u, v) ∉ B at huv
    apply Prod.Lex.toLex_lt_toLex.mpr
    by_cases same : r u = r v
    · exact Or.inr ⟨congrArg Neg.neg same, internal u v huv.1 same⟩
    · left
      have notBack : ¬ r u < r v := fun hlt =>
        huv.2 (Finset.mem_filter.mpr ⟨inC huv.1 same, not_lt_of_ge hlt.le⟩)
      omega

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) →
    (∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c) →
    (∀ (r : V → ℤ) (s : V → ℕ), (∀ u v, G.Adj u v → r u = r v → s u < s v) →
      orderedNonEdges G < 4 * ((Finset.univ.filter
        (fun p : V × V => G.Adj p.1 p.2 ∧ r p.1 ≠ r p.2)).card / 2)) →
    (∃ (r : V → Bool) (s : V → ℕ), ∀ u v, G.Adj u v → r u = r v → s u < s v) →
    ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs G F) c) ∧
      4 * F.card ≤ orderedNonEdges G

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) →
    (∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c) →
    (∀ (r : V → ℤ) (s : V → ℕ), (∀ u v, G.Adj u v → r u = r v → s u < s v) →
      orderedNonEdges G < 4 * ((Finset.univ.filter
        (fun p : V × V => G.Adj p.1 p.2 ∧ r p.1 ≠ r p.2)).card / 2)) →
    (¬ ∃ (r : V → Bool) (s : V → ℕ), ∀ u v, G.Adj u v → r u = r v → s u < s v) →
    ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs G F) c) ∧
      4 * F.card ≤ orderedNonEdges G

theorem main : H1 → H2 → OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R2.H2 := by
  intro twoBlocks moreBlocks V _ _ G _ short cyclic
  by_cases cheap : ∃ (r : V → ℤ) (s : V → ℕ),
      (∀ u v, G.Adj u v → r u = r v → s u < s v) ∧
      4 * ((Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ r p.1 ≠ r p.2)).card / 2) ≤
        orderedNonEdges G
  · obtain ⟨r, s, internal, budget⟩ := cheap
    exact feedbackOfBlocks G r s internal budget
  have expensive (r : V → ℤ) (s : V → ℕ)
      (internal : ∀ u v, G.Adj u v → r u = r v → s u < s v) :
      orderedNonEdges G < 4 * ((Finset.univ.filter
        (fun p : V × V => G.Adj p.1 p.2 ∧ r p.1 ≠ r p.2)).card / 2) :=
    lt_of_not_ge (fun budget => cheap ⟨r, s, internal, budget⟩)
  by_cases two : ∃ (r : V → Bool) (s : V → ℕ), ∀ u v, G.Adj u v → r u = r v → s u < s v
  · exact twoBlocks V G short cyclic expensive two
  · exact moreBlocks V G short cyclic expensive two

end OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R2_H2_R2
