import OMAReductions.R_opg_behzads_conjecture_R1_H2_R2
import Mathlib

/- König's edge-colouring theorem gives the regular case. For arbitrary degree
bounds, join deficient vertices to their twins with the two parts exchanged in
the second copy. This preserves bipartiteness and reduces the largest deficit. -/

-- Credit: @ppleskov, regular bipartite edge colouring, PR #19628
open SimpleGraph Finset

namespace KonigRegular

variable {V : Type}

/-- Hall's condition for a regular graph of positive degree. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/opg-behzads-conjecture.R1.H1.lean#L16-L36 (via LTS Wiki)
lemma hall [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 0 < d)
    (hr : G.IsRegularOfDegree d) (A : Set V) :
    A.ncard ≤ (⋃ x ∈ A, G.neighborSet x).ncard := by
  classical
  obtain ⟨A, rfl⟩ : ∃ A' : Finset V, (A' : Set V) = A := ⟨A.toFinset, by simp⟩
  have hU : (⋃ x ∈ (A : Set V), G.neighborSet x) = ↑(A.biUnion fun x => G.neighborFinset x) := by
    ext y; simp
  rw [hU, Set.ncard_coe_finset, Set.ncard_coe_finset]
  have key := Finset.card_mul_le_card_mul (r := G.Adj) (s := A) (t := A.biUnion fun x => G.neighborFinset x)
    (m := d) (n := d) (fun a ha => ?_) (fun b _ => ?_)
  · exact Nat.le_of_mul_le_mul_right key hd
  · have e : (A.biUnion fun x => G.neighborFinset x).bipartiteAbove G.Adj a = G.neighborFinset a := by
      ext y
      simp only [Finset.bipartiteAbove, Finset.mem_filter, Finset.mem_biUnion, mem_neighborFinset]
      exact ⟨fun h => h.2, fun h => ⟨⟨a, ha, h⟩, h⟩⟩
    rw [e, card_neighborFinset_eq_degree, hr a]
  · rw [← hr b, ← card_neighborFinset_eq_degree]
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.bipartiteBelow, Finset.mem_filter] at hx
    simpa [mem_neighborFinset] using hx.2.symm

/-- Two edges of a matching that share a vertex are equal. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/opg-behzads-conjecture.R1.H1.lean#L39-L45 (via LTS Wiki)
lemma matching_eq {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) {e f : Sym2 V}
    (he : e ∈ M.edgeSet) (hf : f ∈ M.edgeSet) {v : V} (hve : v ∈ e) (hvf : v ∈ f) : e = f := by
  rw [← Sym2.other_spec hve] at he ⊢
  rw [← Sym2.other_spec hvf] at hf ⊢
  rw [Subgraph.mem_edgeSet] at he hf
  obtain ⟨w, _, hw⟩ := hM (M.edge_vert he)
  rw [hw _ he, hw _ hf]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/opg-behzads-conjecture.R1.H1.lean#L47-L99 (via LTS Wiki)
theorem konig [Fintype V] [DecidableEq V] :
    ∀ (d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj], G.IsRegularOfDegree d →
    G.IsBipartite → ∃ ce : G.edgeSet → Fin d, ∀ e f : G.edgeSet, e ≠ f →
      (∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) → ce e ≠ ce f := by
  intro d
  induction d with
  | zero =>
    intro G _ hr _
    have empty : ∀ e : G.edgeSet, False := by
      rintro ⟨z, hz⟩
      induction z using Sym2.ind with
      | h u v =>
        rw [mem_edgeSet] at hz
        have h0 := hr u
        rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero] at h0
        have hv : v ∈ G.neighborFinset u := (mem_neighborFinset _ _ _).2 hz
        simp_all
    exact ⟨fun e => (empty e).elim, fun e => (empty e).elim⟩
  | succ d ih =>
    intro G _ hr hb
    classical
    obtain ⟨s, t, hst⟩ := hb.exists_isBipartiteWith
    obtain ⟨M, hM⟩ := exists_isPerfectMatching_of_forall_ncard_le hst (hall G d.succ_pos hr)
    let G' := G.deleteEdges M.edgeSet
    have adj' : ∀ u v, G'.Adj u v ↔ G.Adj u v ∧ ¬ M.Adj u v := by
      intro u v; simp [G', deleteEdges_adj, Subgraph.mem_edgeSet]
    have hr' : G'.IsRegularOfDegree d := by
      intro v
      obtain ⟨w, hw, hu⟩ := hM.1 (hM.2 v)
      have e : G'.neighborFinset v = (G.neighborFinset v).erase w := by
        ext x
        simp only [mem_neighborFinset, Finset.mem_erase, adj']
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨fun h => h2 (h ▸ hw), h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, fun h => h1 (hu x h)⟩
      rw [← card_neighborFinset_eq_degree, e,
        Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).2 (M.adj_sub hw)),
        card_neighborFinset_eq_degree, hr v]
      rfl
    obtain ⟨ce', hce'⟩ := ih G' hr' (hb.mono_left (deleteEdges_le _))
    have mem' : ∀ e : G.edgeSet, (e : Sym2 V) ∉ M.edgeSet → (e : Sym2 V) ∈ G'.edgeSet := by
      intro e he; rw [edgeSet_deleteEdges]; exact ⟨e.2, he⟩
    refine ⟨fun e => if h : (e : Sym2 V) ∈ M.edgeSet then Fin.last d
      else Fin.castSucc (ce' ⟨e, mem' e h⟩), ?_⟩
    rintro e f hne ⟨v, hve, hvf⟩
    by_cases he : (e : Sym2 V) ∈ M.edgeSet <;> by_cases hf : (f : Sym2 V) ∈ M.edgeSet <;>
      simp only [he, hf, dite_true, dite_false]
    · exact absurd (Subtype.ext (matching_eq hM.1 he hf hve hvf)) hne
    · exact (Fin.castSucc_lt_last _).ne'
    · exact (Fin.castSucc_lt_last _).ne
    · intro h
      exact hce' ⟨e, mem' e he⟩ ⟨f, mem' f hf⟩
        (fun h' => hne (Subtype.ext (by simpa using congrArg Subtype.val h'))) ⟨v, hve, hvf⟩
        (Fin.castSucc_injective _ h)

end KonigRegular

namespace BipartiteTotal

-- Credit: @yuka30240
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3f86d532615539e3f8202167ad9d1d29e562ea50/reductions/opg-behzads-conjecture.R1.lean#L133-L183
/-- Take two copies and join corresponding vertices precisely where the degree is below d. -/
private lemma doubleAtDeficits {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (bip : G.IsBipartite) :
    ∃ (K : SimpleGraph (V × Bool)) (_ : DecidableRel K.Adj), Nonempty (G ↪g K) ∧ K.IsBipartite ∧
      ∀ p : V × Bool, K.degree p = G.degree p.1 + (if G.degree p.1 < d then 1 else 0) := by
  classical
  let K : SimpleGraph (V × Bool) := {
    Adj := fun x y ↦ (x.2 = y.2 ∧ G.Adj x.1 y.1) ∨
      (x.1 = y.1 ∧ x.2 ≠ y.2 ∧ G.degree x.1 < d)
    symm := ⟨by
      rintro x y (⟨hb, ha⟩ | ⟨hv, hb, hd⟩)
      · exact Or.inl ⟨hb.symm, ha.symm⟩
      · exact Or.inr ⟨hv.symm, hb.symm, hv ▸ hd⟩⟩
    loopless := ⟨fun x h ↦ h.elim (fun a ↦ G.loopless.irrefl x.1 a.2) (fun a ↦ a.2.1 rfl)⟩ }
  let _ : DecidableRel K.Adj := Classical.decRel _
  let embed : G ↪g K := {
    toEmbedding := Function.Embedding.sectL V false
    map_rel_iff' := by
      intro u v
      change ((false = false ∧ G.Adj u v) ∨ (u = v ∧ false ≠ false ∧ G.degree u < d)) ↔ _
      simp }
  refine ⟨K, inferInstance, ⟨embed⟩, ?_, ?_⟩
  · -- Reverse the bipartition in exactly one of the two layers.
    obtain ⟨c⟩ := bip
    have flip : ∀ x : Fin 2, x.rev ≠ x := by decide
    refine ⟨Coloring.mk (fun p : V × Bool => if p.2 then (c p.1).rev else c p.1) ?_⟩
    rintro ⟨v, b⟩ ⟨w, t⟩ h
    change (b = t ∧ G.Adj v w) ∨ (v = w ∧ b ≠ t ∧ G.degree v < d) at h
    rcases h with ⟨rfl, adj⟩ | ⟨rfl, ne, _⟩
    · cases b
      · exact c.valid adj
      · exact fun eq => c.valid adj (Fin.rev_injective eq)
    · cases b <;> cases t
      · exact (ne rfl).elim
      · exact (flip _).symm
      · exact flip _
      · exact (ne rfl).elim
  rintro ⟨v, b⟩
  let row := (G.neighborFinset v).map (Function.Embedding.sectL V b)
  have inRow (w : V) (c : Bool) : (w, c) ∈ row ↔ G.Adj v w ∧ c = b := by
    constructor
    · intro hw
      obtain ⟨z, hz, eq⟩ := Finset.mem_map.mp hw
      change (z, b) = (w, c) at eq
      cases eq
      exact ⟨(G.mem_neighborFinset _ _).mp hz, rfl⟩
    · rintro ⟨hw, rfl⟩
      exact Finset.mem_map.mpr ⟨w, (G.mem_neighborFinset _ _).mpr hw, rfl⟩
  have hcard : row.card = G.degree v := by simp [row]
  rw [← K.card_neighborFinset_eq_degree]
  by_cases hd : G.degree v < d
  · have neighbors : K.neighborFinset (v, b) = insert (v, !b) row := by
      ext ⟨w, c⟩
      rw [K.mem_neighborFinset, Finset.mem_insert, inRow]
      change ((b = c ∧ G.Adj v w) ∨ (v = w ∧ b ≠ c ∧ G.degree v < d)) ↔ _
      cases b <;> cases c <;> simp [hd, eq_comm]
    have outside : (v, !b) ∉ row := fun h ↦ G.loopless.irrefl v (inRow _ _ |>.mp h).1
    rw [neighbors, Finset.card_insert_of_notMem outside, hcard]
    simp [hd]
  · have neighbors : K.neighborFinset (v, b) = row := by
      ext ⟨w, c⟩
      rw [K.mem_neighborFinset, inRow]
      change ((b = c ∧ G.Adj v w) ∨ (v = w ∧ b ≠ c ∧ G.degree v < d)) ↔ _
      simp [hd, eq_comm, and_comm]
    rw [neighbors, hcard]
    simp [hd]

-- No connectivity assumption is needed. Restrict the colouring to the first layer.
-- Credit: @yuka30240
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3f86d532615539e3f8202167ad9d1d29e562ea50/reductions/opg-behzads-conjecture.R1.lean#L185-L203
private theorem edgeColors (d gap : ℕ) {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (bip : G.IsBipartite) (upper : ∀ v, G.degree v ≤ d)
    (lower : ∀ v, d ≤ G.degree v + gap) :
    ∃ ce : G.edgeSet → Fin d, ∀ e f : G.edgeSet, e ≠ f →
      (∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) → ce e ≠ ce f := by
  classical
  induction gap generalizing V with
  | zero =>
    exact KonigRegular.konig d G (fun v => le_antisymm (upper v) (by simpa using lower v)) bip
  | succ gap ih =>
    obtain ⟨K, inst, ⟨i⟩, hb, degree⟩ := doubleAtDeficits G d bip
    have bounds (p : V × Bool) : K.degree p ≤ d ∧ d ≤ K.degree p + gap := by
      rw [degree]
      have := upper p.1
      have := lower p.1
      split <;> omega
    obtain ⟨c, hc⟩ := ih K hb (fun p => (bounds p).1) (fun p => (bounds p).2)
    refine ⟨fun e => c (i.mapEdgeSet e), ?_⟩
    rintro e f ne ⟨v, he, hf⟩
    exact hc _ _ (i.mapEdgeSet.injective.ne ne)
      ⟨i v, Sym2.mem_map.mpr ⟨v, he, rfl⟩, Sym2.mem_map.mpr ⟨v, hf, rfl⟩⟩

end BipartiteTotal

-- Credit: @yuka30240
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3f86d532615539e3f8202167ad9d1d29e562ea50/reductions/opg-behzads-conjecture.R1.lean#L75-L90
theorem OMA.solution : OMA.R_opg_behzads_conjecture_R1_H2_R2.H1 := by
  intro V _ G _ d hdeg bip _
  obtain ⟨edge, proper⟩ := BipartiteTotal.edgeColors d d G bip hdeg
    (fun v => Nat.le_add_left _ _)
  obtain ⟨vert⟩ := bip
  refine ⟨fun v => Fin.natAdd d (vert v), fun e => Fin.castAdd 2 (edge e), ?_, ?_, ?_⟩
  · intro u v huv eq
    exact vert.valid huv (Fin.ext (by simpa using congrArg Fin.val eq))
  · intro e f hef common eq
    exact proper e f hef common (Fin.ext (congrArg (fun a : Fin (d + 2) => a.val) eq))
  · intro e v _ eq
    have he := (edge e).isLt
    have bad := congrArg Fin.val eq
    simp at bad
    omega
