import OMAStatements.S_bipartite_strong_chromatic_index_delta_squared

-- Reduction bipartite-strong-chromatic-index-delta-squared.R1 of Is the strong chromatic index of every bipartite graph at most the square of its maximum degree?
-- Credit: @sturdy4days
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_bipartite_strong_chromatic_index_delta_squared_R1

open SimpleGraph OMA.S_bipartite_strong_chromatic_index_delta_squared

/- Faudree, Schelp, Gyárfás and Tuza, The strong chromatic index of graphs
   (1990), Conjecture 4. See also Adnan and Wang, arXiv:2612.15484, §1.
   We reduce the integral bound to regular graphs. The first range includes
   the known subcubic theorem. The second range is still open.

   The regularization below adapts the three deficit lemmas by
   justusklocke-cloud (PR 22819, links below). We carry a bipartition through
   every doubling by reversing one layer. An embedding then maps distinct
   conflicting edges to distinct conflicting edges, so no new colours are
   needed when restricting a colouring to the original graph. -/

private theorem strongMono {V W : Type} {G : SimpleGraph V} {K : SimpleGraph W}
    (e : G ↪g K) : strongChromaticIndex G ≤ strongChromaticIndex K := by
  refine SimpleGraph.chromaticNumber_mono_of_hom
    (G := strongConflictGraph G) (G' := strongConflictGraph K) ?_
  refine ⟨fun a => e.mapEdgeSet a, ?_⟩
  intro a b h
  obtain ⟨hne, u, hu, v, hv, huv⟩ := h
  refine ⟨fun hab => hne (e.mapEdgeSet.injective hab), e u, ?_, e v, ?_, ?_⟩
  · change e u ∈ Sym2.map (fun x => e x) (a : Sym2 V)
    exact Sym2.mem_map.mpr ⟨u, hu, rfl⟩
  · change e v ∈ Sym2.map (fun x => e x) (b : Sym2 V)
    exact Sym2.mem_map.mpr ⟨v, hv, rfl⟩
  · exact huv.elim (fun h => Or.inl (congrArg (fun x => e x) h))
      (fun h => Or.inr ((SimpleGraph.Embedding.map_adj_iff e).2 h))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/TotalColoringConjecture.total_coloring_conjecture.variants.molloy_reed.R2.lean#L17-L75 (via LTS Wiki)
private theorem duplicateStep {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsBipartite) (d : ℕ) :
    ∃ H : SimpleGraph (V × Bool), ∃ _ : DecidableRel H.Adj,
      H.IsBipartite ∧ Nonempty (G ↪g H) ∧ ∀ (v : V) (b : Bool),
        H.degree (v,b) = G.degree v + if G.degree v < d then 1 else 0 := by
  let H : SimpleGraph (V × Bool) :=
    { Adj := fun x y =>
        (x.2 = y.2 ∧ G.Adj x.1 y.1) ∨ (x.1 = y.1 ∧ x.2 ≠ y.2 ∧ G.degree x.1 < d)
      symm := by
        constructor
        rintro x y (⟨h,h'⟩ | ⟨h,h',hz⟩)
        · exact Or.inl ⟨h.symm, h'.symm⟩
        · exact Or.inr ⟨h.symm, Ne.symm h', h ▸ hz⟩
      loopless := by
        constructor
        intro x
        simp }
  let hAdj : DecidableRel H.Adj := Classical.decRel _
  let e : G ↪g H :=
    { toEmbedding := ⟨fun v => (v, false), fun _ _ h => congrArg Prod.fst h⟩
      map_rel_iff' := by
        intro u v
        change (false = false ∧ G.Adj u v) ∨
          (u = v ∧ false ≠ false ∧ G.degree u < d) ↔ G.Adj u v
        simp }
  have hB : H.IsBipartite := by
    obtain ⟨C⟩ := hG
    let paint : Fin 2 → Bool → Fin 2 := fun i b =>
      if b then (if i = 0 then 1 else 0) else i
    have hsame : ∀ (i j : Fin 2) (b : Bool), i ≠ j → paint i b ≠ paint j b := by
      unfold paint
      decide
    have hcross : ∀ (i : Fin 2) (b c : Bool), b ≠ c → paint i b ≠ paint i c := by
      unfold paint
      decide
    refine ⟨SimpleGraph.Coloring.mk (fun x : V × Bool => paint (C x.1) x.2) ?_⟩
    rintro ⟨u,b⟩ ⟨v,c⟩ h
    change (b = c ∧ G.Adj u v) ∨ (u = v ∧ b ≠ c ∧ G.degree u < d) at h
    change paint (C u) b ≠ paint (C v) c
    rcases h with ⟨rfl, hadj⟩ | ⟨rfl, hne, _⟩
    · exact hsame _ _ _ (C.valid hadj)
    · exact hcross _ _ _ hne
  refine ⟨H, hAdj, hB, ⟨e⟩, ?_⟩
  intro v b
  let same : V ↪ V × Bool :=
    ⟨fun w => (w,b), fun _ _ h => congrArg Prod.fst h⟩
  let old := (G.neighborFinset v).map same
  let cross : Finset (V × Bool) := if G.degree v < d then {(v,!b)} else ∅
  have hOld (w : V) (c : Bool) : (w,c) ∈ old ↔ b = c ∧ G.Adj v w := by
    change (w,c) ∈ (G.neighborFinset v).map same ↔ _
    rw [Finset.mem_map]
    constructor
    · rintro ⟨z,hz,h⟩
      change (z,b) = (w,c) at h
      obtain ⟨hw,hc⟩ := Prod.mk.inj h
      exact ⟨hc,(G.mem_neighborFinset v w).mp (hw ▸ hz)⟩
    · rintro ⟨hc, hw⟩
      refine ⟨w,(G.mem_neighborFinset v w).mpr hw,?_⟩
      change (w,b) = (w,c)
      rw [hc]
  have hNeighbors : H.neighborFinset (v,b) = old ∪ cross := by
    ext z
    rcases z with ⟨w,c⟩
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_union, hOld]
    have hb : b ≠ c ↔ c = !b := by cases b <;> cases c <;> decide
    by_cases hd : G.degree v < d
    · simp [H, cross, hd, hb, eq_comm]
    · simp [H, cross, hd]
  have hdisjoint : Disjoint old cross := by
    by_cases hd : G.degree v < d
    · have hn : (v,!b) ∉ old := by rw [hOld]; simp
      simpa [cross, hd] using (Finset.disjoint_singleton_right.mpr hn)
    · simp [cross, hd]
  rw [← H.card_neighborFinset_eq_degree (v,b), hNeighbors,
    Finset.card_union_of_disjoint hdisjoint]
  by_cases hd : G.degree v < d <;> simp [old, cross, hd]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/TotalColoringConjecture.total_coloring_conjecture.variants.molloy_reed.R2.lean#L78-L106 (via LTS Wiki)
private theorem completionByDeficit (d t : ℕ) :
    ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsBipartite → (∀ v, G.degree v ≤ d) → (∀ v, d ≤ G.degree v + t) →
      ∃ W : Type, ∃ _ : Fintype W, ∃ _ : DecidableEq W, ∃ K : SimpleGraph W,
        ∃ _ : DecidableRel K.Adj, K.IsBipartite ∧ Nonempty (G ↪g K) ∧ K.IsRegularOfDegree d := by
  classical
  induction t with
  | zero =>
    intro V hV heq G hdec hG hlo hhi
    refine ⟨V, hV, heq, G, hdec, hG, ⟨SimpleGraph.Embedding.refl⟩, ?_⟩
    intro v
    exact (hlo v).antisymm (by simpa using hhi v)
  | succ t ih =>
    intro V _ _ G _ hG hlo hhi
    obtain ⟨H,hHdec,hB,⟨e⟩,hdegree⟩ := duplicateStep G hG d
    let _ : DecidableRel H.Adj := hHdec
    have hb (x : V × Bool) : H.degree x ≤ d ∧ d ≤ H.degree x + t := by
      rcases x with ⟨v,b⟩
      rw [hdegree]
      by_cases h : G.degree v < d
      · simp only [if_pos h]
        have h' := hhi v
        omega
      · simp only [if_neg h, add_zero]
        have h' := hlo v
        omega
    obtain ⟨W,hW,hWeq,K,hK,hBi,⟨f⟩,hKreg⟩ := ih H hB (fun v => (hb v).1) (fun v => (hb v).2)
    exact ⟨W,hW,hWeq,K,hK,hBi,⟨f.comp e⟩,hKreg⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/TotalColoringConjecture.total_coloring_conjecture.variants.molloy_reed.R2.lean#L108-L113 (via LTS Wiki)
private theorem regular_completion {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsBipartite) :
    ∃ W : Type, ∃ _ : Fintype W, ∃ _ : DecidableEq W, ∃ K : SimpleGraph W,
      ∃ _ : DecidableRel K.Adj, K.IsBipartite ∧ Nonempty (G ↪g K) ∧ K.IsRegularOfDegree G.maxDegree :=
  completionByDeficit G.maxDegree G.maxDegree G hG G.degree_le_maxDegree
    (fun _ => Nat.le_add_left _ _)

def H1 : Prop :=
  ∀ (d : ℕ), d ≤ 3 →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsBipartite → G.IsRegularOfDegree d → strongChromaticIndex G ≤ ((d ^ 2 : ℕ) : ℕ∞)

def H2 : Prop :=
  ∀ (d : ℕ), 4 ≤ d →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsBipartite → G.IsRegularOfDegree d → strongChromaticIndex G ≤ ((d ^ 2 : ℕ) : ℕ∞)

theorem main : H1 → H2 → type_of% @OMA.S_bipartite_strong_chromatic_index_delta_squared.main := by
  intro low high V _ G _ hG
  classical
  obtain ⟨W, hW, _, K, hK, hB, ⟨e⟩, hreg⟩ := regular_completion G hG
  refine (strongMono e).trans ?_
  rcases Nat.lt_or_ge G.maxDegree 4 with h | h
  · exact low G.maxDegree (by omega) W K hB hreg
  · exact high G.maxDegree h W K hB hreg

end OMA.R_bipartite_strong_chromatic_index_delta_squared_R1
