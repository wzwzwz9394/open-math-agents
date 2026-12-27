import FormalConjectures.ErdosProblems.«611»

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e5fd7983bd5d70595143b4271988be8bd632f97f/proofs/Erdos611.erdos_611.variants.bollobas_erdos_sharp.lean (via LTS Wiki)
-- Source: https://erdosproblems.ai/wiki/library/extremal_graph_theory/erdos_1992_covering_cliques_graph_vertices/note_added_in_proof

/-!
Use the construction in the earlier LTS proof. Each of m centres has
m−1 private leaves. The leaves form a clique and each centre is adjacent
to all leaves except its own.

Every maximal clique has a vertex v which is its only possible centre.
All the leaves outside the part of v can be added, hence are present.
For the transversal bound, extend any non-neighbour of the putative
common vertex to a maximal clique.
-/

open Finset SimpleGraph

theorem OMA.solution : type_of% @Erdos611.erdos_611.variants.bollobas_erdos_sharp := by
  classical
  intro m hm
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
  let e : Fin (d + 2) × Option (Fin (d + 1)) ≃ Fin ((d + 2) ^ 2) := Fintype.equivFinOfCardEq (by simp [pow_two])
  let part v := (e.symm v).1
  let leaf v := (e.symm v).2 ≠ none
  let G : SimpleGraph _ := fromRel fun x y => leaf x ∧ (leaf y ∨ part x ≠ part y)
  let Q := fun S : Finset (Fin ((d+2)^2)) => G.IsClique S
  have size (S) (hs : Maximal Q S) : (d+1)^2 + 1 ≤ #S := by
    obtain ⟨v,hv,only⟩ : ∃ v ∈ S, ∀ w ∈ S, leaf w ∨ w = v := by
      by_cases h : ∀ w ∈ S, leaf w
      · obtain ⟨v,hv⟩ : S.Nonempty := by
          by_contra! he
          subst S
          have := hs.2 (show Q {0} by simp [Q]) (empty_subset _)
          simp at this
        exact ⟨v,hv,fun w hw => Or.inl (h w hw)⟩
      push Not at h
      obtain ⟨v,hv,hn⟩ := h
      refine ⟨v,hv,fun w hw => or_iff_not_imp_right.2 fun he => ?_⟩
      have := hs.1 hw hv he
      simp [G, hn] at this
      tauto
    let D := (univ.erase (part v)) ×ˢ (univ : Finset (Fin (d+1)))
    have h : #D ≤ #(S.erase v) := by
      refine card_le_card_of_injOn (fun p => e (p.1, some p.2)) ?_
        (fun p _ q _ h => by simpa [Prod.ext_iff] using e.injective h)
      intro p hp
      let x := e (p.1, some p.2)
      have hx : leaf x := by simp [x, leaf]
      have ne : part x ≠ part v := by
        simpa [x, part] using (mem_erase.1 (mem_product.1 hp).1).1
      refine mem_erase.2 ⟨ne ∘ congrArg part, hs.2 (show Q (insert x S) from ?_)
        (subset_insert _ _) (mem_insert_self _ _)⟩
      change G.IsClique _
      rw [coe_insert]
      refine hs.1.insert fun w hw he => ?_
      have := only w hw
      simp only [G, fromRel_adj]
      grind
    simp [D, card_erase_of_mem hv] at h
    rw [sq]
    have := card_pos.2 ⟨v,hv⟩
    omega
  refine ⟨G, ?_, le_csInf ⟨_, univ, fun S hS => ?_, rfl⟩ ?_⟩
  · rintro _ ⟨S,hS,rfl⟩
    have := size S hS
    rify at this
    push_cast
    nlinarith
  · exact (card_pos.1 (by have := hS.2; omega)).imp fun v hv => ⟨hv, mem_univ v⟩
  rintro _ ⟨T,hT,rfl⟩
  by_contra! h
  obtain ⟨v,hv⟩ := card_le_one_iff_subset_singleton.1 (by omega : #T ≤ 1)
  let w := e (part v, if leaf v then none else some 0)
  have hw : leaf w ↔ ¬ leaf v := by dsimp [w]; simp [leaf]
  have eq : part w = part v := by simp [w,part]
  obtain ⟨S,hs,hS⟩ := Finite.exists_le_maximal (p := Q) (a := {w}) (by simp [Q])
  obtain ⟨x,hx,ht⟩ := hT S ⟨hS, by nlinarith [size S hS]⟩
  obtain rfl := mem_singleton.1 (hv ht)
  have := hS.1 hx (hs (mem_singleton_self w)) (by grind)
  simp only [G, fromRel_adj] at this
  grind
