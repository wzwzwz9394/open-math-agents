import FormalConjectures.ErdosProblems.«1182»

/-!
Burr et al., p. 193, equation (1), with m = 3. Connectedness and the edge budget
force a tree. Use the induction of the LTS proof of the Chvátal variant directly:
the vertices outside the image either allow the leaf to be attached, or contain
a clique in the complement. This avoids the separate expansion lemma and the
global split on the maximum degree. Below the threshold the parity colouring
forces any connected copy into a single part.
-/
-- Source: https://www.renyi.hu/~p_erdos/1980-04.pdf#page=1
-- Source: https://doi.org/10.1002/jgt.3190010118
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3340da1c1a3ab6b508db6296740bcbc66e518d9f/proofs/Erdos1182.erdos_1182.variants.F_ge_pred.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3340da1c1a3ab6b508db6296740bcbc66e518d9f/proofs/Erdos1182.erdos_1182.variants.chvatal.lean (via LTS Wiki)

open SimpleGraph Set Function Fintype

theorem OMA.solution : type_of% @Erdos1182.erdos_1182.variants.F_ge_pred := by
  classical
  intro n hn
  refine Erdos1182.le_F ?_ fun T h e => ?_
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [Nat.choose_succ_succ']
  have hT : T.IsTree := by
    refine isTree_iff_connected_and_card.2 ⟨h, ?_⟩
    have := h.card_vert_le_card_edgeSet_add_one
    simp only [Nat.card_fin, Nat.card_coe_set_eq] at this ⊢
    omega
  refine IsLeast.csInf_eq ⟨fun C => or_iff_not_imp_left.2 fun h => induction_subsingleton_or_nontrivial
    (P := fun A _ => ∀ G : SimpleGraph A, card A ≤ n → G.IsTree → G ⊑ Cᶜ) _
    (fun _ _ _ G _ _ => Subsingleton.elim ⊥ G ▸ bot_isContained_iff_card_le.2 (by simp; omega))
    (fun A _ _ ih G _ t => ?_) T (by simp) hT, fun N H => ?_⟩
  · obtain ⟨v, d⟩ := t.exists_vert_degree_one_of_nontrivial
    obtain ⟨u, e, _⟩ := degree_eq_one_iff_existsUnique_adj.1 d
    have c := @card_subtype_lt A _ (· ≠ v) _ v (· rfl)
    obtain ⟨⟨f, i⟩⟩ := ih _ c _ (by omega) ⟨t.1.induce_compl_singleton_of_degree_eq_one d, t.2.induce _⟩
    obtain ⟨g⟩ := Embedding.nonempty_of_card_le (α := A) (β := ↥(range f)ᶜ)
      (by rw [card_compl_set, card_range_of_injective i, card_fin]; omega)
    have p := Subtype.val_injective.comp g.2
    obtain k | ⟨w, _⟩ := forall_or_exists_not fun a => C.Adj (f ⟨u, e.ne'⟩) (g a)
    · exact ⟨⟨(g ·), fun q => ⟨p.ne q.ne, fun r =>
        h ((not_cliqueFree_iff_top_isContained 3).1 fun j => j _ (is3Clique_triple_iff.2 ⟨k _, k _, r⟩))⟩⟩, p⟩
    · exact ⟨⟨fun a => if h : a = v then g w else f ⟨a, h⟩, fun q => by split_ifs <;> first | exact f.2 q | grind [Adj.symm, compl_adj]⟩, fun a b q => by
        dsimp at q; grind [(g w).2]⟩
  · by_contra!
    rcases H (.comap (·.1 % 2) ⊤) with ⟨⟨f, _⟩⟩ | ⟨⟨f, p⟩⟩
    · have a := @f.2
      simp [Fin.forall_fin_succ] at a
      omega
    · have k i j : (f i).1 % 2 = (f j).1 % 2 := by
        induction (hT.1.1 i j).some
        rfl
        exact (not_not.1 (f.2 ‹_›).2).trans ‹_›
      have := Fin.le_of_injective (n := n - 1) (⟨f · / 2, by omega⟩)
        fun i j h => p (by grind)
      omega
