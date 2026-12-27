import OMAStatements.S_arxiv_2009_00222

open OMA.S_arxiv_2009_00222 SimpleGraph Finset

private def Q3 : SimpleGraph (Fin 8) where
  Adj x y := x.val ^^^ y.val ∈ [1, 2, 4]
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel Q3.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∈ _))

private def f : Sym2 (Fin 8) → ℕ :=
  Sym2.lift ⟨fun x y => Nat.log2 (x.val ^^^ y.val), fun _ _ => by simp [Nat.xor_comm]⟩

private def stp (a b : Fin 8) (T : Finset (Fin 8)) :=
  T ∪ univ.filter fun y => y ≠ a ∧ y ≠ b ∧ ∃ x ∈ T, Q3.Adj x y

private lemma sw (a b u : Fin 8) (hu : u ≠ a ∧ u ≠ b) :
    ∀ n y, y ∈ (stp a b)^[n] {u} → ∃ p : Q3.Walk u y, ∀ x ∈ p.support, x ≠ a ∧ x ≠ b
  | 0, y, hy => by
    obtain rfl : y = u := by simpa using hy
    exact ⟨.nil, by simpa using hu⟩
  | n + 1, y, hy => by
    simp only [Function.iterate_succ_apply', stp, mem_union, mem_filter, mem_univ, true_and] at hy
    rcases hy with hy | ⟨ha, hb, x, hx, hxy⟩
    · exact sw a b u hu n y hy
    · obtain ⟨p, hp⟩ := sw a b u hu n x hx
      refine ⟨p.concat hxy, fun z hz => ?_⟩
      simp [Walk.support_concat] at hz
      rcases hz with hz | rfl
      · exact hp z hz
      · exact ⟨ha, hb⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2009_00222.main) := by
  intro h
  have hr : ∀ a b u v : Fin 8, u ≠ a → u ≠ b → v ≠ a → v ≠ b → v ∈ (stp a b)^[4] {u} := by
    decide +kernel
  have kc : KConnected Q3 3 := by
    refine ⟨by simp, fun S hS u v hu hv => ?_⟩
    obtain ⟨a, b, hsub, h1, h2, h3, h4⟩ :
        ∃ a b : Fin 8, (∀ x ∈ S, x = a ∨ x = b) ∧ u ≠ a ∧ u ≠ b ∧ v ≠ a ∧ v ≠ b := by
      match h : S.card with
      | 0 =>
        have ⟨a, h1, h2⟩ := (by decide : ∀ u v : Fin 8, ∃ a, u ≠ a ∧ v ≠ a) u v
        exact ⟨a, a, by simp [card_eq_zero.1 h], h1, h1, h2, h2⟩
      | 1 =>
        obtain ⟨a, rfl⟩ := card_eq_one.1 h
        simp at hu hv
        exact ⟨a, a, by simp, hu, hu, hv, hv⟩
      | 2 =>
        obtain ⟨a, b, -, rfl⟩ := card_eq_two.1 h
        simp at hu hv
        exact ⟨a, b, by simp, hu.1, hu.2, hv.1, hv.2⟩
      | _ + 3 => omega
    obtain ⟨p, hp⟩ := sw a b u ⟨h1, h2⟩ 4 v (hr a b u v h1 h2 h3 h4)
    exact ⟨p, fun x hx hs => (hsub x hs).elim (hp x hx).1 (hp x hx).2⟩
  have md : IsMDColoring Q3 f := by
    have hb : ∀ u v : Fin 8, u ≠ v → ∃ c : Fin 3, u.val.testBit c ≠ v.val.testBit c := by decide
    have hs : ∀ c : Fin 3, ∀ x y : Fin 8, Q3.Adj x y → f s(x, y) ≠ c →
        x.val.testBit c = y.val.testBit c := by decide
    intro u v huv
    obtain ⟨c, hc⟩ := hb u v huv
    let M := {e | e ∈ Q3.edgeSet ∧ f e = c}
    refine ⟨M, fun _ h => h.1, ⟨c, fun _ h => h.2⟩, ?_⟩
    have hw : ∀ {x y}, (Q3.deleteEdges M).Walk x y → x.val.testBit c = y.val.testBit c := by
      intro _ _ p
      induction p with
      | nil => rfl
      | cons h _ ih => rw [deleteEdges_adj] at h; exact (hs c _ _ h.1 fun he => h.2 ⟨h.1, he⟩).trans ih
    exact fun ⟨p⟩ => hc (hw p)
  have h1 := h (Fin 8) Q3 3 (by omega) kc f md
  have h2 := card_le_card (show ({0, 1, 2} : Finset ℕ) ⊆ Q3.edgeFinset.image f by
    simp [insert_subset_iff, mem_image]
    exact ⟨⟨s(0, 1), by decide, rfl⟩, ⟨s(0, 2), by decide, rfl⟩, ⟨s(0, 4), by decide, rfl⟩⟩)
  simp at h1 h2
  omega
