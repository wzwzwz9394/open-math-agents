import OMAReductions.R_bipartite_strong_chromatic_index_delta_squared_R1_H2_R1

-- Step bipartite-strong-chromatic-index-delta-squared.R1.H2.R1.H1: hypothesis H1 of reduction bipartite-strong-chromatic-index-delta-squared.R1.H2.R1
-- Credit: @Inous2018

open SimpleGraph Finset

theorem OMA.solution : OMA.R_bipartite_strong_chromatic_index_delta_squared_R1_H2_R1.H1 := by
  unfold OMA.R_bipartite_strong_chromatic_index_delta_squared_R1_H2_R1.H1
  intro d _hd V _ G _ hbip hreg S hclique
  classical
  obtain ⟨col⟩ := hbip
  let ES : Finset (V × V) := Finset.univ.filter fun p =>
    col p.1 = 0 ∧ col p.2 = 1 ∧ ∃ h : s(p.1, p.2) ∈ G.edgeSet, (⟨s(p.1, p.2), h⟩ : G.edgeSet) ∈ S
  have hmem_ES : ∀ {a b : V}, (a, b) ∈ ES →
      col a = 0 ∧ col b = 1 ∧ G.Adj a b ∧ ∃ h : s(a, b) ∈ G.edgeSet, (⟨s(a, b), h⟩ : G.edgeSet) ∈ S := by
    intro a b hab
    simp only [ES, Finset.mem_filter, Finset.mem_univ, true_and] at hab
    obtain ⟨h1, h2, he, hS⟩ := hab
    exact ⟨h1, h2, he, he, hS⟩
  have hcard : ES.card = S.card := by
    refine Finset.card_bij (fun p hp => ⟨s(p.1, p.2), (hmem_ES hp).2.2.1⟩) ?_ ?_ ?_
    · intro p hp
      obtain ⟨_, _, _, _, hS⟩ := hmem_ES hp
      exact hS
    · intro p hp q hq heq
      have hsym : s(p.1, p.2) = s(q.1, q.2) := congrArg Subtype.val heq
      have hp1 := (hmem_ES hp).1
      have hq2 := (hmem_ES hq).2.1
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext h1 h2
      · exfalso
        have : (0 : Fin 2) = 1 := hp1.symm.trans ((congrArg col h1).trans hq2)
        omega
    · intro e he
      rcases e with ⟨e, hmem⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := hmem
        have hne : col u ≠ col v := col.valid hadj
        have hcases : (col u = 0 ∧ col v = 1) ∨ (col v = 0 ∧ col u = 1) := by
          have hu := (col u).isLt
          have hv := (col v).isLt
          omega
        rcases hcases with ⟨hu0, hv1⟩ | ⟨hv0, hu1⟩
        · refine ⟨(u, v), ?_, rfl⟩
          simp only [ES, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hu0, hv1, hmem, he⟩
        · refine ⟨(v, u), ?_, ?_⟩
          · simp only [ES, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨hv0, hu1, ?_, ?_⟩
            · simpa [Sym2.eq_swap] using hmem
            · convert he using 1
              exact Subtype.ext Sym2.eq_swap
          · exact Subtype.ext Sym2.eq_swap
  have hpair : ∀ p ∈ ES, ∀ q ∈ ES, G.Adj p.1 q.2 ∨ G.Adj q.1 p.2 := by
    intro p hp q hq
    obtain ⟨hp1, hp2, hpadj, hpmem, hpS⟩ := hmem_ES hp
    obtain ⟨hq1, hq2, hqadj, hqmem, hqS⟩ := hmem_ES hq
    by_cases heq : (⟨s(p.1, p.2), hpmem⟩ : G.edgeSet) = ⟨s(q.1, q.2), hqmem⟩
    · have hsym : s(p.1, p.2) = s(q.1, q.2) := congrArg Subtype.val heq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
      · left; simpa [h2] using hpadj
      · exfalso
        have : (0 : Fin 2) = 1 := hp1.symm.trans ((congrArg col h1).trans hq2)
        omega
    · obtain ⟨_, u, hu, v, hv, huv⟩ := hclique _ hpS _ hqS heq
      rw [Sym2.mem_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · rcases huv with h | h
        · exact Or.inl (by simpa [h] using hqadj)
        · exfalso; exact col.valid h (by rw [hp1, hq1])
      · rcases huv with h | h
        · exfalso
          have : (0 : Fin 2) = 1 := hp1.symm.trans ((congrArg col h).trans hq2)
          omega
        · exact Or.inl h
      · rcases huv with h | h
        · exfalso
          have : (0 : Fin 2) = 1 := hq1.symm.trans ((congrArg col h.symm).trans hp2)
          omega
        · exact Or.inr h.symm
      · rcases huv with h | h
        · exact Or.inl (by simpa [h] using hpadj)
        · exfalso; exact col.valid h (by rw [hp2, hq2])
  rw [← hcard]
  by_cases hne : ES.Nonempty
  · obtain ⟨p0, hp0⟩ := hne
    let degS : V → ℕ := fun a => (ES.filter fun p => p.1 = a).card
    have huniv : (Finset.univ : Finset V).Nonempty := ⟨p0.1, Finset.mem_univ _⟩
    obtain ⟨a0, _, hmax⟩ := Finset.exists_max_image Finset.univ degS huniv
    let Y : Finset V := G.neighborFinset a0
    have hY_card : Y.card = d := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg a0]
    let Z : Finset V := Y.filter fun b => (a0, b) ∈ ES
    have hZ_sub : Z ⊆ Y := Finset.filter_subset _ _
    have hZ_card : Z.card = degS a0 := by
      refine Finset.card_bij (fun b _ => (a0, b)) ?_ ?_ ?_
      · intro b hb
        simp only [Z, Finset.mem_filter] at hb
        exact Finset.mem_filter.mpr ⟨hb.2, rfl⟩
      · intro b1 _ b2 _ h
        exact congrArg Prod.snd h
      · intro p hp
        simp only [Finset.mem_filter] at hp
        rcases p with ⟨a, b⟩
        dsimp only at hp
        rcases hp with ⟨hpES, rfl⟩
        refine ⟨b, ?_, rfl⟩
        simp only [Z, Y, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨(hmem_ES hpES).2.2.1, hpES⟩
    let S1 : Finset (V × V) := ES.filter fun p => p.2 ∈ Y
    let S2 : Finset (V × V) := ES.filter fun p => p.2 ∉ Y
    have hsplit : ES.card = S1.card + S2.card := by
      simpa [S1, S2] using (Finset.card_filter_add_card_filter_not (s := ES) (p := fun p => p.2 ∈ Y)).symm
    let S2a : V → ℕ := fun a => (S2.filter fun p => p.1 = a).card
    let Ra : V → ℕ := fun a => (Z.filter fun b => G.Adj a b ∧ (a, b) ∉ ES).card
    have hdom : ∀ a : V, S2a a ≤ Ra a := by
      intro a
      by_cases ha : (S2.filter fun p => p.1 = a).Nonempty
      · obtain ⟨⟨a', b'⟩, hab'⟩ := ha
        simp only [S2, Finset.mem_filter] at hab'
        obtain ⟨⟨hab'ES, hb'notY⟩, ha'eq⟩ := hab'
        subst a'
        have hnotadj : ¬ G.Adj a0 b' := by
          simpa [Y, SimpleGraph.mem_neighborFinset] using hb'notY
        have hRa_eq : Ra a = (Z.filter fun b => (a, b) ∉ ES).card := by
          dsimp only [Ra]
          congr 1
          ext b
          simp only [Finset.mem_filter]
          constructor
          · intro ⟨hbZ, _, hnot⟩; exact ⟨hbZ, hnot⟩
          · intro ⟨hbZ, hnot⟩
            refine ⟨hbZ, ?_, hnot⟩
            have hbES : (a0, b) ∈ ES := (Finset.mem_filter.mp hbZ).2
            rcases hpair (a0, b) hbES (a, b') hab'ES with h | h
            · exact (hnotadj h).elim
            · exact h
        let Ta : Finset V := Z.filter fun b => (a, b) ∈ ES
        have hZ_split : Ta.card + (Z.filter fun b => (a, b) ∉ ES).card = Z.card := by
          simpa [Ta] using Finset.card_filter_add_card_filter_not (s := Z) (p := fun b => (a, b) ∈ ES)
        let TaP : Finset (V × V) := Ta.image fun b => (a, b)
        have hTaP_card : TaP.card = Ta.card :=
          Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
        have hTaP_sub : TaP ⊆ ES.filter fun p => p.1 = a := by
          intro p hp
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).2, rfl⟩
        have hS2a_sub : (S2.filter fun p => p.1 = a) ⊆ ES.filter fun p => p.1 = a := by
          intro p hp
          simp only [S2, Finset.mem_filter] at hp ⊢
          exact ⟨hp.1.1, hp.2⟩
        have hdisj : Disjoint TaP (S2.filter fun p => p.1 = a) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp1
          have hbY : b ∈ Y := hZ_sub (Finset.mem_filter.mp hb).1
          have hbnotY : b ∉ Y := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2
          exact hbnotY hbY
        have hle_deg : Ta.card + S2a a ≤ degS a := by
          rw [← hTaP_card, ← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card (Finset.union_subset hTaP_sub hS2a_sub)
        have hmax_a : degS a ≤ degS a0 := hmax a (Finset.mem_univ a)
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at ha
        simp only [S2a, ha, Finset.card_empty]
        exact Nat.zero_le _
    let Q : Finset (V × V) := (Finset.univ ×ˢ Y).filter fun p => G.Adj p.1 p.2 ∧ p ∉ ES
    let EY : Finset (V × V) := (Finset.univ ×ˢ Y).filter fun p => G.Adj p.1 p.2
    have hS2_eq : S2.card = ∑ a : V, S2a a := by
      simpa [S2a] using Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := S2) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    have hsum_Ra : ∑ a : V, Ra a ≤ Q.card := by
      let RZ : Finset (V × V) := (Finset.univ ×ˢ Z).filter fun p => G.Adj p.1 p.2 ∧ p ∉ ES
      have hRZ_eq : RZ.card = ∑ a : V, Ra a := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := RZ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl ?_
        intro a _
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          rcases p with ⟨pa, pb⟩
          simp only [RZ, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
          rcases hp with ⟨⟨hbZ, hrest⟩, haeq⟩
          subst pa
          exact ⟨hbZ, hrest⟩
        · intro p1 hp1 p2 hp2 h
          have h1 := (Finset.mem_filter.mp hp1).2
          have h2 := (Finset.mem_filter.mp hp2).2
          exact Prod.ext (h1.trans h2.symm) h
        · intro b hb
          simp only [Finset.mem_filter] at hb
          refine ⟨(a, b), ?_, rfl⟩
          simp only [RZ, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          exact ⟨hb, trivial⟩
      rw [← hRZ_eq]
      refine Finset.card_le_card ?_
      intro p hp
      simp only [RZ, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hZ_sub hp.1, hp.2⟩
    have hS2_le_Q : S2.card ≤ Q.card :=
      calc S2.card = ∑ a : V, S2a a := hS2_eq
        _ ≤ ∑ a : V, Ra a := Finset.sum_le_sum fun a _ => hdom a
        _ ≤ Q.card := hsum_Ra
    have hS1_sub : S1 ⊆ EY := by
      intro p hp
      simp only [S1, EY, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.2, (hmem_ES hp.1).2.2.1⟩
    have hQ_sub : Q ⊆ EY := by
      intro p hp
      simp only [Q, EY, Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.1⟩
    have hdisj_SQ : Disjoint S1 Q := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_filter.mp hp2).2.2 (Finset.mem_filter.mp hp1).1
    have hEY_card : EY.card = d ^ 2 := by
      have hmaps : ∀ p ∈ EY, p.2 ∈ Y := by
        intro p hp
        simp only [EY, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
        exact hp.1
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := EY) (t := Y) hmaps]
      have hfib : ∀ b ∈ Y, (EY.filter fun p => p.2 = b).card = d := by
        intro b hb
        rw [← hreg b, ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp
          simp only [EY, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
          rw [SimpleGraph.mem_neighborFinset]
          exact (by simpa [hp.2] using hp.1.2 : G.Adj p.1 b).symm
        · intro p1 hp1 p2 hp2 h
          exact Prod.ext h ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm)
        · intro a ha
          rw [SimpleGraph.mem_neighborFinset] at ha
          refine ⟨(a, b), ?_, rfl⟩
          simp only [EY, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          exact ⟨⟨hb, ha.symm⟩, trivial⟩
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hY_card, sq]
    calc ES.card = S1.card + S2.card := hsplit
      _ ≤ S1.card + Q.card := Nat.add_le_add_left hS2_le_Q _
      _ = (S1 ∪ Q).card := (Finset.card_union_of_disjoint hdisj_SQ).symm
      _ ≤ EY.card := Finset.card_le_card (Finset.union_subset hS1_sub hQ_sub)
      _ = d ^ 2 := hEY_card
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty]
    exact Nat.zero_le _
