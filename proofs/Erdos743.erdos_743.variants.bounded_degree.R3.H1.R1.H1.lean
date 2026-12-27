import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R3_H1_R1

open Finset SimpleGraph
open scoped Classical

private lemma mapped_bound {k n : ℕ} (G : SimpleGraph (Fin k)) (f : Fin k ↪ Fin n)
    (x : Fin n) : (G.map f).degree x ≤ G.maxDegree := by
  by_cases h : ∃ a, f a = x
  · obtain ⟨a, rfl⟩ := h
    have hs : (G.map f).neighborFinset (f a) ⊆ (G.neighborFinset a).image f := by
      intro y hy
      rw [mem_neighborFinset, map_adj] at hy
      obtain ⟨b, c, hb, he, rfl⟩ := hy
      obtain rfl := f.injective he
      exact mem_image.mpr ⟨c, by rw [mem_neighborFinset]; exact hb, rfl⟩
    exact (card_le_card hs).trans (card_image_le.trans (G.degree_le_maxDegree a))
  · have he : (G.map f).neighborFinset x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      rw [mem_neighborFinset, map_adj] at hy
      obtain ⟨a, _, _, ha, _⟩ := hy
      exact h ⟨a, ha⟩
    rw [← card_neighborFinset_eq_degree, he, card_empty]
    exact Nat.zero_le _

private lemma mapped_count {k n : ℕ} (G : SimpleGraph (Fin k)) (f : Fin k ↪ Fin n)
    (C : SimpleGraph (Fin n)) [DecidableRel C.Adj] (he : C = G.map f) (ht : G.IsTree) :
    #C.edgeFinset + 1 = k := by
  have h : C.edgeFinset = G.edgeFinset.map f.sym2Map := by
    rw [← Finset.coe_inj, coe_edgeFinset, Finset.coe_map, coe_edgeFinset, he, edgeSet_map]
  rw [h, card_map, ht.card_edgeFinset, Fintype.card_fin]

private lemma union_count {n : ℕ} (B C : SimpleGraph (Fin n)) [DecidableRel C.Adj]
    [Fintype (B ⊔ C).edgeSet]
    (hd : Disjoint B.edgeFinset C.edgeFinset) :
    #(B ⊔ C).edgeFinset = #B.edgeFinset + #C.edgeFinset := by
  rw [edgeFinset_sup, card_union_of_disjoint hd]

theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R3_H1_R1.H1 := by
  intro d
  refine ⟨1, ?_⟩
  intro n hn T hT
  let m := Nat.sqrt n
  have hm : 1 ≤ m := Nat.le_sqrt.mpr hn
  -- Reserve the block [(k-1)m, km) for the tree of order k.
  let f : (k : Set.Icc 2 n) → Fin k ↪ Fin n := fun k =>
    if hk : k.val ≤ m then
      ⟨fun i => ⟨(k.val - 1) * m + i.val, by
        have h := k.property.1
        calc
          _ < (k.val - 1) * m + m := Nat.add_lt_add_left (i.isLt.trans_le hk) _
          _ = k.val * m := by rw [← Nat.succ_mul, show (k.val - 1).succ = k.val by omega]
          _ ≤ n := (Nat.mul_le_mul_right m hk).trans (Nat.sqrt_le n)⟩,
        fun a b hab => Fin.ext (Nat.add_left_cancel (congrArg Fin.val hab))⟩
    else Fin.castLEEmb k.property.2
  let A := fun k : Set.Icc 2 n => (T k).map (f k)
  have sep : ∀ k l : Set.Icc 2 n, k.val < l.val → l.val ≤ m →
      Disjoint (A k).edgeSet (A l).edgeSet := by
    intro k l hkl hl
    apply Set.disjoint_left.mpr
    intro e he he'
    induction e
    rw [mem_edgeSet, map_adj] at he he'
    obtain ⟨a, _, _, ha, _⟩ := he
    obtain ⟨b, _, _, hb, _⟩ := he'
    have eq := congrArg Fin.val (ha.trans hb.symm)
    have hk := hkl.le.trans hl
    simp only [f, dif_pos hk, dif_pos hl, Function.Embedding.coeFn_mk] at eq
    change (k.val - 1) * m + a.val = (l.val - 1) * m + b.val at eq
    have h := Nat.mul_le_mul_right m (show k.val ≤ l.val - 1 by omega)
    have hp := k.property.1
    have hh : (k.val - 1) * m + m = k.val * m := by
      rw [← Nat.succ_mul, show (k.val - 1).succ = k.val by omega]
    omega
  have pack : ∀ r, 1 ≤ r → r ≤ m → ∃ B : SimpleGraph (Fin n),
      (∀ x, B.degree x ≤ d * r) ∧ #B.edgeFinset = r.choose 2 ∧
      ∀ e, e ∈ B.edgeSet ↔ ∃ k : Set.Icc 2 n, k.val ≤ r ∧ e ∈ (A k).edgeSet := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base =>
      intro _
      refine ⟨⊥, by simp, by simp, ?_⟩
      intro e
      simp only [edgeSet_bot, Set.notMem_empty, false_iff]
      rintro ⟨k, hk, _⟩
      have := k.property.1
      omega
    | succ r hr ih =>
      intro h
      obtain ⟨B, hd, hc, he⟩ := ih (by omega)
      let l : Set.Icc 2 n := ⟨r + 1, by exact ⟨by omega, h.trans (Nat.sqrt_le_self n)⟩⟩
      obtain ⟨ht, hb⟩ := hT l ⟨l.property.1, h⟩
      have dis : Disjoint B.edgeFinset (A l).edgeFinset := by
        apply Finset.disjoint_left.mpr
        intro e he₁ he₂
        obtain ⟨k, hk, ha⟩ := (he e).mp (mem_edgeFinset.mp he₁)
        exact Set.disjoint_left.mp (sep k l (Nat.lt_succ_of_le hk) h) ha (mem_edgeFinset.mp he₂)
      refine ⟨B ⊔ A l, ?_, ?_, ?_⟩
      · intro x
        rw [← card_neighborFinset_eq_degree, neighborFinset_sup, Nat.mul_succ]
        exact (card_union_le _ _).trans (Nat.add_le_add (hd x) ((mapped_bound (T l) (f l) x).trans hb))
      · have ha : #(A l).edgeFinset + 1 = r + 1 :=
          mapped_count (T l) (f l) (A l) rfl ht
        refine (@union_count n B (A l) _ (@SimpleGraph.fintypeEdgeSet _ _ _ (fun a b => Classical.propDecidable _)) dis).trans ?_
        ·
          rw [hc, Nat.add_right_cancel ha, Nat.choose_succ_succ r 1, Nat.choose_one_right,
            Nat.add_comm]
      · intro e
        rw [edgeSet_sup, Set.mem_union, he]
        constructor
        · rintro (⟨k, hk, ha⟩ | ha)
          · exact ⟨k, by omega, ha⟩
          · exact ⟨l, le_rfl, ha⟩
        · rintro ⟨k, hk, ha⟩
          by_cases hkr : k.val ≤ r
          · exact Or.inl ⟨k, hkr, ha⟩
          · have eq : k = l := Subtype.ext (show k.val = r + 1 by omega)
            exact Or.inr (eq ▸ ha)
  obtain ⟨B, hd, hc, he⟩ := pack m hm le_rfl
  refine ⟨B, fun k => f k, B.maxDegree_le_of_forall_degree_le _ hd, hc, ?_, sep⟩
  exact fun k hk => ⟨(f k).injective, fun {e} ha => (he e).mpr ⟨k, hk, ha⟩⟩
