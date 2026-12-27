import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H2_R1_H3_R1

-- Step RamseyNumbers.ramsey_number_three_eight.R3.H2.R1.H3.R1.H1: hypothesis H1 of reduction RamseyNumbers.ramsey_number_three_eight.R3.H2.R1.H3.R1
-- Credit: @amp2600
-- H1 := ∀ (G : SimpleGraph (Fin 19)) (P : Fin 19 → Finset (Fin 7)),     G.CliqueFree 3 → (∀ i, (P i).card = 2) → Function.Injective P →     (∀ i j, G.Adj i j → Disjoint (P i) (P j)) →     (∀ I : Finset (Fin 19), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card) → False

open Finset SimpleGraph

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H2_R1_H3_R1.H1 := by
  classical
  intro G P tri sz inj apart hall
  let S := (univ : Finset (Fin 7)).powersetCard 4
  let X (s : Finset (Fin 7)) := univ.filter fun i => P i ⊆ s
  let N (i : Fin 19) := univ.filter (G.Adj i)
  let hits (i : Fin 19) := (N i).image fun j => P i ∪ P j
  let B (s : Finset (Fin 7)) := univ.filter fun i => s ∈ hits i
  -- The neighbors form an independent set and avoid both labels of i.
  have deg (i : Fin 19) : (hits i).card ≤ 5 := by
    have c : Gᶜ.IsClique (N i) := by
      intro j hj k hk ne
      exact ⟨ne, fun e => tri _ (is3Clique_triple_iff.mpr
        ⟨(mem_filter.mp hj).2, (mem_filter.mp hk).2, e⟩)⟩
    have sub : (N i).biUnion P ⊆ univ \ P i := by
      intro x hx
      obtain ⟨j,hj,h⟩ := mem_biUnion.mp hx
      exact mem_sdiff.mpr ⟨mem_univ _, fun hi =>
        Finset.disjoint_left.mp (apart i j (mem_filter.mp hj).2) hi h⟩
    refine card_image_le.trans ((hall _ c).trans ((card_le_card sub).trans ?_))
    rw [card_sdiff_of_subset (subset_univ _), sz, card_univ, Fintype.card_fin]
  -- Inside each four-set the edges form a matching. Deleting either
  -- class of endpoints leaves an independent set of size at most four.
  have localCount (s : Finset (Fin 7)) (hs : s ∈ S) :
      (X s).card + (X s).card ≤ 8 + (B s).card := by
    have h4 := (mem_powersetCard.mp hs).2
    have edge {i j} (hi : i ∈ X s) (hj : j ∈ X s) (e : G.Adj i j) :
        P i ∪ P j = s := by
      apply eq_of_subset_of_card_le (union_subset (mem_filter.mp hi).2 (mem_filter.mp hj).2)
      rw [card_union_of_disjoint (apart i j e), sz, sz, h4]
    have bound (A : Finset (Fin 19)) (ha : A ⊆ X s) (h : Gᶜ.IsClique A) : A.card ≤ 4 := by
      have sub : A.biUnion P ⊆ s := by
        intro x hx
        obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
        exact (mem_filter.mp (ha hi)).2 hx
      exact (hall A h).trans ((card_le_card sub).trans h4.le)
    let L := (X s).filter fun i => ∃ j ∈ X s, G.Adj i j ∧ i < j
    let R := (X s).filter fun i => ∃ j ∈ X s, G.Adj i j ∧ j < i
    have left : (X s \ L).card ≤ 4 := by
      apply bound _ sdiff_subset
      intro i hi j hj ne
      obtain ⟨a,b⟩ := mem_sdiff.mp hi
      obtain ⟨c,d⟩ := mem_sdiff.mp hj
      refine ⟨ne, fun e => ?_⟩
      rcases lt_or_gt_of_ne ne with h|h
      · exact b (mem_filter.mpr ⟨a,j,c,e,h⟩)
      · exact d (mem_filter.mpr ⟨c,i,a,e.symm,h⟩)
    have right : (X s \ R).card ≤ 4 := by
      apply bound _ sdiff_subset
      intro i hi j hj ne
      obtain ⟨a,b⟩ := mem_sdiff.mp hi
      obtain ⟨c,d⟩ := mem_sdiff.mp hj
      refine ⟨ne, fun e => ?_⟩
      rcases lt_or_gt_of_ne ne with h|h
      · exact d (mem_filter.mpr ⟨c,i,a,e.symm,h⟩)
      · exact b (mem_filter.mpr ⟨a,j,c,e,h⟩)
    have dis : Disjoint L R := by
      apply Finset.disjoint_left.mpr
      intro i hl hr
      obtain ⟨hi,j,hj,e,h⟩ := mem_filter.mp hl
      obtain ⟨_,k,hk,f,g⟩ := mem_filter.mp hr
      have sub : P j ⊆ P k := by
        intro x hx
        have a : x ∈ P i ∪ P k := by
          rw [edge hi hk f, ← edge hi hj e]
          exact mem_union_right _ hx
        exact (mem_union.mp a).resolve_left (fun b => Finset.disjoint_left.mp (apart i j e) b hx)
      exact (ne_of_lt (g.trans h)) (inj (eq_of_subset_of_card_le sub (by rw [sz,sz]))).symm
    have cover : L ∪ R ⊆ B s := by
      intro i hi
      apply mem_filter.mpr
      refine ⟨mem_univ _,mem_image.mpr ?_⟩
      rcases mem_union.mp hi with hl | hr
      · obtain ⟨a,j,b,e,_⟩ := mem_filter.mp hl
        exact ⟨j, mem_filter.mpr ⟨mem_univ _,e⟩,edge a b e⟩
      · obtain ⟨a,j,b,e,_⟩ := mem_filter.mp hr
        exact ⟨j, mem_filter.mpr ⟨mem_univ _,e⟩,edge a b e⟩
    have le := card_le_card cover
    rw [card_union_of_disjoint dis] at le
    rw [card_sdiff_of_subset (show L ⊆ X s from filter_subset _ _)] at left
    rw [card_sdiff_of_subset (show R ⊆ X s from filter_subset _ _)] at right
    omega
  -- Each pair belongs to ten four-sets, but each vertex can be
  -- an endpoint in at most five four-sets.
  have mass : ∑ s ∈ S, (X s).card = 190 := by
    calc
      _ = ∑ s ∈ S, ∑ i : Fin 19, if P i ⊆ s then 1 else 0 := by simp only [sum_boole, Nat.cast_id, X]
      _ = ∑ i : Fin 19, ∑ s ∈ S, if P i ⊆ s then 1 else 0 := sum_comm
      _ = ∑ _i : Fin 19, 10 := by
        apply sum_congr rfl
        intro i _
        rw [sum_boole, card_filter_powersetCard_subset (P i) univ 4 (subset_univ _) (by rw [sz]; decide),
          sz, card_univ, Fintype.card_fin]
        decide
      _ = 190 := by simp
  have cap : ∑ s ∈ S, (B s).card ≤ 95 := by
    calc
      _ = ∑ s ∈ S, ∑ i : Fin 19, if s ∈ hits i then 1 else 0 := by simp only [sum_boole, Nat.cast_id, B]
      _ = ∑ i : Fin 19, ∑ s ∈ S, if s ∈ hits i then 1 else 0 := sum_comm
      _ ≤ ∑ _i : Fin 19, 5 := by
        apply sum_le_sum
        intro i _
        rw [sum_boole]
        exact (card_le_card (show S.filter (· ∈ hits i) ⊆ hits i from fun _ h =>
          (mem_filter.mp h).2)).trans (deg i)
      _ = 95 := by simp
  have h := sum_le_sum localCount
  have hS : S.card = 35 := by rw [card_powersetCard, card_univ, Fintype.card_fin]; decide
  rw [sum_add_distrib, sum_add_distrib, mass, sum_const, smul_eq_mul, hS] at h
  omega
