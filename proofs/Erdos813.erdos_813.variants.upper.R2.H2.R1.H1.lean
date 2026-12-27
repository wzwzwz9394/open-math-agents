import OMAReductions.R_Erdos813_erdos_813_variants_upper_R2_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos813_erdos_813_variants_upper_R2_H2_R1.H1 := by
  classical
  intro n d D hD
  let out := fun x => D.filter (fun e => e.1 = x)
  let inc := fun x => D.filter (fun e => e.2 = x)
  let bad := univ.filter (fun x => 2*d < (out x).card + (inc x).card)
  have hb : bad.card ≤ n := by
    have h : bad.card * (2*d+1) ≤ n*d + n*d := calc
      _ = ∑ _x ∈ bad, (2*d+1) := by simp
      _ ≤ ∑ x ∈ bad, ((out x).card + (inc x).card) :=
        sum_le_sum fun x hx => (mem_filter.mp hx).2
      _ ≤ _ := by
        unfold out inc
        rw [sum_add_distrib, sum_card_fiberwise_eq_card_filter D bad Prod.fst,
          sum_card_fiberwise_eq_card_filter D bad Prod.snd]
        exact Nat.add_le_add ((card_filter_le _ _).trans hD) ((card_filter_le _ _).trans hD)
    by_contra! hn
    have hm := Nat.mul_le_mul_right (2*d+1) (Nat.le_of_lt hn)
    nlinarith
  have hg : Fintype.card (Fin n) ≤ Fintype.card ↥(univ \ bad) := by
    rw [Fintype.card_fin, Fintype.card_coe, card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin]
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hg
  let f := g.trans (Function.Embedding.subtype _)
  refine ⟨f, ?_⟩
  intro a s hs
  replace hs := hs.ge
  induction a generalizing s with
  | zero =>
    obtain ⟨x,hx⟩ := card_pos.mp (by simpa using hs : 0 < s.card)
    exact ⟨{x}, singleton_subset_iff.mpr hx, by simp, by simp⟩
  | succ a ih =>
    rw [Nat.mul_succ] at hs
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < s.card)
    let B := insert (f x) ((out (f x)).image Prod.snd ∪ (inc (f x)).image Prod.fst)
    have hdeg : (out (f x)).card + (inc (f x)).card ≤ 2*d := by
      apply le_of_not_gt
      intro h
      exact (mem_sdiff.mp (g x).property).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hB : B.card ≤ 2*d+1 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ ((card_union_le _ _).trans
        ((Nat.add_le_add card_image_le card_image_le).trans hdeg)))
    let R := s.filter (fun y => f y ∈ B)
    have hR : R.card ≤ 2*d+1 :=
      (card_le_card_of_injOn f (t := B) (fun _ hy => (mem_filter.mp hy).2)
        f.injective.injOn).trans hB
    obtain ⟨t,ht,hc,hi⟩ := ih (s \ R) (by apply le_trans _ (le_card_sdiff R s); omega)
    have avoid (y) (hy : y ∈ t) : f y ∉ B :=
      fun h => (mem_sdiff.mp (ht hy)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (ht hy)).1,h⟩)
    have hxt : x ∉ t := fun h => avoid x h (mem_insert_self _ _)
    refine ⟨insert x t, insert_subset hx (ht.trans sdiff_subset),
      by rw [card_insert_of_notMem hxt, hc], ?_⟩
    intro u hu v hv huv
    rcases mem_insert.mp hu with rfl | hut
    · rcases mem_insert.mp hv with rfl | hv
      · exact (huv rfl).elim
      · intro e
        exact avoid v hv (mem_insert_of_mem (mem_union_left _
          (mem_image.mpr ⟨(_, _), mem_filter.mpr ⟨e,rfl⟩,rfl⟩)))
    · rcases mem_insert.mp hv with rfl | hv
      · intro e
        exact avoid u hut (mem_insert_of_mem (mem_union_right _
          (mem_image.mpr ⟨(_, _), mem_filter.mpr ⟨e,rfl⟩,rfl⟩)))
      · exact hi u hut v hv huv
