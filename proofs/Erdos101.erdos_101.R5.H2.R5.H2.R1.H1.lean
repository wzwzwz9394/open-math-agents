import OMAReductions.R_Erdos101_erdos_101_R5_H2_R5_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R5.H2.R5.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R5.H2.R5.H2.R1
-- Credit: @futurum-dev

/-! Greedy selection by strong induction on |I|: pick i in I; the indices equal to i or whose set meets
B i number at most a b (each of the at most a points of B i lies in at most b sets); remove them,
recurse, and add i to the family found. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R1.H1 := by
  classical
  intro α β I B a b ha hb hBa hdeg
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact ⟨∅, by simp, by simp, by simp⟩
    let N := I.filter (fun j => j = i ∨ ¬ Disjoint (B j) (B i))
    have hNI : N ⊆ I := Finset.filter_subset _ _
    have hiN : i ∈ N := Finset.mem_filter.mpr ⟨hi, Or.inl rfl⟩
    have hNcard : N.card ≤ a * b := by
      rcases (B i).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
      · have hsub : N ⊆ {i} := by
          intro j hj
          simpa [he] using (Finset.mem_filter.mp hj).2
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton]; exact Nat.mul_pos ha hb)
      · have hsub : N ⊆ (B i).biUnion (fun x => I.filter (fun j => x ∈ B j)) := by
          intro j hj
          obtain ⟨hjI, h⟩ := Finset.mem_filter.mp hj
          rw [Finset.mem_biUnion]
          rcases h with h | h
          · exact ⟨x0, hx0, Finset.mem_filter.mpr ⟨hjI, h ▸ hx0⟩⟩
          · obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp h
            exact ⟨x, hx2, Finset.mem_filter.mpr ⟨hjI, hx1⟩⟩
        calc
          N.card ≤ _ := Finset.card_le_card hsub
          _ ≤ ∑ x ∈ B i, (I.filter (fun j => x ∈ B j)).card := Finset.card_biUnion_le
          _ ≤ ∑ _x ∈ B i, b := Finset.sum_le_sum (fun x _ =>
            hdeg x _ (Finset.filter_subset _ _) (fun j hj => (Finset.mem_filter.mp hj).2))
          _ = (B i).card * b := by simp
          _ ≤ a * b := Nat.mul_le_mul_right _ (hBa i hi)
    obtain ⟨S, hS, hcard, hdisj⟩ := ih (I \ N) (Finset.sdiff_ssubset hNI ⟨i, hiN⟩)
      (fun j hj => hBa j (Finset.mem_sdiff.mp hj).1)
      (fun x J hJ => hdeg x J (hJ.trans Finset.sdiff_subset))
    have hiS : i ∉ S := fun h => (Finset.mem_sdiff.mp (hS h)).2 hiN
    refine ⟨insert i S, Finset.insert_subset hi (hS.trans Finset.sdiff_subset), ?_, ?_⟩
    · have hsplit := Finset.card_sdiff_add_card_eq_card hNI
      rw [Finset.card_insert_of_notMem hiS, Nat.mul_succ]
      omega
    · rw [Finset.coe_insert]
      refine Set.PairwiseDisjoint.insert hdisj (fun s hs _ => ?_)
      obtain ⟨hsI, hsN⟩ := Finset.mem_sdiff.mp (hS hs)
      by_contra h
      exact hsN (Finset.mem_filter.mpr ⟨hsI, Or.inr (fun hd => h hd.symm)⟩)
