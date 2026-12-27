import OMAReductions.R_Erdos600_erdos_600_parts_i_R1_H2_R1

open scoped Classical

theorem OMA.solution : OMA.R_Erdos600_erdos_600_parts_i_R1_H2_R1.H2 := by
  intro n r _ F good x y ne miss count slack
  let H : SimpleGraph (Fin n) := {
    Adj := fun u v => F.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)
    symm := ⟨by
      rintro u v (h | ⟨a,b⟩ | ⟨a,b⟩)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨b,a⟩)
      · exact Or.inr (Or.inl ⟨b,a⟩)⟩
    loopless := ⟨by
      rintro u (h | ⟨a,b⟩ | ⟨a,b⟩)
      · exact h.ne rfl
      · exact ne (a.symm.trans b)
      · exact ne (b.symm.trans a)⟩ }
  let C := fun (G : SimpleGraph (Fin n)) (u v : Fin n) =>
    Finset.univ.filter fun w => G.Adj u w ∧ G.Adj v w
  have mem (G : SimpleGraph (Fin n)) (u v w : Fin n) :
      w ∈ C G u v ↔ G.Adj u w ∧ G.Adj v w := by simp [C]
  have comm (G : SimpleGraph (Fin n)) (u v : Fin n) : C G u v = C G v u := by
    ext w
    rw [mem, mem, and_comm]
  have sub (u v : Fin n) : C F u v ⊆ C H u v := by
    intro w hw
    obtain ⟨a,b⟩ := (mem _ _ _ _).mp hw
    exact (mem _ _ _ _).mpr ⟨Or.inl a, Or.inl b⟩
  have same (u : Fin n) (a : u ≠ x) (b : u ≠ y) (v : Fin n) :
      H.Adj u v ↔ F.Adj u v := by
    change (_ ∨ (_ ∧ _) ∨ (_ ∧ _)) ↔ _
    simp [a,b]
  have pair : C H x y = C F x y := by
    refine Finset.Subset.antisymm ?_ (sub _ _)
    intro w hw
    obtain ⟨a,b⟩ := (mem _ _ _ _).mp hw
    have e := same w a.ne.symm b.ne.symm
    exact (mem _ _ _ _).mpr ⟨((e x).mp a.symm).symm, ((e y).mp b.symm).symm⟩
  have stable (u v : Fin n) (a : u ≠ x) (b : u ≠ y)
      (h : F.Adj u v) (outside : u ∉ C F x y) : C H u v = C F u v := by
    refine Finset.Subset.antisymm ?_ (sub _ _)
    intro w hw
    obtain ⟨p,q⟩ := (mem _ _ _ _).mp hw
    have t := (same u a b w).mp p
    apply (mem _ _ _ _).mpr
    refine ⟨t, ?_⟩
    rcases q with q | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact q
    · exact (outside ((mem _ _ _ _).mpr ⟨h.symm,t.symm⟩)).elim
    · exact (outside ((mem _ _ _ _).mpr ⟨t.symm,h.symm⟩)).elim
  have incident (u v : Fin n) (hu : u = x ∨ u = y) (h : F.Adj u v) :
      (C H u v).card ≤ r := by
    have hvx : v ≠ x := by
      rintro rfl
      rcases hu with e | e
      · exact h.ne e
      · exact miss (e ▸ h.symm)
    have hvy : v ≠ y := by
      rintro rfl
      rcases hu with e | e
      · exact miss (e ▸ h)
      · exact h.ne e
    let z := if u = x then y else x
    have inc : C H u v ⊆ insert z (C F u v) := by
      intro w hw
      obtain ⟨p,q⟩ := (mem _ _ _ _).mp hw
      apply Finset.mem_insert.mpr
      rcases p with p | ⟨e,d⟩ | ⟨e,d⟩
      · exact Or.inr ((mem _ _ _ _).mpr ⟨p,(same v hvx hvy w).mp q⟩)
      · exact Or.inl (by simp [z,e,d])
      · exact Or.inl (by simp [z,e,d,ne.symm])
    exact (Finset.card_le_card inc).trans
      ((Finset.card_insert_le _ _).trans (slack u v hu h))
  letI : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
  refine ⟨H, ?_, ?_, insert x (insert y (C F x y)), ?_, ?_⟩
  · have lt : F < H := by
      refine lt_of_le_not_ge (fun _ _ h => Or.inl h) ?_
      intro h
      exact miss (h (show H.Adj x y from Or.inr (Or.inl ⟨rfl,rfl⟩)))
    exact Finset.card_lt_card (SimpleGraph.edgeFinset_strict_mono lt)
  · intro u v h
    change (C H u v).card ∈ Finset.Icc 1 r
    rcases h with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (good u v h)
      refine Finset.mem_Icc.mpr ⟨lo.trans (Finset.card_le_card (sub _ _)), ?_⟩
      by_cases a : u = x ∨ u = y
      · exact incident u v a h
      by_cases b : v = x ∨ v = y
      · rw [comm]
        exact incident v u b h.symm
      have eq : C H u v = C F u v := by
        ext w
        rw [mem, mem, same u (not_or.mp a).1 (not_or.mp a).2,
          same v (not_or.mp b).1 (not_or.mp b).2]
      rw [eq]
      exact hi
    · rw [pair]
      exact count
    · rw [comm, pair]
      exact count
  · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        (Finset.mem_Icc.mp count).2 1)) 1)
  · intro u hu v
    simp only [Finset.mem_insert, not_or] at hu
    have e := same u hu.1 hu.2.1 v
    exact ⟨e, fun h => congrArg Finset.card (stable u v hu.1 hu.2.1 (e.mp h) hu.2.2)⟩
