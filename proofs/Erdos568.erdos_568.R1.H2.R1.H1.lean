import OMAReductions.R_Erdos568_erdos_568_R1_H2_R1

open scoped Classical

theorem OMA.solution : OMA.R_Erdos568_erdos_568_R1_H2_R1.H1 := by
  intro k
  refine ⟨3 ^ k, by exact Nat.one_le_pow k 3 (by decide), ?_⟩
  intro N t hN C hfree
  suffices aux : ∀ (j : ℕ) (S : Finset (Fin N)), 3 ^ j * t ≤ S.card →
      (¬ ∃ f : Fin j → Fin N, (∀ i, f i ∈ S) ∧
        ∀ u v, u ≠ v → C.Adj (f u) (f v)) →
      ∃ P : Finset (Fin N), t ≤ P.card ∧
        ∀ A : Finset (Fin N), A ⊆ P → A.card ≤ 2 →
          t ≤ (P.filter fun x => ∀ y ∈ A, ¬ C.Adj x y).card by
    apply aux k Finset.univ (by simpa using hN)
    rintro ⟨f, _, hf⟩
    exact hfree ⟨f, fun i j e => Classical.byContradiction fun h => (hf i j h).ne e, hf⟩
  intro j
  induction j with
  | zero =>
    intro S _ h
    exact False.elim (h ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩)
  | succ j ih =>
    intro S hS h
    let R := fun y => S.filter (fun x => C.Adj x y)
    by_cases high : ∃ y ∈ S, 3 ^ j * t ≤ (R y).card
    · obtain ⟨y, hy, hd⟩ := high
      apply ih (R y) hd
      rintro ⟨f, hm, ha⟩
      apply h
      refine ⟨Fin.cons y f, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simpa using hy
        | succ i => simpa using (Finset.mem_filter.mp (hm i)).1
      · intro u v huv
        cases u using Fin.cases <;> cases v using Fin.cases
        · exact (huv rfl).elim
        · rename_i i
          simpa using (Finset.mem_filter.mp (hm i)).2.symm
        · rename_i i
          simpa using (Finset.mem_filter.mp (hm i)).2
        · rename_i i l
          simpa using ha i l (fun e => huv (congrArg Fin.succ e))
    rw [pow_succ', Nat.mul_assoc] at hS
    have ht : t ≤ 3 ^ j * t := Nat.le_mul_of_pos_left _ (by positivity)
    refine ⟨S, by omega, ?_⟩
    intro A hA ha
    have hb := (Finset.card_biUnion_le_card_mul A R (3 ^ j * t)
      (fun y hy => le_of_not_ge (fun e => high ⟨y, hA hy, e⟩))).trans
        (Nat.mul_le_mul_right _ ha)
    refine le_trans ?_ (Finset.card_le_card (s := S \ A.biUnion R) ?_)
    · exact le_trans (by omega) (Finset.le_card_sdiff _ _)
    intro x hx
    obtain ⟨hxS, hxR⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_filter.mpr ⟨hxS, fun y hy he =>
      hxR (Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨hxS, he⟩⟩)⟩
