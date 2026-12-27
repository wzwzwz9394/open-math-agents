import OMAStatements.S_ls_simulates_cp

namespace OMA.S_ls_simulates_cp

lemma sound {n : ℕ} (Φ : List (LinIneq n)) :
    (∃ x, IsZeroOne x ∧ ∀ L ∈ Φ, 0 ≤ L.eval x) → (∀ π, ¬CPRefutation Φ π) ∧ ∀ ρ, ¬LSRefutation Φ ρ := by
  rintro ⟨x, hx, hΦ⟩
  have h1 : ∀ π, CPValid Φ π → ∀ L ∈ π, 0 ≤ L.eval x := by
    intro π
    induction π with
    | nil => simp
    | cons L rest ih =>
      rintro ⟨hr, hl⟩
      refine List.forall_mem_cons.2 ⟨?_, ih hr⟩
      rcases hl with h | ⟨k, h⟩ | ⟨c₁, c₂, L₁, h1, L₂, h2, rfl⟩ | ⟨d, hd, L', h, ha, hb⟩
      · exact hΦ L h
      · rcases h with rfl | rfl <;> rcases hx k with h | h <;> simp [LinIneq.eval, varNonneg, varLeOne, h]
      · have := ih hr _ h1
        have := ih hr _ h2
        simp only [LinIneq.eval, addLin, smulLin, add_mul, Finset.sum_add_distrib, mul_assoc,
          ← Finset.mul_sum] at *
        nlinarith
      · have h := ih hr _ h
        simp only [LinIneq.eval, ha, mul_assoc, ← Finset.mul_sum] at h ⊢
        rw [hb, ← Int.div_def]
        linarith [Int.le_ediv_of_mul_le (Int.natCast_pos.2 hd)
          (by linarith : (-∑ i, L.a i * x i) * d ≤ L'.b)]
  have h2 : ∀ ρ, LSValid Φ ρ → ∀ Q ∈ ρ, 0 ≤ Q.eval x := by
    intro ρ
    induction ρ with
    | nil => simp
    | cons Q rest ih =>
      rintro ⟨hr, hl⟩
      refine List.forall_mem_cons.2 ⟨?_, ih hr⟩
      rcases hl with ⟨L, h, rfl⟩ | ⟨k, h⟩ | ⟨c₁, c₂, Q₁, h1, Q₂, h2, rfl⟩ | ⟨k, L, h, h'⟩
      · simpa [QuadPoly.eval, LinIneq.eval, ofLin] using hΦ L h
      · rcases h with rfl | rfl | rfl | rfl <;> rcases hx k with h | h <;>
          simp [QuadPoly.eval, ofLin, varNonneg, varLeOne, boolSqPos, boolSqNeg, ite_and, h]
      · have := ih hr _ h1
        have := ih hr _ h2
        simp only [QuadPoly.eval, addQuad, smulQuad, add_mul, Finset.sum_add_distrib, mul_assoc,
          ← Finset.mul_sum] at *
        nlinarith
      · have := ih hr _ h
        rcases h' with rfl | rfl <;> rcases hx k with h | h <;>
          simp [QuadPoly.eval, ofLin, mulVar, mulOneSubVar, sub_mul, h] at this ⊢ <;> linarith
  exact ⟨fun π ⟨hv, hm⟩ => by simpa [LinIneq.eval, negOneLin] using h1 π hv _ hm,
    fun ρ ⟨hv, hm⟩ => by simpa [QuadPoly.eval, negOneQuad, ofLin, negOneLin] using h2 ρ hv _ hm⟩

lemma sim {n : ℕ} (Φ π : List (LinIneq n)) (hπ : CPUnitSplitValid Φ π) :
    (∃ π', π ⊆ π' ∧ CPValid Φ π' ∧ π'.length ≤ 2 * π.length) ∧
      ∃ ρ, π.map ofLin ⊆ ρ ∧ LSValid Φ ρ ∧ ρ.length ≤ 5 * π.length := by
  induction π with
  | nil => exact ⟨⟨[], by simp [CPValid]⟩, [], by simp [LSValid]⟩
  | cons L rest ih =>
    obtain ⟨⟨π', hs, hv, hl⟩, ρ, hs', hv', hl'⟩ := ih hπ.1
    have e := List.cons_subset_cons L hs
    have e' := List.cons_subset_cons (ofLin L) hs'
    rcases hπ.2 with h | ⟨k, h⟩ | ⟨c₁, c₂, L₁, h1, L₂, h2, rfl⟩ | ⟨k, h1, h2⟩
    · exact ⟨⟨_, e, ⟨hv, .inl h⟩, by simp; omega⟩, _, e', ⟨hv', .inl ⟨L, h, rfl⟩⟩, by simp; omega⟩
    · exact ⟨⟨_, e, ⟨hv, .inr (.inl ⟨k, h⟩)⟩, by simp; omega⟩, _, e',
        ⟨hv', .inr (.inl ⟨k, by rcases h with rfl | rfl <;> simp⟩)⟩, by simp; omega⟩
    · exact ⟨⟨_, e, ⟨hv, .inr (.inr (.inl ⟨c₁, c₂, L₁, hs h1, L₂, hs h2, rfl⟩))⟩, by simp; omega⟩,
        _, e', ⟨hv', .inr (.inr (.inl ⟨c₁, c₂, _, hs' (List.mem_map_of_mem h1), _,
          hs' (List.mem_map_of_mem h2), by simp [ofLin, addLin, smulLin, addQuad, smulQuad]⟩))⟩,
        by simp; omega⟩
    · refine ⟨⟨_, List.cons_subset_cons _ (List.subset_cons_of_subset _ hs),
        ⟨⟨hv, .inr (.inr (.inl ⟨1, 1, _, hs h1, _, hs h2, rfl⟩))⟩,
          .inr (.inr (.inr ⟨2, two_pos, _, List.mem_cons_self, fun i => ?_, ?_⟩))⟩, by simp; omega⟩,
        _ :: _ :: _ :: _ :: _ :: ρ, List.cons_subset_cons _ fun _ h => by simp [hs' h],
        ⟨⟨⟨⟨⟨hv', .inr (.inr (.inr ⟨k, _, hs' (List.mem_map_of_mem h1), .inr rfl⟩))⟩,
          .inr (.inr (.inr ⟨k, _, List.mem_cons_of_mem _ (hs' (List.mem_map_of_mem h2)), .inl rfl⟩))⟩,
          .inr (.inr (.inl ⟨1, 1, _, List.mem_cons_of_mem _ List.mem_cons_self, _, List.mem_cons_self,
            rfl⟩))⟩,
          .inr (.inl ⟨k, .inr (.inr (.inl rfl))⟩)⟩,
          .inr (.inr (.inl ⟨1, 2, _, List.mem_cons_of_mem _ List.mem_cons_self, _, List.mem_cons_self,
            ?_⟩))⟩,
        by simp; omega⟩
      · simp only [addLin, smulLin, varNonneg, varLeOne]
        split_ifs <;> ring
      · simp only [addLin, smulLin, varNonneg, varLeOne, ← Int.div_def]
        omega
      · simp only [ofLin, addQuad, smulQuad, mulOneSubVar, mulVar, addLin, varNonneg, varLeOne,
          boolSqPos, ite_and, QuadPoly.mk.injEq, funext_iff]
        refine ⟨fun i j => ?_, fun i => ?_, by ring⟩ <;> split_ifs <;> ring

end OMA.S_ls_simulates_cp

theorem OMA.solution : type_of% @OMA.S_ls_simulates_cp.main := by
  refine ⟨OMA.S_ls_simulates_cp.sound, fun Φ π ⟨hv, hm⟩ => ?_⟩
  obtain ⟨⟨π', h1, h2, h3⟩, ρ, h4, h5, h6⟩ := OMA.S_ls_simulates_cp.sim Φ π hv
  exact ⟨⟨π', ⟨h2, h1 hm⟩, h3⟩, ρ, ⟨h5, h4 (List.mem_map_of_mem hm)⟩, h6⟩
