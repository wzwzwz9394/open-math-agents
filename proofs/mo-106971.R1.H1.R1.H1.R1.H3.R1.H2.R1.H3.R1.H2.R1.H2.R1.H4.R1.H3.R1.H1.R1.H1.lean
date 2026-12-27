import OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1

open private box pull degenerate degenerateChains
  from OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1
open private Grid Row Event degree rowStreams gridStreams gridStreams_length
  interleave_perm eventCell innerShuffle
  from OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1
open private outerEndpoints middleEndpoints endpoints
  from OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1

-- A nonempty word supplies an event at its own row and column.
private lemma rowHit (u : Row) (i j b : ℕ) (hb : b < u.length) (h : u[b] ≠ []) :
    ∃ a : ℤ, (i, j + b, a) ∈ (rowStreams i j u).flatten := by
  induction u generalizing j b with
  | nil => simp at hb
  | cons w u ih =>
    cases b with
    | zero =>
      change w ≠ [] at h
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil w h
      refine ⟨a, ?_⟩
      simp only [rowStreams, List.flatten_cons, List.mem_append, Nat.add_zero]
      exact Or.inl (List.mem_map.mpr ⟨a, ha, rfl⟩)
    | succ b =>
      obtain ⟨a, ha⟩ := ih (j + 1) b (by simpa using hb) h
      rw [show j + 1 + b = j + b.succ by omega] at ha
      exact ⟨a, by rw [rowStreams, List.flatten_cons]; exact List.mem_append_right _ ha⟩

private lemma gridHit (u : Grid) (i r s : ℕ) (hr : r < u.length)
    (hs : s < u[r].length) (h : u[r][s] ≠ []) :
    ∃ a : ℤ, (i + r, s, a) ∈ (gridStreams i u).flatten := by
  induction u generalizing i r with
  | nil => simp at hr
  | cons w u ih =>
    rw [gridStreams, List.flatten_append]
    cases r with
    | zero =>
      obtain ⟨a, ha⟩ := rowHit w i 0 s hs h
      rw [Nat.zero_add] at ha
      exact ⟨a, List.mem_append_left _ ha⟩
    | succ r =>
      obtain ⟨a, ha⟩ := ih (i + 1) r (by simpa using hr) hs h
      rw [show i + 1 + r = i + r.succ by omega] at ha
      exact ⟨a, List.mem_append_right _ ha⟩

-- The extra event contributes equally at both ends of a retained interval
-- in at least one coordinate. Its contribution to the box therefore cancels.
private lemma repeatedSlice {p q p' q' : ℕ} (events : List Event)
    (f : Fin (p' + 1) → Fin (p + 1)) (g : Fin (q' + 1) → Fin (q + 1))
    {r s : ℕ} {a : ℤ} (he : (r, s, a) ∈ events)
    (h : (∀ i, r < (f i).val ↔ r < (f 0).val) ∨ (∀ j, s < (g j).val ↔ s < (g 0).val)) :
    degenerate ⟨p', q', events.length, pull (eventCell p q events).2.2.2 f g id⟩ := by
  obtain ⟨l, u, rfl⟩ := List.mem_iff_append.mp he
  refine Or.inr (Or.inr ⟨⟨l.length, by simp⟩, ?_⟩)
  intro i j
  have ht : (l ++ (r, s, a) :: u).take (l.length + 1) = l ++ [(r, s, a)] := by
    simp [List.take_append]
  dsimp only [pull, box, eventCell, id, Fin.val_castSucc, Fin.val_succ]
  simp only [ht, List.take_left, List.filterMap_append, List.sum_append,
    List.filterMap_cons, List.filterMap_nil]
  rcases h with h | h
  · simp only [h i]
    ring
  · simp only [h j]
    ring

private lemma facesMem (p q : ℕ) (events : List Event)
    (rows : ∀ i < p, ∃ j a, (i, j, a) ∈ events)
    (cols : ∀ j < q, ∃ i a, (i, j, a) ∈ events) :
    outerEndpoints (eventCell p q events) + middleEndpoints (eventCell p q events) ∈
      degenerateChains (p + q + events.length - 1) := by
  apply Submodule.add_mem
  · cases p with
    | zero => exact Submodule.zero_mem _
    | succ p =>
      obtain ⟨j, a, ha⟩ := rows 0 (by omega)
      obtain ⟨k, b, hb⟩ := rows p (by omega)
      rw [eventCell, outerEndpoints]
      apply Submodule.add_mem
      · apply Finsupp.single_mem_supported
        refine ⟨show p + q + events.length = p.succ + q + events.length - 1 by omega, ?_⟩
        exact repeatedSlice events Fin.succ id ha (.inl (by simp))
      · apply Finsupp.single_mem_supported
        refine ⟨show p + q + events.length = p.succ + q + events.length - 1 by omega, ?_⟩
        exact repeatedSlice events Fin.castSucc id hb (.inl (by intro i; simp; omega))
  · cases q with
    | zero => exact Submodule.zero_mem _
    | succ q =>
      obtain ⟨i, a, ha⟩ := cols 0 (by omega)
      obtain ⟨k, b, hb⟩ := cols q (by omega)
      rw [eventCell, middleEndpoints]
      apply Submodule.add_mem
      · apply Finsupp.single_mem_supported
        refine ⟨show p + q + events.length = p + q.succ + events.length - 1 by omega, ?_⟩
        exact repeatedSlice events id Fin.succ ha (.inr (by simp))
      · apply Finsupp.single_mem_supported
        refine ⟨show p + q + events.length = p + q.succ + events.length - 1 by omega, ?_⟩
        exact repeatedSlice events id Fin.castSucc hb (.inr (by intro j; simp; omega))

theorem OMA.solution : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro u hu _
  change endpoints (innerShuffle (Finsupp.single u 1)) ∈ degenerateChains (degree u - 1)
  rw [innerShuffle, Finsupp.linearCombination_single, one_smul, map_list_sum]
  apply (degenerateChains (degree u - 1)).list_sum_mem
  intro _ hx
  obtain ⟨x, hterm, rfl⟩ := List.mem_map.mp hx
  obtain ⟨⟨events, c⟩, hm, rfl⟩ := List.mem_map.mp hterm
  have hp : events.Perm (gridStreams 0 u).flatten := interleave_perm _ (events, c) hm
  have hl := hp.length_eq
  rw [gridStreams_length] at hl
  rw [endpoints, Finsupp.linearCombination_single]
  apply Submodule.smul_mem
  rw [degree, ← hl]
  apply facesMem
  · intro r hr
    obtain ⟨w, hw, hne⟩ := (hu.1 _ (List.getElem_mem hr)).2.1
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hw
    obtain ⟨a, ha⟩ := gridHit u 0 r s hr hs hne
    rw [Nat.zero_add] at ha
    exact ⟨s, a, hp.mem_iff.mpr ha⟩
  · intro s hs
    obtain ⟨v, hv, hne⟩ := hu.2 s hs
    have hvlen := (hu.1 v hv).1
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hv
    have hb : s < u[r].length := hvlen.symm ▸ hs
    rw [getElem!_pos u[r] s hb] at hne
    obtain ⟨a, ha⟩ := gridHit u 0 r s hr hb hne
    rw [Nat.zero_add] at ha
    exact ⟨r, a, hp.mem_iff.mpr ha⟩
