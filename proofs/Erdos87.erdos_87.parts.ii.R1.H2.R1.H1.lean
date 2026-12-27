import OMAReductions.R_Erdos87_erdos_87_parts_ii_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos87_erdos_87_parts_ii_R1_H2_R1.H1 := by
  classical
  let Has {n : ℕ} (C : SimpleGraph (Fin n)) (s : Finset (Fin n)) (a : ℕ) :=
    ∃ t : Finset (Fin n), t ⊆ s ∧ t.card = a ∧
      ∀ u ∈ t, ∀ v ∈ t, u ≠ v → C.Adj u v
  have empty {n : ℕ} (C : SimpleGraph (Fin n)) (s : Finset (Fin n)) : Has C s 0 :=
    ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  have enlarge {n a : ℕ} {C : SimpleGraph (Fin n)} {s r : Finset (Fin n)}
      (sub : r ⊆ s) (h : Has C r a) : Has C s a := by
    obtain ⟨t, ht, hc, he⟩ := h
    exact ⟨t, ht.trans sub, hc, he⟩
  have extend {n a : ℕ} {C : SimpleGraph (Fin n)} {s r : Finset (Fin n)}
      {x : Fin n} (hx : x ∈ s) (sub : r ⊆ s) (adj : ∀ y ∈ r, C.Adj x y)
      (h : Has C r a) : Has C s (a + 1) := by
    obtain ⟨t, ht, hc, he⟩ := h
    have out : x ∉ t := fun h => (adj x (ht h)).ne rfl
    refine ⟨insert x t, Finset.insert_subset hx (ht.trans sub), by
      rw [Finset.card_insert_of_notMem out, hc], ?_⟩
    intro u hu v hv ne
    rcases Finset.mem_insert.mp hu with rfl | hut <;>
      rcases Finset.mem_insert.mp hv with rfl | hvt
    · exact (ne rfl).elim
    · exact adj _ (ht hvt)
    · exact (adj _ (ht hut)).symm
    · exact he _ hut _ hvt ne
  have ramsey (a b : ℕ) : ∃ N : ℕ, ∀ n (C : SimpleGraph (Fin n))
      (s : Finset (Fin n)), N ≤ s.card → Has C s a ∨ Has Cᶜ s b := by
    induction a generalizing b with
    | zero => exact ⟨0, fun _ C s _ => Or.inl (empty C s)⟩
    | succ a ih =>
      induction b with
      | zero => exact ⟨0, fun _ C s _ => Or.inr (empty Cᶜ s)⟩
      | succ b jh =>
        obtain ⟨A, ha⟩ := ih (b + 1)
        obtain ⟨B, hb⟩ := jh
        refine ⟨A + B + 1, ?_⟩
        intro n C s hs
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
        let r := s.erase x
        have hr : r.card = s.card - 1 := Finset.card_erase_of_mem hx
        have sub : r ⊆ s := Finset.erase_subset _ _
        by_cases big : A ≤ (r.filter (C.Adj x)).card
        · have inc := (Finset.filter_subset (C.Adj x) r).trans sub
          rcases ha n C _ big with h | h
          · exact Or.inl (extend hx inc (fun _ hy => (Finset.mem_filter.mp hy).2) h)
          · exact Or.inr (enlarge inc h)
        · have sum := Finset.card_filter_add_card_filter_not (s := r) (C.Adj x)
          have small : B ≤ (r.filter fun y => ¬ C.Adj x y).card := by omega
          have inc := (Finset.filter_subset (fun y => ¬ C.Adj x y) r).trans sub
          rcases hb n C _ small with h | h
          · exact Or.inl (enlarge inc h)
          · refine Or.inr (extend hx inc ?_ h)
            intro y hy
            obtain ⟨hy, hn⟩ := Finset.mem_filter.mp hy
            exact ⟨(Finset.mem_erase.mp hy).1.symm, hn⟩
  intro k hk
  let P (n : ℕ) := ∀ C : SimpleGraph (Fin n),
    Has C Finset.univ k ∨ Has Cᶜ Finset.univ k
  obtain ⟨N, hN⟩ := ramsey k k
  have ex : ∃ n, P n := ⟨N, fun C => hN N C _ (by simp)⟩
  have lower {n : ℕ} {C : SimpleGraph (Fin n)} (h : Has C Finset.univ k) : k ≤ n := by
    obtain ⟨t, ht, hc, _⟩ := h
    simpa [hc] using Finset.card_le_card ht
  have pos : 0 < Nat.find ex := by
    rcases Nat.find_spec ex ⊥ with h | h <;> exact lt_of_lt_of_le (by omega) (lower h)
  let q := Nat.find ex - 1
  have bad : ¬ P q := Nat.find_min ex (by unfold q; omega)
  unfold P at bad
  push Not at bad
  obtain ⟨C, hC, hD⟩ := bad
  have copy (G : SimpleGraph (Fin q)) (f : Fin k → Fin q) (hf : Function.Injective f)
      (he : ∀ u v, (⊤ : SimpleGraph (Fin k)).Adj u v → G.Adj (f u) (f v)) :
      Has G Finset.univ k := by
    refine ⟨Finset.univ.image f, Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin], ?_⟩
    intro u hu v hv ne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact he i j (show i ≠ j from fun e => ne (congrArg f e))
  refine ⟨q, ⟨C, ?_, ?_⟩, ?_⟩
  · rintro ⟨f, hf, he⟩
    exact hC (copy C f hf he)
  · rintro ⟨f, hf, he⟩
    exact hD (copy Cᶜ f hf he)
  · have force : P (q + 1) := by
      rw [show q + 1 = Nat.find ex by unfold q; omega]
      exact Nat.find_spec ex
    intro G
    rcases force G with ⟨t, _, hc, he⟩ | ⟨t, _, hc, he⟩
    · exact Or.inl ⟨t, hc, he⟩
    · exact Or.inr ⟨t, hc, fun u hu v hv ne => (he u hu v hv ne).2⟩
