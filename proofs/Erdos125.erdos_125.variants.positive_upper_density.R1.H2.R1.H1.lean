import OMAReductions.R_Erdos125_erdos_125_variants_positive_upper_density_R1_H2_R1

open scoped Classical

theorem OMA.solution : OMA.R_Erdos125_erdos_125_variants_positive_upper_density_R1_H2_R1.H1 := by
  intro b k N hb hN
  have blocks (m : ℕ) : ∃ A : Finset ℕ, A.card = 2 ^ m ∧
      ∀ n ∈ A, n < b ^ m ∧ ∃ s : Finset ℕ, s ⊆ Finset.range m ∧ n = ∑ i ∈ s, b ^ i := by
    induction m with
    | zero =>
      refine ⟨{0}, by simp, ?_⟩
      intro n hn
      obtain rfl := Finset.mem_singleton.mp hn
      exact ⟨by simp, ∅, by simp, by simp⟩
    | succ m ih =>
      obtain ⟨A, hcard, hA⟩ := ih
      let B := A.image (fun n => b ^ m + n)
      have disj : Disjoint A B := by
        apply Finset.disjoint_left.mpr
        intro n hn hn'
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hn'
        have := (hA _ hn).1
        omega
      have bound : b ^ m * 2 ≤ b ^ (m + 1) := by
        rw [pow_succ]
        exact Nat.mul_le_mul_left _ hb
      refine ⟨A ∪ B, ?_, ?_⟩
      · have hB : B.card = A.card :=
          Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
        rw [Finset.card_union_of_disjoint disj, hB, hcard, pow_succ, mul_two]
      intro n hn
      rcases Finset.mem_union.mp hn with ha | ha
      · obtain ⟨hlt, s, hs, he⟩ := hA n ha
        exact ⟨by omega, s, hs.trans (Finset.range_mono (Nat.le_succ m)), he⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨hlt, s, hs, he⟩ := hA x hx
        have hm : m ∉ s := fun h => (Nat.lt_irrefl m) (Finset.mem_range.mp (hs h))
        refine ⟨by omega, insert m s, ?_, by rw [Finset.sum_insert hm, ← he]⟩
        rw [Finset.range_add_one]
        exact Finset.insert_subset_insert m hs
  obtain ⟨A, hcard, hA⟩ := blocks k
  rw [← hcard]
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hlt, s, _, he⟩ := hA n hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlt.trans_le hN), s, he⟩
