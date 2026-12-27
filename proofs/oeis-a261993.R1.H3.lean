import OMAReductions.R_oeis_a261993_R1

open Finset

theorem OMA.solution : OMA.R_oeis_a261993_R1.H3 := by
  intro n hn
  let s := Icc 2 n
  let u := (s ×ˢ s).filter fun p => p.1 ≤ p.2
  let l := (s ×ˢ s).filter fun p => p.2 ≤ p.1
  have swap : u.card = l.card := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      simpa [u, l, and_comm] using hp
    · intro p hp
      simpa [u, l, and_comm] using hp
    · intro p _; exact Prod.swap_swap p
    · intro p _; exact Prod.swap_swap p
  have whole : u ∪ l = s ×ˢ s := by
    ext ⟨i,j⟩
    simp only [u, l, mem_union, mem_filter]
    grind
  have common : u ∩ l = s.diag := by
    ext ⟨i,j⟩
    simp only [u, l, mem_inter, mem_filter, mem_product, mem_diag]
    grind
  have total := card_union_add_card_inter u l
  rw [whole, common, card_product, diag_card, ← swap] at total
  have sc : s.card = n - 1 := by simp [s, Nat.card_Icc]
  rw [sc] at total
  have tri : n * (n - 1) = u.card + u.card := by
    rw [← total, ← Nat.succ_mul, show (n - 1).succ = n by omega]
  let d : Finset (ℕ × ℕ) := {(5,5), (18,18), (6,18)}
  have sub : d ⊆ u := by
    simp [d, u, s]
    grind
  have dc : d.card = 3 := by decide
  have fresh : (1,1) ∉ u \ d := by simp [u, s]
  have reps : ((Icc 1 n ×ˢ Icc 1 n).filter (fun p =>
      p = (1,1) ∨ (2 ≤ p.1 ∧ p.1 ≤ p.2 ∧
        p ≠ (5,5) ∧ p ≠ (18,18) ∧ p ≠ (6,18)))) =
      insert (1,1) (u \ d) := by
    ext ⟨i,j⟩
    simp only [u, s, d, mem_filter, mem_product, mem_Icc, mem_insert,
      mem_singleton, mem_sdiff, Prod.mk.injEq]
    grind
  rw [reps, card_insert_of_notMem fresh, card_sdiff_of_subset sub, dc, tri]
  have := card_le_card sub
  omega
