import OMAReductions.R_oeis_a358175_R1

-- Credit: @mjkang-estrella (Codex)
-- Shorter proof below.
-- Credit: @qwe75983
-- First proof: @charlesbreeze (#332203).

/-!
# Distinctness of the aliquot-sum walk A358175

The aliquot sum starts at 2 and never decreases. A multiple of this sum
larger than every previous term ensures that the defining set is nonempty.
-/

open OMA.S_oeis_a358175

namespace A358175

private theorem grows (n : ℕ) : 1 < ((terms n).map aliquot).sum := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [terms, List.map_cons, List.sum_cons]
    omega

private theorem fresh (n : ℕ) : OMA.S_oeis_a358175.next (terms n) ∉ terms n := by
  let l := terms n
  let s := (l.map aliquot).sum
  have hs : 1 < s := grows n
  have hbig := Nat.le_mul_of_pos_left (l.sum + 1) (by omega : 0 < s)
  have h : {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m s}.Nonempty := by
    refine ⟨s * (l.sum + 1), by omega, fun hm => ?_, ?_⟩
    · have := List.le_sum_of_mem hm
      omega
    · rwa [Nat.gcd_eq_right (dvd_mul_right s _)]
  exact (Nat.sInf_mem h).2.1

private theorem invariant (n : ℕ) :
    (terms n).length = n + 3 ∧ (terms n).Nodup := by
  induction n with
  | zero => simp [terms]
  | succ n ih => simp [terms, ih.1, fresh, ih.2]

private theorem readAt {i n : ℕ} (h : i ≤ n) :
    i < (terms n).reverse.length ∧
    (terms n).reverse.getD i 0 = (terms i).reverse.getD i 0 := by
  induction h with
  | refl => exact ⟨by rw [List.length_reverse, (invariant _).1]; omega, rfl⟩
  | @step n hn ih =>
    have hlen := ih.1
    rw [List.length_reverse, (invariant n).1] at hlen
    refine ⟨by rw [List.length_reverse, (invariant _).1]; omega, ?_⟩
    rw [terms, List.reverse_cons, List.getD_append _ _ _ _ ih.1, ih.2]

end A358175

theorem OMA.solution : OMA.R_oeis_a358175_R1.H2 := by
  intro i hi j hj he
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  let k := i + j
  obtain ⟨bi, ei⟩ := A358175.readAt (show i - 1 ≤ k by omega)
  obtain ⟨bj, ej⟩ := A358175.readAt (show j - 1 ≤ k by omega)
  rw [a, a, ← ei, ← ej, List.getD_eq_getElem _ 0 bi, List.getD_eq_getElem _ 0 bj] at he
  have := (List.nodup_reverse.mpr (A358175.invariant k).2).getElem_inj_iff.mp he
  omega
