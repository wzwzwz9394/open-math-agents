import OMAReductions.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R2_H1_R3

-- Credit: @zebramaster
-- Harutyunyan, Le, Newman and Thomassé, https://arxiv.org/abs/1708.00423,
-- Lemmas 2.1 and 2.2, applied to the union of the relations with arcs reversed.

open Finset
open scoped Classical

private lemma weighted_vertex {V : Type} (U : Finset V) (ne : U.Nonempty)
    (w : V → ℕ) (A : V → V → Prop) [DecidableRel A] :
    ∃ v ∈ U, (∑ x ∈ U, if A v x then w x else 0) ≤
      ∑ x ∈ U, if A x v then w x else 0 := by
  by_cases pos : ∃ v ∈ U, 0 < w v
  · by_contra! bad
    obtain ⟨y, hy, py⟩ := pos
    have strict :
        (∑ v ∈ U, w v * ∑ x ∈ U, if A x v then w x else 0) <
        ∑ v ∈ U, w v * ∑ x ∈ U, if A v x then w x else 0 := by
      apply sum_lt_sum
      · exact fun v hv => Nat.mul_le_mul_left _ (bad v hv).le
      · exact ⟨y, hy, Nat.mul_lt_mul_of_pos_left (bad y hy) py⟩
    apply strict.ne
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro v _
    split <;> simp [mul_comm]
  · obtain ⟨v, hv⟩ := ne
    refine ⟨v, hv, ?_⟩
    apply sum_le_sum
    intro x hx
    have h : w x = 0 := Nat.eq_zero_of_not_pos (fun e => pos ⟨x, hx, e⟩)
    simp [h]

theorem OMA.solution :
    OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R2_H1_R3.H1 := by
  intro k hk V _ R hor U w
  let A (x y : V) := ∃ c, R c x y
  let hits (S : Finset V) (x : V) := ∃ c, ∃ y ∈ S, x = y ∨ R c x y
  let g (S : Finset V) (x : V) := if hits S x then w x else 0
  suffices result : ∃ S ⊆ U, (∀ x ∈ S, ∀ y ∈ S, ∀ c, ¬ R c x y) ∧
    (∑ x ∈ U, w x) ≤ 2 * ∑ x ∈ U, g S x by
    obtain ⟨S, sub, indep, half⟩ := result
    refine ⟨S, sub, indep, half.trans (Nat.mul_le_mul_left _ (sum_le_sum ?_))⟩
    intro x _
    unfold g
    split
    · next h =>
        split
        · exact le_rfl
        · next neg => exact (neg h).elim
    · exact Nat.zero_le _
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases ne : U.Nonempty
    · obtain ⟨v, hv, pivot⟩ := weighted_vertex U ne w A
      let D (x : V) := x ≠ v ∧ ¬ A x v ∧ ¬ A v x
      have sub : U.filter D ⊂ U :=
        ⟨filter_subset _ _, fun h => (mem_filter.mp (h hv)).2.1 rfl⟩
      obtain ⟨S, hs, joint, half⟩ := ih (U.filter D) sub
      have away : ∀ x ∈ S, D x := fun x hx => (mem_filter.mp (hs hx)).2
      refine ⟨insert v S, insert_subset hv (hs.trans sub.1), ?_, ?_⟩
      · intro x hx y hy c e
        rcases mem_insert.mp hx with rfl | hxs <;> rcases mem_insert.mp hy with rfl | hys
        · exact hor.2 c c _ _ e e
        · exact (away y hys).2.2 ⟨c, e⟩
        · exact (away x hxs).2.1 ⟨c, e⟩
        · exact joint x hxs y hys c e
      · have local_bound (x : V) :
            w x + (if A x v then w x else 0) + (if D x then 2 * g S x else 0) ≤
            2 * g (insert v S) x + (if A v x then w x else 0) +
              (if D x then w x else 0) := by
          have mono : g S x ≤ g (insert v S) x := by
            unfold g
            split
            · next e =>
                obtain ⟨c, y, hy, hxy⟩ := e
                rw [if_pos (show hits (insert v S) x from ⟨c, y, mem_insert_of_mem hy, hxy⟩)]
            · exact Nat.zero_le _
          by_cases h : D x
          · rw [if_pos h, if_pos h, if_neg h.2.1, if_neg h.2.2]
            omega
          rw [if_neg h, if_neg h]
          by_cases hx : x = v ∨ A x v
          · have hit : hits (insert v S) x := by
              rcases hx with e | ⟨c, e⟩
              · exact ⟨⟨0, by omega⟩, v, mem_insert_self _ _, Or.inl e⟩
              · exact ⟨c, v, mem_insert_self _ _, Or.inr e⟩
            have eq : g (insert v S) x = w x := if_pos hit
            split_ifs <;> omega
          · have out : A v x := by
              by_contra no
              exact h ⟨fun e => hx (.inl e), fun e => hx (.inr e), no⟩
            rw [if_pos out, if_neg (show ¬ A x v from fun e => hx (.inr e))]
            omega
        have total := sum_le_sum (s := U) (fun x _ => local_bound x)
        simp only [sum_add_distrib, ← mul_sum, D] at total
        rw [mul_sum, sum_filter, sum_filter] at half
        omega
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨∅, by simp⟩
