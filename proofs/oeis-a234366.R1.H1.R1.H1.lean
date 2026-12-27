import OMAReductions.R_oeis_a234366_R1_H1_R1

/-! The first prime index already contributes one to the weighted sum. -/

-- Step oeis-a234366.R1.H1.R1.H1
-- Credit: @qwe75983 with OpenAI Codex

open OMA.S_oeis_a234366 ArithmeticFunction
open scoped ArithmeticFunction

private lemma q_two : q 2 = 1 := by
  let p : Nat.Partition 2 := ⟨{2}, by simp, by simp⟩
  apply Finset.card_eq_one.mpr
  refine ⟨p, Finset.ext fun v => ?_⟩
  simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · intro h
    apply Nat.Partition.ext
    change v.parts = {2}
    have s := v.parts_sum
    have pos : ∀ x ∈ v.parts, 0 < x := fun _ hx => v.parts_pos hx
    generalize v.parts = m at *
    obtain ⟨a, ha'⟩ := Multiset.exists_mem_of_ne_zero (show m ≠ 0 by
      intro hz; simp [hz] at s)
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha'
    have ha := pos a (by simp)
    by_cases ht : t = 0
    · subst t
      simp at s
      simp [s]
    obtain ⟨b, hb'⟩ := Multiset.exists_mem_of_ne_zero ht
    obtain ⟨t', rfl⟩ := Multiset.exists_cons_of_mem hb'
    have hb := pos b (by simp)
    have hn : a ≠ b := fun e => (Multiset.nodup_cons.mp h).1 (by simp [e])
    simp only [Multiset.sum_cons] at s
    omega
  · rintro rfl
    exact Multiset.nodup_singleton _

theorem OMA.solution : OMA.R_oeis_a234366_R1_H1_R1.H1 := by
  intro B hB
  refine ⟨3, hB.trans_lt ?_⟩
  have h : (Finset.range 3).filter Nat.Prime = {2} := by decide
  rw [h, Finset.sum_singleton, q_two, show 1 + 1 = (2 : ℕ) by rfl,
    vonMangoldt_apply_prime Nat.prime_two]
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
