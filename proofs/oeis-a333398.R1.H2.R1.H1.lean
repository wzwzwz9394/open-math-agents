import OMAReductions.R_oeis_a333398_R1_H2_R1
import Mathlib

section
open OMA.S_oeis_a333398

private lemma terms_length (n : ℕ) : (terms n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

private lemma a400_succ (n : ℕ) : a400 (n + 1) = nextTerm (terms n) := by
  have hlen : (terms n).length = n := terms_length n
  simp [a400, terms, List.getD_eq_getElem?_getD, hlen]

private lemma terms_sum (n : ℕ) : (terms n).sum = a n := by
  induction n with
  | zero => simp [terms, a]
  | succ n ih =>
    simp [terms, ih, a, Finset.sum_range_succ, a400_succ]

private lemma terms_take (m n : ℕ) (h : m ≤ n) : (terms n).take m = terms m := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    subst hm
    rfl
  | succ n ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact List.take_of_length_le (by rw [terms_length])
    · have hle : m ≤ n := Nat.lt_succ_iff.mp hlt
      rw [terms, List.take_append_of_le_length (by rw [terms_length]; exact hle)]
      exact ih hle

private lemma mem_psums_terms (n : ℕ) (z : ℤ) :
    z ∈ psums (terms n) ↔ ∃ m < n, a (m + 1) = z := by
  simp only [psums, List.mem_map, List.mem_range, terms_length]
  refine ⟨fun ⟨m, hm, h⟩ => ⟨m, hm, ?_⟩, fun ⟨m, hm, h⟩ => ⟨m, hm, ?_⟩⟩
  · rwa [terms_take (m + 1) n hm, terms_sum] at h
  · rwa [terms_take (m + 1) n hm, terms_sum]

theorem OMA.solution : OMA.R_oeis_a333398_R1_H2_R1.H1 := by
  intro y T S _hyT hmiss hS
  have hstep : ∀ n ∈ S, a (n + 1) ∈ T ∧ a (n + 1) ∉ psums (terms n) := by
    intro n hn
    obtain ⟨j, hj_eq, hj_fresh, hj_lt⟩ := hS n hn
    let K : Set ℕ := {k : ℕ | e k ∉ terms n ∧ (terms n).sum + e k ∉ psums (terms n)}
    have hjK : j ∈ K := by
      refine ⟨hj_fresh, ?_⟩
      rw [terms_sum, hj_eq, mem_psums_terms]
      rintro ⟨m, _, hm⟩
      exact hmiss m hm
    set r := sInf K
    have hrK : r ∈ K := Nat.sInf_mem ⟨j, hjK⟩
    have ha_next : a (n + 1) = a n + e r := by
      rw [a, Finset.sum_range_succ, a400_succ, nextTerm]
      rfl
    have hr_le : r ≤ j := Nat.sInf_le hjK
    have hr_ne : r ≠ j := by
      intro h
      apply hmiss n
      rw [ha_next, h, hj_eq]
    have hr_lt : r < j := lt_of_le_of_ne hr_le hr_ne
    have hr_new : a n + e r ∉ psums (terms n) := by
      simpa only [terms_sum] using hrK.2
    refine ⟨?_, ?_⟩
    · rw [ha_next]
      exact hj_lt r hr_lt hrK.1 hr_new
    · rw [ha_next]
      exact hr_new
  refine Finset.card_le_card_of_injOn (fun n => a (n + 1)) ?_ ?_
  · intro n hn
    exact (hstep n hn).1
  · intro n₁ hn₁ n₂ hn₂ heq
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · exfalso
      exact (hstep n₂ hn₂).2 ((mem_psums_terms n₂ (a (n₂ + 1))).mpr ⟨n₁, hlt, heq⟩)
    · rfl
    · exfalso
      exact (hstep n₁ hn₁).2 ((mem_psums_terms n₁ (a (n₁ + 1))).mpr ⟨n₂, hgt, heq.symm⟩)

end
