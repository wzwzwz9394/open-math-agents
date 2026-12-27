import OMAReductions.R_oeis_a352920_R2
import Mathlib

-- Credit: @jmillertasirio
open OMA.S_oeis_a352920

private lemma f_length (n : ℕ) : (f n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [f, ih]

private lemma term (n : ℕ) : b (n+1) = (f n).getLastD 0 := by
  simp only [b, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  cases n with
  | zero => rfl
  | succ n =>
    rw [f, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [f_length])]
    simp [List.getLastD_eq_getLast?, f_length]

/-- The fallback infimum of the empty set in ℕ is zero, which also
shares no bits with the preceding term. -/
private lemma adjacent (n : ℕ) : b (n+1) &&& b n = 0 := by
  cases n with
  | zero => simp [show b 0 = 0 from rfl]
  | succ n =>
    rw [term, term, f]
    let S : Set ℕ := {m | 0 < m ∧ m ∉ f n ∧ m &&& (f n).getLastD 0 = 0}
    have h : sInf S &&& (f n).getLastD 0 = 0 := by
      rcases S.eq_empty_or_nonempty with he | hn
      · rw [he, Nat.sInf_empty, Nat.zero_and]
      · exact (Nat.sInf_mem hn).2.2
    simpa only [S, List.getLastD_eq_getLast?, List.getLast?_append,
      List.getLast?_singleton, Option.some_or, Option.getD_some] using h

theorem OMA.solution : OMA.R_oeis_a352920_R2.H1 := by
  intro i n _ hn he
  have hl := adjacent (n-1)
  have hr := adjacent n
  rw [Nat.sub_add_cancel hn, he, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod] at hl
  rw [he, Nat.and_two_pow_sub_one_eq_mod] at hr
  exact ⟨Nat.dvd_of_mod_eq_zero hl, Nat.dvd_of_mod_eq_zero hr⟩
