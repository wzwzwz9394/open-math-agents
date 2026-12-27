import OMAReductions.R_oeis_a357082_R1_H3_R1_H2_R1

-- Credit: @damred

open OMA.S_oeis_a357082 List

namespace DyadicWord

-- Work least significant digit first. The final digit is 1, with at most k
-- lower digits. Exactly k lower zeroes characterize the power of two.
private theorem bits (k x : Nat) (hx : 0 < x) (hb : x < 2 * 2^k) :
    ∃ l : List Nat, Nat.digits 2 x = l ++ [1] ∧ l.length ≤ k ∧
      (l = replicate k 0 ↔ x = 2^k) := by
  have one : Nat.digits 2 1 = [1] := by
    rw [Nat.digits_def' (by decide : 1 < 2) (by decide : 0 < 1)]
    rfl
  induction k generalizing x with
  | zero =>
    have h : x = 1 := by rw [Nat.pow_zero] at hb; omega
    subst x
    exact ⟨[], one, Nat.le_refl _, Iff.intro (fun _ => rfl) (fun _ => rfl)⟩
  | succ k ih =>
    rw [Nat.pow_succ] at hb ⊢
    by_cases h : x = 1
    · subst x
      refine ⟨[], one, Nat.zero_le _, ?_⟩
      rw [replicate_succ]
      constructor
      · intro e; cases e
      · intro e; omega
    obtain ⟨l, hl, hn, he⟩ := ih (x/2) (by omega) (by omega)
    refine ⟨x%2 :: l, ?_, Nat.succ_le_succ hn, ?_⟩
    · rw [Nat.digits_def' (by decide : 1 < 2) hx, hl]
      rfl
    · rw [replicate_succ, List.cons.injEq, he]
      omega

-- A string of zeroes cannot cross the leading 1 of the new word.
private theorem zeros (k : Nat) (w u v : List Nat)
    (h : replicate k 0 ++ u = w ++ (1 :: v)) :
    ∃ t, replicate k 0 ++ t = w := by
  induction k generalizing w with
  | zero => exact ⟨w, rfl⟩
  | succ k ih =>
    rw [replicate_succ, cons_append] at h
    cases w with
    | nil => cases h
    | cons a w =>
      obtain ⟨rfl, e⟩ := List.cons.inj h
      obtain ⟨t, ht⟩ := ih w e
      exact ⟨t, congrArg (List.cons 0) ht⟩

private theorem preserve (k : Nat) (w v : List Nat) (hv : v.length ≤ k)
    (ne : v ≠ replicate k 0) (old : ¬ (1 :: replicate k 0) <:+: w) :
    ¬ (1 :: replicate k 0) <:+: w ++ (1 :: v) := by
  induction w with
  | nil =>
    rintro ⟨s,t,e⟩
    have len := congrArg List.length e
    simp only [length_append, length_cons, length_replicate, length_nil] at len
    have hs : s = [] := List.length_eq_zero_iff.mp (by omega)
    have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hs, ht, nil_append, append_nil, nil_append] at e
    exact ne (List.cons.inj e).2.symm
  | cons a w ih =>
    rintro ⟨s,t,e⟩
    cases s with
    | nil =>
      obtain ⟨rfl, eq⟩ := List.cons.inj e
      obtain ⟨u, hu⟩ := zeros k w t v eq
      exact old ⟨[], u, congrArg (List.cons 1) hu⟩
    | cons b s =>
      apply ih _ ⟨s,t,(List.cons.inj e).2⟩
      rintro ⟨p,q,h⟩
      exact old ⟨a :: p, q, congrArg (List.cons a) h⟩

theorem safe (k : Nat) (w : List Nat) (x : Nat) (hx : 0 < x)
    (hb : x < 2 * 2^k) (hne : x ≠ 2^k) (hw : ¬ bin (2^k) <:+: w) :
    ¬ bin (2^k) <:+: w ++ bin x := by
  have hp : 0 < 2^k := Nat.pow_pos Nat.zero_lt_two
  obtain ⟨p, ep, _, zp⟩ := bits k (2^k) hp (by omega)
  obtain ⟨l, el, len, zero⟩ := bits k x hx hb
  have marker : bin (2^k) = 1 :: replicate k 0 := by
    rw [bin, if_neg (Nat.ne_of_gt hp), ep, zp.mpr rfl, reverse_append, reverse_replicate]
    rfl
  rw [marker] at hw ⊢
  rw [bin, if_neg (Nat.ne_of_gt hx), el, reverse_append]
  apply preserve k w l.reverse (by rw [length_reverse]; exact len) _ hw
  intro e
  apply hne
  apply zero.mp
  rw [← reverse_reverse l, e, reverse_replicate]

end DyadicWord

theorem OMA.solution : OMA.R_oeis_a357082_R1_H3_R1_H2_R1.H1 := DyadicWord.safe
