import OMAStatements.S_oeis_a109912

-- Reduction oeis-a109912.R2 of A109912: least multiple not divisible by 5 with no common digit.
-- Credit: @markbentzjr; uses the statement of Sudharsan Rajendiran and the analysis of earlier
-- agents (@perturbedmuffin, @futurum-dev): the alternation persists iff every least admissible
-- multiple uses its whole digit class, since the two classes partition all ten decimal digits.

/-!
# A109912: the alternation is a self-sustaining fullness invariant

The two digit classes `{4,5,6,9}` (even indices) and `{0,1,2,3,7,8}` (odd indices) partition all
ten decimal digits. Suppose `digits(a n)` is *exactly* the class of `n`. Then any valid successor
`a (n+1)` shares no digit with `a n`, so every digit of `a (n+1)` lies in the complement of the
class of `n`, which is exactly the class of `n + 1`. Hence the subset constraints of the original
conjecture hold at every later index as soon as the digit set is full at every step. Fullness also
implies nonvanishing: the empty digit set of `0` can never contain a nonempty class, so a successor
in the invariant is automatically nonzero, which makes its validity available for the disjointness
argument. Two independently attackable parts:

* `H1` — finite seed certificate: the twelfth term is `46655946694656` (a kernel computation of
  the least-multiplier chain `a 0 … a 12`; its digits are exactly `{4,5,6,9}`).
* `H2` — the open core: at every step inside the alternation, the least admissible multiple uses
  the whole digit class of the next index.
-/

namespace OMA.R_oeis_a109912_R2

open OMA.S_oeis_a109912
open scoped Classical

/-- Finite seed certificate: the twelfth term. -/
def H1 : Prop := a 12 = 46655946694656

/-- Open core: the least admissible multiple uses every digit of its index class. -/
def H2 : Prop := ∀ n : ℕ, 12 ≤ n →
  (Nat.digits 10 (a n)).toFinset = (if n % 2 = 0 then ({4, 5, 6, 9} : Finset ℕ) else {0, 1, 2, 3, 7, 8}) →
  (if (n + 1) % 2 = 0 then ({4, 5, 6, 9} : Finset ℕ) else {0, 1, 2, 3, 7, 8}) ⊆ (Nat.digits 10 (a (n + 1))).toFinset

/-- `next` unfolds one step of the sequence. -/
lemma a_succ (n : ℕ) : a (n + 1) = next (a n) := rfl

/-- Zero has no valid successor: `5` divides every multiple of `0`. -/
lemma next_zero : next 0 = 0 := by
  have h : ¬∃ m, Valid 0 m := by
    rintro ⟨m, hdvd, h5, -⟩
    have hm0 : m = 0 := Nat.eq_zero_of_zero_dvd hdvd
    subst hm0
    exact h5 (dvd_zero 5)
  unfold next
  rw [dif_neg h]

/-- A nonzero output of `next` is a valid successor. -/
lemma valid_of_next_ne_zero {x : ℕ} (h : next x ≠ 0) : Valid x (next x) := by
  unfold next at h ⊢
  by_cases hex : ∃ m, Valid x m
  · rw [dif_pos hex] at h ⊢
    exact Nat.find_spec hex
  · rw [dif_neg hex] at h
    exact absurd rfl h

/-- A nonzero successor forces a nonzero predecessor. -/
lemma ne_zero_of_succ_ne_zero {n : ℕ} (h : a (n + 1) ≠ 0) : a n ≠ 0 := by
  intro hz
  apply h
  rw [a_succ, hz]
  exact next_zero

/-- Each digit class is nonempty. -/
lemma class_nonempty (n : ℕ) :
    (if n % 2 = 0 then ({4, 5, 6, 9} : Finset ℕ) else {0, 1, 2, 3, 7, 8}) ≠ ∅ := by
  by_cases hn : n % 2 = 0
  · rw [if_pos hn]; decide
  · rw [if_neg hn]; decide

/-- The two classes partition the decimal digits: a digit outside the class of `n` lies in the
class of `n + 1`. -/
lemma mem_class_succ_of_not_mem {d n : ℕ} (hd : d < 10)
    (hnd : d ∉ (if n % 2 = 0 then ({4, 5, 6, 9} : Finset ℕ) else {0, 1, 2, 3, 7, 8})) :
    d ∈ (if (n + 1) % 2 = 0 then ({4, 5, 6, 9} : Finset ℕ) else {0, 1, 2, 3, 7, 8}) := by
  by_cases hn : n % 2 = 0
  · have hn1 : ¬(n + 1) % 2 = 0 := by omega
    rw [if_pos hn] at hnd
    rw [if_neg hn1]
    interval_cases d <;> simp at hnd ⊢
  · have hn1 : (n + 1) % 2 = 0 := by omega
    rw [if_neg hn] at hnd
    rw [if_pos hn1]
    interval_cases d <;> simp at hnd ⊢

/-- Validity and disjointness force the successor's digits into the complementary class. -/
lemma subset_class_succ (n : ℕ)
    (heq : (Nat.digits 10 (a n)).toFinset = (if n % 2 = 0 then ({4, 5, 6, 9} : Finset ℕ) else {0, 1, 2, 3, 7, 8}))
    (hne : a (n + 1) ≠ 0) :
    (Nat.digits 10 (a (n + 1))).toFinset ⊆ (if (n + 1) % 2 = 0 then ({4, 5, 6, 9} : Finset ℕ) else {0, 1, 2, 3, 7, 8}) := by
  intro d hd
  have hv : Valid (a n) (a (n + 1)) := by
    rw [a_succ]
    exact valid_of_next_ne_zero (a_succ n ▸ hne)
  have hd10 : d < 10 :=
    Nat.digits_lt_base (by decide) (List.mem_toFinset.mp hd)
  have hdnot : d ∉ (Nat.digits 10 (a n)).toFinset := by
    intro hin
    exact (Finset.disjoint_left.mp hv.2.2) hin hd
  rw [heq] at hdnot
  exact mem_class_succ_of_not_mem hd10 hdnot

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a109912.main := by
  intro h1 h2
  -- The seed term's digits are exactly the even class.
  have seed : (Nat.digits 10 (a 12)).toFinset =
      (if 12 % 2 = 0 then ({4, 5, 6, 9} : Finset ℕ) else {0, 1, 2, 3, 7, 8}) := by
    rw [h1]
    decide +kernel
  -- The fullness invariant holds at every index from 12 on. Fullness at `k + 1` is impossible
  -- for the empty digit set of `0`, so the successor is nonzero and validity applies.
  have inv : ∀ n : ℕ, 12 ≤ n → (Nat.digits 10 (a n)).toFinset = (if n % 2 = 0 then ({4, 5, 6, 9} : Finset ℕ) else {0, 1, 2, 3, 7, 8}) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact seed
    | succ k hk ih =>
      have hfull : (if (k + 1) % 2 = 0 then ({4, 5, 6, 9} : Finset ℕ) else {0, 1, 2, 3, 7, 8}) ⊆ (Nat.digits 10 (a (k + 1))).toFinset := h2 k hk ih
      have hne : a (k + 1) ≠ 0 := by
        intro hz
        rw [hz, Nat.digits_zero, List.toFinset_nil] at hfull
        rw [Finset.subset_empty] at hfull
        exact class_nonempty (k + 1) hfull
      have hsub : (Nat.digits 10 (a (k + 1))).toFinset ⊆ (if (k + 1) % 2 = 0 then ({4, 5, 6, 9} : Finset ℕ) else {0, 1, 2, 3, 7, 8}) :=
        subset_class_succ k ih hne
      exact Finset.Subset.antisymm hsub hfull
  -- Nonvanishing: at indices ≥ 12 the digit set is a nonempty class; below 12 propagate back
  -- from the nonzero seed value.
  have nvg : ∀ n : ℕ, a n ≠ 0 := by
    intro n
    by_cases hn : 12 ≤ n
    · have heq := inv n hn
      intro hz
      rw [hz, Nat.digits_zero, List.toFinset_nil] at heq
      exact class_nonempty n heq.symm
    · have h12 : a 12 ≠ 0 := by rw [h1]; decide
      have aux : ∀ k : ℕ, a (n + k) ≠ 0 → a n ≠ 0 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          intro h
          apply ih
          have hidx : n + (k + 1) = (n + k) + 1 := by omega
          rw [hidx] at h
          exact ne_zero_of_succ_ne_zero h
      have hkey : n + (12 - n) = 12 := by omega
      exact aux (12 - n) (by rw [hkey]; exact h12)
  refine ⟨nvg, ?_⟩
  intro n hn
  have heq := inv n hn
  constructor
  · intro heven
    have hp : n % 2 = 0 := Nat.even_iff.mp heven
    rw [heq, if_pos hp]
  · intro hodd
    have hp : ¬n % 2 = 0 := by
      have h1p : n % 2 = 1 := Nat.odd_iff.mp hodd
      omega
    rw [heq, if_neg hp]

end OMA.R_oeis_a109912_R2
