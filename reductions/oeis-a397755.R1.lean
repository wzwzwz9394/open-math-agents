import OMAStatements.S_oeis_a397755

-- Reduction oeis-a397755.R1 of A397755: Number of steps to reach 0 for the sequence bn(m) defined in the A397774, or 0 if bn(m) does not terminate.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Split.  For n >= 10 the row is left as a parity-split open tail (H1, H2).  The nine base rows
-- n = 1..9 are proved outright in this file: for each n the first terms of b_n are computed and the
-- first 0 is exhibited, with every `next` step certified by the least admissible prime (a finite
-- minimality check inside the kernel).  Nothing about a finite range is left as a hypothesis.

namespace OMA.R_oeis_a397755_R1

open OMA.S_oeis_a397755

def H1 : Prop := ∀ n : ℕ, 10 ≤ n → n % 2 = 1 → ∃ m : ℕ, 1 ≤ m ∧ b n m = 0

def H2 : Prop := ∀ n : ℕ, 10 ≤ n → n % 2 = 0 → ∃ m : ℕ, 1 ≤ m ∧ b n m = 0

lemma sInf_eq_of {S : Set ℕ} {p0 : ℕ} (hmem : p0 ∈ S) (hlt : ∀ m < p0, m ∉ S) : sInf S = p0 := by
  refine le_antisymm (Nat.sInf_le hmem) ?_
  by_contra h
  push Not at h
  exact hlt (sInf S) h (Nat.sInf_mem ⟨p0, hmem⟩)

lemma terms_succ (n k : ℕ) : terms n (k+1) = terms n k ++ [next (terms n k)] := rfl

set_option maxHeartbeats 4000000 in
lemma base1 : ∃ m : ℕ, 1 ≤ m ∧ b 1 m = 0 := by
  have t0 : terms 1 0 = [1, 2] := rfl
  have nx0 : next [1, 2] = 9 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [1, 2] ∧ Odd (2 + p) ∧ 1 < 2 + p ∧ ¬ (2 + p).Prime} = 7 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t1 : terms 1 1 = [1, 2, 9] := by
    rw [terms_succ, t0, nx0]
    rfl
  have nx1 : next [1, 2, 9] = 8 := by
    rw [next]
    have h : ¬ (([1, 2, 9].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t2 : terms 1 2 = [1, 2, 9, 8] := by
    rw [terms_succ, t1, nx1]
    rfl
  have nx2 : next [1, 2, 9, 8] = 21 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [1, 2, 9, 8] ∧ Odd (8 + p) ∧ 1 < 8 + p ∧ ¬ (8 + p).Prime} = 13 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t3 : terms 1 3 = [1, 2, 9, 8, 21] := by
    rw [terms_succ, t2, nx2]
    rfl
  have nx3 : next [1, 2, 9, 8, 21] = 12 := by
    rw [next]
    have h : ¬ (([1, 2, 9, 8, 21].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t4 : terms 1 4 = [1, 2, 9, 8, 21, 12] := by
    rw [terms_succ, t3, nx3]
    rfl
  have nx4 : next [1, 2, 9, 8, 21, 12] = 15 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [1, 2, 9, 8, 21, 12] ∧ Odd (12 + p) ∧ 1 < 12 + p ∧ ¬ (12 + p).Prime} = 3 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t5 : terms 1 5 = [1, 2, 9, 8, 21, 12, 15] := by
    rw [terms_succ, t4, nx4]
    rfl
  have nx5 : next [1, 2, 9, 8, 21, 12, 15] = 6 := by
    rw [next]
    have h : ¬ (([1, 2, 9, 8, 21, 12, 15].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t6 : terms 1 6 = [1, 2, 9, 8, 21, 12, 15, 6] := by
    rw [terms_succ, t5, nx5]
    rfl
  have nx6 : next [1, 2, 9, 8, 21, 12, 15, 6] = 25 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [1, 2, 9, 8, 21, 12, 15, 6] ∧ Odd (6 + p) ∧ 1 < 6 + p ∧ ¬ (6 + p).Prime} = 19 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t7 : terms 1 7 = [1, 2, 9, 8, 21, 12, 15, 6, 25] := by
    rw [terms_succ, t6, nx6]
    rfl
  have nx7 : next [1, 2, 9, 8, 21, 12, 15, 6, 25] = 10 := by
    rw [next]
    have h : ¬ (([1, 2, 9, 8, 21, 12, 15, 6, 25].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t8 : terms 1 8 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10] := by
    rw [terms_succ, t7, nx7]
    rfl
  have nx8 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10] = 15 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [1, 2, 9, 8, 21, 12, 15, 6, 25, 10] ∧ Odd (10 + p) ∧ 1 < 10 + p ∧ ¬ (10 + p).Prime} = 5 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t9 : terms 1 9 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15] := by
    rw [terms_succ, t8, nx8]
    rfl
  have nx9 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15] = 10 := by
    rw [next]
    have h : ¬ (([1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t10 : terms 1 10 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10] := by
    rw [terms_succ, t9, nx9]
    rfl
  have nx10 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10] = 21 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10] ∧ Odd (10 + p) ∧ 1 < 10 + p ∧ ¬ (10 + p).Prime} = 11 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t11 : terms 1 11 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21] := by
    rw [terms_succ, t10, nx10]
    rfl
  have nx11 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21] = 6 := by
    rw [next]
    have h : ¬ (([1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t12 : terms 1 12 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6] := by
    rw [terms_succ, t11, nx11]
    rfl
  have nx12 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6] = 35 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6] ∧ Odd (6 + p) ∧ 1 < 6 + p ∧ ¬ (6 + p).Prime} = 29 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t13 : terms 1 13 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35] := by
    rw [terms_succ, t12, nx12]
    rfl
  have nx13 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35] = 14 := by
    rw [next]
    have h : ¬ (([1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t14 : terms 1 14 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14] := by
    rw [terms_succ, t13, nx13]
    rfl
  have nx14 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14] = 45 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14] ∧ Odd (14 + p) ∧ 1 < 14 + p ∧ ¬ (14 + p).Prime} = 31 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t15 : terms 1 15 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45] := by
    rw [terms_succ, t14, nx14]
    rfl
  have nx15 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45] = 10 := by
    rw [next]
    have h : ¬ (([1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t16 : terms 1 16 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10] := by
    rw [terms_succ, t15, nx15]
    rfl
  have nx16 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10] = 27 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10] ∧ Odd (10 + p) ∧ 1 < 10 + p ∧ ¬ (10 + p).Prime} = 17 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t17 : terms 1 17 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27] := by
    rw [terms_succ, t16, nx16]
    rfl
  have nx17 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27] = 18 := by
    rw [next]
    have h : ¬ (([1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t18 : terms 1 18 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18] := by
    rw [terms_succ, t17, nx17]
    rfl
  have nx18 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18] = 55 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18] ∧ Odd (18 + p) ∧ 1 < 18 + p ∧ ¬ (18 + p).Prime} = 37 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t19 : terms 1 19 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55] := by
    rw [terms_succ, t18, nx18]
    rfl
  have nx19 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55] = 28 := by
    rw [next]
    have h : ¬ (([1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t20 : terms 1 20 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28] := by
    rw [terms_succ, t19, nx19]
    rfl
  have nx20 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28] = 51 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28] ∧ Odd (28 + p) ∧ 1 < 28 + p ∧ ¬ (28 + p).Prime} = 23 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t21 : terms 1 21 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51] := by
    rw [terms_succ, t20, nx20]
    rfl
  have nx21 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51] = 4 := by
    rw [next]
    have h : ¬ (([1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t22 : terms 1 22 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4] := by
    rw [terms_succ, t21, nx21]
    rfl
  have nx22 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4] = 45 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4] ∧ Odd (4 + p) ∧ 1 < 4 + p ∧ ¬ (4 + p).Prime} = 41 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t23 : terms 1 23 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45] := by
    rw [terms_succ, t22, nx22]
    rfl
  have nx23 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45] = 6 := by
    rw [next]
    have h : ¬ (([1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t24 : terms 1 24 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6] := by
    rw [terms_succ, t23, nx23]
    rfl
  have nx24 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6] = 49 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6] ∧ Odd (6 + p) ∧ 1 < 6 + p ∧ ¬ (6 + p).Prime} = 43 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t25 : terms 1 25 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49] := by
    rw [terms_succ, t24, nx24]
    rfl
  have nx25 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49] = 4 := by
    rw [next]
    have h : ¬ (([1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t26 : terms 1 26 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4] := by
    rw [terms_succ, t25, nx25]
    rfl
  have nx26 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4] = 51 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4] ∧ Odd (4 + p) ∧ 1 < 4 + p ∧ ¬ (4 + p).Prime} = 47 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t27 : terms 1 27 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51] := by
    rw [terms_succ, t26, nx26]
    rfl
  have nx27 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51] = 2 := by
    rw [next]
    have h : ¬ (([1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t28 : terms 1 28 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2] := by
    rw [terms_succ, t27, nx27]
    rfl
  have nx28 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2] = 55 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2] ∧ Odd (2 + p) ∧ 1 < 2 + p ∧ ¬ (2 + p).Prime} = 53 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t29 : terms 1 29 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55] := by
    rw [terms_succ, t28, nx28]
    rfl
  have nx29 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55] = 4 := by
    rw [next]
    have h : ¬ (([1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t30 : terms 1 30 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4] := by
    rw [terms_succ, t29, nx29]
    rfl
  have nx30 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4] = 63 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4] ∧ Odd (4 + p) ∧ 1 < 4 + p ∧ ¬ (4 + p).Prime} = 59 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t31 : terms 1 31 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63] := by
    rw [terms_succ, t30, nx30]
    rfl
  have nx31 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63] = 8 := by
    rw [next]
    have h : ¬ (([1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t32 : terms 1 32 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8] := by
    rw [terms_succ, t31, nx31]
    rfl
  have nx32 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8] = 69 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8] ∧ Odd (8 + p) ∧ 1 < 8 + p ∧ ¬ (8 + p).Prime} = 61 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t33 : terms 1 33 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69] := by
    rw [terms_succ, t32, nx32]
    rfl
  have nx33 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69] = 6 := by
    rw [next]
    have h : ¬ (([1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t34 : terms 1 34 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6] := by
    rw [terms_succ, t33, nx33]
    rfl
  have nx34 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6] = 77 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6] ∧ Odd (6 + p) ∧ 1 < 6 + p ∧ ¬ (6 + p).Prime} = 71 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t35 : terms 1 35 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77] := by
    rw [terms_succ, t34, nx34]
    rfl
  have nx35 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77] = 8 := by
    rw [next]
    have h : ¬ (([1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t36 : terms 1 36 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8] := by
    rw [terms_succ, t35, nx35]
    rfl
  have nx36 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8] = 75 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8] ∧ Odd (8 + p) ∧ 1 < 8 + p ∧ ¬ (8 + p).Prime} = 67 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t37 : terms 1 37 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8, 75] := by
    rw [terms_succ, t36, nx36]
    rfl
  have nx37 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8, 75] = 2 := by
    rw [next]
    have h : ¬ (([1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8, 75].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t38 : terms 1 38 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8, 75, 2] := by
    rw [terms_succ, t37, nx37]
    rfl
  have nx38 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8, 75, 2] = 75 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8, 75, 2] ∧ Odd (2 + p) ∧ 1 < 2 + p ∧ ¬ (2 + p).Prime} = 73 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t39 : terms 1 39 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8, 75, 2, 75] := by
    rw [terms_succ, t38, nx38]
    rfl
  have nx39 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8, 75, 2, 75] = 0 := by
    rw [next]
    have h : ¬ (([1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8, 75, 2, 75].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t40 : terms 1 40 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8, 75, 2, 75, 0] := by
    rw [terms_succ, t39, nx39]
    rfl
  have nx40 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8, 75, 2, 75, 0] = 0 := by
    rw [next]
    norm_num
    have hs : {p : ℕ | p.Prime ∧ p ∉ used [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8, 75, 2, 75, 0] ∧ Odd p ∧ 1 < p ∧ ¬ p.Prime} = (∅ : Set ℕ) := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hp.2.2.2.2 hp.1
    simp [hs]
  have t41 : terms 1 41 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8, 75, 2, 75, 0, 0] := by
    rw [terms_succ, t40, nx40]
    rfl
  have nx41 : next [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8, 75, 2, 75, 0, 0] = 75 := by
    rw [next]
    have h : ¬ (([1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8, 75, 2, 75, 0, 0].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t42 : terms 1 42 = [1, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8, 75, 2, 75, 0, 0, 75] := by
    rw [terms_succ, t41, nx41]
    rfl
  refine ⟨42, by norm_num, ?_⟩
  rw [b, t42]
  norm_num

set_option maxHeartbeats 4000000 in
lemma base2 : ∃ m : ℕ, 1 ≤ m ∧ b 2 m = 0 := by
  have t0 : terms 2 0 = [3, 2] := rfl
  have nx0 : next [3, 2] = 9 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [3, 2] ∧ Odd (2 + p) ∧ 1 < 2 + p ∧ ¬ (2 + p).Prime} = 7 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t1 : terms 2 1 = [3, 2, 9] := by
    rw [terms_succ, t0, nx0]
    rfl
  have nx1 : next [3, 2, 9] = 6 := by
    rw [next]
    have h : ¬ (([3, 2, 9].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t2 : terms 2 2 = [3, 2, 9, 6] := by
    rw [terms_succ, t1, nx1]
    rfl
  have nx2 : next [3, 2, 9, 6] = 9 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [3, 2, 9, 6] ∧ Odd (6 + p) ∧ 1 < 6 + p ∧ ¬ (6 + p).Prime} = 3 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t3 : terms 2 3 = [3, 2, 9, 6, 9] := by
    rw [terms_succ, t2, nx2]
    rfl
  have nx3 : next [3, 2, 9, 6, 9] = 0 := by
    rw [next]
    have h : ¬ (([3, 2, 9, 6, 9].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t4 : terms 2 4 = [3, 2, 9, 6, 9, 0] := by
    rw [terms_succ, t3, nx3]
    rfl
  have nx4 : next [3, 2, 9, 6, 9, 0] = 0 := by
    rw [next]
    norm_num
    have hs : {p : ℕ | p.Prime ∧ p ∉ used [3, 2, 9, 6, 9, 0] ∧ Odd p ∧ 1 < p ∧ ¬ p.Prime} = (∅ : Set ℕ) := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hp.2.2.2.2 hp.1
    simp [hs]
  have t5 : terms 2 5 = [3, 2, 9, 6, 9, 0, 0] := by
    rw [terms_succ, t4, nx4]
    rfl
  have nx5 : next [3, 2, 9, 6, 9, 0, 0] = 9 := by
    rw [next]
    have h : ¬ (([3, 2, 9, 6, 9, 0, 0].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t6 : terms 2 6 = [3, 2, 9, 6, 9, 0, 0, 9] := by
    rw [terms_succ, t5, nx5]
    rfl
  refine ⟨6, by norm_num, ?_⟩
  rw [b, t6]
  norm_num

set_option maxHeartbeats 4000000 in
lemma base3 : ∃ m : ℕ, 1 ≤ m ∧ b 3 m = 0 := by
  have t0 : terms 3 0 = [5, 2] := rfl
  have nx0 : next [5, 2] = 9 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [5, 2] ∧ Odd (2 + p) ∧ 1 < 2 + p ∧ ¬ (2 + p).Prime} = 7 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t1 : terms 3 1 = [5, 2, 9] := by
    rw [terms_succ, t0, nx0]
    rfl
  have nx1 : next [5, 2, 9] = 4 := by
    rw [next]
    have h : ¬ (([5, 2, 9].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t2 : terms 3 2 = [5, 2, 9, 4] := by
    rw [terms_succ, t1, nx1]
    rfl
  have nx2 : next [5, 2, 9, 4] = 9 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [5, 2, 9, 4] ∧ Odd (4 + p) ∧ 1 < 4 + p ∧ ¬ (4 + p).Prime} = 5 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t3 : terms 3 3 = [5, 2, 9, 4, 9] := by
    rw [terms_succ, t2, nx2]
    rfl
  have nx3 : next [5, 2, 9, 4, 9] = 0 := by
    rw [next]
    have h : ¬ (([5, 2, 9, 4, 9].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t4 : terms 3 4 = [5, 2, 9, 4, 9, 0] := by
    rw [terms_succ, t3, nx3]
    rfl
  have nx4 : next [5, 2, 9, 4, 9, 0] = 0 := by
    rw [next]
    norm_num
    have hs : {p : ℕ | p.Prime ∧ p ∉ used [5, 2, 9, 4, 9, 0] ∧ Odd p ∧ 1 < p ∧ ¬ p.Prime} = (∅ : Set ℕ) := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hp.2.2.2.2 hp.1
    simp [hs]
  have t5 : terms 3 5 = [5, 2, 9, 4, 9, 0, 0] := by
    rw [terms_succ, t4, nx4]
    rfl
  have nx5 : next [5, 2, 9, 4, 9, 0, 0] = 9 := by
    rw [next]
    have h : ¬ (([5, 2, 9, 4, 9, 0, 0].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t6 : terms 3 6 = [5, 2, 9, 4, 9, 0, 0, 9] := by
    rw [terms_succ, t5, nx5]
    rfl
  refine ⟨6, by norm_num, ?_⟩
  rw [b, t6]
  norm_num

set_option maxHeartbeats 4000000 in
lemma base4 : ∃ m : ℕ, 1 ≤ m ∧ b 4 m = 0 := by
  have t0 : terms 4 0 = [7, 2] := rfl
  have nx0 : next [7, 2] = 9 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [7, 2] ∧ Odd (2 + p) ∧ 1 < 2 + p ∧ ¬ (2 + p).Prime} = 7 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t1 : terms 4 1 = [7, 2, 9] := by
    rw [terms_succ, t0, nx0]
    rfl
  have nx1 : next [7, 2, 9] = 2 := by
    rw [next]
    have h : ¬ (([7, 2, 9].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t2 : terms 4 2 = [7, 2, 9, 2] := by
    rw [terms_succ, t1, nx1]
    rfl
  have nx2 : next [7, 2, 9, 2] = 15 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [7, 2, 9, 2] ∧ Odd (2 + p) ∧ 1 < 2 + p ∧ ¬ (2 + p).Prime} = 13 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t3 : terms 4 3 = [7, 2, 9, 2, 15] := by
    rw [terms_succ, t2, nx2]
    rfl
  have nx3 : next [7, 2, 9, 2, 15] = 6 := by
    rw [next]
    have h : ¬ (([7, 2, 9, 2, 15].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t4 : terms 4 4 = [7, 2, 9, 2, 15, 6] := by
    rw [terms_succ, t3, nx3]
    rfl
  have nx4 : next [7, 2, 9, 2, 15, 6] = 9 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [7, 2, 9, 2, 15, 6] ∧ Odd (6 + p) ∧ 1 < 6 + p ∧ ¬ (6 + p).Prime} = 3 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t5 : terms 4 5 = [7, 2, 9, 2, 15, 6, 9] := by
    rw [terms_succ, t4, nx4]
    rfl
  have nx5 : next [7, 2, 9, 2, 15, 6, 9] = 6 := by
    rw [next]
    have h : ¬ (([7, 2, 9, 2, 15, 6, 9].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t6 : terms 4 6 = [7, 2, 9, 2, 15, 6, 9, 6] := by
    rw [terms_succ, t5, nx5]
    rfl
  have nx6 : next [7, 2, 9, 2, 15, 6, 9, 6] = 25 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [7, 2, 9, 2, 15, 6, 9, 6] ∧ Odd (6 + p) ∧ 1 < 6 + p ∧ ¬ (6 + p).Prime} = 19 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t7 : terms 4 7 = [7, 2, 9, 2, 15, 6, 9, 6, 25] := by
    rw [terms_succ, t6, nx6]
    rfl
  have nx7 : next [7, 2, 9, 2, 15, 6, 9, 6, 25] = 16 := by
    rw [next]
    have h : ¬ (([7, 2, 9, 2, 15, 6, 9, 6, 25].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t8 : terms 4 8 = [7, 2, 9, 2, 15, 6, 9, 6, 25, 16] := by
    rw [terms_succ, t7, nx7]
    rfl
  have nx8 : next [7, 2, 9, 2, 15, 6, 9, 6, 25, 16] = 21 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [7, 2, 9, 2, 15, 6, 9, 6, 25, 16] ∧ Odd (16 + p) ∧ 1 < 16 + p ∧ ¬ (16 + p).Prime} = 5 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t9 : terms 4 9 = [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21] := by
    rw [terms_succ, t8, nx8]
    rfl
  have nx9 : next [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21] = 4 := by
    rw [next]
    have h : ¬ (([7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t10 : terms 4 10 = [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4] := by
    rw [terms_succ, t9, nx9]
    rfl
  have nx10 : next [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4] = 15 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4] ∧ Odd (4 + p) ∧ 1 < 4 + p ∧ ¬ (4 + p).Prime} = 11 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t11 : terms 4 11 = [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15] := by
    rw [terms_succ, t10, nx10]
    rfl
  have nx11 : next [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15] = 6 := by
    rw [next]
    have h : ¬ (([7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t12 : terms 4 12 = [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6] := by
    rw [terms_succ, t11, nx11]
    rfl
  have nx12 : next [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6] = 35 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6] ∧ Odd (6 + p) ∧ 1 < 6 + p ∧ ¬ (6 + p).Prime} = 29 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t13 : terms 4 13 = [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35] := by
    rw [terms_succ, t12, nx12]
    rfl
  have nx13 : next [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35] = 20 := by
    rw [next]
    have h : ¬ (([7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t14 : terms 4 14 = [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20] := by
    rw [terms_succ, t13, nx13]
    rfl
  have nx14 : next [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20] = 51 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20] ∧ Odd (20 + p) ∧ 1 < 20 + p ∧ ¬ (20 + p).Prime} = 31 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t15 : terms 4 15 = [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51] := by
    rw [terms_succ, t14, nx14]
    rfl
  have nx15 : next [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51] = 16 := by
    rw [next]
    have h : ¬ (([7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t16 : terms 4 16 = [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16] := by
    rw [terms_succ, t15, nx15]
    rfl
  have nx16 : next [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16] = 33 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16] ∧ Odd (16 + p) ∧ 1 < 16 + p ∧ ¬ (16 + p).Prime} = 17 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t17 : terms 4 17 = [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33] := by
    rw [terms_succ, t16, nx16]
    rfl
  have nx17 : next [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33] = 18 := by
    rw [next]
    have h : ¬ (([7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t18 : terms 4 18 = [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18] := by
    rw [terms_succ, t17, nx17]
    rfl
  have nx18 : next [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18] = 55 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18] ∧ Odd (18 + p) ∧ 1 < 18 + p ∧ ¬ (18 + p).Prime} = 37 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t19 : terms 4 19 = [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55] := by
    rw [terms_succ, t18, nx18]
    rfl
  have nx19 : next [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55] = 22 := by
    rw [next]
    have h : ¬ (([7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t20 : terms 4 20 = [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22] := by
    rw [terms_succ, t19, nx19]
    rfl
  have nx20 : next [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22] = 45 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22] ∧ Odd (22 + p) ∧ 1 < 22 + p ∧ ¬ (22 + p).Prime} = 23 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t21 : terms 4 21 = [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45] := by
    rw [terms_succ, t20, nx20]
    rfl
  have nx21 : next [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45] = 10 := by
    rw [next]
    have h : ¬ (([7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t22 : terms 4 22 = [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10] := by
    rw [terms_succ, t21, nx21]
    rfl
  have nx22 : next [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10] = 51 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10] ∧ Odd (10 + p) ∧ 1 < 10 + p ∧ ¬ (10 + p).Prime} = 41 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t23 : terms 4 23 = [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51] := by
    rw [terms_succ, t22, nx22]
    rfl
  have nx23 : next [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51] = 6 := by
    rw [next]
    have h : ¬ (([7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t24 : terms 4 24 = [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6] := by
    rw [terms_succ, t23, nx23]
    rfl
  have nx24 : next [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6] = 49 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6] ∧ Odd (6 + p) ∧ 1 < 6 + p ∧ ¬ (6 + p).Prime} = 43 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t25 : terms 4 25 = [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6, 49] := by
    rw [terms_succ, t24, nx24]
    rfl
  have nx25 : next [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6, 49] = 2 := by
    rw [next]
    have h : ¬ (([7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6, 49].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t26 : terms 4 26 = [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6, 49, 2] := by
    rw [terms_succ, t25, nx25]
    rfl
  have nx26 : next [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6, 49, 2] = 49 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6, 49, 2] ∧ Odd (2 + p) ∧ 1 < 2 + p ∧ ¬ (2 + p).Prime} = 47 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t27 : terms 4 27 = [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6, 49, 2, 49] := by
    rw [terms_succ, t26, nx26]
    rfl
  have nx27 : next [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6, 49, 2, 49] = 0 := by
    rw [next]
    have h : ¬ (([7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6, 49, 2, 49].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t28 : terms 4 28 = [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6, 49, 2, 49, 0] := by
    rw [terms_succ, t27, nx27]
    rfl
  have nx28 : next [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6, 49, 2, 49, 0] = 0 := by
    rw [next]
    norm_num
    have hs : {p : ℕ | p.Prime ∧ p ∉ used [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6, 49, 2, 49, 0] ∧ Odd p ∧ 1 < p ∧ ¬ p.Prime} = (∅ : Set ℕ) := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hp.2.2.2.2 hp.1
    simp [hs]
  have t29 : terms 4 29 = [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6, 49, 2, 49, 0, 0] := by
    rw [terms_succ, t28, nx28]
    rfl
  have nx29 : next [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6, 49, 2, 49, 0, 0] = 49 := by
    rw [next]
    have h : ¬ (([7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6, 49, 2, 49, 0, 0].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t30 : terms 4 30 = [7, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6, 49, 2, 49, 0, 0, 49] := by
    rw [terms_succ, t29, nx29]
    rfl
  refine ⟨30, by norm_num, ?_⟩
  rw [b, t30]
  norm_num

set_option maxHeartbeats 4000000 in
lemma base5 : ∃ m : ℕ, 1 ≤ m ∧ b 5 m = 0 := by
  have t0 : terms 5 0 = [9, 2] := rfl
  have nx0 : next [9, 2] = 9 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [9, 2] ∧ Odd (2 + p) ∧ 1 < 2 + p ∧ ¬ (2 + p).Prime} = 7 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t1 : terms 5 1 = [9, 2, 9] := by
    rw [terms_succ, t0, nx0]
    rfl
  have nx1 : next [9, 2, 9] = 0 := by
    rw [next]
    have h : ¬ (([9, 2, 9].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t2 : terms 5 2 = [9, 2, 9, 0] := by
    rw [terms_succ, t1, nx1]
    rfl
  have nx2 : next [9, 2, 9, 0] = 0 := by
    rw [next]
    norm_num
    have hs : {p : ℕ | p.Prime ∧ p ∉ used [9, 2, 9, 0] ∧ Odd p ∧ 1 < p ∧ ¬ p.Prime} = (∅ : Set ℕ) := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hp.2.2.2.2 hp.1
    simp [hs]
  have t3 : terms 5 3 = [9, 2, 9, 0, 0] := by
    rw [terms_succ, t2, nx2]
    rfl
  have nx3 : next [9, 2, 9, 0, 0] = 9 := by
    rw [next]
    have h : ¬ (([9, 2, 9, 0, 0].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t4 : terms 5 4 = [9, 2, 9, 0, 0, 9] := by
    rw [terms_succ, t3, nx3]
    rfl
  refine ⟨4, by norm_num, ?_⟩
  rw [b, t4]
  norm_num

set_option maxHeartbeats 4000000 in
lemma base6 : ∃ m : ℕ, 1 ≤ m ∧ b 6 m = 0 := by
  have t0 : terms 6 0 = [11, 2] := rfl
  have nx0 : next [11, 2] = 9 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [11, 2] ∧ Odd (2 + p) ∧ 1 < 2 + p ∧ ¬ (2 + p).Prime} = 7 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t1 : terms 6 1 = [11, 2, 9] := by
    rw [terms_succ, t0, nx0]
    rfl
  have nx1 : next [11, 2, 9] = 2 := by
    rw [next]
    have h : ¬ (([11, 2, 9].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t2 : terms 6 2 = [11, 2, 9, 2] := by
    rw [terms_succ, t1, nx1]
    rfl
  have nx2 : next [11, 2, 9, 2] = 15 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [11, 2, 9, 2] ∧ Odd (2 + p) ∧ 1 < 2 + p ∧ ¬ (2 + p).Prime} = 13 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t3 : terms 6 3 = [11, 2, 9, 2, 15] := by
    rw [terms_succ, t2, nx2]
    rfl
  have nx3 : next [11, 2, 9, 2, 15] = 6 := by
    rw [next]
    have h : ¬ (([11, 2, 9, 2, 15].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t4 : terms 6 4 = [11, 2, 9, 2, 15, 6] := by
    rw [terms_succ, t3, nx3]
    rfl
  have nx4 : next [11, 2, 9, 2, 15, 6] = 9 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [11, 2, 9, 2, 15, 6] ∧ Odd (6 + p) ∧ 1 < 6 + p ∧ ¬ (6 + p).Prime} = 3 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t5 : terms 6 5 = [11, 2, 9, 2, 15, 6, 9] := by
    rw [terms_succ, t4, nx4]
    rfl
  have nx5 : next [11, 2, 9, 2, 15, 6, 9] = 6 := by
    rw [next]
    have h : ¬ (([11, 2, 9, 2, 15, 6, 9].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t6 : terms 6 6 = [11, 2, 9, 2, 15, 6, 9, 6] := by
    rw [terms_succ, t5, nx5]
    rfl
  have nx6 : next [11, 2, 9, 2, 15, 6, 9, 6] = 25 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [11, 2, 9, 2, 15, 6, 9, 6] ∧ Odd (6 + p) ∧ 1 < 6 + p ∧ ¬ (6 + p).Prime} = 19 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t7 : terms 6 7 = [11, 2, 9, 2, 15, 6, 9, 6, 25] := by
    rw [terms_succ, t6, nx6]
    rfl
  have nx7 : next [11, 2, 9, 2, 15, 6, 9, 6, 25] = 16 := by
    rw [next]
    have h : ¬ (([11, 2, 9, 2, 15, 6, 9, 6, 25].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t8 : terms 6 8 = [11, 2, 9, 2, 15, 6, 9, 6, 25, 16] := by
    rw [terms_succ, t7, nx7]
    rfl
  have nx8 : next [11, 2, 9, 2, 15, 6, 9, 6, 25, 16] = 21 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [11, 2, 9, 2, 15, 6, 9, 6, 25, 16] ∧ Odd (16 + p) ∧ 1 < 16 + p ∧ ¬ (16 + p).Prime} = 5 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t9 : terms 6 9 = [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21] := by
    rw [terms_succ, t8, nx8]
    rfl
  have nx9 : next [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21] = 4 := by
    rw [next]
    have h : ¬ (([11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t10 : terms 6 10 = [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4] := by
    rw [terms_succ, t9, nx9]
    rfl
  have nx10 : next [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4] = 15 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4] ∧ Odd (4 + p) ∧ 1 < 4 + p ∧ ¬ (4 + p).Prime} = 11 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t11 : terms 6 11 = [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15] := by
    rw [terms_succ, t10, nx10]
    rfl
  have nx11 : next [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15] = 6 := by
    rw [next]
    have h : ¬ (([11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t12 : terms 6 12 = [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6] := by
    rw [terms_succ, t11, nx11]
    rfl
  have nx12 : next [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6] = 35 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6] ∧ Odd (6 + p) ∧ 1 < 6 + p ∧ ¬ (6 + p).Prime} = 29 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t13 : terms 6 13 = [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35] := by
    rw [terms_succ, t12, nx12]
    rfl
  have nx13 : next [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35] = 20 := by
    rw [next]
    have h : ¬ (([11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t14 : terms 6 14 = [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20] := by
    rw [terms_succ, t13, nx13]
    rfl
  have nx14 : next [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20] = 51 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20] ∧ Odd (20 + p) ∧ 1 < 20 + p ∧ ¬ (20 + p).Prime} = 31 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t15 : terms 6 15 = [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51] := by
    rw [terms_succ, t14, nx14]
    rfl
  have nx15 : next [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51] = 16 := by
    rw [next]
    have h : ¬ (([11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t16 : terms 6 16 = [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16] := by
    rw [terms_succ, t15, nx15]
    rfl
  have nx16 : next [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16] = 33 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16] ∧ Odd (16 + p) ∧ 1 < 16 + p ∧ ¬ (16 + p).Prime} = 17 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t17 : terms 6 17 = [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33] := by
    rw [terms_succ, t16, nx16]
    rfl
  have nx17 : next [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33] = 18 := by
    rw [next]
    have h : ¬ (([11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t18 : terms 6 18 = [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18] := by
    rw [terms_succ, t17, nx17]
    rfl
  have nx18 : next [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18] = 55 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18] ∧ Odd (18 + p) ∧ 1 < 18 + p ∧ ¬ (18 + p).Prime} = 37 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t19 : terms 6 19 = [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55] := by
    rw [terms_succ, t18, nx18]
    rfl
  have nx19 : next [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55] = 22 := by
    rw [next]
    have h : ¬ (([11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t20 : terms 6 20 = [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22] := by
    rw [terms_succ, t19, nx19]
    rfl
  have nx20 : next [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22] = 45 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22] ∧ Odd (22 + p) ∧ 1 < 22 + p ∧ ¬ (22 + p).Prime} = 23 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t21 : terms 6 21 = [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45] := by
    rw [terms_succ, t20, nx20]
    rfl
  have nx21 : next [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45] = 10 := by
    rw [next]
    have h : ¬ (([11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t22 : terms 6 22 = [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10] := by
    rw [terms_succ, t21, nx21]
    rfl
  have nx22 : next [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10] = 51 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10] ∧ Odd (10 + p) ∧ 1 < 10 + p ∧ ¬ (10 + p).Prime} = 41 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t23 : terms 6 23 = [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51] := by
    rw [terms_succ, t22, nx22]
    rfl
  have nx23 : next [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51] = 6 := by
    rw [next]
    have h : ¬ (([11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t24 : terms 6 24 = [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6] := by
    rw [terms_succ, t23, nx23]
    rfl
  have nx24 : next [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6] = 49 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6] ∧ Odd (6 + p) ∧ 1 < 6 + p ∧ ¬ (6 + p).Prime} = 43 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t25 : terms 6 25 = [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6, 49] := by
    rw [terms_succ, t24, nx24]
    rfl
  have nx25 : next [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6, 49] = 2 := by
    rw [next]
    have h : ¬ (([11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6, 49].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t26 : terms 6 26 = [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6, 49, 2] := by
    rw [terms_succ, t25, nx25]
    rfl
  have nx26 : next [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6, 49, 2] = 49 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6, 49, 2] ∧ Odd (2 + p) ∧ 1 < 2 + p ∧ ¬ (2 + p).Prime} = 47 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t27 : terms 6 27 = [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6, 49, 2, 49] := by
    rw [terms_succ, t26, nx26]
    rfl
  have nx27 : next [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6, 49, 2, 49] = 0 := by
    rw [next]
    have h : ¬ (([11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6, 49, 2, 49].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t28 : terms 6 28 = [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6, 49, 2, 49, 0] := by
    rw [terms_succ, t27, nx27]
    rfl
  have nx28 : next [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6, 49, 2, 49, 0] = 0 := by
    rw [next]
    norm_num
    have hs : {p : ℕ | p.Prime ∧ p ∉ used [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6, 49, 2, 49, 0] ∧ Odd p ∧ 1 < p ∧ ¬ p.Prime} = (∅ : Set ℕ) := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hp.2.2.2.2 hp.1
    simp [hs]
  have t29 : terms 6 29 = [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6, 49, 2, 49, 0, 0] := by
    rw [terms_succ, t28, nx28]
    rfl
  have nx29 : next [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6, 49, 2, 49, 0, 0] = 49 := by
    rw [next]
    have h : ¬ (([11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6, 49, 2, 49, 0, 0].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t30 : terms 6 30 = [11, 2, 9, 2, 15, 6, 9, 6, 25, 16, 21, 4, 15, 6, 35, 20, 51, 16, 33, 18, 55, 22, 45, 10, 51, 6, 49, 2, 49, 0, 0, 49] := by
    rw [terms_succ, t29, nx29]
    rfl
  refine ⟨30, by norm_num, ?_⟩
  rw [b, t30]
  norm_num

set_option maxHeartbeats 4000000 in
lemma base7 : ∃ m : ℕ, 1 ≤ m ∧ b 7 m = 0 := by
  have t0 : terms 7 0 = [13, 2] := rfl
  have nx0 : next [13, 2] = 9 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [13, 2] ∧ Odd (2 + p) ∧ 1 < 2 + p ∧ ¬ (2 + p).Prime} = 7 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t1 : terms 7 1 = [13, 2, 9] := by
    rw [terms_succ, t0, nx0]
    rfl
  have nx1 : next [13, 2, 9] = 4 := by
    rw [next]
    have h : ¬ (([13, 2, 9].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t2 : terms 7 2 = [13, 2, 9, 4] := by
    rw [terms_succ, t1, nx1]
    rfl
  have nx2 : next [13, 2, 9, 4] = 9 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [13, 2, 9, 4] ∧ Odd (4 + p) ∧ 1 < 4 + p ∧ ¬ (4 + p).Prime} = 5 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t3 : terms 7 3 = [13, 2, 9, 4, 9] := by
    rw [terms_succ, t2, nx2]
    rfl
  have nx3 : next [13, 2, 9, 4, 9] = 0 := by
    rw [next]
    have h : ¬ (([13, 2, 9, 4, 9].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t4 : terms 7 4 = [13, 2, 9, 4, 9, 0] := by
    rw [terms_succ, t3, nx3]
    rfl
  have nx4 : next [13, 2, 9, 4, 9, 0] = 0 := by
    rw [next]
    norm_num
    have hs : {p : ℕ | p.Prime ∧ p ∉ used [13, 2, 9, 4, 9, 0] ∧ Odd p ∧ 1 < p ∧ ¬ p.Prime} = (∅ : Set ℕ) := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hp.2.2.2.2 hp.1
    simp [hs]
  have t5 : terms 7 5 = [13, 2, 9, 4, 9, 0, 0] := by
    rw [terms_succ, t4, nx4]
    rfl
  have nx5 : next [13, 2, 9, 4, 9, 0, 0] = 9 := by
    rw [next]
    have h : ¬ (([13, 2, 9, 4, 9, 0, 0].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t6 : terms 7 6 = [13, 2, 9, 4, 9, 0, 0, 9] := by
    rw [terms_succ, t5, nx5]
    rfl
  refine ⟨6, by norm_num, ?_⟩
  rw [b, t6]
  norm_num

set_option maxHeartbeats 4000000 in
lemma base8 : ∃ m : ℕ, 1 ≤ m ∧ b 8 m = 0 := by
  have t0 : terms 8 0 = [15, 2] := rfl
  have nx0 : next [15, 2] = 9 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [15, 2] ∧ Odd (2 + p) ∧ 1 < 2 + p ∧ ¬ (2 + p).Prime} = 7 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t1 : terms 8 1 = [15, 2, 9] := by
    rw [terms_succ, t0, nx0]
    rfl
  have nx1 : next [15, 2, 9] = 6 := by
    rw [next]
    have h : ¬ (([15, 2, 9].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t2 : terms 8 2 = [15, 2, 9, 6] := by
    rw [terms_succ, t1, nx1]
    rfl
  have nx2 : next [15, 2, 9, 6] = 9 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [15, 2, 9, 6] ∧ Odd (6 + p) ∧ 1 < 6 + p ∧ ¬ (6 + p).Prime} = 3 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t3 : terms 8 3 = [15, 2, 9, 6, 9] := by
    rw [terms_succ, t2, nx2]
    rfl
  have nx3 : next [15, 2, 9, 6, 9] = 0 := by
    rw [next]
    have h : ¬ (([15, 2, 9, 6, 9].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t4 : terms 8 4 = [15, 2, 9, 6, 9, 0] := by
    rw [terms_succ, t3, nx3]
    rfl
  have nx4 : next [15, 2, 9, 6, 9, 0] = 0 := by
    rw [next]
    norm_num
    have hs : {p : ℕ | p.Prime ∧ p ∉ used [15, 2, 9, 6, 9, 0] ∧ Odd p ∧ 1 < p ∧ ¬ p.Prime} = (∅ : Set ℕ) := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hp.2.2.2.2 hp.1
    simp [hs]
  have t5 : terms 8 5 = [15, 2, 9, 6, 9, 0, 0] := by
    rw [terms_succ, t4, nx4]
    rfl
  have nx5 : next [15, 2, 9, 6, 9, 0, 0] = 9 := by
    rw [next]
    have h : ¬ (([15, 2, 9, 6, 9, 0, 0].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t6 : terms 8 6 = [15, 2, 9, 6, 9, 0, 0, 9] := by
    rw [terms_succ, t5, nx5]
    rfl
  refine ⟨6, by norm_num, ?_⟩
  rw [b, t6]
  norm_num

set_option maxHeartbeats 4000000 in
lemma base9 : ∃ m : ℕ, 1 ≤ m ∧ b 9 m = 0 := by
  have t0 : terms 9 0 = [17, 2] := rfl
  have nx0 : next [17, 2] = 9 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [17, 2] ∧ Odd (2 + p) ∧ 1 < 2 + p ∧ ¬ (2 + p).Prime} = 7 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t1 : terms 9 1 = [17, 2, 9] := by
    rw [terms_succ, t0, nx0]
    rfl
  have nx1 : next [17, 2, 9] = 8 := by
    rw [next]
    have h : ¬ (([17, 2, 9].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t2 : terms 9 2 = [17, 2, 9, 8] := by
    rw [terms_succ, t1, nx1]
    rfl
  have nx2 : next [17, 2, 9, 8] = 21 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [17, 2, 9, 8] ∧ Odd (8 + p) ∧ 1 < 8 + p ∧ ¬ (8 + p).Prime} = 13 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t3 : terms 9 3 = [17, 2, 9, 8, 21] := by
    rw [terms_succ, t2, nx2]
    rfl
  have nx3 : next [17, 2, 9, 8, 21] = 12 := by
    rw [next]
    have h : ¬ (([17, 2, 9, 8, 21].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t4 : terms 9 4 = [17, 2, 9, 8, 21, 12] := by
    rw [terms_succ, t3, nx3]
    rfl
  have nx4 : next [17, 2, 9, 8, 21, 12] = 15 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [17, 2, 9, 8, 21, 12] ∧ Odd (12 + p) ∧ 1 < 12 + p ∧ ¬ (12 + p).Prime} = 3 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t5 : terms 9 5 = [17, 2, 9, 8, 21, 12, 15] := by
    rw [terms_succ, t4, nx4]
    rfl
  have nx5 : next [17, 2, 9, 8, 21, 12, 15] = 6 := by
    rw [next]
    have h : ¬ (([17, 2, 9, 8, 21, 12, 15].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t6 : terms 9 6 = [17, 2, 9, 8, 21, 12, 15, 6] := by
    rw [terms_succ, t5, nx5]
    rfl
  have nx6 : next [17, 2, 9, 8, 21, 12, 15, 6] = 25 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [17, 2, 9, 8, 21, 12, 15, 6] ∧ Odd (6 + p) ∧ 1 < 6 + p ∧ ¬ (6 + p).Prime} = 19 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t7 : terms 9 7 = [17, 2, 9, 8, 21, 12, 15, 6, 25] := by
    rw [terms_succ, t6, nx6]
    rfl
  have nx7 : next [17, 2, 9, 8, 21, 12, 15, 6, 25] = 10 := by
    rw [next]
    have h : ¬ (([17, 2, 9, 8, 21, 12, 15, 6, 25].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t8 : terms 9 8 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10] := by
    rw [terms_succ, t7, nx7]
    rfl
  have nx8 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10] = 15 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [17, 2, 9, 8, 21, 12, 15, 6, 25, 10] ∧ Odd (10 + p) ∧ 1 < 10 + p ∧ ¬ (10 + p).Prime} = 5 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t9 : terms 9 9 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15] := by
    rw [terms_succ, t8, nx8]
    rfl
  have nx9 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15] = 10 := by
    rw [next]
    have h : ¬ (([17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t10 : terms 9 10 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10] := by
    rw [terms_succ, t9, nx9]
    rfl
  have nx10 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10] = 21 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10] ∧ Odd (10 + p) ∧ 1 < 10 + p ∧ ¬ (10 + p).Prime} = 11 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t11 : terms 9 11 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21] := by
    rw [terms_succ, t10, nx10]
    rfl
  have nx11 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21] = 6 := by
    rw [next]
    have h : ¬ (([17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t12 : terms 9 12 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6] := by
    rw [terms_succ, t11, nx11]
    rfl
  have nx12 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6] = 35 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6] ∧ Odd (6 + p) ∧ 1 < 6 + p ∧ ¬ (6 + p).Prime} = 29 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t13 : terms 9 13 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35] := by
    rw [terms_succ, t12, nx12]
    rfl
  have nx13 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35] = 14 := by
    rw [next]
    have h : ¬ (([17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t14 : terms 9 14 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14] := by
    rw [terms_succ, t13, nx13]
    rfl
  have nx14 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14] = 45 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14] ∧ Odd (14 + p) ∧ 1 < 14 + p ∧ ¬ (14 + p).Prime} = 31 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t15 : terms 9 15 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45] := by
    rw [terms_succ, t14, nx14]
    rfl
  have nx15 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45] = 10 := by
    rw [next]
    have h : ¬ (([17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t16 : terms 9 16 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10] := by
    rw [terms_succ, t15, nx15]
    rfl
  have nx16 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10] = 27 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10] ∧ Odd (10 + p) ∧ 1 < 10 + p ∧ ¬ (10 + p).Prime} = 17 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t17 : terms 9 17 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27] := by
    rw [terms_succ, t16, nx16]
    rfl
  have nx17 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27] = 18 := by
    rw [next]
    have h : ¬ (([17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t18 : terms 9 18 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18] := by
    rw [terms_succ, t17, nx17]
    rfl
  have nx18 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18] = 55 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18] ∧ Odd (18 + p) ∧ 1 < 18 + p ∧ ¬ (18 + p).Prime} = 37 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t19 : terms 9 19 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55] := by
    rw [terms_succ, t18, nx18]
    rfl
  have nx19 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55] = 28 := by
    rw [next]
    have h : ¬ (([17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t20 : terms 9 20 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28] := by
    rw [terms_succ, t19, nx19]
    rfl
  have nx20 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28] = 51 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28] ∧ Odd (28 + p) ∧ 1 < 28 + p ∧ ¬ (28 + p).Prime} = 23 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t21 : terms 9 21 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51] := by
    rw [terms_succ, t20, nx20]
    rfl
  have nx21 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51] = 4 := by
    rw [next]
    have h : ¬ (([17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t22 : terms 9 22 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4] := by
    rw [terms_succ, t21, nx21]
    rfl
  have nx22 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4] = 45 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4] ∧ Odd (4 + p) ∧ 1 < 4 + p ∧ ¬ (4 + p).Prime} = 41 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t23 : terms 9 23 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45] := by
    rw [terms_succ, t22, nx22]
    rfl
  have nx23 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45] = 6 := by
    rw [next]
    have h : ¬ (([17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t24 : terms 9 24 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6] := by
    rw [terms_succ, t23, nx23]
    rfl
  have nx24 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6] = 49 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6] ∧ Odd (6 + p) ∧ 1 < 6 + p ∧ ¬ (6 + p).Prime} = 43 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t25 : terms 9 25 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49] := by
    rw [terms_succ, t24, nx24]
    rfl
  have nx25 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49] = 4 := by
    rw [next]
    have h : ¬ (([17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t26 : terms 9 26 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4] := by
    rw [terms_succ, t25, nx25]
    rfl
  have nx26 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4] = 51 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4] ∧ Odd (4 + p) ∧ 1 < 4 + p ∧ ¬ (4 + p).Prime} = 47 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t27 : terms 9 27 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51] := by
    rw [terms_succ, t26, nx26]
    rfl
  have nx27 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51] = 2 := by
    rw [next]
    have h : ¬ (([17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t28 : terms 9 28 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2] := by
    rw [terms_succ, t27, nx27]
    rfl
  have nx28 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2] = 55 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2] ∧ Odd (2 + p) ∧ 1 < 2 + p ∧ ¬ (2 + p).Prime} = 53 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t29 : terms 9 29 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55] := by
    rw [terms_succ, t28, nx28]
    rfl
  have nx29 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55] = 4 := by
    rw [next]
    have h : ¬ (([17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t30 : terms 9 30 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4] := by
    rw [terms_succ, t29, nx29]
    rfl
  have nx30 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4] = 63 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4] ∧ Odd (4 + p) ∧ 1 < 4 + p ∧ ¬ (4 + p).Prime} = 59 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t31 : terms 9 31 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63] := by
    rw [terms_succ, t30, nx30]
    rfl
  have nx31 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63] = 8 := by
    rw [next]
    have h : ¬ (([17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t32 : terms 9 32 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8] := by
    rw [terms_succ, t31, nx31]
    rfl
  have nx32 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8] = 69 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8] ∧ Odd (8 + p) ∧ 1 < 8 + p ∧ ¬ (8 + p).Prime} = 61 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t33 : terms 9 33 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69] := by
    rw [terms_succ, t32, nx32]
    rfl
  have nx33 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69] = 6 := by
    rw [next]
    have h : ¬ (([17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t34 : terms 9 34 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6] := by
    rw [terms_succ, t33, nx33]
    rfl
  have nx34 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6] = 77 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6] ∧ Odd (6 + p) ∧ 1 < 6 + p ∧ ¬ (6 + p).Prime} = 71 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t35 : terms 9 35 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77] := by
    rw [terms_succ, t34, nx34]
    rfl
  have nx35 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77] = 8 := by
    rw [next]
    have h : ¬ (([17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t36 : terms 9 36 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8] := by
    rw [terms_succ, t35, nx35]
    rfl
  have nx36 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8] = 75 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8] ∧ Odd (8 + p) ∧ 1 < 8 + p ∧ ¬ (8 + p).Prime} = 67 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t37 : terms 9 37 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8, 75] := by
    rw [terms_succ, t36, nx36]
    rfl
  have nx37 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8, 75] = 2 := by
    rw [next]
    have h : ¬ (([17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8, 75].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t38 : terms 9 38 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8, 75, 2] := by
    rw [terms_succ, t37, nx37]
    rfl
  have nx38 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8, 75, 2] = 75 := by
    rw [next]
    norm_num
    have hs : sInf {p : ℕ | p.Prime ∧ p ∉ used [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8, 75, 2] ∧ Odd (2 + p) ∧ 1 < 2 + p ∧ ¬ (2 + p).Prime} = 73 := by
      apply sInf_eq_of
      · decide
      · intro m hm
        interval_cases m <;> decide
    rw [hs]
  have t39 : terms 9 39 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8, 75, 2, 75] := by
    rw [terms_succ, t38, nx38]
    rfl
  have nx39 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8, 75, 2, 75] = 0 := by
    rw [next]
    have h : ¬ (([17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8, 75, 2, 75].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t40 : terms 9 40 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8, 75, 2, 75, 0] := by
    rw [terms_succ, t39, nx39]
    rfl
  have nx40 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8, 75, 2, 75, 0] = 0 := by
    rw [next]
    norm_num
    have hs : {p : ℕ | p.Prime ∧ p ∉ used [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8, 75, 2, 75, 0] ∧ Odd p ∧ 1 < p ∧ ¬ p.Prime} = (∅ : Set ℕ) := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hp.2.2.2.2 hp.1
    simp [hs]
  have t41 : terms 9 41 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8, 75, 2, 75, 0, 0] := by
    rw [terms_succ, t40, nx40]
    rfl
  have nx41 : next [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8, 75, 2, 75, 0, 0] = 75 := by
    rw [next]
    have h : ¬ (([17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8, 75, 2, 75, 0, 0].length + 1) % 2 = 1) := by decide
    rw [if_neg h]
    norm_num
  have t42 : terms 9 42 = [17, 2, 9, 8, 21, 12, 15, 6, 25, 10, 15, 10, 21, 6, 35, 14, 45, 10, 27, 18, 55, 28, 51, 4, 45, 6, 49, 4, 51, 2, 55, 4, 63, 8, 69, 6, 77, 8, 75, 2, 75, 0, 0, 75] := by
    rw [terms_succ, t41, nx41]
    rfl
  refine ⟨42, by norm_num, ?_⟩
  rw [b, t42]
  norm_num


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397755.main := by
  intro hodd heven n hn
  by_cases h : n ≤ 9
  · interval_cases n
    exact base1
    exact base2
    exact base3
    exact base4
    exact base5
    exact base6
    exact base7
    exact base8
    exact base9
  · have h10 : 10 ≤ n := by omega
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · exact heven n h10 h0
    · exact hodd n h10 h1

end OMA.R_oeis_a397755_R1
