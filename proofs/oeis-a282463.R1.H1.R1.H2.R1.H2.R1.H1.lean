import OMAReductions.R_oeis_a282463_R1_H1_R1_H2_R1_H2_R1

-- Step oeis-a282463.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a282463.R1.H1.R1.H2.R1.H2.R1
-- Credit: @bdolan02
-- Source: https://oeis.org/A282463 (Zhi-Wei Sun), statement by @JeremyDevs.
-- Finite classification and exception list by @MonMothma1ABY in
-- https://github.com/lefttosolve2/open-math-agents/pull/379736.
-- Periodic masks adapted from @jeremymccartycollective-ai in
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a271169.R1.H1.R1.H1.R1.lean
-- For the shift-and-union method see @StarrySky123123's fifth-power proof
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a271169.R1.H2.R1.H1.lean

namespace QuarticCover

-- Shift a set of possible sums by each f j, j < k, and take the union.
private def extend (b : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => (b <<< f k) ||| extend b f k

private theorem extractBit {b k n : ℕ} {f : ℕ → ℕ}
    (h : (extend b f k).testBit n = true) :
    ∃ j r : ℕ, b.testBit r = true ∧ n = r + f j := by
  induction k with
  | zero => simp [extend] at h
  | succ k ih =>
    rw [extend, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨k, n - f k, h.2, by omega⟩
    · exact ih h

private def pair := extend (extend 1 (· ^ 2) 512) (· ^ 2) 512
private def family (c k : ℕ) := extend pair (fun j => c * (j+1)^4) k

private theorem hit {c k n : ℕ} (h : (family c k).testBit n = true)
    (exclude : ∀ u z w : ℕ, 0 < u → n ≠ c*u^4 + z^2 + w^2) : False := by
  unfold family pair at h
  obtain ⟨j, r, hr, e⟩ := extractBit h
  obtain ⟨z, s, hs, e'⟩ := extractBit hr
  obtain ⟨w, t, ht, e''⟩ := extractBit hs
  change (2^0 : ℕ).testBit t = true at ht
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at ht
  exact exclude (j+1) z w (by omega) (by omega)

-- Bits for the explicitly listed exceptions.
private def listed : List ℕ → ℕ
  | [] => 0
  | j :: js => 2 ^ j ||| listed js

private theorem in_list {js : List ℕ} {n : ℕ} (h : (listed js).testBit n = true) :
    n ∈ js := by
  induction js with
  | nil => simp [listed] at h
  | cons j js ih =>
    rw [listed, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
    exact List.mem_cons.mpr (h.imp Eq.symm ih)

-- A 32-bit word containing all residues outside the two required classes.
private def skip : ℕ := 1735882615
private def outside (n : ℕ) : Prop := n % 4 ≠ 3 ∧ n % 32 ≠ 28

private theorem skip_sound (n : ℕ) (h : skip.testBit n = true) : outside n := by
  by_cases hn : n < 32
  · unfold outside
    interval_cases n <;> revert h <;> decide
  · have hf : skip.testBit n = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (show skip < 2 ^ 32 by decide)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hf] at h

private def twice (s b : ℕ) := b ||| (b <<< s)

private theorem twice_sound {s b : ℕ} (hs : s % 32 = 0)
    (ih : ∀ n, b.testBit n = true → outside n) :
    ∀ n, (twice s b).testBit n = true → outside n := by
  intro n h
  rw [twice, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · exact ih n h
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    have ho := ih _ h.2
    unfold outside at ho ⊢
    omega

private def ignored :=
  twice 131072 (twice 65536 (twice 32768 (twice 16384 (twice 8192 (twice 4096
    (twice 2048 (twice 1024 (twice 512 (twice 256 (twice 128 (twice 64 (twice 32 skip))))))))))))

private theorem ignored_sound : ∀ n, ignored.testBit n = true → outside n := by
  unfold ignored
  repeat apply twice_sound (by decide)
  exact skip_sound

private def exceptions : List ℕ :=
  [143,715,1151,3571,3911,5843,7707,12476,14951,17783,19751,82587,134747]

-- For c = 2, 10, 50 the last positive u below the cutoff is 19, 12, 8.
private def low := (1 <<< 262144 : ℕ) - 1

private theorem low_bit {n k : ℕ} (hn : n < k) : ((1 <<< k : ℕ) - 1).testBit n = true := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true hn]

set_option maxRecDepth 4096 in
private theorem certificate :
    (family 2 19 ||| family 10 12 ||| family 50 8 ||| ignored ||| listed exceptions)
      &&& low = low := by
  decide +kernel

end QuarticCover

open QuarticCover in
theorem OMA.solution : OMA.R_oeis_a282463_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hn residue h2 h10 h50
  have one : low.testBit n = true := low_bit hn
  have h := congrArg (fun m : ℕ => m.testBit n) certificate
  rw [Nat.testBit_and, one, Bool.and_true] at h
  simp only [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with (((a | b) | c) | d) | e
  · exact (hit a h2).elim
  · exact (hit b h10).elim
  · exact (hit c h50).elim
  · have ho := ignored_sound n d
    exact (residue.elim ho.1 ho.2).elim
  · exact in_list e
