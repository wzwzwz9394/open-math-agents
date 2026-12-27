import OMAReductions.R_OeisA109671_conjecture_R2_H1_R1

/-!
# A fivefold copy of each finite segment of A109671

Daniel Larsen, Focusing Sequences and Self-Similarity, Fibonacci Quarterly 58
(2020), p. 237, supplies the seed 2268. The reduction proves the general
focusing criterion. Here a running bound checks all its inequalities at once.
-/

-- Credit: @czm111111
-- Shorter proof by @wcwishson

namespace OMA.Fivefold

open OeisA109671 Finset

private def step (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  if n < 2 then n else if n % 2 = 0 then f (n/2) else
    let x := f (n-2)
    let y := f ((n-1)/2)
    if x > y then x-y else x+y

private def readAt (t n : ℕ) : ℕ := (t >>> (8*n)) % 256

-- Store one byte per term. The subsequent test verifies the decoded
-- recurrence, so correctness does not assume the absence of overflow.
private def table : ℕ := Nat.rec 0 (fun n t => t + (step n (readAt t) <<< (8*n))) 2269

private def value := readAt table

private def need (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => max (2*f (n+1)-2) (need f n - f (n+1))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem test :
    (List.range 2269).all (fun n => decide (value n = step n value)) = true ∧
    value 2268 = 4 ∧ need value 2267 = 0 := by
  decide +kernel

private lemma agrees {n : ℕ} (h : n < 2269) : a n = value n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have eq := of_decide_eq_true (List.all_eq_true.mp test.1 n (List.mem_range.mpr h))
    rw [eq, a.eq_def]
    dsimp only [step]
    by_cases small : n < 2
    · interval_cases n <;> rfl
    rw [if_neg (by omega), if_neg (by omega), if_neg small,
      ih (n/2) (by omega) (by omega), ih (n-2) (by omega) (by omega),
      ih ((n-1)/2) (by omega) (by omega)]

-- Reading the recurrence for need backwards bounds every term by the
-- budget available in its suffix. This is precisely the focus hypothesis.
private lemma focus (i : ℕ) (hi : i < 2268-1) :
    2 * a (2268-(i+1)) ≤ (∑ t ∈ range i, a (2268-(t+1))) + 2 := by
  have back : need value (2267-i) ≤ ∑ t ∈ range i, a (2268-(t+1)) := by
    induction i with
    | zero => simp [test.2.2]
    | succ i ih =>
      have b := ih (by omega)
      rw [show 2267-i = 2267-(i+1)+1 by omega, need, max_le_iff] at b
      rw [sum_range_succ, agrees (by omega),
        show 2268-(i+1) = 2267-(i+1)+1 by omega]
      exact Nat.sub_le_iff_le_add.mp b.2
  rw [show 2267-i = 2267-(i+1)+1 by omega, need, max_le_iff] at back
  rw [agrees (by omega),show 2268-(i+1) = 2267-(i+1)+1 by omega]
  exact Nat.sub_le_iff_le_add.mp back.1

end OMA.Fivefold

open OMA.Fivefold

theorem OMA.solution : OMA.R_OeisA109671_conjecture_R2_H1_R1.H1 := by
  apply OMA.R_OeisA109671_conjecture_R2_H1_R1.similarOfFocus
    (n := 2268) (p := 5) (by decide) (by decide) (by decide)
  · rw [agrees (by decide), test.2.1]
  · exact focus
