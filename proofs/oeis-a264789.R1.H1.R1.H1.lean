import OMAReductions.R_oeis_a264789_R1_H1_R1
open OMA.S_oeis_a264789
open OMA.R_oeis_a264789_R1 (T_odd_eq_sqrt_add_one)
private def t (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else Nat.sqrt (3*x^2)+1

private def count (n k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun j => Even (t^[j] n))).card

private def search (k x c : ℕ) : ℕ → Bool
  | 0 => false
  | f+1 =>
    let d := c + (1 - x%2)
    decide (39*(k+1) ≤ 88*d) || search (k+1) (t x) d f

private theorem count_add (n k : ℕ) :
    count n (k+1) = if (t^[k] n)%2=0 then count n k + 1 else count n k := by
  unfold count
  rw [Finset.range_add_one, Finset.filter_insert]
  simp only [Nat.even_iff]
  split
  · rw [Finset.card_insert_of_notMem]
    simp
  · rfl

private theorem search_correct (n k fuel : ℕ)
    (h : search k (t^[k] n) (count n k) fuel = true) :
    ∃ l : ℕ, 1 ≤ l ∧ 39*l ≤ 88*count n l := by
  induction fuel generalizing k with
  | zero => simp [search] at h
  | succ f ih =>
    have ed : count n k + (1 - (t^[k] n)%2) = count n (k+1) := by
      rw [count_add]
      split <;> omega
    rw [search, Bool.or_eq_true, decide_eq_true_eq, ed] at h
    rcases h with h|h
    · exact ⟨k+1, by omega, h⟩
    · apply ih (k+1)
      rw [Function.iterate_succ_apply']
      exact h

private def check : ℕ → Bool
  | 0 => true
  | i+1 => search 0 (1001+2*i) 0 130 && check i

private theorem checked : check 500 = true := by decide +kernel

private theorem lookup (i len : ℕ) (hi : i < len) (h : check len = true) :
    search 0 (1001+2*i) 0 130 = true := by
  induction len with
  | zero => omega
  | succ n ih =>
    rw [check, Bool.and_eq_true] at h
    by_cases he : i = n
    · subst i; exact h.1
    · exact ih (by omega) h.2

private theorem eqT : t = T := by
  funext x
  unfold t
  by_cases h : Even x
  · simp [T, h, Nat.even_iff.mp h]
  · rw [T_odd_eq_sqrt_add_one h, if_neg (mt Nat.even_iff.mpr h)]

theorem OMA.solution : OMA.R_oeis_a264789_R1_H1_R1.H1 := by
  intro n lo hi
  by_cases he : Even n
  · refine ⟨1, le_rfl, ?_⟩
    simp [Finset.filter_singleton, he]
  have ho : n%2 = 1 := by rw [Nat.even_iff] at he; omega
  have h := lookup ((n-1001)/2) 500 (by omega) checked
  rw [show 1001+2*((n-1001)/2)=n by omega] at h
  have e := search_correct n 0 130 h
  unfold count at e
  rw [eqT] at e
  exact e
