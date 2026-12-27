import OMAReductions.R_oeis_a186254_R1_H2_R1_H2_R1

-- Step oeis-a186254.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a186254.R1.H2.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ j n : ℕ, j ≤ 300 → 2 ≤ j → j < n → u 2 n = 0 →     (∀ k, j ≤ k → k < n → u 2 k ≠ 0 ∧ Nat.gcd (u 2 k) (2 * k + 1) = 1) →     u 2 (j - 1) ≠ 0 → Nat.gcd (u 2 (j - 1)) (2 * j - 1) ≠ 1 →     2 * j < (u 2 j) ^ 2

-- Related forward scan for the zero case:
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a186254.R1.H2.R1.H1.R1.H1.lean
-- Recurrence of Benoit Cloitre, https://oeis.org/A186254

/-!
We can omit all the hypotheses about the subsequent descent. Starting at
index 2 with input 1, there are only three nontrivial drops from a nonzero
input through index 300. We check the index and output of each such drop.
-/

namespace Drop186254
open OMA.S_oeis_a186254

def step (k x : ℕ) : ℕ := Int.natAbs ((x : ℤ) - (Nat.gcd x (2*k-1) : ℤ))

def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | len+1, k, x =>
    let y := step k x
    decide (x = 0 ∨ Nat.gcd x (2*k-1) = 1 ∨
      (k = 32 ∧ y = 42) ∨ (k = 238 ∧ y = 418) ∨ (k = 241 ∧ y = 403)) &&
    scan len (k+1) y

theorem classify (len k : ℕ) (hk : 2 ≤ k) (h : scan len k (u 2 (k-1)) = true)
    (j : ℕ) (hj : k ≤ j) (ht : j < k+len) (hx : u 2 (j-1) ≠ 0)
    (hg : Nat.gcd (u 2 (j-1)) (2*j-1) ≠ 1) :
    (j = 32 ∧ u 2 j = 42) ∨ (j = 238 ∧ u 2 j = 418) ∨ (j = 241 ∧ u 2 j = 403) := by
  induction len generalizing k with
  | zero => omega
  | succ len ih =>
    have hs : step k (u 2 (k-1)) = u 2 k := by
      obtain ⟨r, rfl⟩ : ∃ r, k = r+2 := ⟨k-2, by omega⟩
      rfl
    simp only [scan, hs, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases he : k = j
    · subst k
      exact (h.1.resolve_left hx).resolve_left hg
    · exact ih (k+1) (by omega) (by simpa only [Nat.add_sub_cancel] using h.2)
        (by omega) (by omega)

set_option maxRecDepth 6000 in
theorem checked : scan 299 2 (u 2 (2-1)) = true := by decide +kernel

end Drop186254

theorem OMA.solution : OMA.R_oeis_a186254_R1_H2_R1_H2_R1.H1 := by
  intro j _ hj hj' _ _ _ hx hg
  rcases Drop186254.classify 299 2 le_rfl Drop186254.checked j hj' (by omega) hx hg with
    ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h] <;> decide
