import OMAStatements.S_oeis_a297444

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297444.lean#L8-L13 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297444.lean#L16-L23 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297444.lean#L26-L63 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297444.lean#L65-L69 (via LTS Wiki)
-- Credit: @STARDUSTLC666
-- Functional induction adapted from the A297556 shortening of @bnb9001's original Lean proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297556.lean#L3-L31
-- Every least positive-threshold witness ends in 0. Appending 20 gives the maximal drop.
open OMA.S_oeis_a297444

private def b : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 6
  | n + 3 => 9 * b (n+1) + 6

theorem OMA.solution : type_of% @OMA.S_oeis_a297444.main := by
  have step x (h : 2 < x) : downVar x = x / 3 % 3 - x % 3 + downVar (x / 3) := by
    unfold downVar
    rw [Nat.digits_def', Nat.digits_def'] <;> first | rfl | omega
  have small : ∀ x < 9, downVar x ≤ x / 3 := by decide
  have last n : b (n+1) % 3 = 0 := by
    rcases n with _ | _ | n <;> simp [b] <;> omega
  have c n : (0 < b n ∧ downVar (b n) = n) ∧ ∀ x, 0 < x → n ≤ downVar x → b n ≤ x := by
    induction n using b.induct with
    | case4 n i =>
      have e y (h : y = b (n+1)) : downVar y = n+1 ∧ y % 3 = 0 := by
        rw [h]
        exact ⟨i.1.2, last n⟩
      have k x : _ ∧ _ ∧ _ ∧ _ ∧ _ :=
        ⟨step x, step (x / 3), e (x / 3 / 3), i.2 (x / 3 / 3), small x⟩
      unfold b
      exact ⟨by have := k (9 * b (n+1) + 6); omega, fun x _ _ => by have := k x; omega⟩
    | _ => exact ⟨by decide, fun x _ _ => by have := small x; unfold b; omega⟩
  have d n : a n = b n := by
    induction n using a.induct <;> simp [a, b, *, Nat.add_assoc]
    omega
  exact fun n => ⟨b n, (d n).symm, (c n).1, fun x h => (c n).2 x h.1 h.2.ge⟩
