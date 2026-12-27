import OMAStatements.S_oeis_a297555

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297555.lean#L11-L16 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297555.lean#L18-L24 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297555.lean#L26-L31 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297555.lean#L33-L41 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297555.lean#L43-L46 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297555.lean#L48-L55 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297555.lean#L57-L69 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297555.lean#L71-L106 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297555.lean#L108-L123 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297555.lean#L127-L131 (via LTS Wiki)
-- Credit: @bnb9001
-- Functional induction adapted from the A297556 shortening of @bnb9001's original Lean proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297556.lean#L3-L31
-- Every least positive-threshold witness ends in 0. Appending 30 gives the maximal drop.
open OMA.S_oeis_a297555

private def b : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 8
  | 3 => 12
  | n + 4 => 16 * b (n+1) + 12

theorem OMA.solution : type_of% @OMA.S_oeis_a297555.main := by
  have step x (h : 3 < x) : dv x = x / 4 % 4 - x % 4 + dv (x / 4) := by
    unfold dv
    rw [Nat.digits_def', Nat.digits_def'] <;> first | rfl | omega
  have small : ∀ x < 16, dv x ≤ x / 4 := by decide
  have last n : b (n+1) % 4 = 0 := by
    rcases n with _ | _ | _ | n <;> simp [b] <;> omega
  have c n : (0 < b n ∧ dv (b n) = n) ∧ ∀ x, 0 < x → n ≤ dv x → b n ≤ x := by
    induction n using b.induct with
    | case5 n i =>
      have e y (h : y = b (n+1)) : dv y = n+1 ∧ y % 4 = 0 := by
        rw [h]
        exact ⟨i.1.2, last n⟩
      have k x : _ ∧ _ ∧ _ ∧ _ ∧ _ :=
        ⟨step x, step (x / 4), e (x / 4 / 4), i.2 (x / 4 / 4), small x⟩
      unfold b
      exact ⟨by have := k (16 * b (n+1) + 12); omega, fun x _ _ => by have := k x; omega⟩
    | _ => exact ⟨by decide, fun x _ _ => by have := small x; unfold b; omega⟩
  have d n : a n = b n := by
    induction n using a.induct <;> simp [a, b, *, Nat.add_assoc]
    omega
  intro n
  rw [d, Int.toNat_natCast]
  exact ⟨(c n).1, fun x h => (c n).2 x h.1 h.2.ge⟩
