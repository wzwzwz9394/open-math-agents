import OMAStatements.S_oeis_a297445

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297445.lean#L8-L13 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297445.lean#L16-L23 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297445.lean#L25-L56 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297445.lean#L58-L61 (via LTS Wiki)
-- Shorter proof: @STARDUSTLC666. First catalogue proof: @jleguina.
-- Functional induction adapted from the A297556 shortening of @bnb9001's original Lean proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297556.lean#L3-L31
-- Appending 02 in base three adds two units of upward variation.
open OMA.S_oeis_a297445

private def b : ℕ → ℕ
  | 0 => 1
  | 1 => 5
  | n + 2 => 9 * b n + 2

theorem OMA.solution : type_of% @OMA.S_oeis_a297445.main := by
  have step x (h : 2 < x) : upVar x = x % 3 - x / 3 % 3 + upVar (x / 3) := by
    unfold upVar
    rw [Nat.digits_def', Nat.digits_def'] <;> first | rfl | omega
  have small : ∀ x < 9, upVar x < 2 ∧ upVar x ≤ x / 5 := by decide
  have c n : (0 < b n ∧ upVar (b n) = n) ∧ ∀ x, 0 < x → n ≤ upVar x → b n ≤ x := by
    induction n using b.induct with
    | case3 n i =>
      have e y (h : y = b n) : upVar y = n := h ▸ i.1.2
      have k x : _ ∧ _ ∧ _ ∧ _ ∧ _ :=
        ⟨step x, step (x / 3), e (x / 3 / 3), i.2 (x / 3 / 3), small x⟩
      unfold b
      exact ⟨by have := k (9 * b n + 2); omega, fun x _ _ => by have := k x; omega⟩
    | _ => exact ⟨by decide, fun x _ _ => by have := small x; unfold b; omega⟩
  have d n : a n = b n := by induction n using a.induct <;> simp [a, b, *] <;> omega
  exact fun n => ⟨b n, (d n).symm, (c n).1, fun x h => (c n).2 x h.1 h.2.ge⟩
