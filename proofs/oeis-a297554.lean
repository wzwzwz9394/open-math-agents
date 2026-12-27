import OMAStatements.S_oeis_a297554

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297554.lean#L11-L11 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297554.lean#L13-L18 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297554.lean#L20-L28 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297554.lean#L30-L30 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297554.lean#L32-L37 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297554.lean#L39-L48 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297554.lean#L50-L52 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297554.lean#L54-L69 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297554.lean#L72-L120 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297554.lean#L122-L140 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297554.lean#L144-L148 (via LTS Wiki)
-- Credit: @bnb9001
-- Functional induction adapted from the A297556 shortening of @bnb9001's original Lean proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a297556.lean#L3-L31
-- The last digit alternates between 0 and 3. Appending the opposite digit gains three units.
open OMA.S_oeis_a297554

private def digit (n : ℕ) := if n % 2 = 0 then 3 else 0

private def b : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 7
  | 3 => 12
  | n + 4 => 4 * b (n+1) + digit (n+4)

theorem OMA.solution : type_of% @OMA.S_oeis_a297554.main := by
  have step x (h : 3 < x) :
      tv x = (x % 4 - x / 4 % 4 + (x / 4 % 4 - x % 4)) + tv (x / 4) := by
    unfold tv
    rw [Nat.digits_def', Nat.digits_def'] <;> first | rfl | omega
  have small : ∀ x < 16, tv x ≤ x / 4 + x / 7 ∧ (3 ≤ tv x → 12 ≤ x) := by decide
  have last n : b (n+1) % 4 = digit (n+1) := by
    rcases n with _ | _ | _ | n
    · decide
    · decide
    · decide
    change (4 * b (n+1) + digit (n+4)) % 4 = digit (n+4)
    unfold digit
    split <;> omega
  have c n : (0 < b n ∧ tv (b n) = n) ∧ ∀ x, 0 < x → n ≤ tv x → b n ≤ x := by
    induction n using b.induct with
    | case5 n i =>
      have e y (h : y = b (n+1)) : tv y = n+1 ∧ y % 4 = digit (n+1) := by
        rw [h]
        exact ⟨i.1.2, last n⟩
      have k x : _ ∧ _ ∧ _ := ⟨step x, e (x / 4), i.2 (x / 4)⟩
      unfold b
      constructor
      · have hk := k (4 * b (n+1) + digit (n+4))
        unfold digit at hk ⊢
        split_ifs at hk ⊢ <;> omega
      · intro x _ _
        have hk := k x
        have := small x
        unfold digit at hk ⊢
        split_ifs at hk ⊢ <;> omega
    | _ => exact ⟨by decide, fun x _ _ => by have := small x; unfold b; omega⟩
  have d n : a n = b n := by
    induction n using a.induct with
    | case7 n i j l =>
      have h6 : b (n+6) = 4 * b (n+3) + digit (n+6) := rfl
      have h4 : b (n+4) = 4 * b (n+1) + digit (n+4) := rfl
      have h : digit (n+6) = digit (n+4) := by
        unfold digit
        rw [show (n+6) % 2 = (n+4) % 2 by omega]
      rw [a, i, j, l, h6, h4, h]
      omega
    | _ => decide
  intro n
  rw [d, Int.toNat_natCast]
  exact ⟨(c n).1, fun x h => (c n).2 x h.1 h.2.ge⟩
