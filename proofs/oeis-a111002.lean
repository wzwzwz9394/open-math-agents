import OMAStatements.S_oeis_a111002

-- Credit: @MMexicann
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a111002.lean#L9-L43 (via LTS Wiki)
open OMA.S_oeis_a111002

theorem OMA.solution : type_of% @OMA.S_oeis_a111002.main := by
  have formula (n : ℕ) : a n = (n ^ 2 + n + 1) * (7 : ℕ).gcd (2 * n + 1) := by
    let q := n ^ 2 + n + 1
    let b := n * (n - 1) + 1
    let m := 2 * n + 1
    have h : f n = q * b ∧ f (n + 1) = q * (b + 2 * m) ∧
        4 * b + 4 * m = 7 + m * m := by
      cases n <;> refine ⟨?_, ?_, ?_⟩ <;> simp [f, q, b, m] <;> ring1
    have hb : Nat.Coprime 2 b := (Nat.even_mul_pred_self n).add_one.coprime_two_left
    have hm : Nat.Coprime 4 m := (show Odd m from ⟨n, rfl⟩).coprime_two_left.pow_left 2
    rw [a, h.1, h.2.1, Nat.gcd_mul_left, Nat.gcd_self_add_right, hb.gcd_mul_left_cancel_right]
    calc
      _ = q * (4 * b + 4 * m).gcd m := by
        rw [Nat.gcd_add_mul_right_left, hm.gcd_mul_left_cancel]
      _ = _ := by rw [h.2.2, Nat.gcd_add_mul_right_left]
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 21 := ⟨n - 21, by omega⟩
  have period (k : ℕ) : (7 : ℕ).gcd (2 * (k + 7) + 1) = (7 : ℕ).gcd (2 * k + 1) := by
    rw [show 2 * (k + 7) + 1 = (2 * k + 1) + 2 * 7 by omega, Nat.gcd_add_mul_right_right]
  simp only [Nat.reduceSubDiff, Nat.add_sub_cancel, formula]
  rw [period (m + 14), period (m + 7), period m]
  push_cast
  ring1
