import OMAStatements.S_oeis_a397349
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @Volkopat (original proof)
-- Credit: @semyonfox and @andreafulcheri (earlier shortenings)
-- Credit: @StarrySky123123 (integral quotient at each index)
-- Source: https://oeis.org/A397349 (Paul D. Hanna)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/201199

theorem OMA.solution : type_of% @OMA.S_oeis_a397349.main := by
  intro a ha hr
  let D (k : ℕ) := 3 * k^2 - 1
  -- Clear each earlier denominator separately by induction.
  have step (n : ℕ) : 2 ≤ n → ∃ z : ℤ, a n = (D n : ℤ) * (a (n-1) + 3*z) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      refine ⟨∑ k ∈ Finset.Icc 2 (n-1), a (n-k) * (a k / (D k : ℤ)) * k, ?_⟩
      apply Int.cast_injective (α := ℚ)
      rw [hr n hn, Int.cast_mul, Int.cast_natCast, Int.cast_add, Int.cast_mul,
        Int.cast_ofNat, Int.cast_sum, Finset.mul_sum]
      apply congrArg (fun x : ℚ => (D n : ℚ) * ((a (n-1) : ℚ) + x))
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_Icc] at hk
      obtain ⟨z,hz⟩ := ih k (by omega) hk.1
      have hd : 0 < D k := by
        unfold D
        have : 1 ≤ k^2 := by nlinarith
        omega
      have he : a k / (D k : ℤ) = a (k-1) + 3*z := by
        rw [hz, Int.mul_ediv_cancel_left _ (by positivity)]
      rw [he,hz]
      change _ / (D k : ℚ) = _
      have hq : (D k : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n; rw [ha]; decide
    obtain ⟨z,hz⟩ := step (n+1) (by omega)
    have hi := ih (by omega)
    rw [Nat.add_sub_cancel] at hz
    have hD : (D (n+1) : ℤ) = 3*((n : ℤ)+1)^2-1 := by
      unfold D
      rw [Nat.cast_sub (by nlinarith)]
      push_cast
      rfl
    rw [hD] at hz
    have he : a (n+1) =
        3 * (((n : ℤ)+1)^2 * (a n+3*z) - z) - a n := by rw [hz]; ring
    unfold Int.ModEq at hi ⊢
    rw [he]
    split_ifs at hi ⊢ <;> omega
