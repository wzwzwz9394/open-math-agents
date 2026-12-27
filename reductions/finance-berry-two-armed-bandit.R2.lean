import OMAStatements.S_finance_berry_two_armed_bandit

/-!
Credit: @bigdegenenergy

When even `N` successive successes cannot bring the second arm's mean above
the first arm's initial mean, induction makes a first-arm pull optimal after
either outcome of a second-arm pull. Swapping those two pulls preserves the
expected reward and the distribution of the posterior state. The first arm
can therefore match that policy, even if a failure on it reverses the means.
-/

namespace OMA.R_finance_berry_two_armed_bandit_R2

open OMA.S_finance_berry_two_armed_bandit (value pullFirst pullSecond)

private lemma value_succ_eq (n : ℕ) (a b c d : ℝ) :
    value (n + 1) a b c d = max (pullFirst n a b c d) (pullSecond n a b c d) := rfl

private lemma swap_pulls (n : ℕ) (a b c d : ℝ) (hab : a + b ≠ 0) (hcd : c + d ≠ 0) :
    c / (c + d) * (1 + pullFirst n a b (c + 1) d) +
        d / (c + d) * pullFirst n a b c (d + 1) =
    a / (a + b) * (1 + pullSecond n (a + 1) b c d) +
        b / (a + b) * pullSecond n a (b + 1) c d := by
  simp only [pullFirst, pullSecond]
  field_simp [hab, hcd]
  ring

private lemma bounded_pull (N : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hbound : (c + (N : ℝ)) / (c + d + (N : ℝ)) ≤ a / (a + b)) :
    pullSecond N a b c d ≤ pullFirst N a b c d := by
  induction N generalizing c d with
  | zero =>
    simpa [pullFirst, pullSecond, value] using hbound
  | succ n ih =>
    have hs : (c + 1 + (n : ℝ)) / (c + 1 + d + (n : ℝ)) ≤ a / (a + b) := by
      simpa only [Nat.cast_succ, add_assoc, add_left_comm, add_comm] using hbound
    have hf : (c + (n : ℝ)) / (c + (d + 1) + (n : ℝ)) ≤ a / (a + b) := by
      apply le_trans _ hbound
      rw [Nat.cast_succ]
      have hden : c + (d + 1) + (n : ℝ) = c + d + ((n : ℝ) + 1) := by ring
      rw [hden]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hvS : value (n + 1) a b (c + 1) d = pullFirst n a b (c + 1) d := by
      rw [value_succ_eq, max_eq_left (ih (c + 1) d (by positivity) hd hs)]
    have hvF : value (n + 1) a b c (d + 1) = pullFirst n a b c (d + 1) := by
      rw [value_succ_eq, max_eq_left (ih c (d + 1) hc (by positivity) hf)]
    have hS : pullSecond n (a + 1) b c d ≤ value (n + 1) (a + 1) b c d := by
      rw [value_succ_eq]
      exact le_max_right _ _
    have hF : pullSecond n a (b + 1) c d ≤ value (n + 1) a (b + 1) c d := by
      rw [value_succ_eq]
      exact le_max_right _ _
    calc
      pullSecond (n + 1) a b c d =
          c / (c + d) * (1 + pullFirst n a b (c + 1) d) +
            d / (c + d) * pullFirst n a b c (d + 1) := by
              rw [pullSecond, hvS, hvF]
      _ = a / (a + b) * (1 + pullSecond n (a + 1) b c d) +
            b / (a + b) * pullSecond n a (b + 1) c d :=
              swap_pulls n a b c d (by positivity) (by positivity)
      _ ≤ pullFirst (n + 1) a b c d := by
        rw [pullFirst]
        exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hS) (by positivity))
          (mul_le_mul_of_nonneg_left hF (by positivity))

/-- The arbitrary-horizon case where the second arm's posterior mean after
`N` successes is no greater than the first arm's initial mean. -/
def H1 : Prop :=
  ∀ (N : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d → a + b ≤ c + d →
    c / (c + d) ≤ a / (a + b) →
    (c + (N : ℝ)) / (c + d + (N : ℝ)) ≤ a / (a + b) →
    pullSecond N a b c d ≤ pullFirst N a b c d

/-- The open complementary case: the second arm can overtake the first arm's
initial mean within `N` successes, with both original orderings imposed. -/
def H2 : Prop :=
  ∀ (N : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d → a + b ≤ c + d →
    c / (c + d) ≤ a / (a + b) →
    a / (a + b) < (c + (N : ℝ)) / (c + d + (N : ℝ)) →
    pullSecond N a b c d ≤ pullFirst N a b c d

lemma bounded_case : H1 := by
  intro N a b c d ha hb hc hd _ _ hbound
  exact bounded_pull N a b c d ha hb hc hd hbound

theorem main : H1 → H2 → type_of% @OMA.S_finance_berry_two_armed_bandit.main := by
  intro h1 h2 N a b c d ha hb hc hd hsum hmean
  rcases le_or_gt ((c + (N : ℝ)) / (c + d + (N : ℝ))) (a / (a + b)) with h | h
  · exact h1 N a b c d ha hb hc hd hsum hmean h
  · exact h2 N a b c d ha hb hc hd hsum hmean h

end OMA.R_finance_berry_two_armed_bandit_R2
