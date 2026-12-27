import OMAStatements.S_oeis_a143132

namespace A143132

open Finset OMA.S_oeis_a143132

/-- The five surviving terms of the binomial transform. -/
def g (m : ℕ) : ℕ :=
  m.choose 0 * 1 + m.choose 1 * 5 + m.choose 2 * 15 + m.choose 3 * 35 + m.choose 4 * 70

lemma a_eq_g (m : ℕ) : a (m + 1) = g m := by
  unfold a g
  rw [Nat.add_sub_cancel]
  have h1 : ∑ k ∈ range (m + 1), m.choose k * b k =
      ∑ k ∈ range (m + 6), m.choose k * b k := by
    apply sum_subset (range_mono (by omega))
    · intro k _ hk
      simp at hk
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  have h2 : ∑ k ∈ range 5, m.choose k * b k =
      ∑ k ∈ range (m + 6), m.choose k * b k := by
    apply sum_subset (range_mono (by omega))
    · intro k _ hk
      simp at hk
      have : b k = 0 := by
        unfold b
        rw [if_neg (by omega)]
      rw [this, mul_zero]
  rw [h1, ← h2]
  simp [sum_range_succ, b, Nat.choose]

lemma g_period (m : ℕ) : g (m + 4) % 10 = g m % 10 := by
  unfold g
  simp only [Nat.choose_succ_succ', Nat.choose_zero_right, Nat.choose_one_right, Nat.reduceAdd,
    zero_add]
  omega

end A143132

open A143132 in
theorem OMA.solution : type_of% @OMA.S_oeis_a143132.main := by
  rintro (_|m) h
  · omega
  rw [a_eq_g]
  clear h
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < 4
    · interval_cases m <;> decide
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ m by omega)
    rw [g_period, ih k (by omega)]
    split_ifs <;> omega
