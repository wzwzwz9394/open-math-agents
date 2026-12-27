import OMAStatements.S_oeis_a269018

-- Parity of k: k = 2j gives 4^j + 1 (j = 0: p = 2; else a Fermat prime above 3), k = 2j+1 gives 2*4^j - 3,
-- which is 2 mod 3 since 3 | 4^j - 1. Conversely an A176680 term with even n would be 1 mod 3.
open Nat OMA.S_oeis_a269018 in
theorem OMA.solution : type_of% @OMA.S_oeis_a269018.main := fun p => by
  have h4 (j : ℕ) : (3:ℤ) ∣ 2 ^ (2 * j) - 1 := by simpa [pow_mul] using sub_dvd_pow_sub_pow (4:ℤ) 1 j
  have odd (j : ℕ) : (-1:ℤ) ^ (2 * j + 1) = -1 := (odd_two_mul_add_one j).neg_one_pow
  constructor
  · rintro ⟨hp, k, hk⟩
    rcases even_or_odd' k with ⟨j, rfl | rfl⟩
    · simp [pow_mul] at hk
      have e : p = 2 ^ (2 * j) + 1 := by zify; simp [pow_mul]; omega
      rcases j with _ | j
      · exact .inl e
      obtain ⟨m, hm⟩ := pow_of_pow_add_prime one_lt_two (by omega) (e ▸ hp)
      have := (2 * (j + 1)).lt_two_pow_self
      exact .inr (.inl ⟨⟨hp, m, hm ▸ e⟩, by omega⟩)
    · rw [odd j] at hk
      have := h4 j
      exact .inr (.inr ⟨hp, by rw [pow_succ] at hk; omega, _, by linarith⟩)
  · rintro (rfl | ⟨⟨hp, _ | m, rfl⟩, hne⟩ | ⟨hp, hmod, n, hn⟩)
    · exact ⟨by decide, 0, by decide⟩
    · cases hne rfl
    · exact ⟨hp, 2 ^ (m+1), by simp [even_pow]; ring⟩
    · rcases even_or_odd' n with ⟨i, rfl | rfl⟩
      · have := h4 i; omega
      · exact ⟨hp, 2 * i + 1, by rw [odd]; omega⟩
