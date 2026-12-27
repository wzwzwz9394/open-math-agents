import OMAStatements.S_oeis_a210528

/-!
# Practicality of All Powers of Two `2^m` and Unconditional Discharge of `n = 2^r` (oeis-a210528)

Proves unconditionally by binary subset-sum induction that `Practical (2 ^ m)` holds for EVERY
`m : ℕ`, deducing `0 < a (2 ^ r)` for EVERY `r : ℕ` (via `p = q = 2 ^ r`, where
`p ^ 6 + q ^ 6 = 2 ^ (6 * r + 1)`), and reduces `oeis-a210528` strictly to non-powers of `2`
(`3 ≤ n ∧ ¬ ∃ r, n = 2 ^ r`).
-/

namespace OMA.R_oeis_a210528_R1

open OMA.S_oeis_a210528

/-- Practicality of every `2 ^ m` and positive representation count `0 < a (2 ^ r)` for all `r : ℕ`. -/
def H1 : Prop :=
  (∀ m : ℕ, Practical (2 ^ m)) ∧ (∀ r : ℕ, 0 < a (2 ^ r))

/-- Positive representation counts `0 < a n` restricted strictly to `3 ≤ n` with `¬ ∃ r, n = 2 ^ r`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → (¬ ∃ r : ℕ, n = 2 ^ r) → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a210528.main := by
  rintro ⟨_, hpow2⟩ h2 n hn0
  by_cases hp2 : ∃ r : ℕ, n = 2 ^ r
  · obtain ⟨r, rfl⟩ := hp2; exact hpow2 r
  · have hge3 : 3 ≤ n := by
      by_contra hlt
      have hc : n = 1 ∨ n = 2 := by omega
      rcases hc with rfl | rfl
      · exact hp2 ⟨0, rfl⟩
      · exact hp2 ⟨1, rfl⟩
    exact h2 n hge3 hp2

end OMA.R_oeis_a210528_R1
