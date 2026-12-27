import OMAReductions.R_Erdos711_erdos_711_parts_i_R3

/-!
# Exponent Monotonicity (`j₁ ≤ j₂`), Dyadic Scale Reduction (`j = 2^k`), and `j = 1` vs. `j ≥ 2` Split for `Erdos711.erdos_711.parts.i.R3.H2`

Unconditionally proves exact integer-power monotonicity in `j`: for any `1 ≤ j₁ ≤ j₂` and `1 ≤ n`,
if `L ^ j₂ ≤ n ^ (j₂ + 1)` then `L ^ j₁ ≤ n ^ (j₁ + 1)` (raising to `j₁` and using
`(j₂ + 1) * j₁ ≤ (j₁ + 1) * j₂`).

Consequently every `j ≥ 2` follows from the dyadic exponent `2 ^ j` (`1 ≤ j`), splitting
`Erdos711.erdos_711.parts.i.R3.H2` cleanly into:
- `H1`: the quadratic-interval base case `j = 1` (`L ≤ n ^ 2`);
- `H2`: dyadic exponents `j = 2 ^ k` (`1 ≤ k`).
-/

namespace OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R3

private lemma pow_le_of_mul_pow_le {a b k : ℕ} (hk : 0 < k) (h : a ^ k ≤ b ^ k) : a ≤ b := by
  by_contra hlt
  have hba : b < a := by omega
  have hpow : b ^ k < a ^ k := Nat.pow_lt_pow_left hba (by omega)
  omega

private lemma erdos711_mono_j {L n j₁ j₂ : ℕ} (hn : 1 ≤ n) (hj₁ : 1 ≤ j₁) (hle : j₁ ≤ j₂)
    (hbd : L ^ j₂ ≤ n ^ (j₂ + 1)) : L ^ j₁ ≤ n ^ (j₁ + 1) := by
  have hj₂ : 0 < j₂ := by omega
  apply pow_le_of_mul_pow_le hj₂
  rw [← pow_mul, ← pow_mul]
  have h1 : L ^ (j₁ * j₂) ≤ n ^ ((j₂ + 1) * j₁) := by
    rw [mul_comm j₁ j₂, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left hbd j₁
  have hexp : (j₂ + 1) * j₁ ≤ (j₁ + 1) * j₂ := by nlinarith
  exact le_trans h1 (Nat.pow_le_pow_right hn hexp)

/-- Base exponent `j = 1` (quadratic interval bound `L ≤ n ^ 2`). -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ m, ∃ L,
    Erdos711.HasDivisibleDistinctTuple n m L ∧ L ≤ n ^ 2

/-- Dyadic exponents `j = 2 ^ k` (`1 ≤ k`). -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n ≥ N, ∀ m, ∃ L,
    Erdos711.HasDivisibleDistinctTuple n m L ∧ L ^ (2 ^ k) ≤ n ^ (2 ^ k + 1)

theorem main : H1 → H2 → OMA.R_Erdos711_erdos_711_parts_i_R3.H2 := by
  intro h1 h2 j hj
  by_cases hj1 : j = 1
  · subst hj1
    obtain ⟨N, hN⟩ := h1
    refine ⟨N, fun n hn m => ?_⟩
    obtain ⟨L, hL, hbd⟩ := hN n hn m
    exact ⟨L, hL, by simpa using hbd⟩
  · obtain ⟨N, hN⟩ := h2 j hj
    refine ⟨max N 1, fun n hn m => ?_⟩
    obtain ⟨L, hL, hbd⟩ := hN n (le_trans (le_max_left N 1) hn) m
    have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
    have hle : j ≤ 2 ^ j := Nat.le_of_lt Nat.lt_two_pow_self
    exact ⟨L, hL, erdos711_mono_j hn1 hj hle hbd⟩

end OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R3
