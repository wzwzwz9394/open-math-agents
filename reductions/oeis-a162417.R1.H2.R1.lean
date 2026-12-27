import OMAReductions.R_oeis_a162417_R1

namespace OMA.R_oeis_a162417_R1_H2_R1

/-- Discharges `100 < n ≤ 115` and proves the prime-bracketing reduction: any prime pair `p₀ < n^2 ≤ q₀` with `q₀ - p₀ < 2n` forces `q - p ≤ q₀ - p₀ < 2n` without requiring extremal-prime uniqueness checks. -/
def H1 : Prop :=
  (∀ n p q : ℕ, 100 < n → n ≤ 115 →
    IsGreatest {r : ℕ | r.Prime ∧ r < n ^ 2} p →
    IsLeast {r : ℕ | r.Prime ∧ p < r} q → q - p < 2 * n) ∧
  (∀ n p q p₀ q₀ : ℕ,
    p₀.Prime → q₀.Prime → p₀ < n ^ 2 → n ^ 2 ≤ q₀ → q₀ - p₀ < 2 * n →
    IsGreatest {r : ℕ | r.Prime ∧ r < n ^ 2} p →
    IsLeast {r : ℕ | r.Prime ∧ p < r} q → q - p < 2 * n)

/-- Existence of any bracketing prime pair `p₀ < n^2 ≤ q₀` of width `< 2n` for `115 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 115 < n →
    ∃ p₀ q₀ : ℕ, p₀.Prime ∧ q₀.Prime ∧ p₀ < n ^ 2 ∧ n ^ 2 ≤ q₀ ∧ q₀ - p₀ < 2 * n

theorem main : H1 → H2 → OMA.R_oeis_a162417_R1.H2 := by
  rintro ⟨hfin, hbr⟩ h2 n p q hn hp hq
  by_cases hle : n ≤ 115
  · exact hfin n p q hn hle hp hq
  · obtain ⟨p₀, q₀, hp₀, hq₀, hlt, hge, hgap⟩ := h2 n (by omega)
    exact hbr n p q p₀ q₀ hp₀ hq₀ hlt hge hgap hp hq

end OMA.R_oeis_a162417_R1_H2_R1
