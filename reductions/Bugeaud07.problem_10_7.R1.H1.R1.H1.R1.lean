import OMAReductions.R_Bugeaud07_problem_10_7_R1_H1_R1

/-!
# Dyadic Precision & Height Discretization (`ε = 1 / 2^k`, `M = 2^m`) for `Bugeaud07.problem_10_7.R1.H1.R1.H1`

Eliminates both real quantifiers `ε : ℝ` and `M : ℝ` from the sole remaining open leaf
`OMA.R_Bugeaud07_problem_10_7_R1_H1_R1.H1` via monotonicity in `ε` and `M`, restricting to dyadic
tolerances `1 / 2^k` and positive dyadic lower bounds `2^m` (`1 ≤ b` automatically):
- `H1`: coarse precision `ε = 1` (`k = 0`) at all dyadic heights `M = 2^m`;
- `H2`: dyadic fine precisions `ε = 1 / 2^k` (`1 ≤ k`) at all dyadic heights `M = 2^m`.
-/

namespace OMA.R_Bugeaud07_problem_10_7_R1_H1_R1_H1_R1

/-- Coarse precision (`ε = 1`) at all dyadic lower bounds `2 ^ m`. -/
def H1 : Prop :=
  ∀ m : ℕ, ∃ a b c : ℝ, (2 : ℝ) ^ m < a ∧ a < b ∧
    ∀ α ∈ Set.Icc a b, ∀ n : ℕ, 1 ≤ n →
      Int.fract (α ^ n) ∈ Set.Icc c (c + 1 / (2 * b))

/-- Dyadic fine precisions (`1 / 2 ^ k`, `1 ≤ k`) at all dyadic lower bounds `2 ^ m`. -/
def H2 : Prop :=
  ∀ k m : ℕ, 1 ≤ k → ∃ a b c : ℝ, (2 : ℝ) ^ m < a ∧ a < b ∧
    ∀ α ∈ Set.Icc a b, ∀ n : ℕ, 1 ≤ n →
      Int.fract (α ^ n) ∈ Set.Icc c (c + (1 / (2 : ℝ) ^ k) / (2 * b))

theorem main : H1 → H2 → OMA.R_Bugeaud07_problem_10_7_R1_H1_R1.H1 := by
  intro h1 h2 ε hε M
  obtain ⟨m, hm⟩ := exists_nat_gt M
  have hMle : M < (2 : ℝ) ^ m := by
    have hlt : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  by_cases hε1 : 1 ≤ ε
  · obtain ⟨a, b, c, hma, hab, hconf⟩ := h1 m
    have hb0 : 0 < b := lt_trans (lt_trans (by positivity : (0 : ℝ) < (2 : ℝ) ^ m) hma) hab
    refine ⟨a, b, c, lt_trans hMle hma, hab, fun α hα n hn => ?_⟩
    obtain ⟨hlo, hhi⟩ := hconf α hα n hn
    have hdiv : 1 / (2 * b) ≤ ε / (2 * b) :=
      div_le_div_of_nonneg_right hε1 (by positivity)
    exact ⟨hlo, le_trans hhi (by linarith)⟩
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    have hk_le : 1 / (2 : ℝ) ^ (k + 1) ≤ ε := by
      have hpow : (k : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by
        exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
      have hdiv : 1 / (2 : ℝ) ^ (k + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hpow
      exact le_trans hdiv hk.le
    obtain ⟨a, b, c, hma, hab, hconf⟩ := h2 (k + 1) m (by omega)
    have hb0 : 0 < b := lt_trans (lt_trans (by positivity : (0 : ℝ) < (2 : ℝ) ^ m) hma) hab
    refine ⟨a, b, c, lt_trans hMle hma, hab, fun α hα n hn => ?_⟩
    obtain ⟨hlo, hhi⟩ := hconf α hα n hn
    have hdiv : (1 / (2 : ℝ) ^ (k + 1)) / (2 * b) ≤ ε / (2 * b) :=
      div_le_div_of_nonneg_right hk_le (by positivity)
    exact ⟨hlo, le_trans hhi (by linarith)⟩

end OMA.R_Bugeaud07_problem_10_7_R1_H1_R1_H1_R1
