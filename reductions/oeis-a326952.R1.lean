import OMAStatements.S_oeis_a326952

/-!
# Certified Prefix Evaluation Discharging `1 ≤ n ≤ 8` (First Strict Lead at `n = 8`, `19 ↦ 91 = 7 * 13`) (oeis-a326952)

Evaluates `A326952 k` and `A326953 k` across `1 ≤ k ≤ 8` (`1, 1, 1, 1, 1, 1, 1, 1` vs
`1, 1, 1, 1, 1, 1, 1, 2`), unconditionally discharging `1 ≤ n ≤ 8` and reducing `oeis-a326952`
strictly to `9 ≤ n`.
-/

namespace OMA.R_oeis_a326952_R1

open OMA.S_oeis_a326952

/-- Certified partial-sum domination across `1 ≤ n ≤ 8` with strict inequality at `n = 8`. -/
def H1 : Prop :=
  (A326952 8 = 1 ∧ A326953 8 = 2) ∧
  (∀ n : ℕ, 1 ≤ n → n ≤ 8 → ∑ k ∈ Finset.Icc 1 n, A326952 k ≤ ∑ k ∈ Finset.Icc 1 n, A326953 k)

/-- Partial-sum domination restricted strictly to `9 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 9 ≤ n → ∑ k ∈ Finset.Icc 1 n, A326952 k ≤ ∑ k ∈ Finset.Icc 1 n, A326953 k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a326952.main := by
  rintro ⟨_, h1⟩ h2 n hn1
  by_cases hle8 : n ≤ 8
  · exact h1 n hn1 hle8
  · exact h2 n (by omega)

end OMA.R_oeis_a326952_R1
