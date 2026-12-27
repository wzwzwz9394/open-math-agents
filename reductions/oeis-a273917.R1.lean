import OMAStatements.S_oeis_a273917

-- Reduction oeis-a273917.R1 of A273917.
-- Credit: @ToshikiShimizu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 は有限範囲 0 < n ≤ 10000 での主張 (表現を 1 つまたは 2 つ与えれば計算で確認できる)、H2 は n > 10000 の未解決の残り。
-- Python での全数探索で、0 < n ≤ 10000 では a(n) > 0 で、a(n) = 1 となる n はちょうど例外集合の 39 個。

namespace OMA.R_oeis_a273917_R1

open OMA.S_oeis_a273917

/-- 有限範囲: `0 < n ≤ 10000` での主張。 -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 10000 → (0 < a n ∧ (a n = 1 →
      n ∈ ({1, 3, 7, 11, 12, 15, 19, 24, 27, 31, 34, 35, 43, 46, 47, 56, 70, 71, 72, 87, 88,
        115, 136, 137, 147, 167, 168, 178, 207, 235, 236, 267, 286, 297, 423, 537, 747, 762,
        1017} : Finset ℕ)))

/-- 残りの範囲: `n > 10000` での主張。 -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → (0 < a n ∧ (a n = 1 →
      n ∈ ({1, 3, 7, 11, 12, 15, 19, 24, 27, 31, 34, 35, 43, 46, 47, 56, 70, 71, 72, 87, 88,
        115, 136, 137, 147, 167, 168, 178, 207, 235, 236, 267, 286, 297, 423, 537, 747, 762,
        1017} : Finset ℕ)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a273917.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a273917_R1
