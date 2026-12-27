import OMAStatements.S_oeis_a237817

-- Reduction oeis-a237817.R1 of A237817.
-- Credit: @ToshikiShimizu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 は有限範囲 12 < n ≤ 10000 (各 n に素数 p を与えれば計算で確認できる)、H2 は n > 10000 の未解決の残り。
-- Python での全数探索で、12 < n ≤ 10000 のすべての n に p がある (n - p ≤ 256 で足りる)。

namespace OMA.R_oeis_a237817_R1

open OMA.S_oeis_a237817

/-- 有限範囲: `12 < n ≤ 10000` での主張。 -/
def H1 : Prop := ∀ n : ℕ, 12 < n → n ≤ 10000 → 0 < a n

/-- 残りの範囲: `n > 10000` での主張。 -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237817.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a237817_R1
