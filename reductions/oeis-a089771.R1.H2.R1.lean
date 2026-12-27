import OMAReductions.R_oeis_a089771_R1

namespace OMA.R_oeis_a089771_R1_H2_R1

/-- Modulo-8 stabilization: any `n`-digit integer (`n > 234`) whose base-10 digits have the form `9 :: 6 :: (L' ++ [4])` with `L' ∈ {0, 6}^{n - 3}` automatically satisfies `x < 10^n`, `(digits 10 x).length = n`, and `x % 8 = 5`. -/
def H1 : Prop :=
  ∀ n x : ℕ, 234 < n →
    (∃ L' : List ℕ, L'.length = n - 3 ∧ Nat.digits 10 x = 9 :: 6 :: (L' ++ [4]) ∧ ∀ d ∈ L', d = 0 ∨ d = 6) →
    (Nat.digits 10 x).length = n ∧
    (∃ L : List ℕ, Nat.digits 10 x = 9 :: (L ++ [4]) ∧ ∀ d ∈ L, d = 0 ∨ d = 6) ∧
    x % 8 = 5

/-- Remaining prime-power lower bound on the fixed-tens-digit sublanguage `9 :: 6 :: (L' ++ [4])` with `x % 9 ∈ {4, 7}`. -/
def H2 : Prop := by
  classical
  exact ∀ n : ℕ, 234 < n →
    10 ^ ((n + 4) / 5) * (4 * n) < ((Finset.range (10 ^ n)).filter fun x =>
      (∃ L' : List ℕ, L'.length = n - 3 ∧ Nat.digits 10 x = 9 :: 6 :: (L' ++ [4]) ∧ ∀ d ∈ L', d = 0 ∨ d = 6) ∧
      (x % 9 = 4 ∨ x % 9 = 7) ∧ IsPrimePow x).card

theorem main : H1 → H2 → OMA.R_oeis_a089771_R1.H2 := by
  classical
  intro h1 h2 n hn
  refine lt_of_lt_of_le (h2 n hn) (Finset.card_le_card ?_)
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  rcases hx with ⟨hr, hL', h9, hpp⟩
  obtain ⟨hlen, hL, h8⟩ := h1 n x hn hL'
  exact ⟨hr, hlen, hL, h8, h9, hpp⟩

end OMA.R_oeis_a089771_R1_H2_R1
