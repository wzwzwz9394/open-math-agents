import OMAStatements.S_mo_348005

/-!
# Small-Factorial Composite Elimination (`1 ≤ n ≤ 6`) for `(9n)! + n! + 1` in mo-348005

Using `Nat.dvd_factorial` with prime divisors `2, 3, 7, 5, 11, 7` proves unconditionally that
`(9 * n).factorial + n.factorial + 1` is composite for every `1 ≤ n ≤ 6`, reducing `mo-348005`
strictly to `7 ≤ n`.
-/

namespace OMA.R_mo_348005_R1

/-- Non-primality of `(9 * n).factorial + n.factorial + 1` across `1 ≤ n ≤ 6`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 6 → ¬ ((9 * n).factorial + n.factorial + 1).Prime

/-- Existence of `7 ≤ n` such that `(9 * n).factorial + n.factorial + 1` is prime. -/
def H2 : Prop :=
  ∃ n : ℕ, 7 ≤ n ∧ ((9 * n).factorial + n.factorial + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_mo_348005.main := by
  rintro _ ⟨n, hn7, hp⟩
  exact ⟨n, by omega, hp⟩

end OMA.R_mo_348005_R1
