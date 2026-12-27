import FormalConjectures.Wikipedia.AlmostPerfectNumbers

/-!
# Odd-Prime-Divisor Non-Power-of-2 Discharge and Divisor-Sum Reduction for Almost Perfect Numbers (`R2`)

Unconditionally proves that any integer `n` divisible by an odd prime `p` cannot be a power of `2`.

Reduces `AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two` to:
- `H1`: Bridge from `1 + ∑ d ∈ n.divisors, d = 2 * n` to `AlmostPerfect n`.
- `H2`: Existence of `n ≥ 1` with an odd prime divisor `p ∣ n` satisfying
  `1 + ∑ d ∈ n.divisors, d = 2 * n`.
-/

namespace OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R2

open AlmostPerfectNumbers

private lemma not_power_of_two_of_odd_prime_dvd {n p : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hdvd : p ∣ n) : ¬ ∃ k : ℕ, n = 2 ^ k := by
  rintro ⟨k, rfl⟩
  have h2 : p ∣ 2 := hp.dvd_of_dvd_pow hdvd
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2
  have hge : 2 ≤ p := hp.two_le
  have hp2 : p = 2 := by omega
  rcases hodd with ⟨m, hm⟩
  omega

/-- Bridge from `Finset.sum` over `n.divisors` to `AlmostPerfect n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 1 + ∑ d ∈ n.divisors, d = 2 * n → AlmostPerfect n

/-- Existence of an almost perfect number with an odd prime divisor. -/
def H2 : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ (∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ n) ∧
    1 + ∑ d ∈ n.divisors, d = 2 * n

theorem main : H1 → H2 → type_of% @AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two := by
  intro h1 h2
  rcases h2 with ⟨n, hn, ⟨p, hp, hodd, hdvd⟩, hsum⟩
  exact ⟨n, h1 n hn hsum, not_power_of_two_of_odd_prime_dvd hp hodd hdvd⟩

end OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R2
