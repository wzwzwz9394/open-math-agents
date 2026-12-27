import FormalConjectures.Wikipedia.PierpontPrime

/-!
# Lucas Primality Test Reduction for Infinitude of Pierpont Primes (`R4`)

Unconditionally proves the growth bound `a + b < 2 ^ a * 3 ^ b + 1` for all `a, b : ℕ`.

Reduces `PierpontPrime.infinitely_many_pierpont_primes` to:
- `H1`: Lucas primality criterion for `p = 2 ^ a * 3 ^ b + 1` (`1 ≤ a, 1 ≤ b`): existence of a
  primitive-root witness `g : ℕ` modulo `p` (with `g^(2^a 3^b) % p = 1`, `g^(2^(a-1) 3^b) % p ≠ 1`,
  and `g^(2^a 3^(b-1)) % p ≠ 1`) implies `p.Prime`.
- `H2`: Existence of arbitrarily large exponent sums `a + b ≥ N` (`1 ≤ a, 1 ≤ b`) having a
  Lucas primality witness `g` for `2 ^ a * 3 ^ b + 1`.
-/

namespace OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R4

open PierpontPrime

private lemma add_lt_two_pow_mul_three_pow_succ (a b : ℕ) :
    a + b < 2 ^ a * 3 ^ b + 1 := by
  have h1 : a + b < 2 ^ (a + b) := Nat.lt_two_pow_self
  have h2 : 2 ^ (a + b) = 2 ^ a * 2 ^ b := pow_add 2 a b
  have h3 : 2 ^ b ≤ 3 ^ b := Nat.pow_le_pow_left (by omega) b
  have h4 : 2 ^ a * 2 ^ b ≤ 2 ^ a * 3 ^ b := Nat.mul_le_mul_left (2 ^ a) h3
  omega

/-- Lucas primality test for `2 ^ a * 3 ^ b + 1` (`1 ≤ a`, `1 ≤ b`). -/
def H1 : Prop :=
  ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    let p := 2 ^ a * 3 ^ b + 1
    (∃ g : ℕ, g ^ (2 ^ a * 3 ^ b) % p = 1 ∧
      g ^ (2 ^ (a - 1) * 3 ^ b) % p ≠ 1 ∧
      g ^ (2 ^ a * 3 ^ (b - 1)) % p ≠ 1) →
    p.Prime

/-- Arbitrarily large exponent sums `a + b ≥ N` (`1 ≤ a`, `1 ≤ b`) with a Lucas primality witness. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ N ≤ a + b ∧
    let p := 2 ^ a * 3 ^ b + 1
    ∃ g : ℕ, g ^ (2 ^ a * 3 ^ b) % p = 1 ∧
      g ^ (2 ^ (a - 1) * 3 ^ b) % p ≠ 1 ∧
      g ^ (2 ^ a * 3 ^ (b - 1)) % p ≠ 1

theorem main : H1 → H2 → type_of% @PierpontPrime.infinitely_many_pierpont_primes := by
  intro h1 h2
  apply Set.infinite_of_forall_exists_gt
  intro N
  rcases h2 N with ⟨a, b, ha, hb, hge, hg⟩
  have hprime : (2 ^ a * 3 ^ b + 1).Prime := h1 a b ha hb hg
  have hgt : N < 2 ^ a * 3 ^ b + 1 :=
    lt_of_le_of_lt hge (add_lt_two_pow_mul_three_pow_succ a b)
  exact ⟨2 ^ a * 3 ^ b + 1, ⟨hprime, a, b, rfl⟩, hgt⟩

end OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R4
