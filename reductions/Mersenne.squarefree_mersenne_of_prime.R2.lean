import FormalConjectures.Wikipedia.Mersenne

/-!
# Small-Prime Discharges (`p = 2, 3`) and Mod-4 Split (`p ≥ 5`) for Squarefree Mersenne Numbers (`R2`)

Unconditionally discharges `p = 2` and `p = 3` via `Mersenne.squarefree_mersenne_small_primes`,
and splits odd primes `5 ≤ p` into `p % 4 = 1` (`H1`) and `p % 4 = 3` (`H2`).
-/

open Mersenne

namespace OMA.R_Mersenne_squarefree_mersenne_of_prime_R2

/-- Squarefreeness of `M_p` for primes `p ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → Squarefree (mersenne p)

/-- Squarefreeness of `M_p` for primes `p ≥ 7` with `p ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p % 4 = 3 → Squarefree (mersenne p)

theorem main : H1 → H2 → type_of% @Mersenne.squarefree_mersenne_of_prime := by
  intro h1 h2 p hp
  by_cases hp2 : p = 2
  · subst hp2; exact squarefree_mersenne_small_primes.1
  · by_cases hp3 : p = 3
    · subst hp3; exact squarefree_mersenne_small_primes.2.1
    · have hodd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with rfl | h
        · exact absurd rfl hp2
        · exact h
      have hge5 : 5 ≤ p := by
        have := hp.two_le
        omega
      have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hmod4 with hm1 | hm3
      · exact h1 p hp hm1
      · exact h2 p hp (by omega) hm3

end OMA.R_Mersenne_squarefree_mersenne_of_prime_R2
