import FormalConjectures.Wikipedia.Dickson
import Mathlib

/-!
# Reduction `Dickson.generalized_twin_primes.R3`

We decompose `Dickson.generalized_twin_primes` (for every `k > 0`, infinitely many primes `p` such
that `p + 2 * k` is prime) via a primorial `W = 210 = 2 * 3 * 5 * 7` admissibility reduction
(`W`-trick for the linear pattern `{0, 2 * k}`), completely independent of `R1` (Selberg divisor
sieve) and `R2` (dyadic Haar correlations):

* `H1` (Unconditional mod-210 local admissibility and progression-to-infinitude lift):
  (1) By the Chinese Remainder Theorem across the primes `2, 3, 5, 7`, every even shift `2 * k`
      (`k > 0`) admits a residue class `r < 210` with `Nat.Coprime r 210` and
      `Nat.Coprime (r + 2 * k) 210`, avoiding all local divisibility obstructions modulo `2, 3, 5, 7`.
  (2) Unboundedness of prime pairs `(210 * m + r, 210 * m + r + 2 * k)` in any fixed progression
      `r (mod 210)` implies `Infinite {p : ℕ | p.Prime ∧ (p + 2 * k).Prime}`.
* `H2` (Prime pairs in admissible mod-210 arithmetic progressions):
  For every `k > 0` and every mod-210 admissible residue `r < 210` with `Nat.Coprime r 210` and
  `Nat.Coprime (r + 2 * k) 210`, there are arbitrarily large `m : ℕ` for which `210 * m + r` and
  `210 * m + r + 2 * k` are both prime (the `W = 210` `W`-tricked Dickson/Hardy-Littlewood
  conjecture for `{0, 2 * k}`).
-/

namespace OMA.R_Dickson_generalized_twin_primes_R3

/-- Unconditional mod-210 admissibility for every even shift `2 * k` (`k > 0`), together with
the lift from unbounded prime pairs in a mod-210 progression to infinitude of `{p | p.Prime ∧ (p + 2 * k).Prime}`. -/
def H1 : Prop :=
  (∀ k : ℕ, 0 < k →
    ∃ r : ℕ, r < 210 ∧ Nat.Coprime r 210 ∧ Nat.Coprime (r + 2 * k) 210) ∧
  (∀ k r : ℕ,
    (∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ (210 * m + r).Prime ∧ (210 * m + r + 2 * k).Prime) →
    Infinite {p : ℕ | p.Prime ∧ (p + 2 * k).Prime})

/-- Unbounded prime pairs `(210 * m + r, 210 * m + r + 2 * k)` in every mod-210 admissible
residue class `r < 210` for every positive shift `k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k →
    ∀ r : ℕ, r < 210 → Nat.Coprime r 210 → Nat.Coprime (r + 2 * k) 210 →
      ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ (210 * m + r).Prime ∧ (210 * m + r + 2 * k).Prime

theorem main : H1 → H2 → type_of% @Dickson.generalized_twin_primes := by
  rintro ⟨hadm, hinf⟩ h2 k hk
  obtain ⟨r, hr, hcop1, hcop2⟩ := hadm k hk
  exact hinf k r (h2 k hk r hr hcop1 hcop2)

end OMA.R_Dickson_generalized_twin_primes_R3
