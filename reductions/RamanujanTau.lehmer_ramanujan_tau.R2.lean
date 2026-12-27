import FormalConjectures.Wikipedia.RamanujanTau

/-!
# Prime vs. Non-Prime Split for Lehmer's Ramanujan-Tau Non-Vanishing Conjecture (`R2`)

Splits `RamanujanTau.lehmer_ramanujan_tau` (`∀ n > 0, τ n ≠ 0`) into:
- `H1`: prime arguments (`p.Prime → τ p ≠ 0`, the core Lehmer prime conjecture),
- `H2`: non-prime positive integers (`0 < n → ¬ n.Prime → τ n ≠ 0`).
-/

open RamanujanTau

namespace OMA.R_RamanujanTau_lehmer_ramanujan_tau_R2

/-- Lehmer's conjecture at prime arguments (`p.Prime → τ p ≠ 0`). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → τ p ≠ 0

/-- Non-vanishing of `τ n` at non-prime positive integers. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ n.Prime → τ n ≠ 0

theorem main : H1 → H2 → type_of% @RamanujanTau.lehmer_ramanujan_tau := by
  intro h1 h2 n hn
  by_cases hp : n.Prime
  · exact h1 n hp
  · exact h2 n hn hp

end OMA.R_RamanujanTau_lehmer_ramanujan_tau_R2
