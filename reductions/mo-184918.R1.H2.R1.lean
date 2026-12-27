import OMAReductions.R_mo_184918_R1

/-!
# Reduction of mo-184918.R1.H2 by shifting past small primes so `log (log p) > 0`

Shifting the summation index by `7` preserves summability (`summable_nat_add_iff 7`) and ensures
`Nat.nth Nat.Prime (n + 8) ≥ n + 10 ≥ 10 > exp 2`, so both `log p > 2` and `log (log p) > 0`
are strictly positive on the entire remaining tail.
-/

namespace OMA.R_mo_184918_R1_H2_R1

open OMA.S_mo_184918 (gap)

/-- Index-shift invariance of `Summable` and strict positivity `log p > 2`, `log (log p) > 0` for `k ≥ 8`. -/
def H1 : Prop :=
  (∀ f : ℕ → ℝ, Summable (fun n => f (n + 7)) → Summable f) ∧
  (∀ n : ℕ,
    10 ≤ Nat.nth Nat.Prime (n + 8) ∧
    2 < Real.log (Nat.nth Nat.Prime (n + 8) : ℝ) ∧
    0 < Real.log (Real.log (Nat.nth Nat.Prime (n + 8) : ℝ)))

/-- Summability on the shifted tail `n + 7` where `log p_{n+8} > 2` and `log (log p_{n+8}) > 0`. -/
def H2 : Prop :=
  (∀ n : ℕ,
    10 ≤ Nat.nth Nat.Prime (n + 8) ∧
    2 < Real.log (Nat.nth Nat.Prime (n + 8) : ℝ) ∧
    0 < Real.log (Real.log (Nat.nth Nat.Prime (n + 8) : ℝ))) →
  Summable (fun n : ℕ =>
    if (gap (n + 8) : ℝ) < Real.log (Nat.nth Nat.Prime (n + 8)) /
        Real.log (Real.log (Nat.nth Nat.Prime (n + 8))) ∧
        (gap (n + 7) : ℝ) < Real.sqrt (Nat.nth Nat.Prime (n + 8))
    then (1 : ℝ) / (Nat.nth Nat.Prime (n + 8) : ℝ) else 0)

theorem main : H1 → H2 → OMA.R_mo_184918_R1.H2 := by
  rintro ⟨hshift, hbounds⟩ h2
  apply hshift
  simpa [Nat.add_assoc] using h2 hbounds

end OMA.R_mo_184918_R1_H2_R1
