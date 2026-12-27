import OMAReductions.R_RudinsConjecture_rudins_conjecture_strong_R1

/-!
# `sSup` Elimination (`Qmax` to Universal Progression Bound), `(24, 1)` Discharge, and Step-Parity Split for Strong Rudin Conjecture (`R1.H2`)

Unconditionally proves:
1. `Qmax N ≤ Q N 24 1` follows from the supremum-free universal inequality
   `∀ q a : ℕ, IsNontrivial q a → Q N q a ≤ Q N 24 1` via `csSup_le` (with nonemptiness
   witnessed by `isNontrivial_24_1`).
2. The extremal progression `(q, a) = (24, 1)` is discharged trivially by reflexivity.

Splits `RudinsConjecture.rudins_conjecture_strong.R1.H2` cleanly by the parity of the common
difference `q` into:
- `H1`: odd-step nontrivial arithmetic progressions (`Odd q`);
- `H2`: even-step nontrivial arithmetic progressions (`Even q`, `(q, a) ≠ (24, 1)`).
-/

namespace OMA.R_RudinsConjecture_rudins_conjecture_strong_R1_H2_R1

open RudinsConjecture

/-- Odd-step nontrivial arithmetic progressions (`Odd q`) bounded by `Q N 24 1`. -/
def H1 : Prop :=
  ∀ N : ℕ, 6 ≤ N → ∀ q a : ℕ, IsNontrivial q a → Odd q → Q N q a ≤ Q N 24 1

/-- Even-step nontrivial arithmetic progressions (`Even q`, `(q, a) ≠ (24, 1)`) bounded by
`Q N 24 1`. -/
def H2 : Prop :=
  ∀ N : ℕ, 6 ≤ N → ∀ q a : ℕ, IsNontrivial q a → Even q → (q, a) ≠ (24, 1) →
    Q N q a ≤ Q N 24 1

theorem main : H1 → H2 → OMA.R_RudinsConjecture_rudins_conjecture_strong_R1.H2 := by
  intro hodd hev N hN
  unfold Qmax
  refine csSup_le ⟨Q N 24 1, 24, 1, isNontrivial_24_1, rfl⟩ ?_
  rintro _ ⟨q, a, hnt, rfl⟩
  by_cases h24 : (q, a) = (24, 1)
  · rcases Prod.mk.inj h24 with ⟨rfl, rfl⟩
    exact le_rfl
  · rcases Nat.even_or_odd q with hq_ev | hq_odd
    · exact hev N hN q a hnt hq_ev h24
    · exact hodd N hN q a hnt hq_odd

end OMA.R_RudinsConjecture_rudins_conjecture_strong_R1_H2_R1
