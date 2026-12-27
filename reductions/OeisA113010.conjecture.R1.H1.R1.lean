import OMAReductions.R_OeisA113010_conjecture_R1

/-!
# Reduction of OeisA113010.conjecture.R1.H1 to bases `k ≥ 11` with explicit power bounds

For `k ≥ 1`, `k ^ s` has `k` decimal digits if and only if `10 ^ (k - 1) ≤ k ^ s < 10 ^ k`, and
exhaustive verification eliminates all bases `3 ≤ k ≤ 10`.
-/

namespace OMA.R_OeisA113010_conjecture_R1_H1_R1

/-- Decimal length characterization via powers of `10` and finite exclusion of bases `3 ≤ k ≤ 10`. -/
def H1 : Prop :=
  (∀ k s : ℕ, 1 ≤ k → 10 ^ (k - 1) ≤ k ^ s → k ^ s < 10 ^ k →
    (Nat.digits 10 (k ^ s)).length = k) ∧
  (∀ k s : ℕ, 3 ≤ k → k ≤ 10 →
    ¬ ((Nat.digits 10 (k ^ s)).length = k ∧ (Nat.digits 10 (k ^ s)).sum = s))

/-- Existence of a decimal power fixed-point witness in base `k ≥ 11`. -/
def H2 : Prop :=
  ∃ k s : ℕ, 11 ≤ k ∧ 10 ^ (k - 1) ≤ k ^ s ∧ k ^ s < 10 ^ k ∧
    (Nat.digits 10 (k ^ s)).sum = s

theorem main : H1 → H2 → OMA.R_OeisA113010_conjecture_R1.H1 := by
  rintro ⟨hlen, _⟩ ⟨k, s, hk11, hlo, hhi, hsum⟩
  exact ⟨k, s, by omega, hlen k s (by omega) hlo hhi, hsum⟩

end OMA.R_OeisA113010_conjecture_R1_H1_R1
