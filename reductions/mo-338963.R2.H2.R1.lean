import OMAReductions.R_mo_338963_R2

namespace OMA.R_mo_338963_R2_H2_R1

/-- In the hook versus two-row degree comparison, powers of two are
    excluded by an obstruction modulo 8. -/
def H1 : Prop :=
  ∀ n k j : ℕ, 8 ≤ n → (∃ a : ℕ, n = 2^a) →
    3 ≤ k → k ≤ n - 3 → 2 ≤ j → 2*j ≤ n - 1 →
    2 * (n - 2) * (n - 1).choose j ≠ (n - 2 - k) * (k - 1) * (k - 2) * n.choose k

/-- The remaining Diophantine core, with the original sieve conditions. -/
def H2 : Prop :=
  ∀ n k j : ℕ, 8 ≤ n → (¬ IsPrimePow n ∨ 2 ∣ n) →
    ¬ (∃ p a : ℕ, p.Prime ∧ 2 < p ∧ 0 < a ∧ n = 2*p^a) →
    (∀ p m a : ℕ, p.Prime → 2 < p → 0 < m → m ≤ p → 0 < a →
      n = m*p^a → ∃ t u : ℕ, 0 < t ∧ t < m ∧ u < m ∧ k = p^a*t ∧
        (((m-1).choose u : ℕ) : ZMod p)^2 = ((m.choose t : ℕ) : ZMod p)^2) →
    ¬ (∃ a : ℕ, n = 2^a) →
    3 ≤ k → k ≤ n - 3 → 2 ≤ j → 2*j ≤ n - 1 →
    2 * (n - 2) * (n - 1).choose j ≠ (n - 2 - k) * (k - 1) * (k - 2) * n.choose k

theorem main : H1 → H2 → OMA.R_mo_338963_R2.H2 := by
  intro h₁ h₂ n k j hn hpp htwop hgrid hk hkn hj hjn
  by_cases hpow : ∃ a : ℕ, n = 2^a
  · exact h₁ n k j hn hpow hk hkn hj hjn
  · exact h₂ n k j hn hpp htwop hgrid hpow hk hkn hj hjn

end OMA.R_mo_338963_R2_H2_R1
