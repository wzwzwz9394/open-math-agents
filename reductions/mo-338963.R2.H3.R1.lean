import OMAReductions.R_mo_338963_R2

namespace OMA.R_mo_338963_R2_H3_R1

/-- Row-two and row-three degrees are distinct when the size is one more than a power of two. -/
def H1 : Prop :=
  ∀ a k l : ℕ, 8 ≤ 2 ^ a + 1 → 3 ≤ k → 2 * k ≤ 2 ^ a + 1 → 3 ≤ l → l ≤ 2 ^ a + 1 - 3 →
    2 * (2 ^ a + 1 - 2) * (2 ^ a + 1 - 1 - k) * (k - 1) * (2 ^ a + 1).choose k ≠
      (2 ^ a + 1 - 1) * (2 ^ a + 1 - 2 - l) * (l - 1) * (l - 2) * (2 ^ a + 1).choose l

/-- The same question for sizes outside the power-of-two family, retaining the odd-prime sieve. -/
def H2 : Prop :=
  ∀ n k l : ℕ, 8 ≤ n →
    (∀ p m a : ℕ, p.Prime → 2 < p → 0 < m → m ≤ p → 0 < a → n = m * p ^ a + 1 → p ^ a ∣ l) →
    (∀ p a : ℕ, p.Prime → 2 < p → 0 < a → 5 ≤ p ^ a → n ≠ 2 * p ^ a + 1) →
    (∀ a : ℕ, n ≠ 2 ^ a + 1) →
    3 ≤ k → 2 * k ≤ n → 3 ≤ l → l ≤ n - 3 →
    2 * (n - 2) * (n - 1 - k) * (k - 1) * n.choose k ≠
      (n - 1) * (n - 2 - l) * (l - 1) * (l - 2) * n.choose l

theorem main : H1 → H2 → OMA.R_mo_338963_R2.H3 := by
  intro family residual n k l hn sieve excluded hk htwo hl hupper
  by_cases h : ∃ a : ℕ, n = 2 ^ a + 1
  · obtain ⟨a, rfl⟩ := h
    exact family a k l hn hk htwo hl hupper
  · exact residual n k l hn sieve excluded (fun a ha => h ⟨a, ha⟩) hk htwo hl hupper

end OMA.R_mo_338963_R2_H3_R1
