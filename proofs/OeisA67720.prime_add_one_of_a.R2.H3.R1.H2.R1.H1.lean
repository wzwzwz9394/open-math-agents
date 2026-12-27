import OMAReductions.R_OeisA67720_prime_add_one_of_a_R2_H3_R1_H2_R1

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private theorem small : ∀ i : Fin 151,
    3 ≤ (2*i.val + 1).primeFactors.card →
    (2*i.val)^2 + 1 = 10817 ∨ (2*i.val)^2 + 1 = 26897 ∨
    (2*i.val)^2 + 1 = 37637 ∨ (2*i.val)^2 + 1 = 52901 ∨
    (2*i.val)^2 + 1 = 64517 ∨ (2*i.val)^2 + 1 = 73985 ∨
    (2*i.val)^2 + 1 = 80657 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private theorem fewer (n : ℕ) (h : n = 10817 ∨ n = 26897 ∨ n = 37637 ∨
    n = 52901 ∨ n = 64517 ∨ n = 73985 ∨ n = 80657) :
    n.primeFactors.card < 3 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem OMA.solution : OMA.R_OeisA67720_prime_add_one_of_a_R2_H3_R1_H2_R1.H1 := by
  intro k p hk _ even _ _ h₁ h₂
  obtain ⟨j, hj⟩ := even
  have he : k = 2*j := by omega
  rw [he] at h₁ h₂
  exact (Nat.not_lt_of_ge h₂ (fewer _ (small ⟨j, by omega⟩ h₁))).elim
