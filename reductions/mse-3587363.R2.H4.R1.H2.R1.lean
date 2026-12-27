import OMAReductions.R_mse_3587363_R2_H4_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mse_3587363_R2_H4_R1_H2_R1

def H1 : Prop :=
  ∀ n p m e : ℕ, n ≤ 300 → 15000 < n → 5 ≤ e → e.Prime → e + e ≤ n →
    p.Prime → 3 < p → p < n → n < 2 * p →
    (∃ q : ℕ, q.Prime ∧ n + 2 < q ∧ q ∣ m) →
    p ^ 5 ∣ n.factorial + p → Nat.ModEq (e ^ 2) (p ^ e) p → n.factorial + p ≠ m ^ e

def H2 : Prop :=
  ∀ n p m e : ℕ, 300 < n → 15000 < n → 5 ≤ e → e.Prime → e + e ≤ n →
    p.Prime → 3 < p → p < n → n < 2 * p →
    (∃ q : ℕ, q.Prime ∧ n + 2 < q ∧ q ∣ m) →
    p ^ 5 ∣ n.factorial + p → Nat.ModEq (e ^ 2) (p ^ e) p → n.factorial + p ≠ m ^ e

theorem main : H1 → H2 → OMA.R_mse_3587363_R2_H4_R1.H2 := by
  intro h1 h2 n p m e
  by_cases h : n ≤ 300
  · exact h1 n p m e h
  · exact h2 n p m e (Nat.lt_of_not_ge h)

end OMA.R_mse_3587363_R2_H4_R1_H2_R1
