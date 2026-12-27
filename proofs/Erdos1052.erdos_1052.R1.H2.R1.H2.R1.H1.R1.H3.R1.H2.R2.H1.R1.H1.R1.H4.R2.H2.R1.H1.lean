import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H4_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H1.R1.H1.R1.H4.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H1.R1.H1.R1.H4.R2.H2.R1
-- Credit: @huurou
-- H1 := ∀ r s : ℕ, r ≤ 300 → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →     ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →     (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →     ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →     4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →     (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →       ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →       (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧       ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →     16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →     31 ∣ n →     (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →       q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →     607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →     5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →     3 ≤ S.card → S.card ≤ 15 → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →     ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n → 80 ≤ padicValNat 2 n →     r ∈ S → r ≠ 65537 → 6000 ≤ r → r < 2000000 → r ∣ 2^padicValNat 2 n+1 → 64 ∣ r-1 →     s ∈ S → s ≠ 65537 → s ≠ r → s < 1500000 →     ¬ (6000 ≤ s ∧ s ∣ 2^padicValNat 2 n+1) → padicValNat 2 n ≤ A

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H4_R2_H2_R1.H1 := by
  intro r _s hrUpper
  refine ⟨0, ?_⟩
  intro _n _hUnitary _hNonSquarefree _S _hS _hMin _hRatio _hDiv4 _hDiv3 _hDiv5 _hDiv7 _hDiv19
  intro _hExtend _hDiv16 _hRem64 _hDiv31 _hPrimes _hDiv607 _hDiv223 _hNot3967 _hExp48
  intro _hProd _hMinCard _hMaxCard _hRem32 _hDiv65537 _hExpNot3 _hExpNot7 _hExp80 _hrMem _hrNe hrLower
  exact ((show ¬ ((6000 : ℕ) ≤ 300) by decide) (hrLower.trans hrUpper)).elim

