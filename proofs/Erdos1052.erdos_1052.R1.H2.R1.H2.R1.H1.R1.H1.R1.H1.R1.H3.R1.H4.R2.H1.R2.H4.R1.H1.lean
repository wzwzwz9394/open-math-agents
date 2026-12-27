import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2_H1_R2_H4_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H4.R2.H1.R2.H4.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H4.R2.H1.R2.H4.R1
-- Credit: @huurou
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/376806
-- H1 := ∀ w : ℕ, w ≤ 300 → ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →     ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →     (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →     ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →     4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →     (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →       ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →       (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧       ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →     16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →     31 ∣ n →     (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →       q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →     223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →     5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →     2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →     1024 ∣ padicValNat 2 n →     ∀ k t z : ℕ, 20 ≤ k → Odd t → padicValNat 2 n = 2 ^ k * t → z ∈ S →     z % 3 = 2 → z ∣ Nat.fermatNumber k → 2 ^ (k + 2) ∣ z - 1 →     w ∈ S → w ≤ 1100219 → ¬ w ∣ 2 ^ padicValNat 2 n + 1 → w % 8 = 7 → k ≤ L

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2_H1_R2_H4_R1.H1 := by
  intro w hw
  refine ⟨0, ?_⟩
  intro _ _ _ S _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ hLower
  intro _ _ _ _ _ _ _ _ _ _ _ _ hwMem
  -- wはSに属するので、Sの各元の下限がwにも当てはまる。
  have hwLower : 2626 ≤ w := hLower w hwMem
  exact False.elim ((Nat.not_le.mpr (by decide : 300 < 2626)) (hwLower.trans hw))
