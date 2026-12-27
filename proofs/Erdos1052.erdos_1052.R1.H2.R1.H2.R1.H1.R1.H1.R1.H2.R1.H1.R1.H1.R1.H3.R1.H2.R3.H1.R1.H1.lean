import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R3.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R3.H1.R1
-- Credit: @huurou
-- H1 := ∀ b r : ℕ, b ≤ 300 → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →     ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →     (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →     ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097 →     4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →     (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →       ∏ z ∈ N, (((z:ℚ)+1)/((z:ℚ)-2-N.card)) ≤ 2101/2097 →       (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z%3=2) ∧ ∀ z ∈ N, z%3=2 → Even (n.factorization z)) →     16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →     31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →     ∏ z ∈ S, (1+5/(z:ℚ)) ≤ 5001/5000 → (∀ z ∈ S, 25000 ≤ z) →     8191 ∣ n → ¬7933 ∣ n → 16381 ∣ n → ¬19423 ∣ n →     (126943 ∣ n → 126943^2 ∣ n) → (131071 ∣ n → 131071^2 ∣ n) →     31653/31652 < ∏ z ∈ S, (1+5/(z:ℚ)) → S.card ≤ 298 →     (∀ p : ℕ, p.Prime → p ∣ n → ¬p^2 ∣ n → p < 68378 →       p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607 ∨ p=3967 ∨ p=8191 ∨ p=16381) →     2 ≤ S.card → b ∈ S → r ∈ S → b < 47162223 → b < r →     (∀ z ∈ S, b ≤ z) → (∀ z ∈ S, z ≠ b → r ≤ z) → padicValNat 2 n ≤ A

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3_H1_R1.H1 := by
  intro b r hb
  refine ⟨0, ?_⟩
  intro n _ _ S
  intro _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ hLower
  intro _ _ _ _ _ _ _ _ _ _ hbIn
  have impossible : ¬ 25000 ≤ 300 := by decide
  exact (impossible (Nat.le_trans (hLower b hbIn) hb)).elim
