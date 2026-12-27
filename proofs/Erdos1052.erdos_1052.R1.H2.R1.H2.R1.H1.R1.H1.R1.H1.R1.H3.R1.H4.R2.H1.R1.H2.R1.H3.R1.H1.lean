import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2_H1_R1_H2_R1_H3_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H4.R2.H1.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H4.R2.H1.R1.H2.R1.H3.R1
-- Credit: @huurou
-- H1 := ∀ B w : ℕ, B ≤ 300 → ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →     ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →     (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →     ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →     4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →     (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →       ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →       (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧       ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →     16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →     31 ∣ n →     (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →       q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →     223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →     5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →     2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →     1024 ∣ padicValNat 2 n →     ∀ k t z : ℕ, 20 ≤ k → Odd t → padicValNat 2 n = 2 ^ k * t → z ∈ S →     z % 3 = 2 → z ∣ Nat.fermatNumber k → 2 ^ (k + 2) ∣ z - 1 →     w ∈ S → w ≤ 1100219 → ¬ w ∣ 2 ^ padicValNat 2 n + 1 →     5001 / 5000 < ∏ p ∈ S.filter (fun p => p ≤ B), (1 + 5 / (p : ℚ)) → B < z →     (∃ p ∈ S, p ≠ w ∧ B < p ∧ ¬ w ∣ n.factorization p ∧       p ^ (w - 1) ≡ 1 [MOD w ^ 2] ∧       w ^ 2 ∣ p ^ (n.factorization p % (w - 1)) + 1) → k ≤ L

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2_H1_R1_H2_R1_H3_R1.H1 := by
  intro B w hB
  refine ⟨0, ?_⟩
  intro n _ _ S _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ hS
  intro _ _ k t z _ _ _ _ _ _ _ _ _ _ hprod
  -- 300 以下の要素は S に含まれないので、積の添字集合は空になる
  have hEmpty : S.filter (fun p => p ≤ B) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp hpB
    have hLower := hS p hp
    exact (show ¬ (2626 : ℕ) ≤ 300 by decide) (hLower.trans (hpB.trans hB))
  rw [hEmpty, Finset.prod_empty] at hprod
  norm_num at hprod
