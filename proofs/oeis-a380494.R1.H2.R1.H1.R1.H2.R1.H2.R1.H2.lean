import OMAReductions.R_oeis_a380494_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Step oeis-a380494.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a380494.R1.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H2 := ∀ p q i : ℕ, 300 < p → 19 < p → p.Prime → q.Prime → p < q → q ≤ 113 →     (∀ r, p < r → r < q → ¬ Nat.Prime r) →     (Nat.digits 10 (a (i+1))).sum + 1 = q →     (∀ j < i, (Nat.digits 10 (a (j+1))).sum + 1 ≠ q) →     ∃ j < i, (Nat.digits 10 (a (j+1))).sum + 1 = p

theorem OMA.solution : OMA.R_oeis_a380494_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro p q i hp _ _ _ hpq hq
  omega
