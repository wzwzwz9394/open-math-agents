import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R2_H1_R1_H1_R1

-- Credit: @damred
/-- The allowed prime divisors leave only 223 in the interval [128, 300]. -/
private theorem small_support {r n : ℕ}
    (hp : Nat.Prime r) (hs : r ^ 2 ∣ n) (hlo : 128 ≤ r) (hhi : r ≤ 300)
    (hsmall : ∀ q : ℕ, Nat.Prime q → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) :
    r = 223 := by
  rw [Nat.pow_two] at hs
  have hd : r ∣ n := Nat.dvd_trans (Nat.dvd_mul_right r r) hs
  have h := hsmall r hp hd (by omega)
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R2_H1_R1_H1_R1.H1 := by
  intro r hhi _ hp hmod
  refine ⟨0, ?_⟩
  intro n _ _ S hmem hsize _
  intro _ _ _ _ _ _
  intro _ _ _ hsmall
  intro _ _ _ _ _ _ hr
  have heq := small_support hp ((hmem r).mp hr).2.2 (hsize r hr).1 hhi hsmall
  rw [heq] at hmod
  exact False.elim ((by decide : ¬ (223 : ℕ) % 4 = 1) hmod)
