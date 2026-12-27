import OMAReductions.R_oeis_a066435_R1_H1_R1_H1_R1

-- Step oeis-a066435.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a066435.R1.H1.R1.H1.R1
-- Credit: @huurou
-- H2 := ∀ n e o : ℕ, 300 < n → (n=3 ∨ n=21) → 3000<e → 3000<o → 2∣e → o%2=1 →     e%3=1 → 3/2 < (sigma 1 o : ℚ)/(o : ℚ) → 3≤o.primeFactors.card →     (∀ a : ℕ, e≠2^a) → (sigma 1 e)%2=0 → (sigma 1 o)%2=0 →     ((∃ p ∈ e.primeFactors, p%3=1 ∧ e.factorization p%2=1) ∨       (∃ p ∈ o.primeFactors, p%3=1 ∧ o.factorization p%2=1)) →     ¬ ((e=o+n ∧ sigma 1 e=sigma 1 o+sigma 1 n) ∨        (o=e+n ∧ sigma 1 o=sigma 1 e+sigma 1 n))

theorem OMA.solution : OMA.R_oeis_a066435_R1_H1_R1_H1_R1.H2 := by
  intro n e o hlarge hn
  rcases hn with hn | hn <;> omega

