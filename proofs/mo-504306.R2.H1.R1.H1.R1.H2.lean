import OMAReductions.R_mo_504306_R2_H1_R1_H1_R1

-- Step mo-504306.R2.H1.R1.H1.R1.H2: hypothesis H2 of reduction mo-504306.R2.H1.R1.H1.R1
-- Credit: @seionwon
-- H2 := ∀ n : ℤ, (∀ p : ℕ, p.Prime → (p : ℤ) ∣ n → (p : ℤ) ^ 2 ∣ n) →
--   radical n.natAbs ^ 2 ∣ n.natAbs

theorem OMA.solution : OMA.R_mo_504306_R2_H1_R1_H1_R1.H2 := by
  intro n hpow
  rw [Nat.radical_eq_prod_primeFactors, ← Finset.prod_pow]
  have hprod_dvd : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ^ 2 ∣ n.natAbs) →
      (∏ p ∈ s, p ^ 2) ∣ n.natAbs := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert a s ha ih =>
      intro hs
      rw [Finset.prod_insert ha]
      have hpa : a.Prime ∧ a ^ 2 ∣ n.natAbs := hs a (Finset.mem_insert_self a s)
      have hrest : ∀ p ∈ s, p.Prime ∧ p ^ 2 ∣ n.natAbs :=
        fun p hp => hs p (Finset.mem_insert_of_mem hp)
      refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ hpa.2 (ih hrest)
      exact Nat.coprime_prod_right_iff.mpr fun q hq =>
        Nat.coprime_pow_primes 2 2 hpa.1 (hrest q hq).1 (fun heq => ha (heq ▸ hq))
  refine hprod_dvd n.natAbs.primeFactors fun p hp => ?_
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd_int : (p : ℤ) ∣ n := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
  have hsq_int : ((p ^ 2 : ℕ) : ℤ) ∣ n := by
    simpa only [Nat.cast_pow] using hpow p hprime hdvd_int
  exact ⟨hprime, Int.natCast_dvd.mp hsq_int⟩
