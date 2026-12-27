import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R1.H1.R1.H2.R3.H1 of Erdos Problem 1052.
-- Proof: put b = 2^a c and P = prod S. The primes of S are distinct and do not divide b, so
-- b * P has prime factors b.primeFactors (disjoint union) S, the same exponents as b on the
-- first part and exponent 1 on S. The product of (1 + q^e) over b * P is then the left side
-- of the balance, which equals 2 * (b * P). By the unitary divisor product formula, the proper
-- unitary divisors of b * P sum to b * P. The 2-adic exponent is a, since c is odd and 2 is not in S.

namespace OMA.Erdos1052StepPackage

theorem facP {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (q : ℕ) :
    (∏ p ∈ S, p).factorization q = if q ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod (fun p hp => (hS p hp).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(hS p hp).factorization, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem solution_aux : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R3.H1 := by
  classical
  intro c a S hc ha hS hbal
  set b := 2 ^ a * c with hb
  set P := ∏ p ∈ S, p with hP
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  have h2c : ¬ 2 ∣ c := by
    rintro ⟨k, rfl⟩
    exact (Nat.not_even_iff_odd.mpr hc) (even_two_mul k)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact h2c (dvd_zero 2)
  have hb0 : b ≠ 0 := by
    rw [hb]
    positivity
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hSp p hp).ne_zero
  have hN0 : b * P ≠ 0 := mul_ne_zero hb0 hP0
  have hfN : ∀ q, (b * P).factorization q = b.factorization q + (if q ∈ S then 1 else 0) := by
    intro q
    rw [Nat.factorization_mul hb0 hP0, Finsupp.add_apply, hP, facP hSp]
  have hSb : ∀ p ∈ S, b.factorization p = 0 := fun p hp =>
    Nat.factorization_eq_zero_of_not_dvd (hS p hp).2
  have hdisj : Disjoint b.primeFactors S := by
    rw [Finset.disjoint_left]
    intro q hq hqS
    exact (hS q hqS).2 (Nat.dvd_of_mem_primeFactors hq)
  have hpfP : P.primeFactors = S := Nat.primeFactors_prod hSp
  have hpfN : (b * P).primeFactors = b.primeFactors ∪ S := by
    rw [Nat.primeFactors_mul hb0 hP0, hpfP]
  have hprod : ∏ q ∈ (b * P).primeFactors, (1 + q ^ (b * P).factorization q) = 2 * (b * P) := by
    rw [hpfN, Finset.prod_union hdisj]
    have e1 : ∏ q ∈ b.primeFactors, (1 + q ^ (b * P).factorization q) =
        ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q) := by
      apply Finset.prod_congr rfl
      intro q hq
      rw [hfN, if_neg (fun h => Finset.disjoint_left.mp hdisj hq h), add_zero]
    have e2 : ∏ q ∈ S, (1 + q ^ (b * P).factorization q) = ∏ q ∈ S, (1 + q) := by
      apply Finset.prod_congr rfl
      intro q hq
      rw [hfN, if_pos hq, hSb q hq, zero_add, pow_one]
    rw [e1, e2, hbal]
    ring
  have hb2 : b.factorization 2 = a := by
    rw [hb, Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2c, add_zero]
  have h2S : (2 : ℕ) ∉ S := by
    intro h
    apply (hS 2 h).2
    rw [hb]
    exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c
  refine ⟨?_, ?_, ?_⟩
  · unfold Erdos1052.IsUnitaryPerfect
    have h1 := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_sum_proper_add hN0
    rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hN0, hprod, two_mul] at h1
    exact ⟨(Nat.add_right_cancel h1).symm, Nat.pos_of_ne_zero hN0⟩
  · rw [hfN, if_neg h2S, hb2, add_zero]
  · intro p hp
    rw [hfN, if_pos hp, hSb p hp, zero_add]

end OMA.Erdos1052StepPackage

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R3.H1 :=
  OMA.Erdos1052StepPackage.solution_aux
