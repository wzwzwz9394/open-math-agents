import OMAReductions.R_Erdos1053_erdos_1053_variants_guy_R1_H3_R1

namespace OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H3_R1_H2_R1

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

private lemma splitSigma (p b a : ℕ) (hp : p.Prime) (hc : p.Coprime b) :
    σ 1 ((p ^ a * b) ^ 2) =
      (∑ i ∈ range (a * 2 + 1), p ^ i) * σ 1 (b ^ 2) := by
  rw [mul_pow, ← pow_mul, isMultiplicative_sigma.map_mul_of_coprime
    ((hc.pow_left _).pow_right _), sigma_one_apply_prime_pow hp]

/-- Bound only the number of distinct primes, allowing arbitrary primes and exponents. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → Odd k → ∃ r : ℕ, ∀ m : ℕ, Odd m →
    σ 1 (m ^ 2) = k * m ^ 2 → m.primeFactors.card ≤ r

/-- Uniform isolation from below for ratios of odd squares with bounded support.
In a limiting Euler product, a prime escaping to infinity contributes one,
while an unbounded exponent at a fixed odd prime contributes p/(p-1).
The latter introduces an even denominator against an odd numerator. -/
def H2 : Prop :=
  ∀ k r : ℕ, 3 ≤ k → Odd k → ∃ C : ℕ, ∀ d : ℕ, Odd d →
    d.primeFactors.card ≤ r → σ 1 (d ^ 2) < k * d ^ 2 →
    σ 1 (d ^ 2) ≤ C * (k * d ^ 2 - σ 1 (d ^ 2))

theorem main : H1 → H2 → OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H3_R1.H2 := by
  intro h1 h2 k hk ho
  obtain ⟨r, hr⟩ := h1 k hk ho
  obtain ⟨C, hC⟩ := h2 k r hk ho
  refine ⟨(2*C+1)^r + 1, ?_⟩
  intro m hm hodd he
  have hm0 : m ≠ 0 := by omega
  have hs := hr m hodd he
  have bound (p : ℕ) (h : p ∈ m.primeFactors) : p ^ m.factorization p ≤ 2*C+1 := by
    have hp := Nat.prime_of_mem_primeFactors h
    have hp0 := hp.pos
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero
      (hp.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors h)).ne'
    let b := m / p ^ m.factorization p
    have hc : p.Coprime b := Nat.coprime_ordCompl hp hm0
    have hb : p ^ (a+1) * b = m := by
      rw [← Nat.succ_eq_add_one, ← ha]
      exact Nat.ordProj_mul_ordCompl_eq_self m p
    have hb0 : b ≠ 0 := by intro e; apply hm0; rw [← hb, e, mul_zero]
    have hB := sigma_pos 1 (b^2) (pow_ne_zero _ hb0)
    let d := p ^ a * b
    have hd : p*d = m := by simp only [d, ← mul_assoc, ← pow_succ', hb]
    have hdv : d ∣ m := hd ▸ dvd_mul_left d p
    have step : σ 1 (m^2) = p^2 * σ 1 (d^2) + (p+1)*σ 1 (b^2) := by
      unfold d
      rw [← hb, splitSigma p b _ hp hc, splitSigma p b _ hp hc,
        show (a+1)*2+1 = a*2+1+1+1 by omega, geom_sum_succ, geom_sum_succ]
      ring
    rw [he, ← hd, mul_pow, show k*(p^2*d^2) = p^2*(k*d^2) by ring] at step
    have lt : σ 1 (d^2) < k*d^2 := by
      apply Nat.lt_of_mul_lt_mul_left (a := p^2)
      rw [step]
      exact Nat.lt_add_of_pos_right (by positivity)
    have gap := hC d (hodd.of_dvd_nat hdv)
      ((card_le_card (Nat.primeFactors_mono hdv hm0)).trans hs) lt
    have eq : p^2*(k*d^2 - σ 1 (d^2)) = (p+1)*σ 1 (b^2) := by
      rw [Nat.mul_sub, step, Nat.add_sub_cancel_left]
    have low : p^(a*2)*σ 1 (b^2) ≤ σ 1 (d^2) := by
      unfold d
      rw [splitSigma p b _ hp hc, geom_sum_succ']
      exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    have le : p^(a+1)* (p * σ 1 (b^2)) ≤ 2*C*(p * σ 1 (b^2)) := by
      calc
        _ = p^2 * (p^a * σ 1 (b^2)) := by ring
        _ ≤ p^2 * (p^(a*2)*σ 1 (b^2)) := by
          gcongr
          omega
        _ ≤ p^2 * (C * (k*d^2 - σ 1 (d^2))) := Nat.mul_le_mul_left _ (low.trans gap)
        _ = C * ((p+1)*σ 1 (b^2)) := by rw [mul_left_comm, eq]
        _ ≤ C * ((2*p)*σ 1 (b^2)) := by gcongr; omega
        _ = _ := by ring
    rw [ha]
    exact (Nat.le_of_mul_le_mul_right le (by positivity)).trans (by omega)
  have upper : m ≤ (2*C+1)^r := by
    calc
      m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
        (Nat.prod_factorization_pow_eq_self hm0).symm
      _ ≤ ∏ _p ∈ m.primeFactors, (2*C+1) := prod_le_prod' bound
      _ = (2*C+1)^m.primeFactors.card := prod_const _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hs
  omega

end OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H3_R1_H2_R1
