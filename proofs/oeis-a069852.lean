import OMAStatements.S_oeis_a069852
import Mathlib

open Finset OMA.S_oeis_a069852 Nat
variable (p q) [Fact (Nat.Prime p)]
abbrev R := (Rat.padicValuation p).integer
theorem I (h : Nat.Prime q) (g : p ≠ q) : (q:ℚ)⁻¹ ∈ R p := by
  apply Rat.padicValuation_le_one_iff.2
  simpa [h.ne_zero, prime_dvd_prime_iff_eq Fact.out h]
theorem W (h : Nat.Prime q) : p*(q:ℚ)⁻¹ ∈ R p := if g : p = q then by simp [g, h.ne_zero] else mul_mem (natCast_mem _ _) (I _ _ h g)
theorem V i : p*bernoulli i ∈ R p := by
  obtain ⟨k, rfl | rfl⟩ := i.even_or_odd'
  · have ⟨z, h⟩ := Bernoulli.vonStaudt_clausen k
    rw [eq_sub_of_add_eq h.symm, mul_sub, mul_sum]
    exact sub_mem (mul_mem (natCast_mem _ _) (intCast_mem _ _)) (sum_mem fun q h => by simpa using W p q (by simp_all))
  · cases k
    · simpa [bernoulli_one, neg_div] using W p 2 prime_two
    · rw [bernoulli_eq_zero_of_odd] <;> simp
theorem OMA.solution : type_of% @OMA.S_oeis_a069852.main := by
  intro n hn
  have e : bernoulli (2*n+1) = 0 := bernoulli_eq_zero_of_odd (by simp) (by grind)
  rw [a]
  generalize 2*n = m at *
  let B u := 5^(m+1)*(Polynomial.bernoulli (m+1)).eval u
  have f u : B u = ∑ i ∈ range (m+1), bernoulli i * (m+1).choose i * 5^i*(5*u)^(m+1-i) := by
    simp [B, Polynomial.bernoulli, Polynomial.eval_finset_sum, mul_sum, sum_range_succ _ (m+1), e]
    congr! 1 with i h
    grind [mul_pow, pow_mul_pow_sub (5:ℚ) (by grind : i ≤ m+1)]
  trans B (1/5)
  · simp [f]
  have ⟨w, k⟩ : ∃ w : ℤ, w = (B (1/5)-1)/5 := ⟨_, (Rat.den_eq_one_iff _).1 (eq_one_iff_not_exists_prime_dvd.2 fun p hp => by
    have := Fact.mk hp
    apply Rat.padicValuation_le_one_iff.1
    change _ ∈ R p
    by_cases g : p = 5
    · subst g
      rw [f, sum_range_succ']
      simp [sum_div]
      apply sum_mem
      rintro (_ | i) h
      · convert mul_mem (I 5 2 prime_two (by simp)) (intCast_mem _ (-(m+1))) using 1
        simp
        ring
      convert mul_mem (V 5 (i+2)) (natCast_mem _ ((m+1).choose (i+2)*5^i)) using 1
      grind
    obtain ⟨u, h⟩ := exists_mul_mod_eq_one_of_coprime ((coprime_primes prime_five hp).2 (by grind)) hp.one_lt
    refine mul_mem (sub_mem ?_ (one_mem _)) (I _ _ prime_five g)
    rw [← sub_add_cancel (B _) (B u)]
    apply add_mem
    · rw [f, f, ← sum_sub_distrib]
      apply sum_mem
      intro i _
      obtain ⟨w, h⟩ := (ModEq.pow (m+1-i) (h.2.trans (mod_eq_of_lt hp.one_lt).symm)).dvd
      convert mul_mem (V p i) (intCast_mem _ ((m+1).choose i*5^i*w)) using 1
      qify at h
      push_cast
      grind
    · simp only [B, Polynomial.bernoulli_succ_eval, e]
      exact_mod_cast natCast_mem (R p) (5^(m+1)*(0+(m+1)*∑ k ∈ range u, k^m)))⟩
  rw [show Polynomial.eval _ _ = ((5*w+1:ℤ):ℚ)/((5^(m+1):ℤ):ℚ) by simp; field_simp; grind, Rat.num_div_eq_of_coprime (by simp) (Int.isCoprime_iff_gcd_eq_one.1 (.pow_right ⟨1, -w, by ring⟩))]
  grind
