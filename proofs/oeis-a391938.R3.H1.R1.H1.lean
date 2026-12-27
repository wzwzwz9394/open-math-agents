import OMAReductions.R_oeis_a391938_R3_H1_R1

/-!
# Proof of oeis-a391938.R3.H1.R1.H1

For odd squarefree `k ≤ 300`, any equality `k = b * (q + r) + q * r * arithDeriv b` with
`primorialLog k = b * (q * r)` and primes `q < r` strictly larger than all prime factors of `k`
forces `2 ∣ b`, hence `1 ≤ arithDeriv b` and `q * r ≤ 300`. Thus every prime factor of `k` is at
most `11`, where `primorialLog k ≤ 248` contradicts `2 * q * r ≤ primorialLog k` for each
possible largest prime factor `M ∈ {3, 5, 7, 11}`.
-/

namespace OMA.P_oeis_a391938_R3_H1_R1_H1

open OMA.S_oeis_a391938 Nat Finset

private lemma factorization_le_one_of_squarefree {k p : ℕ} (hsf : Squarefree k) (hp : p.Prime) :
    k.factorization p ≤ 1 := by
  by_contra h
  have h2 : 2 ≤ k.factorization p := by omega
  have hdvd : p ^ 2 ∣ k := (pow_dvd_pow p h2).trans (Nat.ordProj_dvd k p)
  rw [sq] at hdvd
  exact hp.ne_one (Nat.isUnit_iff.mp (hsf p hdvd))

private lemma two_dvd_primorial_of_ge_two {n : ℕ} (hn : 2 ≤ n) : 2 ∣ primorial n := by
  unfold primorial
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩)

private lemma primorial_pos_local (n : ℕ) : 0 < primorial n := by
  unfold primorial
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos

private lemma next_prime_ge_of_gt {q : ℕ} (hq : q.Prime) :
    (3 < q → 5 ≤ q) ∧ (5 < q → 7 ≤ q) ∧ (7 < q → 11 ≤ q) ∧
    (11 < q → 13 ≤ q) ∧ (13 < q → 17 ≤ q) ∧ (17 < q → 19 ≤ q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; by_contra hlt
    have : q = 4 := by omega
    subst this; exact absurd hq (by decide)
  · intro h; by_contra hlt
    have : q = 6 := by omega
    subst this; exact absurd hq (by decide)
  · intro h; by_contra hlt
    have : q = 8 ∨ q = 9 ∨ q = 10 := by omega
    rcases this with rfl | rfl | rfl <;> exact absurd hq (by decide)
  · intro h; by_contra hlt
    have : q = 12 := by omega
    subst this; exact absurd hq (by decide)
  · intro h; by_contra hlt
    have : q = 14 ∨ q = 15 ∨ q = 16 := by omega
    rcases this with rfl | rfl | rfl <;> exact absurd hq (by decide)
  · intro h; by_contra hlt
    have : q = 18 := by omega
    subst this; exact absurd hq (by decide)

private theorem main_proof : OMA.R_oeis_a391938_R3_H1_R1.H1 := by
  intro k b q r hk300 _hnopp h2k hsf _hsfpl hq hr hqr hlt hpl heq
  have hk0 : k ≠ 0 := by
    intro h0; subst h0; exact h2k (dvd_zero 2)
  have hk1 : k ≠ 1 := by
    intro h1; subst h1
    have hpl0 : primorialLog 1 = 0 := by simp [primorialLog]
    rw [hpl0] at hpl
    have hqr_pos : 0 < q * r := mul_pos hq.pos hr.pos
    have hb0 : b = 0 := by nlinarith
    have had0 : arithDeriv 0 = 0 := by simp [arithDeriv]
    rw [hb0, had0] at heq
    omega
  have hne : k.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hp_ge3 : ∀ p ∈ k.primeFactors, 3 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      intro h; subst h; exact h2k hpd
    have := hpp.two_le
    omega
  have h2_pl : 2 ∣ primorialLog k := by
    unfold primorialLog
    refine Finset.dvd_sum fun p hp => ?_
    exact dvd_mul_of_dvd_right (two_dvd_primorial_of_ge_two (by have := hp_ge3 p hp; omega)) _
  have ⟨p0, hp0⟩ := hne
  have hpl_pos : 0 < primorialLog k := by
    unfold primorialLog
    have hterm : 0 < k.factorization p0 * primorial (p0 - 1) := by
      refine mul_pos ?_ (primorial_pos_local _)
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hp0))
    exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun p => k.factorization p * primorial (p - 1)) (fun _ _ => Nat.zero_le _) hp0)
  have hb_ne : b ≠ 0 := by
    intro hb0; rw [hb0, zero_mul] at hpl; omega
  have hq_gt3 : 3 < q := lt_of_le_of_lt (hp_ge3 p0 hp0) (hlt p0 hp0)
  have hr_gt3 : 3 < r := lt_trans hq_gt3 hqr
  have h2_ndvd_q : ¬ 2 ∣ q := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h
    omega
  have h2_ndvd_r : ¬ 2 ∣ r := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h
    omega
  have h2_b : 2 ∣ b := by
    rw [hpl] at h2_pl
    rcases Nat.prime_two.dvd_mul.mp h2_pl with h | h
    · exact h
    · rcases Nat.prime_two.dvd_mul.mp h with hq2 | hr2
      · exact False.elim (h2_ndvd_q hq2)
      · exact False.elim (h2_ndvd_r hr2)
  have hb_ge2 : 2 ≤ b := Nat.le_of_dvd (Nat.pos_of_ne_zero hb_ne) h2_b
  have had_ge1 : 1 ≤ arithDeriv b := by
    unfold arithDeriv
    have h2mem : 2 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2_b, hb_ne⟩
    have hf2 : 1 ≤ b.factorization 2 :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using h2mem))
    have hd2 : 1 ≤ b / 2 := by omega
    have hterm : 1 ≤ b.factorization 2 * (b / 2) := Nat.mul_le_mul hf2 hd2
    exact le_trans hterm (Finset.single_le_sum (f := fun p => b.factorization p * (b / p)) (fun _ _ => Nat.zero_le _) h2mem)
  have hqr_le300 : q * r ≤ 300 := by
    have h1 : q * r ≤ q * r * arithDeriv b := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hp_le11 : ∀ p ∈ k.primeFactors, p ≤ 11 := by
    intro p hp
    by_contra hgt
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp13 : 13 ≤ p := by
      have : p ≠ 12 := by intro h; subst h; exact absurd hp_prime (by decide)
      omega
    have hq17 : 17 ≤ q := (next_prime_ge_of_gt hq).2.2.2.2.1 (lt_of_le_of_lt hp13 (hlt p hp))
    have hr19 : 19 ≤ r := (next_prime_ge_of_gt hr).2.2.2.2.2 (lt_of_le_of_lt hq17 hqr)
    nlinarith
  set M := k.primeFactors.max' hne
  have hM_mem : M ∈ k.primeFactors := Finset.max'_mem k.primeFactors hne
  have hM_prime : M.Prime := Nat.prime_of_mem_primeFactors hM_mem
  have hM_ge3 : 3 ≤ M := hp_ge3 M hM_mem
  have hM_le11 : M ≤ 11 := hp_le11 M hM_mem
  have hpl_le_sum : primorialLog k ≤ ∑ p ∈ (Finset.Icc 3 M).filter Nat.Prime, primorial (p - 1) := by
    unfold primorialLog
    calc
      ∑ p ∈ k.primeFactors, k.factorization p * primorial (p - 1)
          ≤ ∑ p ∈ k.primeFactors, primorial (p - 1) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hf1 := factorization_le_one_of_squarefree hsf (Nat.prime_of_mem_primeFactors hp)
            simpa using Nat.mul_le_mul_right (primorial (p - 1)) hf1
      _ ≤ ∑ p ∈ (Finset.Icc 3 M).filter Nat.Prime, primorial (p - 1) := by
            refine Finset.sum_le_sum_of_subset ?_
            intro p hp
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_ge3 p hp, Finset.le_max' _ p hp⟩,
              Nat.prime_of_mem_primeFactors hp⟩
  have hM_cases : M = 3 ∨ M = 5 ∨ M = 7 ∨ M = 11 := by
    have h4 : M ≠ 4 := by intro h; rw [h] at hM_prime; exact absurd hM_prime (by decide)
    have h6 : M ≠ 6 := by intro h; rw [h] at hM_prime; exact absurd hM_prime (by decide)
    have h8 : M ≠ 8 := by intro h; rw [h] at hM_prime; exact absurd hM_prime (by decide)
    have h9 : M ≠ 9 := by intro h; rw [h] at hM_prime; exact absurd hM_prime (by decide)
    have h10 : M ≠ 10 := by intro h; rw [h] at hM_prime; exact absurd hM_prime (by decide)
    omega
  have hMq : M < q := hlt M hM_mem
  rcases hM_cases with hM | hM | hM | hM <;> rw [hM] at hpl_le_sum hMq
  · have hsum : (∑ p ∈ (Finset.Icc 3 3).filter Nat.Prime, primorial (p - 1)) = 2 := by decide
    rw [hsum] at hpl_le_sum
    have hq5 : 5 ≤ q := (next_prime_ge_of_gt hq).1 hMq
    have hr7 : 7 ≤ r := (next_prime_ge_of_gt hr).2.1 (lt_of_le_of_lt hq5 hqr)
    have hqr_lb : 35 ≤ q * r := Nat.mul_le_mul hq5 hr7
    nlinarith
  · have hsum : (∑ p ∈ (Finset.Icc 3 5).filter Nat.Prime, primorial (p - 1)) = 8 := by decide
    rw [hsum] at hpl_le_sum
    have hq7 : 7 ≤ q := (next_prime_ge_of_gt hq).2.1 hMq
    have hr11 : 11 ≤ r := (next_prime_ge_of_gt hr).2.2.1 (lt_of_le_of_lt hq7 hqr)
    have hqr_lb : 77 ≤ q * r := Nat.mul_le_mul hq7 hr11
    nlinarith
  · have hsum : (∑ p ∈ (Finset.Icc 3 7).filter Nat.Prime, primorial (p - 1)) = 38 := by decide
    rw [hsum] at hpl_le_sum
    have hq11 : 11 ≤ q := (next_prime_ge_of_gt hq).2.2.1 hMq
    have hr13 : 13 ≤ r := (next_prime_ge_of_gt hr).2.2.2.1 (lt_of_le_of_lt hq11 hqr)
    have hqr_lb : 143 ≤ q * r := Nat.mul_le_mul hq11 hr13
    nlinarith
  · have hsum : (∑ p ∈ (Finset.Icc 3 11).filter Nat.Prime, primorial (p - 1)) = 248 := by decide
    rw [hsum] at hpl_le_sum
    have hq13 : 13 ≤ q := (next_prime_ge_of_gt hq).2.2.2.1 hMq
    have hr17 : 17 ≤ r := (next_prime_ge_of_gt hr).2.2.2.2.1 (lt_of_le_of_lt hq13 hqr)
    have hqr_lb : 221 ≤ q * r := Nat.mul_le_mul hq13 hr17
    nlinarith

end OMA.P_oeis_a391938_R3_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a391938_R3_H1_R1.H1 :=
  OMA.P_oeis_a391938_R3_H1_R1_H1.main_proof
