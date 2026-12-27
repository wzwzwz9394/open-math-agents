import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H4.R1 of step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H4
-- Credit: @MMexicann

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1

/- Let e be the exponent of 2 in n. A prime from the gcd condition is
Wieferich and its square divides the unitary divisor sum factor 2^e + 1.
When the exponent of p in n is exactly two, its own factor forces
(p² + 1)/2 to divide n. At higher exponent a third copy of p must come
either from 2^e + 1 itself or from a different odd prime power of n.
In the former case the cube lifts to the Fermat exponent p - 1.

The unitary product identity is inherited from R2 by @ubuwaits and
@adammcarter. The three uniform bounds below remain conjectural. -/

private lemma two_exp (e : ℕ) :
    2 ^ (2 * e) - 1 = (2 ^ e - 1) * (2 ^ e + 1) := by
  have h : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by decide)
  rw [mul_comm, pow_mul]
  exact Nat.sub_eq_of_eq_add (by
    have ht := Nat.sub_add_cancel h
    nlinarith [congrArg (· * 2 ^ e) ht])

private lemma lift_square {p e d : ℕ} (hp : p.Prime) (hp2 : ¬ p ∣ 2)
    (hd : d ∣ 2 * e) (hf : p ∣ 2 ^ e + 1) (hs : p ^ 2 ∣ 2 ^ d - 1) :
    p ^ 2 ∣ 2 ^ e + 1 := by
  have h := hs.trans (Nat.pow_sub_one_dvd_pow_sub_one (x := 2) hd)
  rw [two_exp] at h
  apply hp.prime.pow_dvd_of_dvd_mul_left 2 _ h
  intro he
  apply hp2
  have h1 : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by decide)
  simpa only [show 2 ^ e + 1 - (2 ^ e - 1) = 2 by omega] using Nat.dvd_sub hf he

private lemma cube_fermat {p e : ℕ} (hp : p.Prime) (hp2 : ¬ p ∣ 2)
    (he : ¬ p ∣ e) (hc : p ^ 3 ∣ 2 ^ e + 1) : p ^ 3 ∣ 2 ^ (p - 1) - 1 := by
  have h : p ^ 3 ∣ 2 ^ (2 * e) - 1 := by
    rw [two_exp]
    exact dvd_mul_of_dvd_right hc _
  have hf := (Nat.ModEq.pow_totient ((hp.coprime_iff_not_dvd.mpr hp2).symm.pow_right 3)).symm.dvd'
  rw [Nat.totient_prime_pow_succ hp 2] at hf
  have hg := Nat.dvd_gcd h hf
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at hg
  apply hg.trans
  apply Nat.pow_sub_one_dvd_pow_sub_one
  have hcop := hp.coprime_iff_not_dvd.mpr (show ¬ p ∣ 2 * e from
    fun a => (hp.dvd_mul.mp a).elim hp2 he)
  exact ((hcop.pow_left 2).symm.of_dvd_left (Nat.gcd_dvd_left ..)).dvd_of_dvd_mul_left
    (Nat.gcd_dvd_right ..)

/-- An exact square forces the odd divisor (p² + 1)/2 of n. -/
def H1 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  (Odd (n.factorization 2) → 3 ∣ n) → ((n.primeFactors.erase 2).card + (n.primeFactors.filter (fun p => p ≠ 2 ∧ p % 4 = 3 ∧ Odd (n.factorization p))).card ≤ n.factorization 2 + 1) → (n.factorization 2 % 4 = 2 → 5 ∣ n) →
  4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ n.factorization 2 →
      p ^ 2 ∣ 2 ^ n.factorization 2 + 1 → p ^ 2 ∣ 2 ^ (p - 1) - 1 →
      n.factorization p = 2 → (p ^ 2 + 1) / 2 ∣ n → p ≤ P

/-- A cube in the binary term forces a cubic Fermat congruence. -/
def H2 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  (Odd (n.factorization 2) → 3 ∣ n) → ((n.primeFactors.erase 2).card + (n.primeFactors.filter (fun p => p ≠ 2 ∧ p % 4 = 3 ∧ Odd (n.factorization p))).card ≤ n.factorization 2 + 1) → (n.factorization 2 % 4 = 2 → 5 ∣ n) →
  4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ n.factorization 2 →
      p ^ 2 ∣ 2 ^ n.factorization 2 + 1 → p ^ 2 ∣ 2 ^ (p - 1) - 1 →
      p ^ 3 ∣ 2 ^ n.factorization 2 + 1 → p ^ 3 ∣ 2 ^ (p - 1) - 1 → p ≤ P

/-- An extra factor of p comes from another odd prime power. -/
def H3 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  (Odd (n.factorization 2) → 3 ∣ n) → ((n.primeFactors.erase 2).card + (n.primeFactors.filter (fun p => p ≠ 2 ∧ p % 4 = 3 ∧ Odd (n.factorization p))).card ≤ n.factorization 2 + 1) → (n.factorization 2 % 4 = 2 → 5 ∣ n) →
  4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ n.factorization 2 →
      p ^ 2 ∣ 2 ^ n.factorization 2 + 1 → p ^ 2 ∣ 2 ^ (p - 1) - 1 →
      3 ≤ n.factorization p → ¬ p ^ 3 ∣ 2 ^ n.factorization 2 + 1 →
      (∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ p ∧ p ∣ 1 + q ^ n.factorization q) → p ≤ P

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn h3 hcard h5 hs p hp hne he hf d hd
  have hp2 : ¬ p ∣ 2 := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hseed := lift_square hp hp2 (Nat.gcd_dvd_left ..) hf hd
  have hfer := hd.trans (Nat.pow_sub_one_dvd_pow_sub_one (x := 2)
    (Nat.gcd_dvd_right (2 * n.factorization 2) (p - 1)))
  have epos : 0 < n.factorization 2 := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero] at hf
    exact hp2 hf
  have hm : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact epos.ne'
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H2.R2.H1.lean#L50-L54 (via LTS Wiki)
  obtain ⟨hn0, balance⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn0.ne'] at balance
  let F (q : ℕ) := 1 + q ^ n.factorization q
  change ∏ q ∈ n.primeFactors, F q = 2 * n at balance
  have prod : (2 ^ n.factorization 2 + 1) * ∏ q ∈ n.primeFactors.erase 2, F q = 2 * n := by
    rw [add_comm, ← balance, ← Finset.mul_prod_erase _ F hm]
  have hsquare : p ^ 2 ∣ n := hp.prime.pow_dvd_of_dvd_mul_left 2 hp2
    (prod ▸ dvd_mul_of_dvd_left hseed _)
  have hval := (hp.pow_dvd_iff_le_factorization hn0.ne').mp hsquare
  apply (Nat.gcd_le_right (2 * n.factorization 2) (by have := hp.one_lt; omega : 0 < p - 1)).trans
  apply (Nat.sub_le p 1).trans
  by_cases hv : n.factorization p = 2
  · have pm : p ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, hv]
      decide
    have hf' := Finset.dvd_prod_of_mem F pm
    rw [balance] at hf'
    change 1 + p ^ n.factorization p ∣ 2 * n at hf'
    rw [hv, add_comm] at hf'
    have ho := hp.odd_of_ne_two hne
    have htwo : 2 ∣ p ^ 2 + 1 := (ho.pow.add_odd (by decide : Odd (1 : ℕ))).two_dvd
    have hdiv : (p ^ 2 + 1) / 2 ∣ n := by
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
      rwa [Nat.mul_div_cancel' htwo]
    exact (hA n hn h3 hcard h5 hs p hp hne he hseed hfer hv hdiv).trans (le_max_left ..)
  have hhigh : 3 ≤ n.factorization p := by omega
  apply le_trans _ (le_max_right A (max B C))
  by_cases hc : p ^ 3 ∣ 2 ^ n.factorization 2 + 1
  · exact (hB n hn h3 hcard h5 hs p hp hne he hseed hfer hc
      (cube_fermat hp hp2 he hc)).trans (le_max_left ..)
  have hodd : p ∣ ∏ q ∈ n.primeFactors.erase 2, F q := by
    by_contra h
    apply hc
    apply hp.prime.pow_dvd_of_dvd_mul_right 3 h
    rw [prod]
    exact dvd_mul_of_dvd_right ((hp.pow_dvd_iff_le_factorization hn0.ne').mpr hhigh) _
  obtain ⟨q, hq, hqf⟩ := hp.prime.exists_mem_finset_dvd hodd
  have hqp : q ≠ p := by
    rintro rfl
    have hdq : q ∣ q ^ n.factorization q := dvd_pow_self q (by omega)
    exact hp.not_dvd_one ((Nat.dvd_add_left hdq).mp hqf)
  obtain ⟨hq2, hqn⟩ := Finset.mem_erase.mp hq
  exact (hC n hn h3 hcard h5 hs p hp hne he hseed hfer hhigh hc
    ⟨q, hqn, hq2, hqp, hqf⟩).trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
