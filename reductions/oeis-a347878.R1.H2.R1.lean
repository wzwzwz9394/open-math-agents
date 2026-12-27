import OMAReductions.R_oeis_a347878_R1

/-!
# Reduction of `oeis-a347878.R1.H2`

Eliminates all non-square odd `k` with `4 ∤ σ(k)` by a parity obstruction:
- If `Odd k`, `¬ (4 ∣ σ(k))`, and `¬ IsSquare k`, then `k` has at least one odd prime-power
  exponent, hence `2 ∣ σ(k)`; since `4 ∤ σ(k)`, `k` has *exactly one* odd prime-power exponent,
  so `D(k)` is odd and `k + 3 * D(k)` is even, whereas `v₂(σ(k)) = 1` forces `D(σ(k))` to be odd.

The remaining odd-square case is split into:
- `H1`: nonexistence of odd triperfect numbers (`Odd k → σ(k) ≠ 3 * k`), since any odd triperfect
  number satisfies `D(3k) = k + 3 * D(k)` and thus refutes `H2`;
- `H2`: no odd square `k` with `σ(k) ≠ 3 * k` belongs to `A342923`.
-/

namespace OMA.R_oeis_a347878_R1_H2_R1

open OMA.S_oeis_a347878 Finset

private lemma even_arithDeriv_of_not_four_dvd_two_dvd {m : ℕ} (hm2 : 2 ∣ m) (hm4 : ¬ 4 ∣ m) :
    Odd (arithDeriv m) := by
  have hm0 : m ≠ 0 := fun h => hm4 (h ▸ dvd_zero 4)
  have h2pf : 2 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hm2, hm0⟩
  have hv2 : m.factorization 2 = 1 := by
    by_contra hne
    have hge1 : 1 ≤ m.factorization 2 :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ((Nat.support_factorization m).symm ▸ h2pf))
    have hge2 : 2 ≤ m.factorization 2 := by omega
    exact hm4 (dvd_trans (pow_dvd_pow 2 hge2) (Nat.ordProj_dvd m 2))
  have hodd_half : Odd (m / 2) := by
    rw [Nat.odd_iff]
    by_contra h
    have h2 : 2 ∣ m / 2 := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨t, ht⟩ := hm2
    have hdiv : m / 2 = t := by rw [ht, Nat.mul_div_cancel_left t (by decide)]
    rw [hdiv] at h2
    obtain ⟨u, hu⟩ := h2
    exact hm4 ⟨u, by omega⟩
  unfold arithDeriv
  rw [← Finset.add_sum_erase _ _ h2pf]
  have hterm2 : Odd ((m / 2) * m.factorization 2) := by
    rw [hv2, mul_one]
    exact hodd_half
  have hrest : Even (∑ p ∈ m.primeFactors.erase 2, (m / p) * m.factorization p) := by
    rw [even_iff_two_dvd]
    refine Finset.dvd_sum fun p hp => ?_
    have hne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hp_mem : p ∈ m.primeFactors := Finset.mem_of_mem_erase hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
    apply dvd_mul_of_dvd_left
    obtain ⟨q, hq⟩ := hp_dvd
    have hq_eq : m / p = q := by rw [hq, Nat.mul_div_cancel_left q hp_prime.pos]
    rw [hq_eq]
    have hcop : Nat.Coprime 2 p :=
      (Nat.prime_two.coprime_iff_not_dvd).mpr fun h2p =>
        hne2 ((hp_prime.eq_one_or_self_of_dvd 2 h2p).resolve_left (by decide)).symm
    exact hcop.dvd_of_dvd_mul_left (hq ▸ hm2)
  exact hterm2.add_even hrest

private lemma sigma_prime_pow_even_iff {p e : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    2 ∣ ArithmeticFunction.sigma 1 (p ^ e) ↔ Odd e := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp]
  simp only [mul_one]
  have hmod : (∑ i ∈ Finset.range (e + 1), p ^ i) % 2 = (e + 1) % 2 := by
    rw [Finset.sum_nat_mod]
    have h1 : ∀ i ∈ Finset.range (e + 1), p ^ i % 2 = 1 := by
      intro i _
      exact Nat.odd_iff.mp (hp_odd.pow)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  rw [Nat.dvd_iff_mod_eq_zero, hmod, Nat.odd_iff]
  omega

private lemma arithDeriv_odd_of_odd_not_four_dvd_not_sq {k : ℕ} (hk_pos : 0 < k) (hk_odd : Odd k)
    (hsig4 : ¬ 4 ∣ ArithmeticFunction.sigma 1 k) (hnsq : ¬ IsSquare k) :
    Odd (arithDeriv k) ∧ 2 ∣ ArithmeticFunction.sigma 1 k := by
  have hk0 : k ≠ 0 := hk_pos.ne'
  have hodd_p : ∀ p ∈ k.primeFactors, Odd p := fun p hp =>
    hk_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hex_odd_exp : ∃ p ∈ k.primeFactors, Odd (k.factorization p) := by
    by_contra! hall
    apply hnsq
    have heven : ∀ p ∈ k.primeFactors, Even (k.factorization p) := fun p hp =>
      Nat.not_odd_iff_even.mp (hall p hp)
    refine ⟨∏ p ∈ k.primeFactors, p ^ (k.factorization p / 2), ?_⟩
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hk0]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [← pow_add]
    obtain ⟨m, hm⟩ := heven p hp
    congr 1
    omega
  obtain ⟨p₀, hp₀, hp₀_odd⟩ := hex_odd_exp
  have hsig_prod : ArithmeticFunction.sigma 1 k =
      ∏ p ∈ k.primeFactors, ArithmeticFunction.sigma 1 (p ^ (k.factorization p)) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hk0]
    exact ArithmeticFunction.isMultiplicative_sigma.map_prod (fun p => p ^ k.factorization p) k.primeFactors
      fun p hp q hq hne => Nat.Coprime.pow _ _
        ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hq)).mpr hne)
  have h2_p₀ : 2 ∣ ArithmeticFunction.sigma 1 (p₀ ^ (k.factorization p₀)) :=
    (sigma_prime_pow_even_iff (Nat.prime_of_mem_primeFactors hp₀) (hodd_p p₀ hp₀)).mpr hp₀_odd
  have hsig2 : 2 ∣ ArithmeticFunction.sigma 1 k := by
    rw [hsig_prod]
    exact dvd_trans h2_p₀ (Finset.dvd_prod_of_mem _ hp₀)
  have heven_rest : ∀ p ∈ k.primeFactors.erase p₀, Even (k.factorization p) := by
    intro p hp
    rw [← Nat.not_odd_iff_even]
    intro hp_odd
    have hp_mem : p ∈ k.primeFactors := Finset.mem_of_mem_erase hp
    have hne : p₀ ≠ p := (Finset.mem_erase.mp hp).1.symm
    have h2_p : 2 ∣ ArithmeticFunction.sigma 1 (p ^ (k.factorization p)) :=
      (sigma_prime_pow_even_iff (Nat.prime_of_mem_primeFactors hp_mem) (hodd_p p hp_mem)).mpr hp_odd
    have hdvd2 : ArithmeticFunction.sigma 1 (p₀ ^ (k.factorization p₀)) *
        ArithmeticFunction.sigma 1 (p ^ (k.factorization p)) ∣
        ArithmeticFunction.sigma 1 k := by
      rw [hsig_prod, ← Finset.mul_prod_erase _ _ hp₀, ← Finset.mul_prod_erase _ _ hp, ← mul_assoc]
      exact dvd_mul_right _ _
    have h4 : 4 ∣ ArithmeticFunction.sigma 1 k :=
      dvd_trans (mul_dvd_mul h2_p₀ h2_p) hdvd2
    exact hsig4 h4
  refine ⟨?_, hsig2⟩
  unfold arithDeriv
  rw [← Finset.add_sum_erase _ _ hp₀]
  have hodd_quot : Odd (k / p₀) := by
    have hdvd := Nat.ordProj_dvd k p₀
    have hp₀_dvd : p₀ ∣ k := Nat.dvd_of_mem_primeFactors hp₀
    obtain ⟨t, ht⟩ := hp₀_dvd
    have ht_eq : k / p₀ = t := by
      rw [ht, Nat.mul_div_cancel_left t (Nat.prime_of_mem_primeFactors hp₀).pos]
    rw [ht_eq]
    exact hk_odd.of_dvd_nat ⟨p₀, by rw [mul_comm]; exact ht⟩
  have hterm0 : Odd ((k / p₀) * k.factorization p₀) := hodd_quot.mul hp₀_odd
  have hrest : Even (∑ p ∈ k.primeFactors.erase p₀, (k / p) * k.factorization p) := by
    rw [even_iff_two_dvd]
    refine Finset.dvd_sum fun p hp => ?_
    obtain ⟨m, hm⟩ := heven_rest p hp
    exact dvd_mul_of_dvd_right ⟨m, by omega⟩ _
  exact hterm0.add_even hrest

/-- Nonexistence of odd triperfect numbers (`Odd k → σ(k) ≠ 3 * k`). -/
def H1 : Prop := ∀ k : ℕ, Odd k → ArithmeticFunction.sigma 1 k ≠ 3 * k

/-- No odd square `k` with `σ(k) ≠ 3 * k` belongs to `A342923`. -/
def H2 : Prop := ∀ k : ℕ, Odd k → IsSquare k → ArithmeticFunction.sigma 1 k ≠ 3 * k → ¬ inA342923 k

theorem main : H1 → H2 → OMA.R_oeis_a347878_R1.H2 := by
  intro h1 h2 k hk_odd hsig4 hk_mem
  by_cases hsq : IsSquare k
  · by_cases htri : ArithmeticFunction.sigma 1 k = 3 * k
    · exact h1 k hk_odd htri
    · exact h2 k hk_odd hsq htri hk_mem
  · obtain ⟨hd_odd, hsig2⟩ := arithDeriv_odd_of_odd_not_four_dvd_not_sq hk_mem.1 hk_odd hsig4 hsq
    have hleft : Odd (A342925 k) := even_arithDeriv_of_not_four_dvd_two_dvd hsig2 hsig4
    have hright : Even (k + 3 * arithDeriv k) :=
      hk_odd.add_odd ((by decide : Odd 3).mul hd_odd)
    rw [hk_mem.2] at hleft
    exact (Nat.not_odd_iff_even.mpr hright) hleft

end OMA.R_oeis_a347878_R1_H2_R1
