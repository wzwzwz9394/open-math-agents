import OMAReductions.R_oeis_a347878_R1

/-!
# Reduction of `oeis-a347878.R1.H1`

For `k ≡ 2 (mod 4)`, write `k = 2 * m` with `Odd m`.
1. Since `2 ∣ k` and `¬ 4 ∣ k`, `arithDeriv k` is odd, so `k + 3 * arithDeriv k` is odd.
2. Membership `inA342923 k` forces `arithDeriv (σ(k)) = k + 3 * arithDeriv k` to be odd,
   so `¬ (4 ∣ σ(k))` (by `even_arithDeriv_of_four_dvd`).
3. Since `σ(2 * m) = 3 * σ(m)` and `Nat.Coprime 4 3`, this forces `¬ (4 ∣ σ(m))`.

The surviving `¬ (4 ∣ σ(m))` case is split into:
- `H1`: nonexistence of odd perfect numbers (`Odd m → σ(m) ≠ 2 * m`), since any odd perfect
  number `m` gives `inA342923 (2 * m)`;
- `H2`: no odd `m` with `¬ (4 ∣ σ(m))` and `σ(m) ≠ 2 * m` satisfies `inA342923 (2 * m)`.
-/

namespace OMA.R_oeis_a347878_R1_H1_R1

open OMA.S_oeis_a347878 OMA.R_oeis_a347878_R1 Finset

private lemma arithDeriv_odd_of_two_dvd_not_four_dvd {m : ℕ} (hm2 : 2 ∣ m) (hm4 : ¬ 4 ∣ m) :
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

/-- Nonexistence of odd perfect numbers (`Odd m → σ(m) ≠ 2 * m`). -/
def H1 : Prop := ∀ m : ℕ, Odd m → ArithmeticFunction.sigma 1 m ≠ 2 * m

/-- No odd `m` with `4 ∤ σ(m)` and `σ(m) ≠ 2 * m` satisfies `inA342923 (2 * m)`. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → ¬ (4 ∣ ArithmeticFunction.sigma 1 m) →
    ArithmeticFunction.sigma 1 m ≠ 2 * m → ¬ inA342923 (2 * m)

theorem main : H1 → H2 → OMA.R_oeis_a347878_R1.H1 := by
  intro h1 h2 k hmod hk_mem
  have hm2 : 2 ∣ k := ⟨k / 2, by omega⟩
  have hm4 : ¬ 4 ∣ k := fun h => by omega
  have hd_odd : Odd (arithDeriv k) := arithDeriv_odd_of_two_dvd_not_four_dvd hm2 hm4
  have hrhs_odd : Odd (k + 3 * arithDeriv k) := by
    have hk_even : Even k := even_iff_two_dvd.mpr hm2
    exact hk_even.add_odd ((by decide : Odd 3).mul hd_odd)
  have hsig_odd_d : Odd (A342925 k) := hk_mem.2 ▸ hrhs_odd
  have hsig_not4 : ¬ 4 ∣ ArithmeticFunction.sigma 1 k := by
    intro h4
    exact (Nat.not_odd_iff_even.mpr (even_arithDeriv_of_four_dvd h4)) hsig_odd_d
  let m := k / 2
  have hkm : k = 2 * m := by omega
  have hm_odd : Odd m := by
    rw [Nat.odd_iff]
    omega
  have hcop : Nat.Coprime 2 m := (Nat.prime_two.coprime_iff_not_dvd).mpr (fun h =>
    Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h) hm_odd)
  have hsig_mul : ArithmeticFunction.sigma 1 (2 * m) = 3 * ArithmeticFunction.sigma 1 m := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
    have hs2 : ArithmeticFunction.sigma 1 2 = 3 := by decide
    rw [hs2]
  have hm_not4 : ¬ 4 ∣ ArithmeticFunction.sigma 1 m := by
    intro h4m
    apply hsig_not4
    rw [hkm, hsig_mul]
    exact dvd_mul_of_dvd_right h4m 3
  rw [hkm] at hk_mem
  by_cases hperf : ArithmeticFunction.sigma 1 m = 2 * m
  · exact h1 m hm_odd hperf
  · exact h2 m hm_odd hm_not4 hperf hk_mem

end OMA.R_oeis_a347878_R1_H1_R1
