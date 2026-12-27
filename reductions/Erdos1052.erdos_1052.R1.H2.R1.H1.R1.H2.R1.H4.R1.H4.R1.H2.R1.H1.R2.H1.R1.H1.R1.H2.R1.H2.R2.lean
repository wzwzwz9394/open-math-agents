import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1
import Mathlib

/- The 3-ledger of @rudyschnare-tech in the first reduction is applied
to a Sophie Germain identity for every divisor of half the 2-adic valuation.
It forces all those divisors into the classes 1 and 3 modulo 8.
Combining this with the original modulus 12 leaves two classes modulo 48. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R2

-- Two auxiliary proofs reproduced from the first reduction, by @rudyschnare-tech.
theorem ud_one_add_dvd {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z ∈ n.primeFactors) :
    1 + z ^ n.factorization z ∣ 2 * n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
  exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hz

theorem ledger3_kill {n z d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) (hz3 : z ≠ 3) (hz5 : z ≠ 5)
    (ha : padicValNat 2 n % 4 = 2) (hd : d ∣ 2 * n) (hd3 : d % 3 = 2) (hd2 : d % 2 = 1)
    (hd5 : ¬ 5 ∣ d) (hdz : ¬ z ∣ d) : False := by
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hprod
  obtain ⟨r, hr, hrd, hr3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 d hd3
  have hr2 : r ≠ 2 := by
    rintro rfl
    omega
  have hrn : r ∣ n :=
    ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).dvd_of_dvd_mul_left (hrd.trans hd)
  have hr5 : r ≠ 5 := by
    rintro rfl
    exact hd5 hrd
  have hrz : r ≠ z := by
    rintro rfl
    exact hdz hrd
  have ha1 : 1 ≤ padicValNat 2 n := by omega
  have h2n : 2 ∣ n := dvd_of_one_le_padicValNat ha1
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have hfa : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h5a : 5 ∣ 2 ^ padicValNat 2 n + 1 :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.five_dvd_two_pow_add_one ha
  have h2d : 1 + 2 ^ padicValNat 2 n ∣ 2 * n := by
    have := ud_one_add_dvd hn h2mem
    rwa [hfa] at this
  have h2d' : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [add_comm]
    exact h2d
  have h5n : 5 ∣ n := (by decide : Nat.Coprime 5 2).dvd_of_dvd_mul_left (h5a.trans h2d')
  obtain ⟨-, hsimple⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn0 hS
  have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h5n, hn0⟩
  have hrmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩
  have hv5 : n.factorization 5 = 1 := hsimple 5 h5mem (by norm_num) (fun h => hz5 h.symm)
  have hvr : n.factorization r = 1 := hsimple r hrmem hr2 hrz
  have hsub : ({5, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h5mem
    · exact hrmem
  have hpd : (1 + 5 ^ n.factorization 5) * (1 + r ^ n.factorization r) ∣ 2 * n := by
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1 + q ^ n.factorization q) hsub
    rw [Finset.prod_pair (Ne.symm hr5), hprod] at h
    exact h
  rw [hv5, hvr, pow_one, pow_one] at hpd
  have h3r : 3 ∣ 1 + r := by omega
  have h9 : 3 * 3 ∣ (1 + 5) * (1 + r) := Nat.mul_dvd_mul (by norm_num) h3r
  have h9n : 3 ^ 2 ∣ n := by
    have h := h9.trans hpd
    rw [show 3 * 3 = 3 ^ 2 by norm_num] at h
    exact (by decide : Nat.Coprime (3 ^ 2) 2).dvd_of_dvd_mul_left h
  exact hz3 ((hS 3).mp ⟨Nat.prime_three, by norm_num, h9n⟩).symm



private lemma no_eleven (x : ℕ) : ¬ 11 ∣ x ^ 2 + 1 := by
  intro h
  have hz := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod, Nat.pow_mod] at hz
  have hr : x % 11 < 11 := Nat.mod_lt _ (by decide)
  generalize x % 11 = r at hz hr
  interval_cases r <;> norm_num at hz

private lemma residue (t : ℕ) : (16 ^ t : ℕ) % 15 = 1 := by
  rw [Nat.pow_mod] <;> norm_num

private lemma obstruction {d : ℕ} (hd : d % 8 = 5 ∨ d % 8 = 7) :
    ∃ D : ℕ, D ∣ 2 ^ (2 * d) + 1 ∧ D % 3 = 2 ∧ D % 2 = 1 ∧ ¬ 5 ∣ D := by
  let t := d / 8
  let q := 16 ^ t
  have hq : q % 15 = 1 := residue t
  have hq2 : q ^ 2 % 15 = 1 := by
    rw [Nat.pow_mod, hq] <;> decide
  have hpos : 0 < q := by unfold q; positivity
  have hmul : q ≤ q ^ 2 := by
    simpa only [pow_two, mul_one] using Nat.mul_le_mul_left q (show 1 ≤ q from hpos)
  rcases hd with hd | hd
  · have hp : (2 : ℕ) ^ d = 32 * q ^ 2 := by
      have he : d = 5 + (4 * t) * 2 := by unfold t; omega
      rw [he, pow_add, pow_mul, pow_mul] <;> rfl
    have prod : 2 ^ (2 * d) + 1 =
        (32 * q ^ 2 + 1 + 8 * q) * (32 * q ^ 2 + 1 - 8 * q) := by
      rw [Nat.mul_comm 2 d, pow_mul, hp, Nat.mul_sub_left_distrib]
      symm
      apply Nat.sub_eq_of_eq_add
      ring
    refine ⟨32 * q ^ 2 + 1 + 8 * q, ?_, ?_, ?_, ?_⟩
    · rw [prod]
      exact dvd_mul_right _ _
    · omega
    · omega
    · omega
  · have hp : (2 : ℕ) ^ d = 128 * q ^ 2 := by
      have he : d = 7 + (4 * t) * 2 := by unfold t; omega
      rw [he, pow_add, pow_mul, pow_mul] <;> rfl
    have prod : 2 ^ (2 * d) + 1 =
        (128 * q ^ 2 + 1 + 16 * q) * (128 * q ^ 2 + 1 - 16 * q) := by
      rw [Nat.mul_comm 2 d, pow_mul, hp, Nat.mul_sub_left_distrib]
      symm
      apply Nat.sub_eq_of_eq_add
      ring
    refine ⟨128 * q ^ 2 + 1 - 16 * q, ?_, ?_, ?_, ?_⟩
    · rw [prod]
      exact dvd_mul_left _ _
    · omega
    · omega
    · omega

private theorem divisor_classes {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (ha : padicValNat 2 n % 4 = 2) :
    ∀ d : ℕ, d ∣ padicValNat 2 n / 2 → d % 8 = 1 ∨ d % 8 = 3 := by
  intro d hd
  obtain ⟨k, hk⟩ := hd
  have par : (d * k) % 2 = 1 := by omega
  rw [Nat.mul_mod] at par
  have smallD : d % 2 < 2 := Nat.mod_lt _ (by decide)
  have smallK : k % 2 < 2 := Nat.mod_lt _ (by decide)
  have oddD : d % 2 = 1 := by
    by_contra bad
    rw [show d % 2 = 0 by omega] at par
    simp at par
  have oddK : Odd k := by
    rw [oddD, one_mul, Nat.mod_mod] at par
    exact ⟨k / 2, by omega⟩
  by_contra bad
  obtain ⟨D, hdD, h3, h2, h5⟩ := obstruction (d := d) (by omega)
  have h11 : ¬ 11 ∣ D := by
    intro h
    have v := h.trans hdD
    rw [Nat.mul_comm 2 d, pow_mul] at v
    exact no_eleven (2 ^ d) v
  have h2n : 2 ∣ n := dvd_of_one_le_padicValNat (by omega : 1 ≤ padicValNat 2 n)
  have mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn.2.ne'⟩
  have he : n.factorization 2 = 2 * d * k := by
    rw [Nat.factorization_def n Nat.prime_two, mul_assoc]
    omega
  have hdiv := oddK.nat_add_dvd_pow_add_pow (2 ^ (2 * d)) 1
  rw [one_pow, ← pow_mul, ← he, add_comm (2 ^ n.factorization 2) 1] at hdiv
  exact ledger3_kill hn hs (by decide) (by decide) ha
    (hdD.trans (hdiv.trans (ud_one_add_dvd hn mem))) h3 h2 h5 h11

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 48 = 2 →
    (∀ d : ℕ, d ∣ padicValNat 2 n / 2 → d % 8 = 1 ∨ d % 8 = 3) →
    7 ∣ n →
    (∃ C ∈ ([{7, 13, 103, 241, 967, 1933}, {7, 13, 127, 241, 571, 967},
      {7, 31, 43, 61, 127, 223, 241}, {7, 31, 43, 61, 127, 241, 307},
      {7, 31, 43, 61, 127, 241, 967}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 48 = 38 →
    (∀ d : ℕ, d ∣ padicValNat 2 n / 2 → d % 8 = 1 ∨ d % 8 = 3) →
    7 ∣ n →
    (∃ C ∈ ([{7, 13, 103, 241, 967, 1933}, {7, 13, 127, 241, 571, 967},
      {7, 31, 43, 61, 127, 223, 241}, {7, 31, 43, 61, 127, 241, 307},
      {7, 31, 43, 61, 127, 241, 967}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨A, firstBound⟩ ⟨B, secondBound⟩
  refine ⟨max A B, ?_⟩
  intro n hn hs he h20 h28 h12 h7 core
  have h4 : padicValNat 2 n % 4 = 2 := by omega
  have cls := divisor_classes hn hs h4
  have rem := cls _ (dvd_refl (padicValNat 2 n / 2))
  have cases48 : padicValNat 2 n % 48 = 2 ∨ padicValNat 2 n % 48 = 38 := by
    clear * - rem h12
    omega
  rcases cases48 with h | h
  · exact le_trans (firstBound n hn hs he h20 h28 h cls h7 core) (le_max_left _ _)
  · exact le_trans (secondBound n hn hs he h20 h28 h cls h7 core) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R2
