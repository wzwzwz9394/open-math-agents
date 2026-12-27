import OMAStatements.S_oeis_a087203

-- Reduction oeis-a087203.R1 of A087203: a(n) is the smallest m such that m > A037155(n) and n! - m is prime.
-- Credit: @djinyus
-- H1 and H2 together say: for n >= 4 at least two primes q with n < q < (n+1)^2 have n! - q prime.
-- They are sufficient for the conjecture; they are not claimed to be equivalent to it.
-- The argument follows the desk note of 2026-11-30 by @goncalomsdias.

namespace OMA.R_oeis_a087203_R1

open OMA.S_oeis_a087203

def H1 : Prop := ∀ n : ℕ, 4 ≤ n →
    ∃ q : ℕ, q.Prime ∧ n < q ∧ q < (n + 1) ^ 2 ∧ (n.factorial - q).Prime

def H2 : Prop := ∀ n q : ℕ, 4 ≤ n → q.Prime → n < q → q < (n + 1) ^ 2 →
    (n.factorial - q).Prime →
    ∃ q' : ℕ, q'.Prime ∧ q < q' ∧ q' < (n + 1) ^ 2 ∧ (n.factorial - q').Prime

/-- If q > n is prime and n! - q is prime, then n! - q > n. -/
theorem big (n q : ℕ) (hq : q.Prime) (hn : n < q) (hp : (n.factorial - q).Prime) :
    n < n.factorial - q := by
  by_contra h
  push_neg at h
  have hpos : 0 < n.factorial - q := hp.pos
  obtain ⟨t, ht⟩ : ∃ t, t = n.factorial - q := ⟨_, rfl⟩
  rw [← ht] at hp h hpos
  have hF : n.factorial = t + q := by omega
  have hd : t ∣ t + q := hF ▸ Nat.dvd_factorial hpos h
  have hd2 : t ∣ q := (Nat.dvd_add_right (dvd_refl t)).1 hd
  have h3 := (Nat.prime_dvd_prime_iff_eq hp hq).1 hd2
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087203.main := by
  intro h1 h2 n hn
  obtain ⟨q1, hq1, hn1, hw1, hp1⟩ := h1 n hn
  obtain ⟨q2, hq2, h12, hw2, hp2⟩ := h2 n q1 hn hq1 hn1 hw1 hp1
  have hA : q1 ∈ {m : ℕ | 1 < m ∧ m < n.factorial ∧ (n.factorial - m).Prime} :=
    ⟨by omega, by have := hp1.pos; omega, hp1⟩
  have hfle : firstM n ≤ q1 := Nat.sInf_le hA
  have hB : q2 ∈ {m : ℕ | firstM n < m ∧ m < n.factorial ∧ (n.factorial - m).Prime} :=
    ⟨by omega, by have := hp2.pos; omega, hp2⟩
  have hsle : secondM n ≤ q2 := Nat.sInf_le hB
  have hfm : firstM n ∈ {m : ℕ | 1 < m ∧ m < n.factorial ∧ (n.factorial - m).Prime} :=
    Nat.sInf_mem ⟨q1, hA⟩
  have hsm : secondM n ∈ {m : ℕ | firstM n < m ∧ m < n.factorial ∧ (n.factorial - m).Prime} :=
    Nat.sInf_mem ⟨q2, hB⟩
  obtain ⟨hf1, -, -⟩ := hfm
  obtain ⟨hs1, hs2, hs3⟩ := hsm
  by_contra hnp
  have hr := Nat.minFac_prime (show secondM n ≠ 1 by omega)
  have hrd := Nat.minFac_dvd (secondM n)
  have hsq : (secondM n).minFac ^ 2 ≤ secondM n := Nat.minFac_sq_le_self (by omega) hnp
  have hrn : (secondM n).minFac ≤ n := by
    by_contra hc
    push_neg at hc
    have h4 : (n + 1) ^ 2 ≤ (secondM n).minFac ^ 2 := Nat.pow_le_pow_left hc 2
    omega
  have hdF : (secondM n).minFac ∣ n.factorial := Nat.dvd_factorial hr.pos hrn
  have hdd : (secondM n).minFac ∣ n.factorial - secondM n := Nat.dvd_sub hdF hrd
  have heq := (Nat.prime_dvd_prime_iff_eq hr hs3).1 hdd
  have hbig := big n q2 hq2 (by omega) hp2
  omega

end OMA.R_oeis_a087203_R1
