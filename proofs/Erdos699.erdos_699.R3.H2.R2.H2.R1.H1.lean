import OMAReductions.R_Erdos699_erdos_699_R3_H2_R2_H2_R1

/-! Proof of `Erdos699.erdos_699.R3.H2.R2.H2.R1.H1` via Lucas's theorem on primes ≤ 300. -/

namespace OMA_Proof_Erdos699_R3_H2_R2_H2_R1_H1

private def primes300 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
   157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
   239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

private def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all (fun d => decide (d < 2 ∨ p < d * d ∨ p % d ≠ 0))

private lemma isPrimeB_spec {p : ℕ} (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  rw [Nat.prime_def_lt]
  refine ⟨h.1, fun d hd_lt hd => ?_⟩
  by_contra h1
  have hpos : 0 < p := by omega
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hpos
  have hd2 : 2 ≤ d := by omega
  rcases hd with ⟨q, hq⟩
  have hq2 : 2 ≤ q := by nlinarith
  have hq_lt : q < p := by nlinarith
  by_cases hle : d ≤ q
  · have hchk := h.2 d hd_lt
    have hmul : d * d ≤ p := by nlinarith
    have hmod : p % d = 0 := by rw [hq]; exact Nat.mul_mod_right d q
    omega
  · have hchk := h.2 q hq_lt
    have hmul : q * q ≤ p := by nlinarith
    have hmod : p % q = 0 := by rw [hq, mul_comm]; exact Nat.mul_mod_right q d
    omega

private lemma primes300_all_prime : primes300.all isPrimeB = true := by
  decide +kernel

private lemma mem_primes300_prime {p : ℕ} (hp : p ∈ primes300) : p.Prime :=
  isPrimeB_spec (List.all_eq_true.mp primes300_all_prime p hp)

private lemma dvd_choose_of_mod_lt {n k p : ℕ} (hp : p.Prime) (h : n % p < k % p) :
    p ∣ n.choose k := by
  have : Fact p.Prime := ⟨hp⟩
  have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p)
  rw [Nat.choose_eq_zero_of_lt h, zero_mul] at hmod
  exact Nat.modEq_zero_iff_dvd.mp hmod

private def checkN (n : ℕ) : Bool :=
  primes300.any (fun p => decide (n / 2 < p ∧ n % p < 4)) ||
  (List.range 5).all (fun di =>
    let i := di + 4
    primes300.any (fun p => decide (n / 2 < p ∧ n % p < i)) ||
    (List.range (n / 2 + 1)).all (fun j =>
      decide (j ≤ 4 * i) ||
      primes300.any (fun p => decide (i ≤ p ∧ n % p < i % p ∧ n % p < j % p))))

private lemma checkN_all : (List.range 267).all (fun dn => checkN (dn + 34)) = true := by
  decide +kernel

end OMA_Proof_Erdos699_R3_H2_R2_H2_R1_H1

open OMA_Proof_Erdos699_R3_H2_R2_H2_R1_H1 in
theorem OMA.solution : OMA.R_Erdos699_erdos_699_R3_H2_R2_H2_R1.H1 := by
  intro n i j hn hi_lo hi_hi hj_lo hj_hi _hpow
  have hn_lo : 34 ≤ n := by omega
  have hdn : n - 34 ∈ List.range 267 := List.mem_range.mpr (by omega)
  have hchk := List.all_eq_true.mp checkN_all (n - 34) hdn
  rw [show n - 34 + 34 = n by omega] at hchk
  simp only [checkN, Bool.or_eq_true] at hchk
  rcases hchk with hfast | hmid
  · simp only [List.any_eq_true, decide_eq_true_eq] at hfast
    obtain ⟨p, hp_mem, hp_half, hmod4⟩ := hfast
    have hp : p.Prime := mem_primes300_prime hp_mem
    have hi_lt : i < p := by omega
    have hj_lt : j < p := by omega
    have hmi : n % p < i % p := by rw [Nat.mod_eq_of_lt hi_lt]; omega
    have hmj : n % p < j % p := by rw [Nat.mod_eq_of_lt hj_lt]; omega
    exact ⟨p, hp, by omega, Nat.dvd_gcd (dvd_choose_of_mod_lt hp hmi) (dvd_choose_of_mod_lt hp hmj)⟩
  · simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true] at hmid
    have hstep := hmid (i - 4) (by omega)
    rw [show i - 4 + 4 = i by omega] at hstep
    rcases hstep with hfast2 | hslow
    · simp only [List.any_eq_true, decide_eq_true_eq] at hfast2
      obtain ⟨p, hp_mem, hp_half, hmodi⟩ := hfast2
      have hp : p.Prime := mem_primes300_prime hp_mem
      have hi_lt : i < p := by omega
      have hj_lt : j < p := by omega
      have hmi : n % p < i % p := by rw [Nat.mod_eq_of_lt hi_lt]; omega
      have hmj : n % p < j % p := by rw [Nat.mod_eq_of_lt hj_lt]; omega
      exact ⟨p, hp, by omega, Nat.dvd_gcd (dvd_choose_of_mod_lt hp hmi) (dvd_choose_of_mod_lt hp hmj)⟩
    · simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, List.any_eq_true,
        decide_eq_true_eq] at hslow
      rcases hslow j (by omega) with hbad | ⟨p, hp_mem, hip, hmi, hmj⟩
      · omega
      · have hp : p.Prime := mem_primes300_prime hp_mem
        exact ⟨p, hp, hip, Nat.dvd_gcd (dvd_choose_of_mod_lt hp hmi) (dvd_choose_of_mod_lt hp hmj)⟩
