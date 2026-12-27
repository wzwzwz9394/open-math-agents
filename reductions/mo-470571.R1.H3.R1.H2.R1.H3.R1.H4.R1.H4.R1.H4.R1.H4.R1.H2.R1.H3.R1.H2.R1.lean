import OMAReductions.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1

private noncomputable def cyclotomicValue (k : ℕ) : ℕ :=
  (Polynomial.eval 2 (Polynomial.cyclotomic (8 * k) ℤ)).toNat

-- For a factorization p² * r with r < p, the least prime factor determines r.
-- The quotient then determines p, and two square roots determine 2 * m.
private def hasCandidate (k N : ℕ) : Prop :=
  let r := N.minFac
  let p := (N / r).sqrt
  let m := (p - 1).sqrt.sqrt / 2
  2 ^ (4 * k.totient) < 4 * 2 ^ k * r ∧
    r % 512 = 241 ∧ r < p ∧ p.Prime ∧
    N = p ^ 2 * r ∧
    (if k % 4 = 1 then 3 * p ^ 2 else p ^ 2) < 2 ^ k ∧
    p = (2 * m) ^ 4 + 1 ∧ Odd m ∧ k ∣ m

private lemma minFac_of_prime_square_mul {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hlt : r < p) :
    (p ^ 2 * r).minFac = r := by
  have hle := Nat.minFac_le_of_dvd hr.two_le (dvd_mul_left r (p ^ 2))
  have hone : p ^ 2 * r ≠ 1 := by
    exact ne_of_gt (one_lt_mul_of_le_of_lt
      (Nat.one_le_pow 2 p hp.pos) hr.one_lt)
  have hs := Nat.minFac_prime hone
  rcases hs.dvd_mul.mp (Nat.minFac_dvd (p ^ 2 * r)) with hsp | hsr
  · have he := (Nat.prime_dvd_prime_iff_eq hs hp).mp (hs.dvd_of_dvd_pow hsp)
    omega
  · exact (Nat.prime_dvd_prime_iff_eq hs hr).mp hsr

private lemma candidate_of_factorization (m k r : ℕ)
    (hm : Odd m) (hk : Squarefree k) (hsf : k ∣ m ^ 4)
    (hp : ((2 * m) ^ 4 + 1).Prime) (hr : r.Prime)
    (hlt : r < (2 * m) ^ 4 + 1) (hres : r % 512 = 241)
    (hlarge : (2 : ℕ) ^ (4 * k.totient) ≤ 4 * ((2 * m) ^ 4 + 1) ^ 2 * r)
    (hbound : (if k % 4 = 1 then 3 * ((2 * m) ^ 4 + 1) ^ 2 else
      ((2 * m) ^ 4 + 1) ^ 2) < 2 ^ k)
    (hN : cyclotomicValue k = ((2 * m) ^ 4 + 1) ^ 2 * r) :
    hasCandidate k (cyclotomicValue k) := by
  let p := (2 * m) ^ 4 + 1
  change p.Prime at hp
  change r < p at hlt
  change (2 : ℕ) ^ (4 * k.totient) ≤ 4 * p ^ 2 * r at hlarge
  change (if k % 4 = 1 then 3 * p ^ 2 else p ^ 2) < 2 ^ k at hbound
  change cyclotomicValue k = p ^ 2 * r at hN
  have hlo : (2 : ℕ) ^ (4 * k.totient) < 4 * 2 ^ k * r := by
    have hpow : p ^ 2 < 2 ^ k := by
      split_ifs at hbound <;> omega
    exact hlarge.trans_lt (Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left hpow (by decide)) hr.pos)
  have hdiv : p ^ 2 * r / r = p ^ 2 := Nat.mul_div_cancel _ hr.pos
  have hroot : (p - 1).sqrt.sqrt / 2 = m := by
    change Nat.sqrt (Nat.sqrt (((2 * m) ^ 4 + 1) - 1)) / 2 = m
    rw [Nat.add_sub_cancel, show (2 * m) ^ 4 = ((2 * m) ^ 2) ^ 2 by ring,
      Nat.sqrt_eq', Nat.sqrt_eq']
    omega
  simp only [hasCandidate, hN, minFac_of_prime_square_mul hp hr hlt, hdiv, Nat.sqrt_eq', hroot]
  exact ⟨hlo, hres, hlt, hp, trivial, hbound, rfl, hm, (hk.dvd_pow_iff_dvd (by decide)).mp hsf⟩

theorem noCandidate_of_small_divisor {k N s : ℕ} (hs : 2 ≤ s) (hd : s ∣ N)
    (hsize : 4 * 2 ^ k * s ≤ 2 ^ (4 * k.totient)) : ¬ hasCandidate k N := by
  intro h
  have hmin := Nat.minFac_le_of_dvd hs hd
  have hbound : 4 * 2 ^ k * N.minFac ≤ 2 ^ (4 * k.totient) :=
    (Nat.mul_le_mul_left _ hmin).trans hsize
  exact (Nat.not_lt_of_ge hbound) h.1

def H1 : Prop := ¬ hasCandidate 255255 (cyclotomicValue 255255)
def H2 : Prop := ¬ hasCandidate 345345 (cyclotomicValue 345345)
def H3 : Prop := ¬ hasCandidate 435435 (cyclotomicValue 435435)
def H4 : Prop := ¬ hasCandidate 465465 (cyclotomicValue 465465)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 m k r q _ _ hr _ hc hsf hcases h
  obtain ⟨hm, hp, _, _, hkm, _, _, hbound, hphi, hscaled, _, _, _, _, _, _,
    hrp, _, _, hres, _, _⟩ := h
  change ((2 * m) ^ 4 + 1).Prime at hp
  change r < (2 * m) ^ 4 + 1 at hr
  have hres' : r % 512 = 241 := by
    change r % 512 = (if Squarefree k then (if Even k.primeFactors.card then 241 else 465)
      else 225) at hres
    simpa [hsf, hc, show Even (6 : ℕ) from ⟨3, rfl⟩] using hres
  have hN : cyclotomicValue k = ((2 * m) ^ 4 + 1) ^ 2 * r := by
    change Polynomial.eval 2 (Polynomial.cyclotomic (8 * k) ℤ) =
      (((2 * m) ^ 4 + 1 : ℕ) : ℤ) ^ 2 * (r : ℤ) at hphi
    have he : Polynomial.eval 2 (Polynomial.cyclotomic (8 * k) ℤ) =
        (↑(((2 * m) ^ 4 + 1) ^ 2 * r : ℕ) : ℤ) := by
      push_cast
      exact hphi
    rw [cyclotomicValue, he, Int.toNat_natCast]
  have hcan := candidate_of_factorization m k r hm hsf hkm hp hrp hr hres' hscaled hbound hN
  rcases hcases with rfl | rfl | rfl | rfl
  · exact h1 hcan
  · exact h2 hcan
  · exact h3 hcan
  · exact h4 hcan

end OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1
