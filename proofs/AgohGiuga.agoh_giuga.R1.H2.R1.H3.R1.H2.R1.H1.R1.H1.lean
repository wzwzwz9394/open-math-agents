import OMAReductions.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib

private lemma odd_prime_ge_three {p : ℕ} (hp : p.Prime) {n : ℕ} (hodd : Odd n) (hdvd : p ∣ n) :
    3 ≤ p ∧ p % 2 = 1 := by
  have hp2 : p ≠ 2 := by
    intro h2
    subst h2
    rcases hdvd with ⟨k, hk⟩
    rcases hodd with ⟨m, hm⟩
    omega
  have hge2 := hp.two_le
  rcases hp.eq_two_or_odd with h2 | hmod
  · exact absurd h2 hp2
  · exact ⟨by omega, hmod⟩

private lemma no_three_distinct_odd_giuga (p q r : ℕ)
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hr3 : 3 ≤ r)
    (hp_odd : p % 2 = 1) (hq_odd : q % 2 = 1) (hr_odd : r % 2 = 1)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hle : p * q * r ≤ p * q + p * r + q * r - 1) : False := by
  have hle' : p * q * r + 1 ≤ p * q + p * r + q * r := by
    have hpos : 1 ≤ p * q + p * r + q * r := by nlinarith
    omega
  by_cases hall5 : 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r
  · rcases hall5 with ⟨hp5, hq5, hr5⟩
    have h1 : (p * q) * 5 ≤ (p * q) * r := Nat.mul_le_mul_left (p * q) hr5
    have h2 : (p * r) * 5 ≤ (p * r) * q := Nat.mul_le_mul_left (p * r) hq5
    have h3 : (q * r) * 5 ≤ (q * r) * p := Nat.mul_le_mul_left (q * r) hp5
    have h1' : 5 * (p * q) ≤ p * q * r := by linarith [show (p * q) * 5 = 5 * (p * q) by ring, show (p * q) * r = p * q * r by ring]
    have h2' : 5 * (p * r) ≤ p * q * r := by linarith [show (p * r) * 5 = 5 * (p * r) by ring, show (p * r) * q = p * q * r by ring]
    have h3' : 5 * (q * r) ≤ p * q * r := by linarith [show (q * r) * 5 = 5 * (q * r) by ring, show (q * r) * p = p * q * r by ring]
    omega
  · have h3exists : p = 3 ∨ q = 3 ∨ r = 3 := by omega
    rcases h3exists with rfl | rfl | rfl
    · have hq5 : 5 ≤ q := by omega
      have hr5 : 5 ≤ r := by omega
      rcases (by omega : 7 ≤ q ∨ 7 ≤ r) with hq7 | hr7
      · nlinarith
      · nlinarith
    · have hp5 : 5 ≤ p := by omega
      have hr5 : 5 ≤ r := by omega
      rcases (by omega : 7 ≤ p ∨ 7 ≤ r) with hp7 | hr7
      · nlinarith
      · nlinarith
    · have hp5 : 5 ≤ p := by omega
      have hq5 : 5 ≤ q := by omega
      rcases (by omega : 7 ≤ p ∨ 7 ≤ q) with hp7 | hq7
      · nlinarith
      · nlinarith

theorem OMA.solution :
    OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro n hodd hsq hcard hdiv _ _
  rcases Finset.card_eq_three.mp hcard with ⟨p, q, r, hpq, hpr, hqr, hpf⟩
  have hmem_p : p ∈ n.primeFactors := by rw [hpf]; simp
  have hmem_q : q ∈ n.primeFactors := by rw [hpf]; simp
  have hmem_r : r ∈ n.primeFactors := by rw [hpf]; simp
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hmem_p
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hmem_q
  have hr : r.Prime := Nat.prime_of_mem_primeFactors hmem_r
  have hdp : p ∣ n := Nat.dvd_of_mem_primeFactors hmem_p
  have hdq : q ∣ n := Nat.dvd_of_mem_primeFactors hmem_q
  have hdr : r ∣ n := Nat.dvd_of_mem_primeFactors hmem_r
  have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp hmem_p).2.2
  have hcop_pq : p.Coprime q := (hp.coprime_iff_not_dvd).mpr fun h => hpq ((hq.dvd_iff_eq hp.ne_one).mp h).symm
  have hcop_pr : p.Coprime r := (hp.coprime_iff_not_dvd).mpr fun h => hpr ((hr.dvd_iff_eq hp.ne_one).mp h).symm
  have hcop_qr : q.Coprime r := (hq.coprime_iff_not_dvd).mpr fun h => hqr ((hr.dvd_iff_eq hq.ne_one).mp h).symm
  have hdvd_pq : p * q ∣ n := hcop_pq.mul_dvd_of_dvd_of_dvd hdp hdq
  have hcop_pq_r : (p * q).Coprime r := hcop_pr.mul_left hcop_qr
  have hdvd_pqr : p * q * r ∣ n := hcop_pq_r.mul_dvd_of_dvd_of_dvd hdvd_pq hdr
  rcases hdvd_pqr with ⟨k, hnk⟩
  have hk1 : k = 1 := by
    by_contra hk_ne
    have hk0 : k ≠ 0 := by intro h0; subst h0; simp at hnk; exact hn0 hnk
    let s := k.minFac
    have hs_pr : s.Prime := Nat.minFac_prime hk_ne
    have hs_nunit : ¬ IsUnit s := fun hu => hs_pr.ne_one (Nat.isUnit_iff.mp hu)
    have hs_k : s ∣ k := Nat.minFac_dvd k
    have hs_n : s ∣ n := by
      rcases hs_k with ⟨t, ht⟩
      exact ⟨p * q * r * t, by rw [hnk, ht]; ring⟩
    have hs_mem : s ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hs_pr, hs_n, hn0⟩
    rw [hpf] at hs_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
    rcases hs_k with ⟨t, ht⟩
    rcases hs_mem with hsp | hsq' | hsr
    · subst hsp
      exact hs_nunit (hsq s ⟨q * r * t, by rw [hnk, ht]; ring⟩)
    · subst hsq'
      exact hs_nunit (hsq s ⟨p * r * t, by rw [hnk, ht]; ring⟩)
    · subst hsr
      exact hs_nunit (hsq s ⟨p * q * t, by rw [hnk, ht]; ring⟩)
  subst hk1
  simp only [mul_one] at hnk
  obtain ⟨hp3, hp_odd⟩ := odd_prime_ge_three hp hodd hdp
  obtain ⟨hq3, hq_odd⟩ := odd_prime_ge_three hq hodd hdq
  obtain ⟨hr3, hr_odd⟩ := odd_prime_ge_three hr hodd hdr
  have hdiv_p : p ∣ q * r - 1 := by
    have h1 := dvd_trans (dvd_mul_right p (p - 1)) (hdiv p hmem_p)
    have hnp : n / p = q * r := by
      rw [hnk, show p * q * r = p * (q * r) by ring]
      exact Nat.mul_div_right (q * r) hp.pos
    rwa [hnp] at h1
  have hdiv_q : q ∣ p * r - 1 := by
    have h1 := dvd_trans (dvd_mul_right q (q - 1)) (hdiv q hmem_q)
    have hnq : n / q = p * r := by
      rw [hnk, show p * q * r = q * (p * r) by ring]
      exact Nat.mul_div_right (p * r) hq.pos
    rwa [hnq] at h1
  have hdiv_r : r ∣ p * q - 1 := by
    have h1 := dvd_trans (dvd_mul_right r (r - 1)) (hdiv r hmem_r)
    have hnr : n / r = p * q := by
      rw [hnk]
      exact Nat.mul_div_left (p * q) hr.pos
    rwa [hnr] at h1
  set M := p * q + p * r + q * r - 1
  have hM_p : p ∣ M := by
    have hqr1 : 1 ≤ q * r := by nlinarith
    have heq : M = (q * r - 1) + p * (q + r) := by
      dsimp [M]
      calc
        p * q + p * r + q * r - 1 = q * r + (p * q + p * r) - 1 := by congr 1; ring
        _ = (q * r - 1) + (p * q + p * r) := by omega
        _ = (q * r - 1) + p * (q + r) := by congr 1; ring
    rw [heq]
    exact dvd_add hdiv_p (dvd_mul_right p (q + r))
  have hM_q : q ∣ M := by
    have hpr1 : 1 ≤ p * r := by nlinarith
    have heq : M = (p * r - 1) + q * (p + r) := by
      dsimp [M]
      calc
        p * q + p * r + q * r - 1 = p * r + (p * q + q * r) - 1 := by congr 1; ring
        _ = (p * r - 1) + (p * q + q * r) := by omega
        _ = (p * r - 1) + q * (p + r) := by congr 1; ring
    rw [heq]
    exact dvd_add hdiv_q (dvd_mul_right q (p + r))
  have hM_r : r ∣ M := by
    have hpq1 : 1 ≤ p * q := by nlinarith
    have heq : M = (p * q - 1) + r * (p + q) := by
      dsimp [M]
      calc
        p * q + p * r + q * r - 1 = p * q + (p * r + q * r) - 1 := by congr 1; ring
        _ = (p * q - 1) + (p * r + q * r) := by omega
        _ = (p * q - 1) + r * (p + q) := by congr 1; ring
    rw [heq]
    exact dvd_add hdiv_r (dvd_mul_right r (p + q))
  have hM_pqr : p * q * r ∣ M :=
    hcop_pq_r.mul_dvd_of_dvd_of_dvd (hcop_pq.mul_dvd_of_dvd_of_dvd hM_p hM_q) hM_r
  have hM_pos : 0 < M := by
    have hge2 : 2 ≤ p * q + p * r + q * r := by nlinarith
    dsimp [M]; omega
  have hle : p * q * r ≤ M := Nat.le_of_dvd hM_pos hM_pqr
  exact no_three_distinct_odd_giuga p q r hp3 hq3 hr3 hp_odd hq_odd hr_odd hpq hpr hqr hle
