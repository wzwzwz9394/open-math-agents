import OMAReductions.R_LebesgueNagell_lebesgue_nagell_R2_H1_R1_H2_R1
import Mathlib

namespace OMA.LebesgueNagellH2Proof

open Pell

/-- Helper sum `S(u, m) = 1 + 2 * ∑_{k=1}^m (u^k).x`. -/
private def halfSum {d : ℤ} (u : Solution₁ d) : ℕ → ℤ
  | 0 => 1
  | m + 1 => halfSum u m + 2 * (u ^ (m + 1)).x

/-- Real-part product-to-sum identity: `2 * a.x * b.x = (a * b).x + (a * b⁻¹).x`. -/
private lemma two_x_mul_x {d : ℤ} (a b : Solution₁ d) :
    2 * a.x * b.x = (a * b).x + (a * b⁻¹).x := by
  simp only [Solution₁.x_mul, Solution₁.x_inv, Solution₁.y_inv]
  ring

/-- Chebyshev recurrence for `x`-coordinates of powers. -/
private lemma two_x_mul_x_pow {d : ℤ} (u : Solution₁ d) (k : ℕ) :
    2 * u.x * (u ^ (k + 1)).x = (u ^ (k + 2)).x + (u ^ k).x := by
  have h := two_x_mul_x (u ^ (k + 1)) u
  have h1 : u ^ (k + 1) * u = u ^ (k + 2) := (pow_succ u (k + 1)).symm
  have h2 : u ^ (k + 1) * u⁻¹ = u ^ k := by
    rw [pow_succ, mul_assoc, mul_inv_cancel, mul_one]
  rw [h1, h2] at h
  linarith

/-- Telescoping identity: `(u.x - 1) * S(u, m) = (u^(m+1)).x - (u^m).x`. -/
private lemma telescope {d : ℤ} (u : Solution₁ d) (m : ℕ) :
    (u.x - 1) * halfSum u m = (u ^ (m + 1)).x - (u ^ m).x := by
  induction m with
  | zero =>
    simp [halfSum]
  | succ m ih =>
    simp only [halfSum]
    have hrec := two_x_mul_x_pow u m
    linarith

/-- Factorization `(u^(2*m+1)).x - 1 = (u.x - 1) * S(u, m)^2`. -/
private lemma factor_odd_pow {d : ℤ} (u : Solution₁ d) (hu : 1 < u.x) (m : ℕ) :
    (u ^ (2 * m + 1)).x - 1 = (u.x - 1) * (halfSum u m) ^ 2 := by
  have htel := telescope u m
  have hsq : ((u ^ (m + 1)).x - (u ^ m).x) ^ 2 = (u.x - 1) * ((u ^ (2 * m + 1)).x - 1) := by
    have h1 := two_x_mul_x (u ^ (m + 1)) (u ^ (m + 1))
    have h2 := two_x_mul_x (u ^ m) (u ^ m)
    have h3 := two_x_mul_x (u ^ (m + 1)) (u ^ m)
    have h4 := two_x_mul_x (u ^ (2 * m + 1)) u
    have e1 : u ^ (m + 1) * u ^ (m + 1) = u ^ (2 * m + 2) := by
      rw [← pow_add]; congr 1; omega
    have e2 : u ^ (m + 1) * (u ^ (m + 1))⁻¹ = 1 := mul_inv_cancel _
    have e3 : u ^ m * u ^ m = u ^ (2 * m) := by
      rw [← pow_add]; congr 1; omega
    have e4 : u ^ m * (u ^ m)⁻¹ = 1 := mul_inv_cancel _
    have e5 : u ^ (m + 1) * u ^ m = u ^ (2 * m + 1) := by
      rw [← pow_add]; congr 1; omega
    have e6 : u ^ (m + 1) * (u ^ m)⁻¹ = u := by
      rw [pow_succ, mul_comm (u ^ m) u, mul_assoc, mul_inv_cancel, mul_one]
    have e7 : u ^ (2 * m + 1) * u = u ^ (2 * m + 2) := by
      rw [← pow_succ]
    have e8 : u ^ (2 * m + 1) * u⁻¹ = u ^ (2 * m) := by
      rw [pow_succ, mul_assoc, mul_inv_cancel, mul_one]
    rw [e1, e2, Solution₁.x_one] at h1
    rw [e3, e4, Solution₁.x_one] at h2
    rw [e5, e6] at h3
    rw [e7, e8] at h4
    linarith
  have hsub : (u.x - 1) * ((u ^ (2 * m + 1)).x - 1) = (u.x - 1) * ((u.x - 1) * (halfSum u m) ^ 2) := by
    rw [← hsq, ← htel]
    ring
  have hne : u.x - 1 ≠ 0 := by omega
  exact mul_left_cancel₀ hne hsub

/-- Lower bound: for `1 < d`, `1 < u.x`, `0 < u.y`, and `1 ≤ k`, `(u^k).x ≥ 2` and `(u^k).y > 0`. -/
private lemma x_pow_ge_two {d : ℤ} (hd : 1 < d) (u : Solution₁ d) (hx : 1 < u.x) (hy : 0 < u.y) :
    ∀ k : ℕ, 1 ≤ k → 2 ≤ (u ^ k).x ∧ 0 < (u ^ k).y
  | 0, h => by omega
  | 1, _ => by
    simp only [pow_one]
    exact ⟨by omega, hy⟩
  | k + 2, _ => by
    have ⟨ihx, ihy⟩ := x_pow_ge_two hd u hx hy (k + 1) (by omega)
    rw [pow_succ u (k + 1), Solution₁.x_mul, Solution₁.y_mul]
    constructor
    · nlinarith [mul_pos (by omega : 0 < d) (mul_pos ihy hy)]
    · nlinarith

/-- Lower bound on `halfSum`: `halfSum u m ≥ 1 + 4 * m`. -/
private lemma halfSum_ge {d : ℤ} (hd : 1 < d) (u : Solution₁ d) (hx : 1 < u.x) (hy : 0 < u.y) :
    ∀ m : ℕ, 1 + 4 * (m : ℤ) ≤ halfSum u m
  | 0 => by simp [halfSum]
  | m + 1 => by
    have ih := halfSum_ge hd u hx hy m
    have ⟨hge, _⟩ := x_pow_ge_two hd u hx hy (m + 1) (by omega)
    simp only [halfSum]
    push_cast
    linarith

/-- Mod `d` congruence for `(u^k).x`. -/
private lemma x_pow_mod_d {d : ℤ} (u : Solution₁ d) :
    ∀ k : ℕ, d ∣ (u ^ k).x - (if Even k then 1 else u.x)
  | 0 => by simp
  | k + 1 => by
    have ih := x_pow_mod_d u k
    rw [pow_succ, Solution₁.x_mul]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by simp [hk]
      simp only [hk, ↓reduceIte] at ih
      simp only [hk1, ↓reduceIte]
      obtain ⟨c, hc⟩ := ih
      refine ⟨c * u.x + (u ^ k).y * u.y, ?_⟩
      linear_combination u.x * hc
    · have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp only [hk, ↓reduceIte] at ih
      simp only [hk1, ↓reduceIte]
      obtain ⟨c, hc⟩ := ih
      refine ⟨c * u.x + u.y ^ 2 + (u ^ k).y * u.y, ?_⟩
      linear_combination u.x * hc + u.prop

/-- Mod `d` congruence for `halfSum u m`. -/
private lemma halfSum_mod_d {d : ℤ} (u : Solution₁ d) :
    ∀ m : ℕ, d ∣ halfSum u m -
      (if Even m then (1 + (m : ℤ)) + (m : ℤ) * u.x else (m : ℤ) + (1 + (m : ℤ)) * u.x)
  | 0 => by simp [halfSum]
  | m + 1 => by
    have ih := halfSum_mod_d u m
    have hpow := x_pow_mod_d u (m + 1)
    simp only [halfSum]
    by_cases hm : Even m
    · have hm1 : ¬ Even (m + 1) := by simp [hm]
      simp only [hm, ↓reduceIte] at ih
      simp only [hm1, ↓reduceIte] at hpow ⊢
      obtain ⟨a, ha⟩ := ih
      obtain ⟨b, hb⟩ := hpow
      refine ⟨a + 2 * b, ?_⟩
      push_cast
      linarith
    · have hm1 : Even (m + 1) := by simpa [Nat.even_add_one] using hm
      simp only [hm, ↓reduceIte] at ih
      simp only [hm1, ↓reduceIte] at hpow ⊢
      obtain ⟨a, ha⟩ := ih
      obtain ⟨b, hb⟩ := hpow
      refine ⟨a + 2 * b, ?_⟩
      push_cast
      linarith

/-- Key coprimality consequence: there exists `A` such that `d ∣ A * halfSum u m - (2*m + 1)`. -/
private lemma gcd_halfSum_d_dvd {d : ℤ} (u : Solution₁ d) (m : ℕ) :
    ∃ A : ℤ, d ∣ A * halfSum u m - (2 * (m : ℤ) + 1) := by
  have hmod := halfSum_mod_d u m
  have hxsq : d ∣ u.x ^ 2 - 1 := ⟨u.y ^ 2, by linear_combination u.prop⟩
  by_cases hm : Even m
  · simp only [hm, ↓reduceIte] at hmod
    obtain ⟨a, ha⟩ := hmod
    obtain ⟨b, hb⟩ := hxsq
    let A := (1 + (m : ℤ)) - (m : ℤ) * u.x
    refine ⟨A, ⟨A * a - (m : ℤ) ^ 2 * b, ?_⟩⟩
    linear_combination A * ha - (m : ℤ) ^ 2 * hb
  · simp only [hm, ↓reduceIte] at hmod
    obtain ⟨a, ha⟩ := hmod
    obtain ⟨b, hb⟩ := hxsq
    let A := (m : ℤ) * u.x - (1 + (m : ℤ))
    refine ⟨-(((m : ℤ) - (1 + (m : ℤ)) * u.x)), ?_⟩
    set B := (m : ℤ) - (1 + (m : ℤ)) * u.x
    refine ⟨-(B * a) + (1 + (m : ℤ)) ^ 2 * b, ?_⟩
    linear_combination -(B * ha) + (1 + (m : ℤ)) ^ 2 * hb

/-- If `q ∣ d` and `q ∣ halfSum u m` with `q = 2*m + 1` prime, then `q ∣ u.x - 1`. -/
private lemma q_dvd_x_sub_one {d : ℤ} {q m : ℕ} (hq : q.Prime) (hqm : q = 2 * m + 1)
    (u : Solution₁ d) (hqd : (q : ℤ) ∣ d) (hqS : (q : ℤ) ∣ halfSum u m) :
    (q : ℤ) ∣ u.x - 1 := by
  have hmod : (q : ℤ) ∣ halfSum u m -
      (if Even m then (1 + (m : ℤ)) + (m : ℤ) * u.x else (m : ℤ) + (1 + (m : ℤ)) * u.x) :=
    hqd.trans (halfSum_mod_d u m)
  have hqprime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  by_cases hm : Even m
  · simp only [hm, ↓reduceIte] at hmod
    have hlin : (q : ℤ) ∣ (m : ℤ) * (u.x - 1) := by
      have h1 : (q : ℤ) ∣ (1 + (m : ℤ)) + (m : ℤ) * u.x := by
        simpa using dvd_sub hqS hmod
      have h2 : (m : ℤ) * (u.x - 1) = ((1 + (m : ℤ)) + (m : ℤ) * u.x) - (q : ℤ) := by
        rw [hqm]; push_cast; ring
      rw [h2]
      exact dvd_sub h1 (dvd_refl _)
    rcases hqprime.dvd_or_dvd hlin with hqm' | hux
    · exfalso
      have hnat : q ∣ m := Int.ofNat_dvd.mp hqm'
      have hmpos : 0 < m := by
        have := hq.two_le; omega
      have hle : q ≤ m := Nat.le_of_dvd hmpos hnat
      omega
    · exact hux
  · simp only [hm, ↓reduceIte] at hmod
    have hlin : (q : ℤ) ∣ (1 + (m : ℤ)) * (u.x - 1) := by
      have h1 : (q : ℤ) ∣ (m : ℤ) + (1 + (m : ℤ)) * u.x := by
        simpa using dvd_sub hqS hmod
      have h2 : (1 + (m : ℤ)) * (u.x - 1) = ((m : ℤ) + (1 + (m : ℤ)) * u.x) - (q : ℤ) := by
        rw [hqm]; push_cast; ring
      rw [h2]
      exact dvd_sub h1 (dvd_refl _)
    rcases hqprime.dvd_or_dvd hlin with hqm' | hux
    · exfalso
      have hnat : q ∣ 1 + m := Int.ofNat_dvd.mp hqm'
      have hle : q ≤ 1 + m := Nat.le_of_dvd (by omega) hnat
      have := hq.two_le
      omega
    · exact hux

/-- Mod `q^2` expansion for `(u^k).x` when `q ∣ d` and `q ∣ u.x - 1`. -/
private lemma pow_mod_qsq {d q : ℤ} (u : Solution₁ d) (hqd : q ∣ d) (ht : q ∣ u.x - 1) :
    ∀ k : ℕ, q ^ 2 ∣ (u ^ k).x - (1 + (k : ℤ) ^ 2 * (u.x - 1)) ∧ q ∣ (u ^ k).y - (k : ℤ) * u.y
  | 0 => by simp
  | k + 1 => by
    obtain ⟨ihx, ihy⟩ := pow_mod_qsq u hqd ht k
    obtain ⟨a, ha⟩ := ihx
    obtain ⟨b, hb⟩ := ihy
    obtain ⟨c, hc⟩ := ht
    obtain ⟨e, he⟩ := hqd
    have hxk : (u ^ k).x = 1 + (k : ℤ) ^ 2 * (q * c) + q ^ 2 * a := by
      rw [hc] at ha; linarith
    have hyk : (u ^ k).y = (k : ℤ) * u.y + q * b := by linarith
    have hux : u.x = 1 + q * c := by linarith
    have hdy : d * u.y ^ 2 = 2 * (q * c) + q ^ 2 * c ^ 2 := by
      linear_combination -u.prop + (u.x - 1 + q * c) * hc + 2 * hc
    rw [pow_succ u k, Solution₁.x_mul, Solution₁.y_mul]
    constructor
    · refine ⟨a * (1 + q * c) + (k : ℤ) ^ 2 * c ^ 2 + (k : ℤ) * c ^ 2 + b * e * u.y, ?_⟩
      rw [hxk, hyk, hux]
      push_cast
      have hsub : d * (((k : ℤ) * u.y + q * b) * u.y) =
          (k : ℤ) * (d * u.y ^ 2) + q * b * d * u.y := by ring
      rw [hsub, hdy]
      linear_combination q * b * u.y * he
    · refine ⟨(k : ℤ) ^ 2 * c * u.y + q * a * u.y + b * (1 + q * c) + (k : ℤ) * c * u.y, ?_⟩
      rw [hxk, hyk, hux]
      push_cast
      ring

/-- Sum-of-squares formula in `ℤ`. -/
private lemma six_mul_sum_sq : ∀ m : ℕ,
    6 * (∑ k ∈ Finset.Icc 1 m, (k : ℤ) ^ 2) = (m : ℤ) * ((m : ℤ) + 1) * (2 * (m : ℤ) + 1)
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), mul_add, six_mul_sum_sq m]
    push_cast
    ring

/-- Sum of `halfSum u m` expressed via `Finset.Icc 1 m`. -/
private lemma halfSum_eq_sum {d : ℤ} (u : Solution₁ d) :
    ∀ m : ℕ, halfSum u m = 1 + 2 * ∑ k ∈ Finset.Icc 1 m, (u ^ k).x
  | 0 => by simp [halfSum]
  | m + 1 => by
    rw [halfSum, halfSum_eq_sum u m, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    ring

/-- When `q = 2*m + 1 ≥ 5` is prime and `q ∣ d` and `q ∣ halfSum u m`, we have `q^2 ∣ halfSum u m - q`. -/
private lemma qsq_dvd_halfSum_sub_q {d : ℤ} {q m : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hqm : q = 2 * m + 1) (u : Solution₁ d) (hqd : (q : ℤ) ∣ d) (hqS : (q : ℤ) ∣ halfSum u m) :
    (q : ℤ) ^ 2 ∣ halfSum u m - (q : ℤ) := by
  have ht : (q : ℤ) ∣ u.x - 1 := q_dvd_x_sub_one hq hqm u hqd hqS
  have hdiff : (q : ℤ) ^ 2 ∣
      ∑ k ∈ Finset.Icc 1 m, ((u ^ k).x - (1 + (k : ℤ) ^ 2 * (u.x - 1))) :=
    Finset.dvd_sum fun k _ => (pow_mod_qsq u hqd ht k).1
  have hsum_eq : 3 * (halfSum u m - (q : ℤ)) =
      6 * (∑ k ∈ Finset.Icc 1 m, ((u ^ k).x - (1 + (k : ℤ) ^ 2 * (u.x - 1)))) +
      (u.x - 1) * (m : ℤ) * ((m : ℤ) + 1) * (q : ℤ) := by
    rw [halfSum_eq_sum u m, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Nat.card_Icc, show m + 1 - 1 = m by omega, nsmul_eq_mul, mul_one,
      ← Finset.sum_mul]
    have h6 := six_mul_sum_sq m
    have hq_cast : (q : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hqm
    rw [hq_cast]
    linear_combination (u.x - 1) * h6
  have h3dvd : (q : ℤ) ^ 2 ∣ 3 * (halfSum u m - (q : ℤ)) := by
    rw [hsum_eq]
    apply dvd_add
    · exact dvd_mul_of_dvd_right hdiff 6
    · obtain ⟨c, hc⟩ := ht
      refine ⟨c * (m : ℤ) * ((m : ℤ) + 1), ?_⟩
      rw [hc]
      ring
  have hcop : IsCoprime ((q : ℤ) ^ 2) (3 : ℤ) := by
    apply IsCoprime.pow_left
    have hnd : ¬ (3 : ℤ) ∣ (q : ℤ) := by
      intro h
      have hnat : 3 ∣ q := Int.ofNat_dvd.mp h
      rcases hq.eq_one_or_self_of_dvd 3 hnat with h1 | h3
      · omega
      · omega
    exact (Int.prime_three.coprime_iff_not_dvd.mpr hnd).symm
  exact hcop.dvd_of_dvd_mul_left h3dvd

end OMA.LebesgueNagellH2Proof

theorem OMA.solution : OMA.R_LebesgueNagell_lebesgue_nagell_R2_H1_R1_H2_R1.H2 := by
  intro d hd _ _ u hu hy q hq hq5
  obtain ⟨m, hqm⟩ : ∃ m : ℕ, q = 2 * m + 1 := by
    have hodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
    exact ⟨q / 2, by omega⟩
  set S := OMA.LebesgueNagellH2Proof.halfSum u m
  have hfac : (u ^ q).x - 1 = (u.x - 1) * S ^ 2 := by
    rw [hqm]
    exact OMA.LebesgueNagellH2Proof.factor_odd_pow u hu m
  have hSge : (q : ℤ) < S := by
    have hge := OMA.LebesgueNagellH2Proof.halfSum_ge hd u hu hy m
    have hq_cast : (q : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hqm
    omega
  have hSpos : 0 < S := by omega
  by_contra hall
  push Not at hall
  have hprime_eq_q : ∀ p : ℕ, p.Prime → p ∣ S.natAbs → p = q := by
    intro p hp hpdvd
    have hpint : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpS : (p : ℤ) ∣ S := by
      have h1 : (p : ℤ) ∣ (S.natAbs : ℤ) := Int.ofNat_dvd.mpr hpdvd
      rwa [Int.natAbs_of_nonneg hSpos.le] at h1
    have hp_uq : (p : ℤ) ∣ (u ^ q).x - 1 := by
      rw [hfac]
      exact dvd_mul_of_dvd_right (dvd_pow hpS (by decide)) (u.x - 1)
    have hpd : (p : ℤ) ∣ d := hall (p : ℤ) hpint hp_uq
    obtain ⟨A, hA⟩ := OMA.LebesgueNagellH2Proof.gcd_halfSum_d_dvd u m
    have hq_cast : (q : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hqm
    rw [← hq_cast] at hA
    have hpA : (p : ℤ) ∣ A * S - (q : ℤ) := hpd.trans hA
    have hpq_int : (p : ℤ) ∣ (q : ℤ) := by
      have := dvd_sub (dvd_mul_of_dvd_right hpS A) hpA
      simpa using this
    have hpq : p ∣ q := Int.ofNat_dvd.mp hpq_int
    exact (hq.eq_one_or_self_of_dvd p hpq).resolve_left hp.ne_one
  have hSnat_gt : q < S.natAbs := by
    have : (S.natAbs : ℤ) = S := Int.natAbs_of_nonneg hSpos.le
    omega
  have hSnat_eq : ∃ e : ℕ, S.natAbs = q ^ e := by
    refine ⟨S.natAbs.factorization q, ?_⟩
    have hne : S.natAbs ≠ 0 := by omega
    have hsupp : S.natAbs.factorization.support = {q} := by
      ext p
      simp only [Nat.support_factorization, Nat.mem_primeFactors, Finset.mem_singleton]
      constructor
      · rintro ⟨hp, hpdvd, _⟩
        exact hprime_eq_q p hp hpdvd
      · rintro rfl
        obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : S.natAbs ≠ 1)
        have hpq := hprime_eq_q p hp hpdvd
        subst hpq
        exact ⟨hp, hpdvd, hne⟩
    have hprod : ∏ p ∈ S.natAbs.factorization.support, p ^ S.natAbs.factorization p = S.natAbs :=
      Nat.prod_factorization_pow_eq_self hne
    rw [hsupp, Finset.prod_singleton] at hprod
    exact hprod.symm
  obtain ⟨e, he⟩ := hSnat_eq
  have he2 : 2 ≤ e := by
    by_contra hlt
    push Not at hlt
    interval_cases e
    · simp at he; omega
    · simp at he; omega
  have hqsq_S : (q : ℤ) ^ 2 ∣ S := by
    have h1 : q ^ 2 ∣ S.natAbs := by rw [he]; exact pow_dvd_pow q he2
    have h2 : ((q ^ 2 : ℕ) : ℤ) ∣ (S.natAbs : ℤ) := Int.ofNat_dvd.mpr h1
    rwa [Int.natAbs_of_nonneg hSpos.le, Nat.cast_pow] at h2
  have hqS : (q : ℤ) ∣ S := (dvd_pow_self (q : ℤ) (by decide : 2 ≠ 0)).trans hqsq_S
  have hqd : (q : ℤ) ∣ d := by
    have hq_uq : (q : ℤ) ∣ (u ^ q).x - 1 := by
      rw [hfac]
      exact dvd_mul_of_dvd_right (dvd_pow hqS (by decide)) (u.x - 1)
    exact hall (q : ℤ) (Nat.prime_iff_prime_int.mp hq) hq_uq
  have hqsq_diff := OMA.LebesgueNagellH2Proof.qsq_dvd_halfSum_sub_q hq hq5 hqm u hqd hqS
  have hqsq_q : (q : ℤ) ^ 2 ∣ (q : ℤ) := by
    have h := dvd_sub hqsq_S hqsq_diff
    have heq : S - (OMA.LebesgueNagellH2Proof.halfSum u m - (q : ℤ)) = (q : ℤ) := by
      dsimp only [S]; ring
    rwa [heq] at h
  have hnat : q ^ 2 ∣ q := by
    have hcast : ((q ^ 2 : ℕ) : ℤ) ∣ (q : ℤ) := by simpa using hqsq_q
    exact Int.ofNat_dvd.mp hcast
  have hle : q ^ 2 ≤ q := Nat.le_of_dvd (by omega) hnat
  nlinarith
