import OMAReductions.R_oeis_a267124_R2_H2_R1
import Mathlib

private def PracticalPart (a r : ℕ) : Prop :=
  1 ≤ a ∧ Odd r ∧ Squarefree r ∧
    (2 ≤ a → 1 < r ∧ ∀ q : ℕ, q.Prime → q ∣ r → 2 ^ a < q) ∧
    (∀ q : ℕ, q.Prime → q ∣ r →
      q ≤ (∑ d ∈ (2 ^ a * ∏ s ∈ r.primeFactors.filter (· < q), s).divisors, d) + 1)

private lemma sqfree_small {r : ℕ} (hr : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 15) : Squarefree r := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hqq
  have hq2 := hq.two_le
  have hle3 : q ≤ 3 := by
    by_contra hgt
    have h16 : 16 ≤ q * q := Nat.mul_le_mul (by omega : 4 ≤ q) (by omega : 4 ≤ q)
    rcases hr with rfl | rfl | rfl | rfl <;>
      { have := Nat.le_of_dvd (by decide) hqq; omega }
  rcases hr with rfl | rfl | rfl | rfl <;> (interval_cases q <;> omega)

private lemma cert_1_1 {n p : ℕ} (hp : p.Prime) (heq : p + 2 ^ 1 * 1 = n) :
    ∃ p' a r : ℕ, p'.Prime ∧ 1 ≤ a ∧ Odd r ∧ Squarefree r ∧
      (2 ≤ a → 1 < r ∧ ∀ q : ℕ, q.Prime → q ∣ r → 2 ^ a < q) ∧
      (∀ q : ℕ, q.Prime → q ∣ r →
        q ≤ (∑ d ∈ (2 ^ a * ∏ s ∈ r.primeFactors.filter (· < q), s).divisors, d) + 1) ∧
      p' + 2 ^ a * r = n := by
  refine ⟨p, 1, 1, hp, by decide, ⟨0, by decide⟩, sqfree_small (Or.inl rfl), by omega, ?_, heq⟩
  intro q hq hqd
  exact absurd hqd hq.not_dvd_one

private lemma cert_1_3 {n p : ℕ} (hp : p.Prime) (heq : p + 2 ^ 1 * 3 = n) :
    ∃ p' a r : ℕ, p'.Prime ∧ 1 ≤ a ∧ Odd r ∧ Squarefree r ∧
      (2 ≤ a → 1 < r ∧ ∀ q : ℕ, q.Prime → q ∣ r → 2 ^ a < q) ∧
      (∀ q : ℕ, q.Prime → q ∣ r →
        q ≤ (∑ d ∈ (2 ^ a * ∏ s ∈ r.primeFactors.filter (· < q), s).divisors, d) + 1) ∧
      p' + 2 ^ a * r = n := by
  refine ⟨p, 1, 3, hp, by decide, ⟨1, by decide⟩, sqfree_small (Or.inr (Or.inl rfl)), by omega, ?_, heq⟩
  intro q hq hqd
  have hq_eq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hqd
  subst hq_eq
  decide +kernel

private lemma cert_2_5 {n p : ℕ} (hp : p.Prime) (heq : p + 2 ^ 2 * 5 = n) :
    ∃ p' a r : ℕ, p'.Prime ∧ 1 ≤ a ∧ Odd r ∧ Squarefree r ∧
      (2 ≤ a → 1 < r ∧ ∀ q : ℕ, q.Prime → q ∣ r → 2 ^ a < q) ∧
      (∀ q : ℕ, q.Prime → q ∣ r →
        q ≤ (∑ d ∈ (2 ^ a * ∏ s ∈ r.primeFactors.filter (· < q), s).divisors, d) + 1) ∧
      p' + 2 ^ a * r = n := by
  refine ⟨p, 2, 5, hp, by decide, ⟨2, by decide⟩, sqfree_small (Or.inr (Or.inr (Or.inl rfl))), ?_, ?_, heq⟩
  · intro _
    refine ⟨by decide, fun q hq hqd => ?_⟩
    have hq_eq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hqd
    omega
  · intro q hq hqd
    have hq_eq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hqd
    subst hq_eq
    decide +kernel

private lemma cert_1_15 {n p : ℕ} (hp : p.Prime) (heq : p + 2 ^ 1 * 15 = n) :
    ∃ p' a r : ℕ, p'.Prime ∧ 1 ≤ a ∧ Odd r ∧ Squarefree r ∧
      (2 ≤ a → 1 < r ∧ ∀ q : ℕ, q.Prime → q ∣ r → 2 ^ a < q) ∧
      (∀ q : ℕ, q.Prime → q ∣ r →
        q ≤ (∑ d ∈ (2 ^ a * ∏ s ∈ r.primeFactors.filter (· < q), s).divisors, d) + 1) ∧
      p' + 2 ^ a * r = n := by
  refine ⟨p, 1, 15, hp, by decide, ⟨7, by decide⟩, sqfree_small (Or.inr (Or.inr (Or.inr rfl))), by omega, ?_, heq⟩
  intro q hq hqd
  have hle : q ≤ 15 := Nat.le_of_dvd (by decide) hqd
  have hq2 := hq.two_le
  have hq35 : q = 3 ∨ q = 5 := by
    interval_cases q <;> simp_all +decide
  rcases hq35 with rfl | rfl <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a267124_R2_H2_R1.H1 := by
  intro n ⟨k, hk⟩ hn5 hn63
  set idx := (n - 5) / 2
  have hidx : idx ≤ 29 := by omega
  have hn_eq : n = 2 * idx + 5 := by omega
  rw [hn_eq]
  interval_cases idx
  · exact cert_1_1 (p := 3) (by norm_num) (by norm_num)
  · exact cert_1_1 (p := 5) (by norm_num) (by norm_num)
  · exact cert_1_1 (p := 7) (by norm_num) (by norm_num)
  · exact cert_1_3 (p := 5) (by norm_num) (by norm_num)
  · exact cert_1_1 (p := 11) (by norm_num) (by norm_num)
  · exact cert_1_1 (p := 13) (by norm_num) (by norm_num)
  · exact cert_1_3 (p := 11) (by norm_num) (by norm_num)
  · exact cert_1_1 (p := 17) (by norm_num) (by norm_num)
  · exact cert_1_1 (p := 19) (by norm_num) (by norm_num)
  · exact cert_1_3 (p := 17) (by norm_num) (by norm_num)
  · exact cert_1_1 (p := 23) (by norm_num) (by norm_num)
  · exact cert_2_5 (p := 7) (by norm_num) (by norm_num)
  · exact cert_1_3 (p := 23) (by norm_num) (by norm_num)
  · exact cert_1_1 (p := 29) (by norm_num) (by norm_num)
  · exact cert_1_1 (p := 31) (by norm_num) (by norm_num)
  · exact cert_1_3 (p := 29) (by norm_num) (by norm_num)
  · exact cert_1_3 (p := 31) (by norm_num) (by norm_num)
  · exact cert_1_1 (p := 37) (by norm_num) (by norm_num)
  · exact cert_1_15 (p := 11) (by norm_num) (by norm_num)
  · exact cert_1_1 (p := 41) (by norm_num) (by norm_num)
  · exact cert_1_1 (p := 43) (by norm_num) (by norm_num)
  · exact cert_1_3 (p := 41) (by norm_num) (by norm_num)
  · exact cert_1_1 (p := 47) (by norm_num) (by norm_num)
  · exact cert_2_5 (p := 31) (by norm_num) (by norm_num)
  · exact cert_1_3 (p := 47) (by norm_num) (by norm_num)
  · exact cert_1_1 (p := 53) (by norm_num) (by norm_num)
  · exact cert_2_5 (p := 37) (by norm_num) (by norm_num)
  · exact cert_1_3 (p := 53) (by norm_num) (by norm_num)
  · exact cert_1_1 (p := 59) (by norm_num) (by norm_num)
  · exact cert_1_1 (p := 61) (by norm_num) (by norm_num)
