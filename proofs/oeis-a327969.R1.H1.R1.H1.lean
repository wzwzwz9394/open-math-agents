import OMAReductions.R_oeis_a327969_R1_H1_R1
import Mathlib

-- Credit: @GusEllerm

/-! Primorial-base digit recovery for `oeis-a327969.R1.H1.R1.H1`.

`expAux f k n = p_k ^ (n % p_k) * expAux (f - 1) (k + 1) (n / p_k)`, and every factor of the
tail is a power of a prime `p_j` with `j > k`, so the tail is coprime to `p_k`. Comparing with
`p_k * (p_{k+1} ⋯ p_{k+m-1})` forces the digit `n % p_k = 1`, and induction on the fuel gives
`n = 1 + p_k * (all-ones number from position k + 1)`. The fuel `u + 1` of `expf u` is enough,
since the fuel invariant `n ≤ fuel` is kept by `n ↦ n / p_k`. -/

namespace OMA.P_oeis_a327969_R1_H1_R1_H1

open OMA.S_oeis_a327969

theorem nthPrime_ne {a b : ℕ} (h : a ≠ b) : Nat.nth Nat.Prime a ≠ Nat.nth Nat.Prime b :=
  fun e => h (Nat.nth_injective Nat.infinite_setOfPred_prime e)

/-- `p_{k0}` divides no tail `expAux f k x` with `k0 < k`. -/
theorem not_dvd_expAux (k0 : ℕ) :
    ∀ (f k x : ℕ), k0 < k → ¬ Nat.nth Nat.Prime k0 ∣ expAux f k x := by
  have hp := Nat.prime_nth_prime k0
  intro f
  induction f with
  | zero =>
    intro k x _ h
    simp only [expAux] at h
    exact hp.not_dvd_one h
  | succ f ih =>
    intro k x hk h
    simp only [expAux] at h
    rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h1
    · have h2 := hp.dvd_of_dvd_pow h1
      have h3 := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_nth_prime k)).mp h2
      exact nthPrime_ne (Nat.ne_of_lt hk) h3
    · exact ih (k + 1) _ (by omega) h1

/-- `p_{k0}` divides no product of later primes. -/
theorem not_dvd_prod (k0 m k : ℕ) (hk : k0 < k) :
    ¬ Nat.nth Nat.Prime k0 ∣ ∏ i ∈ Finset.range m, Nat.nth Nat.Prime (k + i) := by
  have hp := Nat.prime_nth_prime k0
  intro h
  obtain ⟨i, _, hi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
  have h3 := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_nth_prime (k + i))).mp hi
  exact nthPrime_ne (show k0 ≠ k + i by omega) h3

theorem key : ∀ (f k0 n m : ℕ), n ≤ f →
    expAux f k0 n = ∏ i ∈ Finset.range m, Nat.nth Nat.Prime (k0 + i) →
    n = ∑ i ∈ Finset.range m, ∏ j ∈ Finset.range i, Nat.nth Nat.Prime (k0 + j) := by
  intro f
  induction f with
  | zero =>
    intro k0 n m hn h
    have hn0 : n = 0 := by omega
    subst hn0
    cases m with
    | zero => simp
    | succ m =>
      exfalso
      simp only [expAux] at h
      rw [Finset.prod_range_succ'] at h
      have hd : Nat.nth Nat.Prime (k0 + 0) ∣ 1 := Dvd.intro_left _ h.symm
      exact (Nat.prime_nth_prime _).not_dvd_one hd
  | succ f ih =>
    intro k0 n m hn h
    simp only [expAux] at h
    have hp : (Nat.nth Nat.Prime k0).Prime := Nat.prime_nth_prime k0
    have hp2 := hp.two_le
    have hfuel : n / Nat.nth Nat.Prime k0 ≤ f := by
      have h1 : n / Nat.nth Nat.Prime k0 ≤ n / 2 := Nat.div_le_div_left hp2 (by norm_num)
      omega
    have hnd := not_dvd_expAux k0 f (k0 + 1) (n / Nat.nth Nat.Prime k0) (by omega)
    have hdm := Nat.div_add_mod n (Nat.nth Nat.Prime k0)
    cases m with
    | zero =>
      simp only [Finset.prod_range_zero, Finset.sum_range_zero] at h ⊢
      have h1 := mul_eq_one.mp h
      have hr : n % Nat.nth Nat.Prime k0 = 0 := by
        rcases Nat.eq_zero_or_pos (n % Nat.nth Nat.Prime k0) with e | e
        · exact e
        · exfalso
          have := Nat.one_lt_pow e.ne' hp.one_lt
          omega
      have hq := ih (k0 + 1) (n / Nat.nth Nat.Prime k0) 0 hfuel (by simpa using h1.2)
      simp only [Finset.sum_range_zero] at hq
      rw [hq, hr] at hdm
      omega
    | succ m =>
      rw [Finset.prod_range_succ'] at h
      simp only [add_zero] at h
      have hP : ∏ i ∈ Finset.range m, Nat.nth Nat.Prime (k0 + (i + 1)) =
          ∏ i ∈ Finset.range m, Nat.nth Nat.Prime (k0 + 1 + i) := by
        apply Finset.prod_congr rfl
        intro i _
        congr 1
        omega
      rw [hP] at h
      have hPnd := not_dvd_prod k0 m (k0 + 1) (by omega)
      have hr : n % Nat.nth Nat.Prime k0 = 1 := by
        rcases Nat.lt_trichotomy (n % Nat.nth Nat.Prime k0) 1 with e | e | e
        · exfalso
          have e0 : n % Nat.nth Nat.Prime k0 = 0 := by omega
          rw [e0, pow_zero, one_mul] at h
          rw [h] at hnd
          exact hnd (Dvd.intro_left _ rfl)
        · exact e
        · exfalso
          have h4 : Nat.nth Nat.Prime k0 ^ 2 ∣
              Nat.nth Nat.Prime k0 ^ (n % Nat.nth Nat.Prime k0) := pow_dvd_pow _ e
          have h5 : Nat.nth Nat.Prime k0 * Nat.nth Nat.Prime k0 ∣
              Nat.nth Nat.Prime k0 *
                ∏ i ∈ Finset.range m, Nat.nth Nat.Prime (k0 + 1 + i) := by
            rw [mul_comm (Nat.nth Nat.Prime k0) (∏ i ∈ Finset.range m, _), ← h, ← pow_two]
            exact Dvd.dvd.mul_right h4 _
          exact hPnd (Nat.dvd_of_mul_dvd_mul_left hp.pos h5)
      rw [hr, pow_one, mul_comm (∏ i ∈ Finset.range m, _) _] at h
      have hq := ih (k0 + 1) (n / Nat.nth Nat.Prime k0) m hfuel
        (Nat.eq_of_mul_eq_mul_left hp.pos h)
      rw [Finset.sum_range_succ']
      have hS : ∑ i ∈ Finset.range m, ∏ j ∈ Finset.range (i + 1), Nat.nth Nat.Prime (k0 + j) =
          Nat.nth Nat.Prime k0 *
            ∑ i ∈ Finset.range m, ∏ j ∈ Finset.range i, Nat.nth Nat.Prime (k0 + 1 + j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.prod_range_succ']
        simp only [add_zero]
        rw [mul_comm]
        congr 1
        apply Finset.prod_congr rfl
        intro j _
        congr 1
        omega
      rw [hS, ← hq, Finset.prod_range_zero]
      rw [hr] at hdm
      omega

end OMA.P_oeis_a327969_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a327969_R1_H1_R1.H1 := by
  intro u k _ h
  have h' : OMA.S_oeis_a327969.expAux (u + 1) 0 u =
      ∏ i ∈ Finset.range k, Nat.nth Nat.Prime (0 + i) := by
    simpa [OMA.S_oeis_a327969.expf] using h
  have := OMA.P_oeis_a327969_R1_H1_R1_H1.key (u + 1) 0 u k (by omega) h'
  simpa using this
