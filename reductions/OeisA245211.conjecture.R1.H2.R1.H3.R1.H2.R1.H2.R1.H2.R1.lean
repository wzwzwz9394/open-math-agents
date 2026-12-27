import OMAReductions.R_OeisA245211_conjecture_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-! Step OeisA245211.conjecture.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2 (`n = m p q`, at least four distinct primes in `m`, every
prime above `4K`, `gcd(m, F m) > 1`, four-wise condition). Removes the least-prime family: with `ℓ` the least prime of `m` and
`D = K m - 4 F(m)` (`K = 4 τ(m) + 1`), `3 K m < ℓ D` leaves no solution. Proof (`p < q`, `P = 2p+1`, `Q = 2q+1`):
`D P Q = K m (P + Q - 1)` gives `D P < 2 K m < ℓ D`, so `P < ℓ` and `P` is coprime to `m`; `P ∣ 2 K m q` then gives
`P ∣ K q`, and `P > K` forces `q = P`; then `D Q = 3 K m`, `Q` is not coprime to `m` (else `D ≥ m`, but `F(m) > τ m`
gives `D < m`), so `Q = ρ` is a prime of `m` (`Q < 2ℓ`), and `ℓ D ≤ ρ D = 3 K m`. Nothing about the size of the
primes is used. The rest is split by `ℓ D ≤ 2 K m` (H1) and `2 K m < ℓ D ≤ 3 K m` (H2, where the argument above gives
`q = 2p + 1` and `2q + 1` a prime of `m`).
-/

open Finset

namespace OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-- General family (any `ω(m)`, no size condition on the primes): with `ℓ` at most every prime of `M` and
`D = K M - 4 F`, `3 K M < ℓ D` leaves no solution. S2-S4 with `ℓ` in place of `4K`: `P < ℓ`, `q = P`,
`2q+1 = ρ` a prime of `M` with `ρ D = 3 K M`, and `ℓ D ≤ ρ D`. -/
theorem step_gen (M F K τ p q ℓ : ℕ) (hK : K = 4 * τ + 1) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hτp : 2 * τ < p) (hℓ : ∀ ρ : ℕ, ρ.Prime → ρ ∣ M → ℓ ≤ ρ)
    (hlow : τ * M < F) (h4 : 4 * F < K * M) (hbig : 3 * K * M < ℓ * (K * M - 4 * F))
    (heq : F * (2 * p + 1) * (2 * q + 1) = K * M * p * q) :
    False := by
  subst hK
  have hKM : 0 < (4 * τ + 1) * M := lt_of_le_of_lt (Nat.zero_le _) h4
  obtain ⟨D, hD⟩ : ∃ D, D + 4 * F = (4 * τ + 1) * M := ⟨_, Nat.sub_add_cancel h4.le⟩
  have hDe : (4 * τ + 1) * M - 4 * F = D := by omega
  rw [hDe] at hbig
  have hDM : D < M := by nlinarith
  have h2D : 2 * ((4 * τ + 1) * M) < ℓ * D := by nlinarith
  have E1 : D * (2 * p + 1) * (2 * q + 1) = (4 * τ + 1) * M * (2 * p + 2 * q + 1) := by
    have hDZ : (D : ℤ) + 4 * F = (4 * τ + 1) * M := by exact_mod_cast hD
    have heqZ : (F : ℤ) * (2 * p + 1) * (2 * q + 1) = (4 * τ + 1) * M * p * q := by exact_mod_cast heq
    have h : ((D * (2 * p + 1) * (2 * q + 1) : ℕ) : ℤ) =
        (((4 * τ + 1) * M * (2 * p + 2 * q + 1) : ℕ) : ℤ) := by
      push_cast
      linear_combination ((2 * (p : ℤ) + 1) * (2 * q + 1)) * hDZ - 4 * heqZ
    exact_mod_cast h
  -- S2: `2p+1 < ℓ`
  have hDP : D * (2 * p + 1) < 2 * ((4 * τ + 1) * M) := by
    have h1 : D * (2 * p + 1) * (2 * q + 1) < 2 * ((4 * τ + 1) * M) * (2 * q + 1) := by
      rw [E1]
      have h' : 2 * p + 2 * q + 1 < 2 * (2 * q + 1) := by omega
      calc (4 * τ + 1) * M * (2 * p + 2 * q + 1) < (4 * τ + 1) * M * (2 * (2 * q + 1)) :=
            mul_lt_mul_of_pos_left h' hKM
        _ = 2 * ((4 * τ + 1) * M) * (2 * q + 1) := by ring
    exact lt_of_mul_lt_mul_right h1 (Nat.zero_le _)
  have hPl : 2 * p + 1 < ℓ := by
    by_contra h
    push Not at h
    have h1 : ℓ * D ≤ (2 * p + 1) * D := Nat.mul_le_mul_right D h
    nlinarith
  have hPM : Nat.Coprime (2 * p + 1) M := Nat.coprime_of_dvd fun k hk hkP hkM => by
    have := hℓ k hk hkM
    have := Nat.le_of_dvd (by omega) hkP
    omega
  -- S3: `q = 2p+1`
  have hdiv : 2 * p + 1 ∣ (2 * M) * ((4 * τ + 1) * q) := by
    have h : (4 * τ + 1) * M * (2 * p + 1) + (2 * M) * ((4 * τ + 1) * q) =
        D * (2 * p + 1) * (2 * q + 1) := by
      rw [E1]; ring
    have h' : 2 * p + 1 ∣ (4 * τ + 1) * M * (2 * p + 1) + (2 * M) * ((4 * τ + 1) * q) := by
      rw [h]; exact ⟨D * (2 * q + 1), by ring⟩
    exact (Nat.dvd_add_right ⟨(4 * τ + 1) * M, by ring⟩).mp h'
  have h2 : Nat.Coprime (2 * p + 1) 2 :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))
  have hPKq : 2 * p + 1 ∣ (4 * τ + 1) * q := (Nat.Coprime.mul_right h2 hPM).dvd_of_dvd_mul_left hdiv
  have hqP : q ∣ 2 * p + 1 := by
    by_contra h
    have hc : Nat.Coprime (2 * p + 1) q :=
      Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr h)
    have := Nat.le_of_dvd (by omega) (hc.dvd_of_dvd_mul_right hPKq)
    omega
  obtain ⟨c, hc⟩ := hqP
  have hc3 : c < 3 := by
    by_contra h
    push Not at h
    have : q * 3 ≤ q * c := Nat.mul_le_mul_left q h
    omega
  have hqeq : q = 2 * p + 1 := by interval_cases c <;> omega
  subst hqeq
  -- S4: `2q+1` is a prime of `M`
  have E2 : D * (2 * (2 * p + 1) + 1) = 3 * (4 * τ + 1) * M := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 * p + 1 by omega)
    calc (2 * p + 1) * (D * (2 * (2 * p + 1) + 1)) = D * (2 * p + 1) * (2 * (2 * p + 1) + 1) := by ring
      _ = (4 * τ + 1) * M * (2 * p + 2 * (2 * p + 1) + 1) := E1
      _ = (2 * p + 1) * (3 * (4 * τ + 1) * M) := by ring
  have hQpos : 0 < 2 * (2 * p + 1) + 1 := by omega
  by_cases hQM : Nat.Coprime (2 * (2 * p + 1) + 1) M
  · exfalso
    have h1 : 2 * (2 * p + 1) + 1 ∣ 3 * (4 * τ + 1) * M := ⟨D, by rw [← E2]; ring⟩
    obtain ⟨c, hc⟩ := hQM.dvd_of_dvd_mul_right h1
    have hD' : D = c * M := by
      apply Nat.eq_of_mul_eq_mul_left hQpos
      rw [mul_comm _ D, E2, hc, mul_assoc]
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0] at hc; omega
    · have : M ≤ c * M := Nat.le_mul_of_pos_left M h0
      omega
  · obtain ⟨ρ, hρ, hρQ, hρM⟩ := Nat.Prime.not_coprime_iff_dvd.mp hQM
    have hρl := hℓ ρ hρ hρM
    obtain ⟨c, hc⟩ := hρQ
    have hc1 : c = 1 := by
      have hc2 : c < 2 := by
        by_contra h
        push Not at h
        have : ρ * 2 ≤ ρ * c := Nat.mul_le_mul_left ρ h
        omega
      interval_cases c <;> omega
    subst hc1
    rw [mul_one] at hc
    have h2' : D * ρ = 3 * (4 * τ + 1) * M := by rw [← hc]; exact E2
    have h3 : ℓ * D ≤ ρ * D := Nat.mul_le_mul_right D hρl
    nlinarith

/-- `F(m) > τ(m) m` for `m > 1` (the divisors `1` and `m`). -/
theorem F_gt (m : ℕ) (hm : 1 < m) :
    m.divisors.card * m < ∑ d ∈ m.divisors, d * d.divisors.card := by
  have hsub : ({1, m} : Finset ℕ) ⊆ m.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
  have h := Finset.sum_le_sum_of_subset (f := fun d => d * d.divisors.card) hsub
  rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ m)] at h
  simp only [Nat.divisors_one, Finset.card_singleton, mul_one] at h
  linarith [mul_comm m m.divisors.card]

/-- Step OeisA245211.conjecture.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2 outside the least-prime family, with `ℓ D ≤ 2 K m`, dropping the two prime-power size premises (statement length)
(`ℓ` the least prime of `m`, `D = K m - 4 F m`). -/
def H1 : Prop := ∀ m p q : ℕ, let K := 4 * m.divisors.card + 1
  let F : ℕ → ℕ := fun s => ∑ d ∈ s.divisors, d * d.divisors.card
  4 * F m < K * m →
  (∀ a b w h ρ : ℕ, a.Coprime b → m = a * b → 0 < w → w * F a = a * h + ρ →
    a * (K * m - 4 * F m) ^ 2 < 16 * w * K ^ 3 * Nat.gcd m (F m) * m ^ 2 + 8 * F b * ρ * K * m * (K * m - 4 * F m)) →
  (∀ r e s : ℕ, r.Prime → 0 < e → ¬ r ∣ s → m = r ^ e * s → ¬ r ∣ F s →
    ¬ (2 * K * s * ((r - 1) ^ 2 * K * s + 4 * F s) + 4 * F (r ^ e) * F s ≤ K * r ^ e * s ∧
      2 * (K * r ^ e * s) + r * (4 * F (r ^ e) * F s) ≤ r * (K * r ^ e * s))) →
  (∃ r ∈ m.primeFactors, r ∣ F (m / r ^ m.factorization r)) → ¬ Squarefree m → 4 ≤ m.primeFactors.card →
  (∀ r ∈ m.primeFactors, 2 * m.divisors.card < r ∧
    (m.factorization r % 4 = 0 ∨ m.factorization r % 4 = 1)) →
  p.Prime → q.Prime → m.Coprime p → m.Coprime q → p ≠ q →
  2 * m.divisors.card < p → 2 * m.divisors.card < q →
  (m.divisors.card % 3 ≠ 2 → p % 3 = 2 ∧ q % 3 = 2 ∧
    ∀ r ∈ m.primeFactors, m.factorization r % 6 ≠ 5 ∧
      (m.factorization r = 1 → r % 3 = 2)) →
  (∀ r ∈ m.primeFactors, 4 * K < r) →
  ¬ (4 * (K + 2) * (F m) + m ≤ (K * K + K) * m ∧
    2 * K * (K + 1) * Nat.gcd m (F m) < m) →
  (∀ s t : ℕ, t.Prime → ¬ t ∣ s → m = s * t → ¬ t ∣ F s →
    t * (K * s) < 8 * t * (F s) +
      (2 * K * s * (K * s +
        4 * F s) + 4 * F s)) →
  (∀ a ∈ m.primeFactors, ∀ b ∈ m.primeFactors, ∀ c ∈ m.primeFactors, ∀ d ∈ m.primeFactors,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    F (a ^ m.factorization a) ∣ K * m ∨ F (b ^ m.factorization b) ∣ K * m ∨
      F (c ^ m.factorization c) ∣ K * m ∨ F (d ^ m.factorization d) ∣ K * m) →
  m.minFac * (K * m - 4 * F m) ≤ 2 * K * m →
  (F m) * (2 * p + 1) * (2 * q + 1) ≠
    K * m * p * q

/-- Step OeisA245211.conjecture.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2 outside the least-prime family, with
`2 K m < ℓ D ≤ 3 K m`, dropping the two prime-power size premises (statement length) (`ℓ` the least prime of `m`, `D = K m - 4 F m`). -/
def H2 : Prop := ∀ m p q : ℕ, let K := 4 * m.divisors.card + 1
  let F : ℕ → ℕ := fun s => ∑ d ∈ s.divisors, d * d.divisors.card
  4 * F m < K * m →
  (∀ a b w h ρ : ℕ, a.Coprime b → m = a * b → 0 < w → w * F a = a * h + ρ →
    a * (K * m - 4 * F m) ^ 2 < 16 * w * K ^ 3 * Nat.gcd m (F m) * m ^ 2 + 8 * F b * ρ * K * m * (K * m - 4 * F m)) →
  (∀ r e s : ℕ, r.Prime → 0 < e → ¬ r ∣ s → m = r ^ e * s → ¬ r ∣ F s →
    ¬ (2 * K * s * ((r - 1) ^ 2 * K * s + 4 * F s) + 4 * F (r ^ e) * F s ≤ K * r ^ e * s ∧
      2 * (K * r ^ e * s) + r * (4 * F (r ^ e) * F s) ≤ r * (K * r ^ e * s))) →
  (∃ r ∈ m.primeFactors, r ∣ F (m / r ^ m.factorization r)) → ¬ Squarefree m → 4 ≤ m.primeFactors.card →
  (∀ r ∈ m.primeFactors, 2 * m.divisors.card < r ∧
    (m.factorization r % 4 = 0 ∨ m.factorization r % 4 = 1)) →
  p.Prime → q.Prime → m.Coprime p → m.Coprime q → p ≠ q →
  2 * m.divisors.card < p → 2 * m.divisors.card < q →
  (m.divisors.card % 3 ≠ 2 → p % 3 = 2 ∧ q % 3 = 2 ∧
    ∀ r ∈ m.primeFactors, m.factorization r % 6 ≠ 5 ∧
      (m.factorization r = 1 → r % 3 = 2)) →
  (∀ r ∈ m.primeFactors, 4 * K < r) →
  ¬ (4 * (K + 2) * (F m) + m ≤ (K * K + K) * m ∧
    2 * K * (K + 1) * Nat.gcd m (F m) < m) →
  (∀ s t : ℕ, t.Prime → ¬ t ∣ s → m = s * t → ¬ t ∣ F s →
    t * (K * s) < 8 * t * (F s) +
      (2 * K * s * (K * s +
        4 * F s) + 4 * F s)) →
  (∀ a ∈ m.primeFactors, ∀ b ∈ m.primeFactors, ∀ c ∈ m.primeFactors, ∀ d ∈ m.primeFactors,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    F (a ^ m.factorization a) ∣ K * m ∨ F (b ^ m.factorization b) ∣ K * m ∨
      F (c ^ m.factorization c) ∣ K * m ∨ F (d ^ m.factorization d) ∣ K * m) →
  2 * K * m < m.minFac * (K * m - 4 * F m) → m.minFac * (K * m - 4 * F m) ≤ 3 * K * m →
  (F m) * (2 * p + 1) * (2 * q + 1) ≠
    K * m * p * q

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m p q K F h4 h8 h7 hgcd hsq hcard hrm hp hq hmp hmq hpq hτp hτq h3 h16 h17 hbig h19 h20 h21
  by_cases hA : m.minFac * (K * m - 4 * F m) ≤ 2 * K * m
  · exact h1 m p q h4 h8 h7 hgcd hsq hcard hrm hp hq hmp hmq hpq hτp hτq h3 hbig h19 h20 h21 hA
  push Not at hA
  by_cases hB : m.minFac * (K * m - 4 * F m) ≤ 3 * K * m
  · exact h2 m p q h4 h8 h7 hgcd hsq hcard hrm hp hq hmp hmq hpq hτp hτq h3 hbig h19 h20 h21 hA hB
  push Not at hB
  intro hsol
  have hm1 : 1 < m := by
    by_contra h
    push Not at h
    interval_cases m <;> simp at hcard
  have hℓ : ∀ ρ : ℕ, ρ.Prime → ρ ∣ m → m.minFac ≤ ρ := fun ρ hρ hρm => Nat.minFac_le_of_dvd hρ.two_le hρm
  have hlow : m.divisors.card * m < F m := F_gt m hm1
  rcases lt_or_gt_of_ne hpq with h | h
  · exact step_gen m (F m) K m.divisors.card p q m.minFac rfl hp hq h hτp hℓ hlow h4 hB hsol
  · refine step_gen m (F m) K m.divisors.card q p m.minFac rfl hq hp h hτq hℓ hlow h4 hB ?_
    calc F m * (2 * q + 1) * (2 * p + 1) = F m * (2 * p + 1) * (2 * q + 1) := by ring
      _ = K * m * p * q := hsol
      _ = K * m * q * p := by ring

end OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
