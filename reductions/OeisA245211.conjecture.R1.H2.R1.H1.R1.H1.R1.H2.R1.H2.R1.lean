import OMAReductions.R_OeisA245211_conjecture_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! Step OeisA245211.conjecture.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2 (`n = m p q`, `m` squarefree with `ω(m) ≥ 97`, so
`K = 4 · 2^ω + 1` and `F(m) = ∏ (2r + 1)`). Removes the least-prime family: with `ℓ` the least prime of `m` and
`D = K m - 4 F(m)`, `3 K m < ℓ D` leaves no solution (same argument as in the `H3` branch: `P = 2p+1 < ℓ`, `q = P`,
`2q+1 = ρ` a prime of `m` with `ρ D = 3 K m`; `F(m) > 2^ω m` gives `D < m`). In particular it removes every `m` whose primes
all exceed `4K` with `4 (K+2) F(m) + m ≤ (K² + K) m` (then `D ≥ m (K+1)/(K+2)` and `ℓ D > 4 K m (K+1)/(K+2) ≥ 3 K m`),
whatever `gcd(m, F m)` is. The rest is split by `ℓ D ≤ 2 K m` (H1) and `2 K m < ℓ D ≤ 3 K m` (H2, where `q = 2p + 1` and `2q + 1`
is a prime of `m`).
-/

open Finset

namespace OMA.R_OeisA245211_conjecture_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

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

/-- For squarefree `m` with at least one prime, `2^ω m < ∏ (2r + 1)`. -/
theorem F_gt_sq (m : ℕ) (hsq : Squarefree m) (hne : m.primeFactors.Nonempty) :
    2 ^ m.primeFactors.card * m < ∏ r ∈ m.primeFactors, (2 * r + 1) := by
  have hm : ∏ r ∈ m.primeFactors, r = m := Nat.prod_primeFactors_of_squarefree hsq
  calc 2 ^ m.primeFactors.card * m = ∏ r ∈ m.primeFactors, (2 * r) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, hm]
    _ < ∏ r ∈ m.primeFactors, (2 * r + 1) :=
        Finset.prod_lt_prod_of_nonempty (fun r hr => by
          have := Nat.pos_of_mem_primeFactors hr; omega) (fun r _ => by omega) hne

/-- Step OeisA245211.conjecture.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2 outside the least-prime family, with `ℓ D ≤ 2 K m`
(`ℓ` the least prime of `m`, `D = K m - 4 F m`). -/
def H1 : Prop := ∀ m p q : ℕ, let K := 4 * 2 ^ m.primeFactors.card + 1
  let F : ℕ → ℕ := fun s => ∏ r ∈ s.primeFactors, (2 * r + 1)
  4 * F m < K * m →
  (∀ a b w h ρ : ℕ, a.Coprime b → m = a * b → 0 < w → w * F a = a * h + ρ →
    a * (K * m - 4 * F m) ^ 2 < 16 * w * K ^ 3 * Nat.gcd m (F m) * m ^ 2 + 8 * F b * ρ * K * m * (K * m - 4 * F m)) →
  97 ≤ m.primeFactors.card → Squarefree m → 3 ≤ m.primeFactors.card →
  (∀ r ∈ m.primeFactors, 2 * 2 ^ m.primeFactors.card < r) →
  p.Prime → q.Prime → m.Coprime p → m.Coprime q → p ≠ q →
  2 * 2 ^ m.primeFactors.card < p → 2 * 2 ^ m.primeFactors.card < q →
  (Even m.primeFactors.card → p % 3 = 2 ∧ q % 3 = 2 ∧ ∀ r ∈ m.primeFactors, r % 3 = 2) →
  ¬ m.Coprime (F m) →
  Odd m.primeFactors.card → (∀ s k : ℕ, s.Prime → 0 < k → m.primeFactors.card + 2 ≠ s ^ k) →
  63 ≤ m.primeFactors.card →
  ¬ ((∀ r ∈ m.primeFactors, 4 * K < r) ∧
    4 * (K + 2) * (F m) + m ≤ (K * K + K) * m ∧
    2 * K * (K + 1) * Nat.gcd m (F m) < m) →
  m.minFac * (K * m - 4 * F m) ≤ 2 * K * m →
  (F m) * (2 * p + 1) * (2 * q + 1) ≠
    K * m * p * q

/-- Step OeisA245211.conjecture.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2 outside the least-prime family, with
`2 K m < ℓ D ≤ 3 K m` (`ℓ` the least prime of `m`, `D = K m - 4 F m`). -/
def H2 : Prop := ∀ m p q : ℕ, let K := 4 * 2 ^ m.primeFactors.card + 1
  let F : ℕ → ℕ := fun s => ∏ r ∈ s.primeFactors, (2 * r + 1)
  4 * F m < K * m →
  (∀ a b w h ρ : ℕ, a.Coprime b → m = a * b → 0 < w → w * F a = a * h + ρ →
    a * (K * m - 4 * F m) ^ 2 < 16 * w * K ^ 3 * Nat.gcd m (F m) * m ^ 2 + 8 * F b * ρ * K * m * (K * m - 4 * F m)) →
  97 ≤ m.primeFactors.card → Squarefree m → 3 ≤ m.primeFactors.card →
  (∀ r ∈ m.primeFactors, 2 * 2 ^ m.primeFactors.card < r) →
  p.Prime → q.Prime → m.Coprime p → m.Coprime q → p ≠ q →
  2 * 2 ^ m.primeFactors.card < p → 2 * 2 ^ m.primeFactors.card < q →
  (Even m.primeFactors.card → p % 3 = 2 ∧ q % 3 = 2 ∧ ∀ r ∈ m.primeFactors, r % 3 = 2) →
  ¬ m.Coprime (F m) →
  Odd m.primeFactors.card → (∀ s k : ℕ, s.Prime → 0 < k → m.primeFactors.card + 2 ≠ s ^ k) →
  63 ≤ m.primeFactors.card →
  ¬ ((∀ r ∈ m.primeFactors, 4 * K < r) ∧
    4 * (K + 2) * (F m) + m ≤ (K * K + K) * m ∧
    2 * K * (K + 1) * Nat.gcd m (F m) < m) →
  2 * K * m < m.minFac * (K * m - 4 * F m) → m.minFac * (K * m - 4 * F m) ≤ 3 * K * m →
  (F m) * (2 * p + 1) * (2 * q + 1) ≠
    K * m * p * q

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m p q K F h4 h8 h97 hsq h3 hrm hp hq hmp hmq hpq hτp hτq hev hgcd hodd hsk h63 hnot
  by_cases hA : m.minFac * (K * m - 4 * F m) ≤ 2 * K * m
  · exact h1 m p q h4 h8 h97 hsq h3 hrm hp hq hmp hmq hpq hτp hτq hev hgcd hodd hsk h63 hnot hA
  push Not at hA
  by_cases hB : m.minFac * (K * m - 4 * F m) ≤ 3 * K * m
  · exact h2 m p q h4 h8 h97 hsq h3 hrm hp hq hmp hmq hpq hτp hτq hev hgcd hodd hsk h63 hnot hA hB
  push Not at hB
  intro hsol
  have hne : m.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  have hℓ : ∀ ρ : ℕ, ρ.Prime → ρ ∣ m → m.minFac ≤ ρ := fun ρ hρ hρm => Nat.minFac_le_of_dvd hρ.two_le hρm
  have hlow : 2 ^ m.primeFactors.card * m < F m := F_gt_sq m hsq hne
  rcases lt_or_gt_of_ne hpq with h | h
  · exact step_gen m (F m) K (2 ^ m.primeFactors.card) p q m.minFac rfl hp hq h hτp hℓ hlow h4 hB hsol
  · refine step_gen m (F m) K (2 ^ m.primeFactors.card) q p m.minFac rfl hq hp h hτq hℓ hlow h4 hB ?_
    calc F m * (2 * q + 1) * (2 * p + 1) = F m * (2 * p + 1) * (2 * q + 1) := by ring
      _ = K * m * p * q := hsol
      _ = K * m * q * p := by ring

end OMA.R_OeisA245211_conjecture_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
