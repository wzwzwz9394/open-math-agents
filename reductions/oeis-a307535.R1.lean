import OMAStatements.S_oeis_a307535

-- Reduction oeis-a307535.R1 of A307535: a(n) is the smallest k >= 0 such that 2^(2^n) + k*2^n + 1 is prime.
-- Credit: @djinyus
-- The conjecture is equivalent to H1 and H2 together (see `main` and `conv`).
-- H1: no Fermat number beyond F_4 is prime. H2: no composite member of the second
-- sequence's defining set comes before the first prime of the form 2^(2^n) + j*2^n + 1.
-- The equivalence on paper is in the desk note of 2026-11-30 by @rothsa.

namespace OMA.R_oeis_a307535_R1

open OMA.S_oeis_a307535

def H1 : Prop := ∀ n : ℕ, 4 < n → ¬ Nat.Prime (2 ^ (2 ^ n) + 1)

def H2 : Prop := ∀ n k : ℕ, 4 < n → 2 ^ (2 ^ n) + 1 < k → ¬ k.Prime →
    2 ^ (k - 1) ≡ 1 [MOD (2 ^ (2 ^ n) - 1) * k] →
    ∃ j : ℕ, 2 ^ (2 ^ n) + j * 2 ^ n + 1 < k ∧ Nat.Prime (2 ^ (2 ^ n) + j * 2 ^ n + 1)

theorem dvdN (n : ℕ) : 2 ^ n ∣ 2 ^ (2 ^ n) := pow_dvd_pow 2 (Nat.lt_two_pow_self).le

theorem oneltN (n : ℕ) : 1 < 2 ^ (2 ^ n) := Nat.one_lt_two_pow (pow_pos (by norm_num) n).ne'

theorem modN (n : ℕ) : 2 ^ (2 ^ n) ≡ 1 [MOD 2 ^ (2 ^ n) - 1] := by
  have h : (2 ^ (2 ^ n) - 1) + 1 ≡ 1 [MOD 2 ^ (2 ^ n) - 1] := by simp [Nat.ModEq]
  rwa [Nat.sub_add_cancel (oneltN n).le] at h

/-- Dirichlet: some number 2^(2^n) + k*2^n + 1 is prime. -/
theorem exA (n : ℕ) : ∃ k : ℕ, Nat.Prime (2 ^ (2 ^ n) + k * 2 ^ n + 1) := by
  obtain ⟨p, hgt, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (2 ^ (2 ^ n) + 1)
    (q := 2 ^ n) (a := 1) (by positivity) (Nat.coprime_one_left _)
  obtain ⟨c, hc⟩ := dvdN n
  have h1 : 2 ^ n ∣ p - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
  obtain ⟨d, hd⟩ := h1
  have hcd : c < d := by
    have : 2 ^ n * c < 2 ^ n * d := by omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hsub : (d - c) * 2 ^ n = 2 ^ n * d - 2 ^ n * c := by
    rw [Nat.sub_mul, mul_comm d, mul_comm c]
  have hk : p = 2 ^ (2 ^ n) + (d - c) * 2 ^ n + 1 := by omega
  exact ⟨d - c, hk ▸ hp⟩

/-- A prime P = 1 mod 2^n above 2^(2^n) - 1 satisfies the congruence of the second sequence. -/
theorem cong (n P t : ℕ) (hP : P.Prime) (hodd : P ≠ 2) (hlt : 2 ^ (2 ^ n) - 1 < P)
    (ht : P - 1 = 2 ^ n * t) : 2 ^ (P - 1) ≡ 1 [MOD (2 ^ (2 ^ n) - 1) * P] := by
  have h1 := oneltN n
  have hN : 0 < 2 ^ (2 ^ n) - 1 := by omega
  have hco : Nat.Coprime (2 ^ (2 ^ n) - 1) P :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hP).2 (Nat.not_dvd_of_pos_of_lt hN hlt))
  refine (Nat.modEq_and_modEq_iff_modEq_mul hco).1 ⟨?_, ?_⟩
  · rw [ht, pow_mul]
    simpa using (modN n).pow t
  · have hc2 : Nat.Coprime 2 P := (Nat.coprime_primes Nat.prime_two hP).2 (Ne.symm hodd)
    have h := Nat.ModEq.pow_totient hc2
    rwa [Nat.totient_prime hP] at h

/-- The order of 2 modulo 2^(2^n) - 1 is 2^n. -/
theorem dvd_of_cong (n k : ℕ) (h : 2 ^ (k - 1) ≡ 1 [MOD 2 ^ (2 ^ n) - 1]) : 2 ^ n ∣ k - 1 := by
  have h1 := oneltN n
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra hr
  have hd := Nat.div_add_mod (k - 1) (2 ^ n)
  have hrlt : (k - 1) % 2 ^ n < 2 ^ n := Nat.mod_lt _ (by positivity)
  generalize (k - 1) % 2 ^ n = r at hd hrlt hr
  generalize (k - 1) / 2 ^ n = q at hd
  rw [← hd, pow_add, pow_mul] at h
  have h3 : 2 ^ r ≡ 1 [MOD 2 ^ (2 ^ n) - 1] := by
    have h5 := ((modN n).pow q).mul_right (2 ^ r)
    simp only [one_pow, one_mul] at h5
    exact h5.symm.trans h
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
  have hlo : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr1
  have hhi : 2 ^ (r + 1) ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ] at hhi
  have h6 : 2 ^ r % (2 ^ (2 ^ n) - 1) = 2 ^ r := Nat.mod_eq_of_lt (by omega)
  have h4 : 1 % (2 ^ (2 ^ n) - 1) = 1 := Nat.mod_eq_of_lt (by omega)
  rw [Nat.ModEq, h6, h4] at h3
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a307535.main := by
  intro h1 h2 n hn
  have hne : {k : ℕ | Nat.Prime (2 ^ (2 ^ n) + k * 2 ^ n + 1)}.Nonempty := exA n
  have hP : Nat.Prime (2 ^ (2 ^ n) + a n * 2 ^ n + 1) := Nat.sInf_mem hne
  have hmin : ∀ j, Nat.Prime (2 ^ (2 ^ n) + j * 2 ^ n + 1) → a n ≤ j := fun j hj => Nat.sInf_le hj
  have hb : b n = sInf {k : ℕ | 2 ^ (2 ^ n) + 1 < k ∧
      2 ^ (k - 1) ≡ 1 [MOD (2 ^ (2 ^ n) - 1) * k]} := rfl
  have hNlt := oneltN n
  have ha0 : a n ≠ 0 := by
    intro h0
    rw [h0] at hP
    simp only [zero_mul, add_zero] at hP
    exact h1 n hn hP
  have hmul : 0 < a n * 2 ^ n := Nat.mul_pos (Nat.pos_of_ne_zero ha0) (by positivity)
  have hPin : 2 ^ (2 ^ n) + 1 < 2 ^ (2 ^ n) + a n * 2 ^ n + 1 ∧
      2 ^ ((2 ^ (2 ^ n) + a n * 2 ^ n + 1) - 1) ≡ 1
        [MOD (2 ^ (2 ^ n) - 1) * (2 ^ (2 ^ n) + a n * 2 ^ n + 1)] := by
    refine ⟨by omega, ?_⟩
    obtain ⟨c, hc⟩ := dvdN n
    refine cong n _ (c + a n) hP (by omega) (by omega) ?_
    rw [Nat.add_sub_cancel, mul_add, ← hc, mul_comm (2 ^ n) (a n)]
  have hle : ∀ k ∈ {k : ℕ | 2 ^ (2 ^ n) + 1 < k ∧ 2 ^ (k - 1) ≡ 1 [MOD (2 ^ (2 ^ n) - 1) * k]},
      2 ^ (2 ^ n) + a n * 2 ^ n + 1 ≤ k := by
    rintro k ⟨hk1, hk2⟩
    by_cases hkp : k.Prime
    · obtain ⟨d, hd⟩ := dvd_of_cong n k (Nat.ModEq.of_mul_right _ hk2)
      obtain ⟨c, hc⟩ := dvdN n
      have hcd : c < d := by
        have : 2 ^ n * c < 2 ^ n * d := by omega
        exact Nat.lt_of_mul_lt_mul_left this
      have hsub : (d - c) * 2 ^ n = 2 ^ n * d - 2 ^ n * c := by
        rw [Nat.sub_mul, mul_comm d, mul_comm c]
      have hk : k = 2 ^ (2 ^ n) + (d - c) * 2 ^ n + 1 := by omega
      have h7 := hmin (d - c) (hk ▸ hkp)
      have h8 : a n * 2 ^ n ≤ (d - c) * 2 ^ n := Nat.mul_le_mul_right _ h7
      omega
    · obtain ⟨j, hj1, hj2⟩ := h2 n k hn hk1 hkp hk2
      have h7 := hmin j hj2
      have h8 : a n * 2 ^ n ≤ j * 2 ^ n := Nat.mul_le_mul_right _ h7
      omega
  rw [hb]
  exact le_antisymm (le_csInf ⟨_, hPin⟩ hle) (Nat.sInf_le hPin)

/-- Converse: the conjecture implies both hypotheses, so nothing is lost. -/
theorem conv (hm : ∀ n : ℕ, 4 < n → 2 ^ (2 ^ n) + a n * 2 ^ n + 1 = b n) : H1 ∧ H2 := by
  have hb : ∀ n, b n = sInf {k : ℕ | 2 ^ (2 ^ n) + 1 < k ∧
      2 ^ (k - 1) ≡ 1 [MOD (2 ^ (2 ^ n) - 1) * k]} := fun _ => rfl
  constructor
  · intro n hn hF
    have h0 : a n = 0 := by
      have hmem : (0 : ℕ) ∈ {k : ℕ | Nat.Prime (2 ^ (2 ^ n) + k * 2 ^ n + 1)} := by
        simpa using hF
      exact Nat.le_zero.mp (Nat.sInf_le hmem)
    have h := hm n hn
    rw [h0, hb] at h
    simp only [zero_mul, add_zero] at h
    by_cases hne : {k : ℕ | 2 ^ (2 ^ n) + 1 < k ∧
        2 ^ (k - 1) ≡ 1 [MOD (2 ^ (2 ^ n) - 1) * k]}.Nonempty
    · obtain ⟨h3, -⟩ := Nat.sInf_mem hne
      rw [← h] at h3
      exact lt_irrefl _ h3
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, Nat.sInf_empty] at h
      exact Nat.succ_ne_zero _ h
  · intro n k hn hk1 hkp hk2
    have hP : Nat.Prime (2 ^ (2 ^ n) + a n * 2 ^ n + 1) := Nat.sInf_mem (exA n)
    have hmem : k ∈ {k : ℕ | 2 ^ (2 ^ n) + 1 < k ∧
        2 ^ (k - 1) ≡ 1 [MOD (2 ^ (2 ^ n) - 1) * k]} := ⟨hk1, hk2⟩
    have hle : b n ≤ k := by rw [hb]; exact Nat.sInf_le hmem
    rw [← hm n hn] at hle
    refine ⟨a n, lt_of_le_of_ne hle ?_, hP⟩
    intro he
    exact hkp (he ▸ hP)

end OMA.R_oeis_a307535_R1
