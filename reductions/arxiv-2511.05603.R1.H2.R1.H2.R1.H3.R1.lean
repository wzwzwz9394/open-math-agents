import OMAReductions.R_arxiv_2511_05603_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Each LCM increment records the new prime powers in one square interval.
The gcd removes the small prime bases. The remaining product detects two primes
by comparison with the upper square. -/

namespace OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1

open Finset

private def increment (n : ℕ) : ℕ :=
  Nat.lcmUpto ((n + 1) ^ 2 - 1) / Nat.lcmUpto (n ^ 2)

private def removed (n : ℕ) : ℕ :=
  Nat.gcd (increment n) (Nat.lcmUpto n)

private def strip (n : ℕ) : ℕ :=
  increment n / removed n

private def primes (n : ℕ) : Finset ℕ :=
  (Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime

theorem endpoint (n : ℕ) : (n + 1) ^ 2 - 1 = n ^ 2 + 2 * n := by
  have h : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  omega

theorem lcm_dvd_lcm {a b : ℕ} (h : a ≤ b) : Nat.lcmUpto a ∣ Nat.lcmUpto b := by
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero _) (Nat.lcmUpto_ne_zero _)]
  intro p hp
  rw [Nat.factorization_lcmUpto _ hp, Nat.factorization_lcmUpto _ hp]
  exact Nat.log_mono_right h

theorem inc_pos (n : ℕ) : 0 < increment n := by
  unfold increment
  apply Nat.div_pos _ (Nat.lcmUpto_pos _)
  apply Nat.le_of_dvd (Nat.lcmUpto_pos _) (lcm_dvd_lcm _)
  rw [endpoint]
  omega

theorem strip_pos (n : ℕ) : 0 < strip n := by
  unfold strip
  apply Nat.div_pos (Nat.le_of_dvd (inc_pos n) (Nat.gcd_dvd_left _ _))
  exact Nat.gcd_pos_of_pos_left _ (inc_pos n)

/-- The finite extension through 73728. -/
def H1 : Prop :=
  ∀ n : ℕ, 65536 < n → n ≤ 73728 → ∃ p : ℕ, p.Prime ∧ p.sqrt = n

/-- If the current LCM increment divides the small LCM, the next stripped
increment stays below its upper square. -/
def H2 : Prop :=
  ∀ n : ℕ, 73728 < n →
    let current := Nat.lcmUpto ((n + 1) ^ 2 - 1) / Nat.lcmUpto (n ^ 2)
    let next := Nat.lcmUpto ((n + 2) ^ 2 - 1) / Nat.lcmUpto ((n + 1) ^ 2)
    current ∣ Nat.lcmUpto n → next / Nat.gcd next (Nat.lcmUpto (n + 1)) < (n + 2) ^ 2

/-- Removing the gcd with the small LCM leaves the interval prime product. -/
def H3 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    let ratio := Nat.lcmUpto ((n + 1) ^ 2 - 1) / Nat.lcmUpto (n ^ 2)
    ratio / Nat.gcd ratio (Nat.lcmUpto n) =
      ∏ p ∈ (Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime, p

theorem strip_eq_one_iff (n : ℕ) : strip n = 1 ↔ increment n ∣ Nat.lcmUpto n := by
  have hmul : strip n * removed n = increment n :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  constructor
  · intro h
    have hEq : removed n = increment n := by simpa [h] using hmul
    rw [← hEq]
    exact Nat.gcd_dvd_right _ _
  · intro h
    have hEq : removed n = increment n := Nat.gcd_eq_left_iff_dvd.2 h
    simp [strip, hEq, Nat.div_self (inc_pos n)]

private theorem nonempty_iff (hprod : H3) (n : ℕ) (hn : 3 ≤ n) :
    (primes n).Nonempty ↔ 1 < strip n := by
  have hproduct : strip n = ∏ p ∈ primes n, p := hprod n hn
  rw [hproduct]
  constructor
  · rintro ⟨p, hp⟩
    have hle : p ≤ ∏ q ∈ primes n, q :=
      Finset.single_le_prod' (fun q hq => (mem_filter.1 hq).2.one_le) hp
    exact (mem_filter.1 hp).2.one_lt.trans_le hle
  · intro h
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.1 he, Finset.prod_empty] at h
    omega

private theorem large_iff (hprod : H3) (n : ℕ) (hn : 3 ≤ n) :
    2 ≤ (primes n).card ↔ (n + 1) ^ 2 ≤ strip n := by
  have hproduct : strip n = ∏ p ∈ primes n, p := hprod n hn
  rw [hproduct]
  constructor
  · intro hc
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 hc
    have hpqle : p * q ≤ ∏ r ∈ primes n, r := by
      calc
        _ = ∏ r ∈ ({p, q} : Finset ℕ), r := by simp [hpq]
        _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le'
          (by simp [Finset.insert_subset_iff, hp, hq])
          (fun r hr _ => (mem_filter.1 hr).2.one_le)
    have hn_sq : n ≤ n ^ 2 := by nlinarith
    have hpn := (mem_Ioo.1 (mem_filter.1 hp).1).1
    have hqn := (mem_Ioo.1 (mem_filter.1 hq).1).1
    rw [pow_two]
    exact (Nat.mul_le_mul (by omega) (by omega)).trans hpqle
  · intro h
    by_contra! hc
    rcases (show (primes n).card = 0 ∨ (primes n).card = 1 by omega) with h0 | h1
    · rw [Finset.card_eq_zero.1 h0, Finset.prod_empty] at h
      have hs : 1 < (n + 1) ^ 2 := by nlinarith
      omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h1
      have hp_mem : p ∈ primes n := by simp [hp]
      have hup := (mem_Ioo.1 (mem_filter.1 hp_mem).1).2
      rw [hp, Finset.prod_singleton] at h
      omega

private theorem from_member {n p : ℕ} (hp : p ∈ primes n) : p.Prime ∧ p.sqrt = n := by
  obtain ⟨hmem, hp⟩ := mem_filter.1 hp
  obtain ⟨hl, hu⟩ := mem_Ioo.1 hmem
  exact ⟨hp, (Nat.eq_sqrt'.2 ⟨hl.le, hu⟩).symm⟩

private theorem to_member {n p : ℕ} (hp : p.Prime) (hs : p.sqrt = n) : p ∈ primes n := by
  obtain ⟨hl, hu⟩ := Nat.eq_sqrt'.1 hs.symm
  have hne : n ^ 2 ≠ p := fun h => Nat.Prime.not_prime_pow le_rfl (h.symm ▸ hp)
  exact mem_filter.2 ⟨mem_Ioo.2 ⟨lt_of_le_of_ne hl hne, hu⟩, hp⟩

/-- The arithmetic condition is equivalent to the transition on the tail. -/
theorem tail_iff (hprod : H3) : H2 ↔
    ∀ n : ℕ, 73728 < n → 2 ≤ (primes (n + 1)).card →
      ∃ p : ℕ, p.Prime ∧ p.sqrt = n := by
  constructor
  · intro hstep n hn hnext
    have hlarge := (large_iff hprod (n + 1) (by omega)).1 hnext
    have hneq : strip n ≠ 1 := by
      intro he
      exact (Nat.not_lt_of_ge hlarge) (hstep n hn ((strip_eq_one_iff n).1 he))
    obtain ⟨p, hp⟩ := (nonempty_iff hprod n (by omega)).2 (by have := strip_pos n; omega)
    exact ⟨p, from_member hp⟩
  · intro hstep
    change ∀ n : ℕ, 73728 < n → increment n ∣ Nat.lcmUpto n →
      strip (n + 1) < (n + 2) ^ 2
    intro n hn hdiv
    by_contra! hlarge
    have hnext := (large_iff hprod (n + 1) (by omega)).2 hlarge
    obtain ⟨p, hp, hs⟩ := hstep n hn hnext
    have hgt := (nonempty_iff hprod n (by omega)).1 ⟨p, to_member hp hs⟩
    rw [(strip_eq_one_iff n).2 hdiv] at hgt
    omega

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1.H3 := by
  intro hfinite hstep hprod n hn hnext
  rcases le_or_gt n 73728 with hbound | hbound
  · exact hfinite n hn hbound
  · exact (tail_iff hprod).1 hstep n hbound hnext

end OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1
