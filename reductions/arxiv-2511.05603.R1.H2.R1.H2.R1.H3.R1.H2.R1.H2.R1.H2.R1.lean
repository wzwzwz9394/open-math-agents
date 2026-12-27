import OMAReductions.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! The finite range uses prime witnesses. The tail uses large prime factors of consecutive binomial coefficients. -/
namespace OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open Nat

/-- The numerator of this binomial coefficient runs over one square window. -/
private def windowBinom (n : ℕ) : ℕ := (n ^ 2 + 2 * n).choose (2 * n)

theorem dvd_add_choose_iff {a k p : ℕ} (hp : p.Prime) (ha : a < p) (hk : k < p) :
    p ∣ (a + k).choose k ↔ p ≤ a + k := by
  have hk' : ¬ p ∣ k ! := fun h => (not_le_of_gt hk) (hp.dvd_factorial.1 h)
  have ha' : ¬ p ∣ a ! := fun h => (not_le_of_gt ha) (hp.dvd_factorial.1 h)
  calc
    p ∣ (a + k).choose k ↔ p ∣ (a + k).choose k * a ! * k ! := by
      rw [hp.dvd_mul, hp.dvd_mul]
      simp [hk', ha']
    _ ↔ p ≤ a + k := by rw [Nat.add_choose_mul_factorial_mul_factorial, hp.dvd_factorial]

theorem dvd_windowBinom_iff {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime)
    (hlarge : n ^ 2 < p) : p ∣ windowBinom n ↔ p < (n + 1) ^ 2 := by
  have hscale : 2 * n ≤ n ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right n hn
  have he : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  rw [windowBinom, dvd_add_choose_iff hp hlarge (hscale.trans_lt hlarge), he]
  omega

private def largeFactors (n : ℕ) : Finset ℕ :=
  (windowBinom n).primeFactors.filter fun p => n ^ 2 < p

private theorem binom_ne_zero (n : ℕ) : windowBinom n ≠ 0 :=
  (Nat.choose_pos (n := n ^ 2 + 2 * n) (k := 2 * n) (by omega)).ne'

theorem largeFactors_eq {n : ℕ} (hn : 2 ≤ n) :
    largeFactors n = (Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime := by
  ext p
  simp only [largeFactors, Finset.mem_filter, Nat.mem_primeFactors_of_ne_zero (binom_ne_zero n),
    Finset.mem_Ioo]
  constructor
  · rintro ⟨⟨hp, hd⟩, hl⟩
    exact ⟨⟨hl, (dvd_windowBinom_iff hn hp hl).1 hd⟩, hp⟩
  · rintro ⟨⟨hl, hu⟩, hp⟩
    exact ⟨⟨hp, (dvd_windowBinom_iff hn hp hl).2 hu⟩, hl⟩

theorem mem_largeFactors {n p : ℕ} (hn : 2 ≤ n) :
    p ∈ largeFactors n ↔ p.Prime ∧ p.sqrt = n := by
  rw [largeFactors_eq hn, Finset.mem_filter, Finset.mem_Ioo]
  constructor
  · rintro ⟨⟨hl, hu⟩, hp⟩
    exact ⟨hp, (Nat.eq_sqrt'.2 ⟨hl.le, hu⟩).symm⟩
  · rintro ⟨hp, hs⟩
    obtain ⟨hl, hu⟩ := Nat.eq_sqrt'.1 hs.symm
    have hlt := lt_of_le_of_ne hl fun he => Nat.Prime.not_prime_pow le_rfl (he.symm ▸ hp)
    exact ⟨⟨hlt, hu⟩, hp⟩

theorem smooth_iff {n : ℕ} :
    windowBinom n ∈ (n ^ 2 + 1).smoothNumbers ↔ ¬ (largeFactors n).Nonempty := by
  rw [Nat.mem_smoothNumbers']
  constructor
  · intro hsmooth he
    obtain ⟨p, hp⟩ := he
    have hd := Finset.mem_filter.1 hp
    have hprime := Nat.mem_primeFactors.1 hd.1
    have hlow : n ^ 2 < p := hd.2
    have := hsmooth p hprime.1 hprime.2.1
    omega
  · intro hempty p hp hd
    by_contra! h
    exact hempty ⟨p, Finset.mem_filter.2
      ⟨Nat.mem_primeFactors.2 ⟨hp, hd, binom_ne_zero n⟩, by omega⟩⟩

def H1 : Prop :=
  ∀ n : ℕ, 131072 < n → n ≤ 163840 → ∃ p : ℕ, p.Prime ∧ p.sqrt = n

def H2 : Prop :=
  ∀ n : ℕ, 163840 < n →
    windowBinom n ∈ (n ^ 2 + 1).smoothNumbers → (largeFactors (n + 1)).card ≤ 1

/-- The large-factor formulation is equivalent to the square-window transition. -/
theorem tail_iff : H2 ↔
    ∀ n : ℕ, 163840 < n →
      2 ≤ ((Finset.Ioo ((n + 1) ^ 2) ((n + 2) ^ 2)).filter Nat.Prime).card →
      ∃ p : ℕ, p.Prime ∧ p.sqrt = n := by
  constructor
  · intro h n hn htwo
    rw [← largeFactors_eq (by omega : 2 ≤ n + 1)] at htwo
    have hne : (largeFactors n).Nonempty := by
      by_contra he
      have hsmall := h n hn (smooth_iff.2 he)
      omega
    obtain ⟨p, hp⟩ := hne
    exact ⟨p, (mem_largeFactors (by omega)).1 hp⟩
  · intro h n hn hsm
    by_contra! hcard
    rw [largeFactors_eq (by omega : 2 ≤ n + 1)] at hcard
    have he : n + 1 + 1 = n + 2 := by omega
    rw [he] at hcard
    obtain ⟨p, hp⟩ := h n hn (by omega)
    exact smooth_iff.1 hsm ⟨p, (mem_largeFactors (by omega)).2 hp⟩

theorem main : H1 → H2 → OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro hfinite htail p q r _ hq hr _ hqr hcut hrs _ hgap
  let n := q.sqrt - 1
  have hnext : n + 1 = q.sqrt := by omega
  have hn : 131072 < n := by omega
  obtain ⟨s, hs, hsn⟩ : ∃ s : ℕ, s.Prime ∧ s.sqrt = n := by
    by_cases hb : n ≤ 163840
    · exact hfinite n hn hb
    · apply tail_iff.1 htail n (by omega)
      rw [← largeFactors_eq (by omega : 2 ≤ n + 1)]
      exact Finset.one_lt_card.2
        ⟨q, (mem_largeFactors (by omega)).2 ⟨hq, hnext.symm⟩,
          r, (mem_largeFactors (by omega)).2 ⟨hr, hrs.trans hnext.symm⟩, hqr.ne⟩
  have hsq : s < q := calc
    s < (n + 1) ^ 2 := (Nat.eq_sqrt'.1 hsn.symm).2
    _ ≤ q := by rw [hnext]; exact Nat.sqrt_le' q
  have hsp : s ≤ p := by
    by_contra! hps
    exact hgap s hps hsq hs
  have hroot := Nat.sqrt_le_sqrt hsp
  omega

end OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
