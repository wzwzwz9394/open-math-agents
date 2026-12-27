import OMAReductions.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
private def roughCount (z x : ℕ) : ℤ :=
  ∑ d ∈ (primorial z).divisors, μ d * (↑(x / d) : ℤ)

private theorem sum_mu_divisors (g : ℕ) :
    ∑ d ∈ g.divisors, μ d = if g = 1 then 1 else 0 := by
  rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]

private theorem roughCount_eq (z x : ℕ) :
    roughCount z x = (↑(((Ioc 0 x).filter fun k => (primorial z).Coprime k).card) : ℤ) := by
  let Q := primorial z
  have hQ : Q ≠ 0 := primorial_ne_zero z
  change (∑ d ∈ Q.divisors, μ d * (↑(x / d) : ℤ)) =
    (↑(((Ioc 0 x).filter fun k => Q.Coprime k).card) : ℤ)
  calc
    _ = ∑ d ∈ Q.divisors, ∑ k ∈ Ioc 0 x, if d ∣ k then μ d else 0 := by
      apply sum_congr rfl
      intro d hd
      rw [← Nat.Ioc_filter_dvd_card_eq_div x d, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ k ∈ Ioc 0 x, ∑ d ∈ Q.divisors, if d ∣ k then μ d else 0 := sum_comm
    _ = ∑ k ∈ Ioc 0 x, if Q.Coprime k then (1 : ℤ) else 0 := by
      apply sum_congr rfl
      intro k hk
      have hfilter :
          ((Q.divisors).filter (fun d => d ∣ Nat.gcd Q k)) =
            (Q.divisors).filter (fun d => d ∣ k) := by
        ext d
        simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        tauto
      rw [← sum_filter, ← hfilter, Nat.divisors_filter_dvd_of_dvd hQ (Nat.gcd_dvd_left Q k)]
      exact sum_mu_divisors _
    _ = _ := by rw [← sum_filter]; simp

private theorem square_sieve_iff (n z k : ℕ) (hn : 2 ≤ n)
    (hz : n ≤ z) (hz' : z ≤ n + 1) (hk : k ∈ Ioo (n ^ 2) ((n + 1) ^ 2)) :
    (primorial z).Coprime k ↔ k.Prime := by
  obtain ⟨hl, hu⟩ := mem_Ioo.1 hk
  have hsqrt : k.sqrt = n := (Nat.eq_sqrt'.2 ⟨hl.le, hu⟩).symm
  have hzlt : z < k := by
    have hn2 : n + 1 ≤ n ^ 2 := by nlinarith
    omega
  constructor
  · intro h
    by_contra hnot
    have hmf : k.minFac.Prime := Nat.minFac_prime (by omega)
    have hmle : k.minFac ≤ k.sqrt :=
      Nat.le_sqrt'.2 (Nat.minFac_sq_le_self (by omega) hnot)
    rw [hsqrt] at hmle
    have hdiv := Nat.dvd_gcd (hmf.dvd_primorial_iff.2 (hmle.trans hz)) (Nat.minFac_dvd k)
    exact hmf.not_dvd_one (h ▸ hdiv)
  · intro hp
    exact (hp.coprime_iff_not_dvd.2 fun hd => (not_le_of_gt hzlt) (hp.dvd_primorial_iff.1 hd)).symm

private theorem roughCount_square (n z : ℕ) (hn : 2 ≤ n)
    (hz : n ≤ z) (hz' : z ≤ n + 1) :
    roughCount z ((n + 1) ^ 2 - 1) - roughCount z (n ^ 2) =
      (↑(((Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime).card) : ℤ) := by
  rw [roughCount_eq, roughCount_eq]
  let P : ℕ → Prop := fun k => (primorial z).Coprime k
  change (↑(((Ioc 0 ((n + 1) ^ 2 - 1)).filter P).card) : ℤ)
    - ↑(((Ioc 0 (n ^ 2)).filter P).card) = _
  have hbound : n ^ 2 ≤ (n + 1) ^ 2 - 1 := by
    have he : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    omega
  have hsub : (Ioc 0 (n ^ 2)).filter P ⊆ (Ioc 0 ((n + 1) ^ 2 - 1)).filter P := by
    intro k hk
    simp only [mem_filter, mem_Ioc] at hk ⊢
    exact ⟨⟨hk.1.1, hk.1.2.trans hbound⟩, hk.2⟩
  rw [← Int.ofNat_sub (card_le_card hsub), ← card_sdiff_of_subset hsub]
  congr 2
  ext k
  simp only [mem_sdiff, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨⟨⟨hk, hu⟩, hp⟩, hl⟩
    have hr : k ∈ Ioo (n ^ 2) ((n + 1) ^ 2) := mem_Ioo.2
      ⟨by omega, by omega⟩
    exact ⟨hr, (square_sieve_iff n z k hn hz hz' hr).1 hp⟩
  · rintro ⟨hr, hp⟩
    obtain ⟨hl, hu⟩ := mem_Ioo.1 hr
    exact ⟨⟨⟨by omega, by omega⟩, (square_sieve_iff n z k hn hz hz' hr).2 hp⟩, by omega⟩
private theorem prime_mem_square_iff (n p : ℕ) :
    p ∈ (Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime ↔
      p.Prime ∧ p.sqrt = n := by
  rw [mem_filter, mem_Ioo]
  constructor
  · rintro ⟨⟨hl, hu⟩, hp⟩
    exact ⟨hp, (Nat.eq_sqrt'.2 ⟨hl.le, hu⟩).symm⟩
  · rintro ⟨hp, hs⟩
    obtain ⟨hl, hu⟩ := Nat.eq_sqrt'.1 hs.symm
    have hne : n ^ 2 ≠ p := by
      intro he
      exact Nat.Prime.not_prime_pow le_rfl (he.symm ▸ hp)
    exact ⟨⟨lt_of_le_of_ne hl hne, hu⟩, hp⟩

private def sieveDensity (z : ℕ) : ℚ :=
  ∑ d ∈ (primorial z).divisors, (μ d : ℚ) / d

private def sieveRemainder (z x : ℕ) : ℚ :=
  ∑ d ∈ (primorial z).divisors, (μ d : ℚ) * (↑(x % d) : ℚ) / d

private theorem roughCount_density (z x : ℕ) :
    (roughCount z x : ℚ) = (x : ℚ) * sieveDensity z - sieveRemainder z x := by
  unfold roughCount sieveDensity sieveRemainder
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  have hdiv : (↑(x % d) : ℚ) + (d : ℚ) * (↑(x / d) : ℚ) = (x : ℚ) := by
    exact_mod_cast Nat.mod_add_div x d
  field_simp
  linear_combination (μ d : ℚ) * hdiv

private theorem count_increment (z a b : ℕ) :
    ((roughCount z b - roughCount z a : ℤ) : ℚ) =
      ((b : ℚ) - a) * sieveDensity z - (sieveRemainder z b - sieveRemainder z a) := by
  push_cast
  rw [roughCount_density, roughCount_density]
  ring

private theorem square_width (n : ℕ) :
    (↑((n + 1) ^ 2 - 1 : ℕ) : ℚ) - (↑(n ^ 2 : ℕ) : ℚ) = 2 * (n : ℚ) := by
  have h : (n + 1) ^ 2 - 1 = n ^ 2 + 2 * n := by
    have h' : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    omega
  rw [h]
  push_cast
  ring

private def primeCount (n : ℕ) : ℕ :=
  ((Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime).card

private theorem primeCount_eq (n z : ℕ) (hn : 2 ≤ n) (hz : n ≤ z)
    (hz' : z ≤ n + 1) :
    (primeCount n : ℚ) = 2 * (n : ℚ) * sieveDensity z -
      (sieveRemainder z ((n + 1) ^ 2 - 1) - sieveRemainder z (n ^ 2)) := by
  have hcount := count_increment z (n ^ 2) ((n + 1) ^ 2 - 1)
  rw [roughCount_square n z hn hz hz', square_width] at hcount
  simpa only [primeCount, Int.cast_natCast] using hcount


/-- One prime in each square window of the finite extension. -/
def H1 : Prop :=
  ∀ n : ℕ, 98304 < n → n ≤ 131072 → ∃ p : ℕ, p.Prime ∧ p.sqrt = n

/-- A gap longer than twice the right endpoint's square root index may
cross at most one square if the right endpoint shares its square window
with a larger prime. -/
def H2 : Prop :=
  ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → p < q → q < r →
    131073 < q.sqrt → r.sqrt = q.sqrt → 2 * q.sqrt < q - p →
    (∀ s : ℕ, p < s → s < q → ¬ s.Prime) →
    q.sqrt ≤ p.sqrt + 1

private theorem long_gap_of_square_span {p q : ℕ} (hq : q.Prime)
    (hspan : p.sqrt + 1 < q.sqrt) : 2 * q.sqrt < q - p := by
  let m := q.sqrt - 1
  have hm : m + 1 = q.sqrt := by omega
  have hpl : p < m ^ 2 := Nat.sqrt_lt'.1 (by omega)
  have hqu : (m + 1) ^ 2 ≤ q := by rw [hm]; exact Nat.sqrt_le' q
  have hqne : (m + 1) ^ 2 ≠ q := fun he =>
    Nat.Prime.not_prime_pow le_rfl (he.symm ▸ hq)
  have hql := lt_of_le_of_ne hqu hqne
  have hexpand : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
  omega

theorem transition_iff_gap :
    (∀ n : ℕ, 131072 < n → 2 ≤ primeCount (n + 1) →
      ∃ p : ℕ, p.Prime ∧ p.sqrt = n) ↔ H2 := by
  constructor
  · intro h p q r hp hq hr hpq hqr hbound hrs _ hgap
    let n := q.sqrt - 1
    have hnext : n + 1 = q.sqrt := by omega
    have htwo : 2 ≤ primeCount (n + 1) := Finset.one_lt_card.2
      ⟨q, (prime_mem_square_iff _ _).2 ⟨hq, hnext.symm⟩,
        r, (prime_mem_square_iff _ _).2 ⟨hr, hrs.trans hnext.symm⟩, hqr.ne⟩
    obtain ⟨s, hs, hsn⟩ := h n (by omega) htwo
    have hsq : s < q := by
      have hsupper := (Nat.eq_sqrt'.1 hsn.symm).2
      have hqlower := Nat.sqrt_le' q
      rw [hnext] at hsupper
      exact hsupper.trans_le hqlower
    have hsp : s ≤ p := by
      by_contra! hps
      exact hgap s hps hsq hs
    have hpqrt := Nat.sqrt_le_sqrt hsp
    omega
  · intro h n hn htwo
    by_contra hnone
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 htwo
    obtain ⟨hal, hau⟩ := mem_Ioo.1 (mem_filter.1 ha).1
    obtain ⟨hbl, hbu⟩ := mem_Ioo.1 (mem_filter.1 hb).1
    have hap := (mem_filter.1 ha).2
    have hbp := (mem_filter.1 hb).2
    have hex : ∃ q : ℕ, n ^ 2 < q ∧ q.Prime :=
      ⟨a, (Nat.pow_le_pow_left (Nat.le_succ n) 2).trans_lt hal, hap⟩
    let q := Nat.find hex
    obtain ⟨hnq, hq⟩ := Nat.find_spec hex
    have hmin (s : ℕ) (hs : n ^ 2 < s) (hsp : s.Prime) : q ≤ s :=
      Nat.find_min' hex ⟨hs, hsp⟩
    have hqa := hmin a ((Nat.pow_le_pow_left (Nat.le_succ n) 2).trans_lt hal) hap
    have hqb := hmin b ((Nat.pow_le_pow_left (Nat.le_succ n) 2).trans_lt hbl) hbp
    have hqlo : (n + 1) ^ 2 ≤ q := by
      by_contra! hqhi
      exact hnone ⟨q, hq, (Nat.eq_sqrt'.2 ⟨hnq.le, hqhi⟩).symm⟩
    have hqs : q.sqrt = n + 1 := (Nat.eq_sqrt'.2 ⟨hqlo, hqa.trans_lt hau⟩).symm
    obtain ⟨r, hr, hqr, hrs⟩ : ∃ r : ℕ, r.Prime ∧ q < r ∧ r.sqrt = q.sqrt := by
      by_cases he : q = a
      · exact ⟨b, hbp, lt_of_le_of_ne hqb (he.trans_ne hab),
          ((prime_mem_square_iff _ _).1 hb).2.trans hqs.symm⟩
      · exact ⟨a, hap, lt_of_le_of_ne hqa he,
          ((prime_mem_square_iff _ _).1 ha).2.trans hqs.symm⟩
    let p := Nat.findGreatest Nat.Prime (n ^ 2)
    have hp : p.Prime := Nat.findGreatest_spec (by nlinarith : 2 ≤ n ^ 2) Nat.prime_two
    have hpn : p < n ^ 2 :=
      lt_of_le_of_ne (Nat.findGreatest_le _) fun he => Nat.Prime.not_prime_pow le_rfl (he ▸ hp)
    have hps : p.sqrt < n := Nat.sqrt_lt'.2 hpn
    have hgap (s : ℕ) (hps' : p < s) (hsq : s < q) (hs : s.Prime) : False := by
      by_cases hsn : s ≤ n ^ 2
      · exact (not_le_of_gt hps') (Nat.le_findGreatest hsn hs)
      · exact (not_le_of_gt hsq) (hmin s (lt_of_not_ge hsn) hs)
    have hlong := long_gap_of_square_span hq (show p.sqrt + 1 < q.sqrt by omega)
    have hbound := h p q r hp hq hr (hpn.trans hnq) hqr (by omega) hrs hlong hgap
    omega

theorem main : H1 → H2 →
    OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro hfinite hgap n hn
  change sieveRemainder (n + 1) ((n + 1) ^ 2 - 1) - sieveRemainder (n + 1) (n ^ 2) =
      2 * (n : ℚ) * sieveDensity (n + 1) →
    2 * ((n : ℚ) + 1) * sieveDensity (n + 1) - 1 ≤
      sieveRemainder (n + 1) ((n + 2) ^ 2 - 1) - sieveRemainder (n + 1) ((n + 1) ^ 2)
  intro hzero
  have hleft := primeCount_eq n (n + 1) (by omega) (by omega) le_rfl
  rw [hzero, sub_self] at hleft
  have hnone : ¬ ∃ p : ℕ, p.Prime ∧ p.sqrt = n := by
    rintro ⟨p, hp, hps⟩
    have hpos : 0 < primeCount n :=
      card_pos.2 ⟨p, (prime_mem_square_iff _ _).2 ⟨hp, hps⟩⟩
    exact (Nat.ne_of_gt hpos) (by exact_mod_cast hleft)
  have hlarge : 131072 < n := by
    by_contra! hb
    exact hnone (hfinite n hn hb)
  have hsmall : primeCount (n + 1) ≤ 1 := by
    by_contra! hb
    exact hnone (transition_iff_gap.2 hgap n hlarge (by omega))
  have hright := primeCount_eq (n + 1) (n + 1) (by omega) le_rfl (by omega)
  simp only [show n + 1 + 1 = n + 2 by omega, Nat.cast_add, Nat.cast_one] at hright
  have hle : (primeCount (n + 1) : ℚ) ≤ 1 := by exact_mod_cast hsmall
  linarith

end OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
