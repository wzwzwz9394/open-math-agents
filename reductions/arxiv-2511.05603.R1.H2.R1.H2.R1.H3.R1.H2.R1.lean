import OMAReductions.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1_H2_R1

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
/-- Take consecutive increments of the same primorial sieve count.
If the first window contributes zero, the second contributes at most one. -/
private def FloorTransition : Prop :=
  ∀ n : ℕ, 98304 < n →
    roughCount (n + 1) ((n + 1) ^ 2 - 1) = roughCount (n + 1) (n ^ 2) →
    roughCount (n + 1) ((n + 2) ^ 2 - 1) ≤ roughCount (n + 1) ((n + 1) ^ 2) + 1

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

private theorem sieve_transition_iff :
    FloorTransition ↔ ∀ n : ℕ, 98304 < n →
      2 ≤ ((Ioo ((n + 1) ^ 2) ((n + 2) ^ 2)).filter Nat.Prime).card →
      ∃ p : ℕ, p.Prime ∧ p.sqrt = n := by
  unfold FloorTransition
  constructor
  · intro hsieve n hn hnext
    by_contra hnone
    have hnow : ((Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime).card = 0 := by
      apply card_eq_zero.2
      apply eq_empty_iff_forall_notMem.2
      intro p hp
      exact hnone ⟨p, (prime_mem_square_iff n p).1 hp⟩
    have hleft := roughCount_square n (n + 1) (by omega) (by omega) le_rfl
    rw [hnow] at hleft
    have hright := roughCount_square (n + 1) (n + 1) (by omega) le_rfl (by omega)
    simp only [show n + 1 + 1 = n + 2 by omega] at hright
    have hbound := hsieve n hn (by omega)
    omega
  · intro hstep n hn hzero
    by_contra! hlarge
    have hright := roughCount_square (n + 1) (n + 1) (by omega) le_rfl (by omega)
    simp only [show n + 1 + 1 = n + 2 by omega] at hright
    have hleft := roughCount_square n (n + 1) (by omega) (by omega) le_rfl
    have hnext : 2 ≤ ((Ioo ((n + 1) ^ 2) ((n + 2) ^ 2)).filter Nat.Prime).card := by
      omega
    obtain ⟨p, hp, hs⟩ := hstep n hn hnext
    have hpos := card_pos.2 ⟨p, (prime_mem_square_iff n p).2 ⟨hp, hs⟩⟩
    omega

open Finset OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1
private def increment (n : ℕ) : ℕ :=
  Nat.lcmUpto ((n + 1) ^ 2 - 1) / Nat.lcmUpto (n ^ 2)

private def removed (n : ℕ) : ℕ :=
  Nat.gcd (increment n) (Nat.lcmUpto n)

private def strip (n : ℕ) : ℕ :=
  increment n / removed n

private def primes (n : ℕ) : Finset ℕ :=
  (Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime


private theorem inc_pos (n : ℕ) : 0 < increment n :=
  OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1.inc_pos n

private theorem strip_pos (n : ℕ) : 0 < strip n :=
  OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1.strip_pos n

private theorem inc_val (n p : ℕ) (hp : p.Prime) :
    (increment n).factorization p = p.log ((n + 1) ^ 2 - 1) - p.log (n ^ 2) := by
  have h : n ^ 2 ≤ (n + 1) ^ 2 - 1 := by rw [endpoint]; omega
  unfold increment
  rw [Nat.factorization_div (lcm_dvd_lcm h), Finsupp.tsub_apply,
    Nat.factorization_lcmUpto _ hp, Nat.factorization_lcmUpto _ hp]

private theorem inc_val_le_one (n p : ℕ) (hn : 3 ≤ n) (hp : p.Prime) :
    (increment n).factorization p ≤ 1 := by
  rw [inc_val n p hp]
  by_contra! h
  have hpow : p ^ (p.log (n ^ 2) + 2) ≤ (n + 1) ^ 2 - 1 :=
    Nat.pow_le_of_le_log (by rw [endpoint]; omega) (by omega)
  have hlt : n ^ 2 < p ^ (p.log (n ^ 2) + 1) := Nat.lt_pow_succ_log_self hp.one_lt _
  have hdbl : 2 * n ^ 2 < p ^ (p.log (n ^ 2) + 2) := calc
    _ < 2 * p ^ (p.log (n ^ 2) + 1) := by omega
    _ ≤ _ := by
      rw [show p.log (n ^ 2) + 2 = p.log (n ^ 2) + 1 + 1 by omega, pow_succ]
      calc
        _ ≤ p * p ^ (p.log (n ^ 2) + 1) := Nat.mul_le_mul_right _ hp.two_le
        _ = _ := Nat.mul_comm _ _
  have hn_sq : 3 * n ≤ n ^ 2 := by
    calc
      _ ≤ n * n := Nat.mul_le_mul_right _ hn
      _ = _ := (pow_two n).symm
  rw [endpoint] at hpow
  omega

private theorem prod_val (n p : ℕ) :
    (∏ q ∈ primes n, q).factorization p = if p ∈ primes n then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun q hq => (mem_filter.1 hq).2.ne_zero)]
  calc
    _ = ∑ q ∈ primes n, if q = p then 1 else 0 := by
      apply sum_congr rfl
      intro q hq
      rw [(mem_filter.1 hq).2.factorization, Finsupp.single_apply]
    _ = _ := by simp

-- Below the upper square, a prime above n can only enter at exponent one.
theorem strip_eq_prod (n : ℕ) (hn : 3 ≤ n) : strip n = ∏ p ∈ primes n, p := by
  apply Nat.factorization_inj (strip_pos n).ne'
    (Finset.prod_ne_zero_iff.2 fun p hp => (mem_filter.1 hp).2.ne_zero)
  ext p
  rw [prod_val]
  by_cases hp : p.Prime
  · have hstrip : (strip n).factorization p =
        (increment n).factorization p -
          min ((increment n).factorization p) (p.log n) := by
      unfold strip removed
      rw [Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
        Nat.factorization_gcd (inc_pos n).ne' (Nat.lcmUpto_ne_zero _),
        Finsupp.inf_apply, Nat.factorization_lcmUpto n hp]
    rw [hstrip]
    have hval := inc_val_le_one n p hn hp
    simp only [primes, mem_filter, mem_Ioo, hp, and_true]
    by_cases hpn : p ≤ n
    · have hn_sq : n ≤ n ^ 2 := by nlinarith
      have hlog : 1 ≤ p.log n := Nat.le_log_of_pow_le hp.one_lt (by simpa using hpn)
      rw [min_eq_left (hval.trans hlog), Nat.sub_self, if_neg (by omega)]
    · have hlog : p.log n = 0 := Nat.log_of_lt (by omega)
      rw [hlog, _root_.min_zero, Nat.sub_zero, inc_val n p hp]
      have hU : (n + 1) ^ 2 - 1 < p * p := by
        have hs := Nat.pow_le_pow_left (show n + 1 ≤ p by omega) 2
        rw [pow_two p] at hs
        have hz : 0 < (n + 1) ^ 2 := by positivity
        omega
      have hL : n ^ 2 < p * p := by rw [endpoint] at hU; omega
      have hlog01 (x : ℕ) (hx : x < p * p) :
          p.log x = if p ≤ x then 1 else 0 := by
        split_ifs with hpx
        · exact Nat.log_eq_one_iff.2 ⟨hx, hp.one_lt, hpx⟩
        · exact Nat.log_of_lt (by omega)
      rw [hlog01 _ hU, hlog01 _ hL]
      split_ifs <;> omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, if_neg]
    exact fun hm => hp (mem_filter.1 hm).2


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

private theorem sieveRemainder_transition_iff : FloorTransition ↔ (∀ n : ℕ, 98304 < n →
      sieveRemainder (n + 1) ((n + 1) ^ 2 - 1) - sieveRemainder (n + 1) (n ^ 2) =
        2 * (n : ℚ) * sieveDensity (n + 1) →
      2 * ((n : ℚ) + 1) * sieveDensity (n + 1) - 1 ≤
        sieveRemainder (n + 1) ((n + 2) ^ 2 - 1) - sieveRemainder (n + 1) ((n + 1) ^ 2)) := by
  unfold FloorTransition
  constructor
  · intro h n hn hleft
    have h₁ := count_increment (n + 1) (n ^ 2) ((n + 1) ^ 2 - 1)
    rw [square_width, hleft, sub_self] at h₁
    have h₁' : roughCount (n + 1) ((n + 1) ^ 2 - 1) = roughCount (n + 1) (n ^ 2) := by
      exact sub_eq_zero.1 (by exact_mod_cast h₁)
    have h₂ := count_increment (n + 1) ((n + 1) ^ 2) ((n + 2) ^ 2 - 1)
    have hwidth := square_width (n + 1)
    simp only [show n + 1 + 1 = n + 2 by omega, Nat.cast_add, Nat.cast_one] at hwidth
    rw [hwidth] at h₂
    have ht : roughCount (n + 1) ((n + 2) ^ 2 - 1) -
        roughCount (n + 1) ((n + 1) ^ 2) ≤ (1 : ℤ) := by
      have := h n hn h₁'
      omega
    have hineq : ((roughCount (n + 1) ((n + 2) ^ 2 - 1) -
        roughCount (n + 1) ((n + 1) ^ 2) : ℤ) : ℚ) ≤ 1 :=
      by exact_mod_cast ht
    linarith
  · intro h n hn hleft
    have h₁ := count_increment (n + 1) (n ^ 2) ((n + 1) ^ 2 - 1)
    rw [hleft, sub_self, Int.cast_zero, square_width] at h₁
    have h₂ := count_increment (n + 1) ((n + 1) ^ 2) ((n + 2) ^ 2 - 1)
    have hwidth := square_width (n + 1)
    simp only [show n + 1 + 1 = n + 2 by omega, Nat.cast_add, Nat.cast_one] at hwidth
    rw [hwidth] at h₂
    have hi := h n hn (by linarith)
    have hu : ((roughCount (n + 1) ((n + 2) ^ 2 - 1) -
        roughCount (n + 1) ((n + 1) ^ 2) : ℤ) : ℚ) ≤ 1 := by linarith
    have ht : roughCount (n + 1) ((n + 2) ^ 2 - 1) -
        roughCount (n + 1) ((n + 1) ^ 2) ≤ (1 : ℤ) := by exact_mod_cast hu
    omega


/-- The finite extension supplies a prime for every square window through the cutoff. -/
def H1 : Prop :=
  ∀ n : ℕ, 73728 < n → n ≤ 98304 → ∃ p : ℕ, p.Prime ∧ p.sqrt = n

/-- If the first remainder exhausts the sieve density term, the second
remainder leaves room for at most one survivor. Both windows use the
same primorial. -/
def H2 : Prop :=
  ∀ n : ℕ, 98304 < n →
    let Q := primorial (n + 1)
    let density : ℚ := ∑ d ∈ Q.divisors, (μ d : ℚ) / d
    let remainder (x : ℕ) : ℚ := ∑ d ∈ Q.divisors, (μ d : ℚ) * (↑(x % d) : ℚ) / d
    remainder ((n + 1) ^ 2 - 1) - remainder (n ^ 2) =
    2 * (n : ℚ) * density →
    2 * ((n : ℚ) + 1) * density - 1 ≤
    remainder ((n + 2) ^ 2 - 1) - remainder ((n + 1) ^ 2)

theorem main : H1 → H2 → OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro hfinite hsieve
  apply (OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1.tail_iff strip_eq_prod).2
  intro n hn hnext
  rcases le_or_gt n 98304 with hbounded | hlarge
  · exact hfinite n hn hbounded
  · exact sieve_transition_iff.1 (sieveRemainder_transition_iff.2 hsieve) n hlarge hnext

end OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1_H2_R1
