import OMAReductions.R_Erdos317_erdos_317_variants_claim2_R2
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Bertrand

-- Reduction Erdos317.erdos_317.variants.claim2.R2.H2.R1 of step Erdos317.erdos_317.variants.claim2.R2.H2
-- Credit: @winsid96

/-!
# A multiplicative gap for possible equality in Erdős 317, claim 2

Let L(n) denote lcm(1,…,n). Equality requires (L(n)/p)² ≡ 1 mod p for
every prime in (n/2,n]. Compare two indices n ≤ m passing these finite
tests and write L(m) = R L(n). The primes in (m/2,m] divide R(R²−1).
Their product exceeds 2^(14m/64), while for 128(m−n) ≤ m we have
R ≤ choose(m,n) ≤ 2^((m+448(m−n))/64). Thus R = 1 for m ≥ 2^24.

Partition [2^(k+7),2^(k+8)) into 128 bins. In each nonempty bin of
survivors it suffices to check the largest survivor, since any smaller
one has the same LCM and its signs extend by zero. H1 proves this
uniqueness of the LCM. H2 asks whether the integer subset sums of
L(n)/d at those maxima eventually avoid consecutive pairs. The converse
shows necessity as well. H2 remains open.
-/

namespace OMA.R_Erdos317_erdos_317_variants_claim2_R2_H2_R1

open Finset Nat Filter

section

-- The next four estimates adapt @joaonevess's argument with its explicit threshold.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/Erdos317.erdos_317.variants.claim2.R1.H2.R1.H2.R1.H1.lean#L8-L34 (via LTS Wiki)
theorem small_part (n : ℕ) (n_pos : 0 < n) :
    ∏ p ∈ Finset.range (2 * n / 3 + 1), p ^ (centralBinom n).factorization p ≤
      (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
  have n2_pos : 1 ≤ 2 * n := mul_pos (zero_lt_two' ℕ) n_pos
  let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
  let f x := x ^ n.centralBinom.factorization x
  have : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h; dsimp only [f]
    rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
  rw [← this, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * n))]
  apply mul_le_mul'
  · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
    · exact Nat.pow_factorization_choose_le (mul_pos two_pos n_pos)
    have : (Finset.Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
    rw [Finset.prod_const]
    refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
  · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
    refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp <| not_le.1 h2)
    refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
    exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/Erdos317.erdos_317.variants.claim2.R1.H2.R1.H2.R1.H1.lean#L36-L59 (via LTS Wiki)
theorem cb_bound (m : ℕ) (hm : 2 < m) :
    m.centralBinom ≤ (2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) *
      (2 * m) ^ ((Finset.Ico (m + 1) (2 * m + 1)).filter Nat.Prime).card := by
  have hm0 : 0 < m := by omega
  rw [← Nat.prod_pow_factorization_centralBinom m]
  rw [← Finset.prod_range_mul_prod_Ico _ (show m + 1 ≤ 2 * m + 1 by omega)]
  rw [← Finset.prod_range_mul_prod_Ico _ (show 2 * m / 3 + 1 ≤ m + 1 by omega)]
  have hmid : ∏ p ∈ Finset.Ico (2 * m / 3 + 1) (m + 1), p ^ (centralBinom m).factorization p = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    rw [Finset.mem_Ico] at hp
    rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hm (by omega) (by omega),
      pow_zero]
  rw [hmid, mul_one]
  apply Nat.mul_le_mul (small_part m hm0)
  calc ∏ p ∈ Finset.Ico (m + 1) (2 * m + 1), p ^ (centralBinom m).factorization p
      = ∏ p ∈ (Finset.Ico (m + 1) (2 * m + 1)).filter Nat.Prime,
          p ^ (centralBinom m).factorization p := by
        refine (Finset.prod_filter_of_ne (fun p _ h => ?_)).symm
        by_contra hp
        exact h (by rw [Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero])
    _ ≤ ∏ p ∈ (Finset.Ico (m + 1) (2 * m + 1)).filter Nat.Prime, (2 * m) :=
        Finset.prod_le_prod' (fun p _ => Nat.pow_factorization_choose_le (by omega))
    _ = _ := Finset.prod_const _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/Erdos317.erdos_317.variants.claim2.R1.H2.R1.H2.R1.H1.lean#L61-L64 (via LTS Wiki)
theorem pow_big (k : ℕ) (hk : 12 ≤ k) : 96 * (k + 1) ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/Erdos317.erdos_317.variants.claim2.R1.H2.R1.H2.R1.H1.lean#L68-L141 (via LTS Wiki)
theorem count_lower (n : ℕ) (hn : 2^24 ≤ n) :
    n / (4 * Nat.log 2 n) < ((Nat.primesLE n).filter fun q => n < 2 * q).card := by
  have hℓ : 24 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn
  have h224 : (2:ℕ) ^ 24 = 16777216 := by norm_num
  rw [h224] at hn
  have hn2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hn1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  set ℓ := Nat.log 2 n with hℓdef
  set m := n / 2 with hmdef
  have hnm : n ≤ 2 * m + 1 := by omega
  have hmn : 2 * m ≤ n := by omega
  set K := ((Finset.Ico (m + 1) (2 * m + 1)).filter Nat.Prime).card with hK
  have hsub : K ≤ ((Nat.primesLE n).filter fun q => n < 2 * q).card := by
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ico] at hp
    rw [Finset.mem_filter, Nat.mem_primesLE]
    exact ⟨⟨by omega, hp.2⟩, by omega⟩
  refine lt_of_lt_of_le ?_ hsub
  by_contra hcon
  push Not at hcon
  have h4K : 4 * ℓ * K ≤ n := le_trans (Nat.mul_le_mul_left _ hcon) (Nat.mul_div_le n (4 * ℓ))
  have hm2 : 2 < m := by omega
  have hcb := cb_bound m hm2
  have h4 := Nat.four_pow_lt_mul_centralBinom m (by omega)
  have h2m : 2 * m ≤ 2 ^ (ℓ + 1) := le_trans hmn hn2.le
  have hmm : m ≤ 2 ^ (ℓ + 1) := le_trans (by omega) h2m
  have hexp : 2 * m < (ℓ + 1) + (ℓ + 1) * Nat.sqrt (2 * m) + 2 * (2 * m / 3) + (ℓ + 1) * K := by
    have key : 2 ^ (2 * m) <
        2 ^ ((ℓ + 1) + (ℓ + 1) * Nat.sqrt (2 * m) + 2 * (2 * m / 3) + (ℓ + 1) * K) := by
      calc 2 ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
        _ < m * m.centralBinom := h4
        _ ≤ m * ((2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) * (2 * m) ^ K) :=
          Nat.mul_le_mul_left _ hcb
        _ ≤ 2 ^ (ℓ + 1) * ((2 ^ (ℓ + 1)) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) *
              (2 ^ (ℓ + 1)) ^ K) := by
          gcongr
        _ = 2 ^ ((ℓ + 1) + (ℓ + 1) * Nat.sqrt (2 * m) + 2 * (2 * m / 3) + (ℓ + 1) * K) := by
          rw [show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul]
          ring
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 key
  have hD : 3 * (2 * m / 3) ≤ 2 * m := Nat.mul_div_le (2 * m) 3
  have hs : Nat.sqrt (2 * m) ≤ Nat.sqrt n := Nat.sqrt_le_sqrt hmn
  have hS2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hk : 48 * (ℓ + 1) ≤ Nat.sqrt n := by
    have h12 : 12 ≤ ℓ / 2 := by omega
    have hpb := pow_big (ℓ / 2) h12
    have hsq : 2 ^ (ℓ / 2) ≤ Nat.sqrt n := by
      rw [Nat.le_sqrt']
      calc (2 ^ (ℓ / 2)) ^ 2 = 2 ^ (2 * (ℓ / 2)) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ n := hn1
    calc 48 * (ℓ + 1) ≤ 96 * (ℓ / 2 + 1) := by omega
      _ ≤ 2 ^ (ℓ / 2) := hpb
      _ ≤ Nat.sqrt n := hsq
  set s := Nat.sqrt (2 * m) with hsdef
  set S := Nat.sqrt n with hSdef
  set D := 2 * m / 3 with hDdef
  have P1 := Nat.mul_le_mul_left (12 * ℓ) hexp
  have P2 := Nat.mul_le_mul_left ℓ hD
  have P3 := Nat.mul_le_mul_left (ℓ + 1) h4K
  have P4 := Nat.mul_le_mul_left (ℓ + 1) hnm
  have P5 := Nat.mul_le_mul_right m hℓ
  have hmQ : m ≤ 12 * (ℓ + 1) * (s + 1) + 1 := by
    by_contra h
    push Not at h
    have P6 := Nat.mul_le_mul_left ℓ h
    nlinarith
  have Q1 := Nat.mul_le_mul_right (s + 1) hk
  have Q2 := Nat.mul_le_mul_left S (show s + 1 ≤ S + 1 by omega)
  have h48 : 48 ≤ S := by omega
  have Q3 := Nat.mul_le_mul_right S h48
  nlinarith

end

section

-- Kummer carry argument of @yalosaws.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/Erdos384.erdos_384.R1.H2.R1.H3.lean#L38-L67 (via LTS Wiki)
theorem lcmStep {y s : ℕ} (hs : 0 < s) (hsy : s ≤ y) (hys : y ≤ 2 * s) :
    lcmUpto y ∣ lcmUpto s * y.choose s := by
  rw [← Nat.factorization_prime_le_iff_dvd (lcmUpto_ne_zero y)
    (mul_ne_zero (lcmUpto_ne_zero s) (choose_ne_zero hsy))]
  intro p hp
  rw [Nat.factorization_mul (lcmUpto_ne_zero s) (choose_ne_zero hsy),
    Finsupp.add_apply, factorization_lcmUpto y hp, factorization_lcmUpto s hp]
  let a := p.log y
  change a ≤ p.log s + (y.choose s).factorization p
  have hpy : p ^ a ≤ y := Nat.pow_log_le_self p (by omega)
  by_cases hsmall : p ^ a ≤ s
  · exact (Nat.le_log_of_pow_le hp.one_lt hsmall).trans (Nat.le_add_right _ _)
  have ha : 0 < a := by
    by_contra! h
    have ha0 : a = 0 := by omega
    simp [ha0, show 1 ≤ s by omega] at hsmall
  have hprev : p ^ (a - 1) ≤ s := by
    have hmul : p ^ (a - 1) * p ≤ y := by
      rwa [← pow_succ, Nat.sub_add_cancel (show 1 ≤ a by omega)]
    have := Nat.mul_le_mul_left (p ^ (a - 1)) hp.two_le
    omega
  have hlog := Nat.le_log_of_pow_le hp.one_lt hprev
  have hcarry : 1 ≤ (y.choose s).factorization p := by
    rw [Nat.factorization_choose hp hsy (Nat.lt_succ_self (p.log y))]
    apply Finset.card_pos.mpr
    refine ⟨a, mem_filter.mpr ⟨mem_Ico.mpr ⟨ha, Nat.lt_succ_self _⟩, ?_⟩⟩
    rw [Nat.mod_eq_of_lt (show s < p ^ a by omega),
      Nat.mod_eq_of_lt (show y - s < p ^ a by omega)]
    omega
  omega

/-- Keep only the n-th summand of (128+1)^m. -/
lemma choose_upper {n m : ℕ} (hnm : n ≤ m) :
    (m.choose n)^64 ≤ 2^(m + 448*(m-n)) := by
  have h : 128^n * m.choose n ≤ (128+1:ℕ)^m := by
    rw [add_pow]
    simp only [one_pow, mul_one, Nat.cast_id]
    exact Finset.single_le_sum (f := fun i => 128^i * m.choose i)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : n < m + 1))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < ((128:ℕ)^n)^64 by positivity)
  calc
    _ = (128^n * m.choose n)^64 := (mul_pow _ _ _).symm
    _ ≤ ((128+1:ℕ)^m)^64 := Nat.pow_le_pow_left h _
    _ = ((128+1:ℕ)^64)^m := by rw [← pow_mul, ← pow_mul, mul_comm m]
    _ ≤ (2*128^64)^m := Nat.pow_le_pow_left (by decide +kernel) _
    _ = ((128:ℕ)^n)^64 * 2^(m + 448*(m-n)) := by
      rw [mul_pow, show (128:ℕ) = 2^7 by norm_num]
      simp only [← pow_mul, ← pow_add]
      congr 1
      omega

/-- The product of primes in the upper half grows faster than 2^(14m/64). -/
lemma product_lower {m : ℕ} (hm : 2^24 ≤ m) :
    2^(14*m) < (∏ p ∈ (Nat.primesLE m).filter (fun q => m < 2*q), p)^64 := by
  let S := (Nat.primesLE m).filter (fun q => m < 2*q)
  let b := Nat.log 2 m
  have hb : 24 ≤ b := Nat.le_log_of_pow_le (by norm_num) hm
  have hk : m < S.card * (4 * b) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 4 * b)).mp (count_lower m hm)
  have he : 14*m < (b-1)*S.card*64 := by
    rw [mul_comm S.card, mul_assoc] at hk
    have h := Nat.mul_le_mul_right S.card hb
    rw [Nat.sub_mul]
    omega
  have hlo : (2^(b-1))^S.card ≤ ∏ p ∈ S, p := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod' fun p hp => ?_
    have ht : m < 2*p := (mem_filter.mp hp).2
    have hm' : 2^b ≤ m := Nat.pow_log_le_self 2 (by omega)
    rw [show b = (b-1)+1 by omega, pow_succ] at hm'
    omega
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left hlo 64)
  rw [← pow_mul, ← pow_mul]
  rw [mul_assoc] at he
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr he

end

section

-- Prime isolation and the equality obstruction below are due to @bennybuoy.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/reductions/Erdos317.erdos_317.variants.claim2.R1.H2.R2.lean#L20-L21 (via LTS Wiki)
lemma divides {n d : ℕ} (hd : 1 ≤ d) (hn : d ≤ n) : d ∣ ((Icc 1 n).lcm id : ℕ) :=
  Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hd, hn⟩)

lemma lcm_mono_dvd {n m : ℕ} (h : n ≤ m) : lcmUpto n ∣ lcmUpto m :=
  Finset.lcm_dvd fun _ hi =>
    divides (mem_Icc.mp hi).1 ((mem_Icc.mp hi).2.trans h)

/-- Shared primes divide R²−1. New primes divide R itself. -/
lemma ratio_congruences {n m R : ℕ} (hR : lcmUpto m = lcmUpto n * R) (hpos : 1 < R)
    (hn : (∀ p : ℕ, p.Prime → p ≤ n → n < 2*p → (p : ℤ) ∣ (↑(lcmUpto n / p) : ℤ)^2 - 1))
    (hm : (∀ p : ℕ, p.Prime → p ≤ m → m < 2*p → (p : ℤ) ∣ (↑(lcmUpto m / p) : ℤ)^2 - 1)) (hnm : n ≤ m) :
    (∏ p ∈ (Nat.primesLE m).filter (fun q => m < 2*q), p) ∣ R * (R^2 - 1) := by
  refine Finset.prod_primes_dvd _ (fun p hp =>
    (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.prime) ?_
  intro p hp
  obtain ⟨hp, ht⟩ := mem_filter.mp hp
  obtain ⟨hpm, hp⟩ := Nat.mem_primesLE.mp hp
  by_cases hpn : p ≤ n
  · apply dvd_mul_of_dvd_right
    have hA := hn p hp hpn (by omega)
    have hB := hm p hp hpm ht
    rw [hR, mul_comm, Nat.mul_div_assoc R (show p ∣ lcmUpto n from divides hp.pos hpn), Nat.cast_mul] at hB
    have hd : (p : ℤ) ∣ (R : ℤ)^2 - 1 := by
      let A : ℤ := ↑(lcmUpto n / p)
      rw [show (R : ℤ)^2 - 1 = ((R*A)^2 - 1) - (R:ℤ)^2 * (A^2 - 1) by ring]
      exact _root_.dvd_sub hB (dvd_mul_of_dvd_right hA _)
    have hsq : 1 ≤ R^2 := one_le_pow₀ (by omega)
    exact_mod_cast hd
  · apply dvd_mul_of_dvd_left
    have h : p ∣ lcmUpto m := divides hp.pos hpm
    rw [hR] at h
    refine (hp.dvd_mul.mp h).resolve_left fun hd => hpn ?_
    have hh := Nat.mem_primeFactors.mpr ⟨hp, hd, lcmUpto_ne_zero n⟩
    rw [Nat.primeFactors_lcmUpto] at hh
    exact (Nat.mem_primesLE.mp hh).1

/-- Two nearby indices passing the cofactor tests must lie on one LCM plateau. -/
theorem gap {n m : ℕ} (hm : 2^24 ≤ m) (hnm : n ≤ m) (hnear : 128*(m-n) ≤ m)
    (h₁ : (∀ p : ℕ, p.Prime → p ≤ n → n < 2*p → (p : ℤ) ∣ (↑(lcmUpto n / p) : ℤ)^2 - 1))
    (h₂ : (∀ p : ℕ, p.Prime → p ≤ m → m < 2*p → (p : ℤ) ∣ (↑(lcmUpto m / p) : ℤ)^2 - 1)) :
    lcmUpto n = lcmUpto m := by
  obtain ⟨R, hR⟩ := lcm_mono_dvd hnm
  by_contra hne
  have hr : 1 < R := by
    have h0 : R ≠ 0 := fun e => lcmUpto_ne_zero m (by rw [hR, e, mul_zero])
    have h1 : R ≠ 1 := fun e => hne (by rw [hR, e, mul_one])
    omega
  have hbig := ratio_congruences hR hr h₁ h₂ hnm
  have hsmall := lcmStep (by omega : 0 < n) hnm (by omega)
  rw [hR] at hsmall
  have hd := (Nat.mul_dvd_mul_iff_left (lcmUpto_pos n)).mp hsmall
  have hrc := Nat.le_of_dvd (Nat.choose_pos hnm) hd
  have hsq : 1 < R^2 := by nlinarith
  have hbound : R * (R^2 - 1) ≤ (m.choose n)^3 := by
    rw [pow_succ (m.choose n) 2, mul_comm (m.choose n ^ 2)]
    exact Nat.mul_le_mul hrc (le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_left hrc _))
  have hP := (Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hbig).trans hbound
  have hlt := lt_of_lt_of_le (product_lower hm) (Nat.pow_le_pow_left hP 64)
  rw [← pow_mul, mul_comm 3, pow_mul (m.choose n) 64 3] at hlt
  have hx := lt_of_lt_of_le hlt (Nat.pow_le_pow_left (choose_upper hnm) 3)
  rw [← pow_mul, Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at hx
  omega

end

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/reductions/Erdos317.erdos_317.variants.claim2.R1.H2.R2.lean#L23-L31 (via LTS Wiki)
lemma isolation : ∀ n p : ℕ, p.Prime → p ≤ n → n < 2*p →
    ∀ d : ℕ, 1 ≤ d → d ≤ n → d ≠ p → p ∣ ((Icc 1 n).lcm id : ℕ) / d := by
  intro n p hp hpn hs d hd hdn hne
  have h := divides hp.pos hpn
  rw [← Nat.mul_div_cancel' (divides hd hdn)] at h
  refine (hp.dvd_mul.mp h).resolve_left ?_
  intro hpd
  have := Nat.le_of_dvd hd hpd
  have := Nat.le_of_dvd (show 0 < d - p by omega) (Nat.dvd_sub hpd (dvd_refl p))
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/reductions/Erdos317.erdos_317.variants.claim2.R1.H2.R2.lean#L33-L82 (via LTS Wiki)
lemma obstruction (n p : ℕ) (hp : p.Prime) (hpn : p ≤ n)
    (iso : ∀ d : ℕ, 1 ≤ d → d ≤ n → d ≠ p → p ∣ ((Icc 1 n).lcm id : ℕ) / d)
    (hm : ¬ (p : ℤ) ∣ (↑(((Icc 1 n).lcm id : ℕ) / p) : ℤ) - 1)
    (ha : ¬ (p : ℤ) ∣ (↑(((Icc 1 n).lcm id : ℕ) / p) : ℤ) + 1)
    (δ : Fin n → ℚ) (hδ : δ '' Set.univ ⊆ {-1, 0, 1}) :
    |∑ k, δ k / (k + 1)| ≠ 1 / (((Icc 1 n).lcm id : ℕ) : ℚ) := by
  intro he
  have hl : ((Icc 1 n).lcm id : ℕ) ≠ 0 := by simp [Finset.lcm_eq_zero_iff]
  have hq : (0 : ℚ) < ((Icc 1 n).lcm id : ℕ) := by positivity
  have ht : ∀ k : Fin n, ∃ z : ℤ, (z = -1 ∨ z = 0 ∨ z = 1) ∧ δ k = z := by
    intro k
    rcases hδ ⟨k, trivial, rfl⟩ with h | h | h
    · exact ⟨-1, by simp, by simpa using h⟩
    · exact ⟨0, by simp, by simpa using h⟩
    · exact ⟨1, by simp, by simpa using h⟩
  choose z hz heq using ht
  let f (k : Fin n) : ℤ := z k * ↑(((Icc 1 n).lcm id : ℕ) / (k.val + 1))
  have hsum : (↑(∑ k, f k) : ℚ) = (((Icc 1 n).lcm id : ℕ) : ℚ) * ∑ k, δ k / (k + 1) := by
    rw [Int.cast_sum, Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have hc : ((k.val : ℚ) + 1) * ↑(((Icc 1 n).lcm id : ℕ) / (k.val + 1)) = ((Icc 1 n).lcm id : ℕ) := by
      exact_mod_cast Nat.mul_div_cancel' (divides (by omega : 1 ≤ k.val + 1) (by omega : k.val + 1 ≤ n))
    simp only [f, Int.cast_mul, Int.cast_natCast, heq]
    rw [← hc]
    field_simp
  have hab : |(∑ k, f k : ℤ)| = 1 := by
    have he' : |(↑(∑ k, f k) : ℚ)| = 1 := by
      rw [hsum, abs_mul, abs_of_pos hq, he]
      field_simp
    exact_mod_cast he'
  let i : Fin n := ⟨p-1, by have := hp.pos; omega⟩
  have hi : i.val + 1 = p := Nat.sub_add_cancel hp.pos
  have hd : (p : ℤ) ∣ (∑ k, f k) - f i := by
    rw [← sum_erase_eq_sub (mem_univ i)]
    refine Finset.dvd_sum fun k hk => dvd_mul_of_dvd_right ?_ _
    have hki := (mem_erase.mp hk).1
    exact_mod_cast iso (k.val+1) (by omega) (by omega) (by
      intro h
      exact hki (Fin.ext (by omega)))
  unfold f at hd
  rw [hi] at hd
  have hn : ¬ (p : ℤ) ∣ 1 := by exact_mod_cast hp.not_dvd_one
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hab with h | h <;>
    rcases hz i with hi' | hi' | hi' <;> rw [h, hi'] at hd
  · apply ha; convert hd using 1; ring
  · apply hn; simpa using hd
  · apply hm; obtain ⟨a, haeq⟩ := hd; use -a; linear_combination -haeq
  · apply hm; convert hd using 1; ring
  · apply hn; simpa using hd
  · apply ha; obtain ⟨a, haeq⟩ := hd; use -a; linear_combination -haeq

lemma necessary {n : ℕ} (δ : Fin n → ℚ) (hδ : δ '' Set.univ ⊆ {-1, 0, 1})
    (he : |∑ k, δ k / (k+1)| = 1 / (lcmUpto n : ℚ)) :
    (∀ p : ℕ, p.Prime → p ≤ n → n < 2*p → (p : ℤ) ∣ (↑(lcmUpto n / p) : ℤ)^2 - 1) := by
  intro p hp hn ht
  rw [show ∀ a : ℤ, a^2 - 1 = (a-1)*(a+1) from fun a => by ring]
  by_contra h
  exact obstruction n p hp hn (isolation n p hp hn ht)
    (fun hd => h (dvd_mul_of_dvd_left hd _))
    (fun hd => h (dvd_mul_of_dvd_right hd _)) δ hδ he

end

section

lemma pad {n m : ℕ} (hnm : n ≤ m) (δ : Fin n → ℚ) (hδ : δ '' Set.univ ⊆ {-1,0,1}) :
    ∃ ε : Fin m → ℚ, ε '' Set.univ ⊆ {-1,0,1} ∧
      ∑ k, ε k / (k+1) = ∑ k, δ k / (k+1) := by
  induction m, hnm using Nat.le_induction with
  | base => exact ⟨δ, hδ, rfl⟩
  | succ m _ ih =>
    obtain ⟨ε, hε, hsum⟩ := ih
    let η : Fin (m+1) → ℚ := Fin.snoc ε 0
    refine ⟨η, ?_, ?_⟩
    · rintro _ ⟨i, _, rfl⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [η]
      · simpa [η] using hε ⟨j, trivial, rfl⟩
    · rw [Fin.sum_univ_castSucc]
      simpa [η] using hsum

/-- Clearing denominators turns a difference of two indicator functions into
a difference of integer subset sums, even when the two sets overlap. -/
lemma clear_subsets {n : ℕ} (A B : Finset (Fin n)) :
    (lcmUpto n : ℚ) * (∑ i : Fin n,
      ((if i ∈ A then (1:ℚ) else 0) - (if i ∈ B then 1 else 0)) / (i+1)) =
    ((∑ i ∈ A, lcmUpto n / (i.val+1) : ℕ) : ℚ) -
    ((∑ i ∈ B, lcmUpto n / (i.val+1) : ℕ) : ℚ) := by
  have term (i : Fin n) : (lcmUpto n : ℚ) / (i+1) =
      (↑(lcmUpto n / (i.val+1)) : ℚ) := by
    apply (div_eq_iff (by positivity : (i:ℚ)+1 ≠ 0)).mpr
    exact_mod_cast (Nat.div_mul_cancel
      (show i.val+1 ∣ lcmUpto n from divides (by omega) i.isLt)).symm
  have sum (S : Finset (Fin n)) :
      (lcmUpto n : ℚ) * (∑ i : Fin n, (if i ∈ S then (1:ℚ) else 0) / (i+1)) =
      ((∑ i ∈ S, lcmUpto n / (i.val+1) : ℕ) : ℚ) := by
    simp only [Finset.mul_sum, ite_div, zero_div, mul_one_div,
      term, ← Finset.sum_filter, Nat.cast_sum]
    simp
  simp only [sub_div, Finset.sum_sub_distrib, mul_sub, sum]

/-- A gap in the binary subset sums is exactly the exclusion of equality. -/
lemma subset_iff (n : ℕ) :
    (∀ A B : Finset (Fin n),
      (∑ i ∈ A, lcmUpto n / (i.val+1)) ≠ (∑ i ∈ B, lcmUpto n / (i.val+1)) + 1) ↔
    (∀ δ : Fin n → ℚ, δ '' Set.univ ⊆ {-1,0,1} →
      |∑ k, δ k / (k+1)| ≠ 1 / (lcmUpto n : ℚ)) := by
  have hpos : (0:ℚ) < lcmUpto n := by exact_mod_cast lcmUpto_pos n
  constructor
  · intro h δ hδ he
    let A := univ.filter fun i => δ i = 1
    let B := univ.filter fun i => δ i = -1
    have e : δ = fun i =>
        (if i ∈ A then (1:ℚ) else 0) - (if i ∈ B then 1 else 0) := by
      funext i
      rcases hδ ⟨i, trivial, rfl⟩ with hi | hi | hi <;>
        change δ i = _ at hi <;> norm_num [A, B, hi]
    have hc : |(lcmUpto n : ℚ) * ∑ i, δ i / (i+1)| = 1 := by
      rw [abs_mul, abs_of_pos hpos, he]
      field_simp
    rw [e, clear_subsets] at hc
    rcases (abs_eq (by norm_num : (0:ℚ) ≤ 1)).mp hc with h₁ | h₂
    · apply h A B
      exact_mod_cast (sub_eq_iff_eq_add'.mp h₁)
    · apply h B A
      rw [← neg_sub] at h₂
      exact_mod_cast (sub_eq_iff_eq_add'.mp (neg_inj.mp h₂))
  · intro h A B he
    apply h (fun i => (if i ∈ A then (1:ℚ) else 0) - (if i ∈ B then 1 else 0))
    · rintro _ ⟨i, _, rfl⟩
      dsimp only
      split_ifs <;> norm_num
    · apply mul_left_cancel₀ hpos.ne'
      rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, clear_subsets, he]
      push_cast
      rw [add_sub_cancel_left, abs_one]
      field_simp

end

section

lemma locate {n K : ℕ} (hn : 128 * 2^K ≤ n) :
    ∃ k j : ℕ, K ≤ k ∧ 128 ≤ j ∧ j < 256 ∧ j*2^k ≤ n ∧ n < (j+1)*2^k := by
  let k := Nat.log 2 (n/128)
  have hk : 2^K ≤ n/128 := (Nat.le_div_iff_mul_le (by decide : 0 < 128)).mpr
    (by rw [mul_comm]; exact hn)
  have hpos : 0 < n/128 := lt_of_lt_of_le (by positivity) hk
  have hlow : 2^k * 128 ≤ n := (Nat.mul_le_mul_right _
    (Nat.pow_log_le_self 2 hpos.ne')).trans (Nat.div_mul_le_self _ _)
  have hhigh : n < 2^(k+1)*128 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 128)).mp
    (Nat.lt_pow_succ_log_self (by decide) (n/128))
  rw [pow_succ] at hhigh
  have ht : 0 < 2^k := by positivity
  refine ⟨k, n/2^k, Nat.le_log_of_pow_le (by decide) hk,
    (Nat.le_div_iff_mul_le ht).mpr ?_, (Nat.div_lt_iff_lt_mul ht).mpr ?_,
    Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)⟩
  · rw [mul_comm]; exact hlow
  · rw [mul_comm]; omega

/-- The first of the two steps is proved here. Each bin contributes at most
one distinct LCM, even if many indices pass its tests. -/
def H1 : Prop :=
  ∀ k : ℕ, 17 ≤ k → ∀ j ∈ Ico 128 256,
    let S := (Ico (j*2^k) ((j+1)*2^k)).filter fun n =>
      ∀ p ∈ Nat.primesLE n, n < 2*p → (p : ℤ) ∣ (↑(lcmUpto n / p) : ℤ)^2 - 1
    (S.image lcmUpto).card ≤ 1

theorem h1_proved : H1 := by
  intro k hk j hj S
  have hj' := (mem_Ico.mp hj).1
  have hbig : 2^24 ≤ j*2^k := by
    exact le_trans (by norm_num : (2:ℕ)^24 ≤ 128*2^17)
      (Nat.mul_le_mul hj' (Nat.pow_le_pow_right (by decide) hk))
  have same {n m : ℕ} (hn : n ∈ S) (hm : m ∈ S) (h : n ≤ m) :
      lcmUpto n = lcmUpto m := by
    obtain ⟨hn, h₁⟩ := mem_filter.mp hn
    obtain ⟨hm, h₂⟩ := mem_filter.mp hm
    obtain ⟨hn, _⟩ := mem_Ico.mp hn
    obtain ⟨hm, ht⟩ := mem_Ico.mp hm
    have hbound := Nat.mul_le_mul_right (2^k) hj'
    rw [add_mul, one_mul] at ht
    exact gap (hbig.trans hm) h (by omega)
      (fun p hp hp' => h₁ p (Nat.mem_primesLE.mpr ⟨hp', hp⟩))
      (fun p hp hp' => h₂ p (Nat.mem_primesLE.mpr ⟨hp', hp⟩))
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hb
  rcases le_total n m with h | h
  · exact same hn hm h
  · exact (same hm hn h).symm

end

/-- Only one subset-sum test per occupied bin, hence at most 128 per scale. -/
def H2 : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ j ∈ Ico 128 256,
    let S := (Ico (j*2^k) ((j+1)*2^k)).filter fun n =>
      ∀ p ∈ Nat.primesLE n, n < 2*p → (p : ℤ) ∣ (↑(lcmUpto n / p) : ℤ)^2 - 1
    ∀ h : S.Nonempty, let n := S.max' h
    ∀ A B : Finset (Fin n),
      (∑ i ∈ A, lcmUpto n / (i.val+1)) ≠ (∑ i ∈ B, lcmUpto n / (i.val+1)) + 1

theorem converse (h : OMA.R_Erdos317_erdos_317_variants_claim2_R2.H2) : H2 := by
  have hall := OMA.R_Erdos317_erdos_317_variants_claim2_R2.main
    OMA.R_Erdos317_erdos_317_variants_claim2_R2.h1_proved h
  obtain ⟨N, hN⟩ := eventually_atTop.mp hall
  refine eventually_atTop.mpr ⟨N, ?_⟩
  intro k hk j hj S hs
  let n := S.max' hs
  have hn : n ∈ S := S.max'_mem hs
  have hl := (mem_Ico.mp (mem_filter.mp hn).1).1
  have he : k < 2^k := Nat.lt_two_pow_self
  have hlow : 2^k ≤ j*2^k := Nat.le_mul_of_pos_left _ (by
    have := (mem_Ico.mp hj).1
    omega)
  apply (subset_iff n).mpr
  intro δ hδ eq
  have hh : |∑ i, δ i / (i+1)| ≠ 0 := by
    rw [eq]
    exact div_ne_zero one_ne_zero (by exact_mod_cast lcmUpto_ne_zero n)
  exact (ne_of_gt (hN n (by omega) δ hδ hh)) eq

theorem main : H1 → H2 → OMA.R_Erdos317_erdos_317_variants_claim2_R2.H2 := by
  intro unique tested
  obtain ⟨K, hK⟩ := eventually_atTop.mp tested
  filter_upwards [Erdos317.claim2_inequality,
    eventually_ge_atTop (128 * 2^(max K 17) : ℕ)] with n hweak hn
  intro δ hδ _ hne
  refine lt_of_le_of_ne (hweak δ hδ hne) (fun he => ?_)
  have eq : |∑ i, δ i / (i+1)| = 1 / (lcmUpto n : ℚ) := he.symm
  obtain ⟨k, j, hk, hj, hj', hl, hu⟩ := locate hn
  have hmem : j ∈ Ico 128 256 := mem_Ico.mpr ⟨hj, hj'⟩
  let S := (Ico (j*2^k) ((j+1)*2^k)).filter fun n =>
      ∀ p ∈ Nat.primesLE n, n < 2*p → (p : ℤ) ∣ (↑(lcmUpto n / p) : ℤ)^2 - 1
  have hs : n ∈ S := by
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hl, hu⟩, ?_⟩
    intro p hp ht
    exact necessary δ hδ eq p (Nat.mem_primesLE.mp hp).2 (Nat.mem_primesLE.mp hp).1 ht
  have hS : S.Nonempty := ⟨n, hs⟩
  let m := S.max' hS
  have hm : m ∈ S := S.max'_mem hS
  have hcard : (S.image lcmUpto).card ≤ 1 := unique k (by omega) j hmem
  have heq : lcmUpto n = lcmUpto m :=
    Finset.card_le_one.mp hcard _ (mem_image_of_mem _ hs) _ (mem_image_of_mem _ hm)
  obtain ⟨ε, hε, hsum⟩ := pad (S.le_max' n hs) δ hδ
  exact (subset_iff m).mp (hK k (by omega) j hmem hS) ε hε (by rw [hsum, eq, heq])

end OMA.R_Erdos317_erdos_317_variants_claim2_R2_H2_R1
