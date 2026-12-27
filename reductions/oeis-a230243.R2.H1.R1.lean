import OMAReductions.R_oeis_a230243_R2
import Mathlib

/-!
# A dyadic criterion for the prime pair p, 3p+8

Two weighted estimates on powers of two suffice, one for each nonzero
residue of p modulo three. The weight on the second form is von Mangoldt,
so the estimates include powers of primes. We remove those terms explicitly.

A composite prime power 3p+8 must have the form q^(5+2j) with q ≥ 5.
Encoding it by q*2^j gives distinct integers whose fourth powers are below
the cutoff. The weight on each exception is at most a fifth of the usual
upper bound. This leaves enough slack to interpolate the entire dyadic
interval. Both weighted lower bounds remain conjectural.
-/

namespace OMA.R_oeis_a230243_R2_H1_R1

open Finset ArithmeticFunction

private theorem noCube {p q : ℕ} (hp : p.Prime) (bad : ¬ (3*p+8).Prime)
    (eq : q^3 = 3*p+8) : False := by
  have mod9 : ∀ x y : ZMod 9, x^3 = 3*y+8 → 3*y = 0 := by decide
  have hz := mod9 q p (by exact_mod_cast congrArg (fun n : ℕ => (n : ZMod 9)) eq)
  have hd : 9 ∣ 3*p := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact hz
  have dp : 3 ∣ p := by omega
  have ep := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp dp
  exact bad (by rw [← ep]; decide)

/-- A proper prime power on the second form has odd exponent at least five. -/
theorem properPower {p : ℕ} (hp : p.Prime) (bad : ¬ (3*p+8).Prime)
    (pp : IsPrimePow (3*p+8)) :
    ∃ q j : ℕ, q.Prime ∧ 5 ≤ q ∧ q^(5+2*j) = 3*p+8 := by
  obtain ⟨q,e,hq,he,eq⟩ := (isPrimePow_nat_iff _).mp pp
  have odd : ¬ Even e := by
    rintro ⟨m,hm⟩
    have h : (q^m)^2 = 3*p+8 := by rw [sq,← pow_add,← hm,eq]
    have obs : ∀ x y : ZMod 3, x^2 ≠ 3*y+8 := by decide
    exact obs (q^m : ℕ) p (by exact_mod_cast congrArg (fun n : ℕ => (n : ZMod 3)) h)
  have one : e ≠ 1 := by
    rintro rfl
    rw [pow_one] at eq
    exact bad (eq ▸ hq)
  have three : e ≠ 3 := by
    rintro rfl
    exact noCube hp bad eq
  rw [Nat.even_iff] at odd
  have low : 5 ≤ e := by omega
  have qlow : 5 ≤ q := by
    by_contra! small
    have cases : q = 2 ∨ q = 3 := by
      have := hq.two_le
      have h4 : q ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hq)
      omega
    rcases cases with rfl | rfl
    · have hd : 4 ∣ 3*p+8 := eq ▸ (pow_dvd_pow (2 : ℕ) (show 2 ≤ e by omega))
      have := hp.eq_two_or_odd
      omega
    · have hd : 3 ∣ 3*p+8 := eq ▸ dvd_pow_self 3 he.ne'
      omega
  exact ⟨q,(e-5)/2,hq,qlow,by rw [show 5+2*((e-5)/2)=e by omega,eq]⟩

private theorem codeBound {q j : ℕ} (hq : 5 ≤ q) :
    5*(q*2^j)^4 ≤ q^(5+2*j) := by
  rw [pow_add, mul_pow, ← pow_mul, Nat.mul_comm j 4, pow_mul, pow_mul]
  rw [show q^5 = q*q^4 by ring, ← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hq)
    (Nat.pow_le_pow_left (by norm_num; nlinarith : 2^4 ≤ q^2) j)

private theorem codeInjective {q r j l : ℕ} (hq : q.Prime) (hr : r.Prime)
    (large : 5 ≤ q) (eq : q*2^j = r*2^l) : q = r ∧ j = l := by
  have dvd : q ∣ r*2^l := eq ▸ dvd_mul_right q _
  rcases hq.dvd_mul.mp dvd with h | h
  · have qr := (Nat.prime_dvd_prime_iff_eq hq hr).mp h
    subst r
    have powers := Nat.eq_of_mul_eq_mul_left hq.pos eq
    exact ⟨rfl, Nat.pow_right_injective (by decide : 2 ≤ 2) powers⟩
  · have := Nat.le_of_dvd (by decide : 0 < 2) (hq.dvd_of_dvd_pow h)
    omega

/-- Inject all exceptional primes below X into a short initial interval. -/
theorem exceptions {X R : ℕ} (hx : 8 ≤ X) (hr : X ≤ R^4)
    (E : Finset ℕ) (he : ∀ p ∈ E, p < X ∧ p.Prime ∧ ¬ (3*p+8).Prime ∧ IsPrimePow (3*p+8)) :
    E.card ≤ R := by
  have data (p : ℕ) (hp : p ∈ E) := properPower (he p hp).2.1 (he p hp).2.2.1 (he p hp).2.2.2
  choose! q j good using data
  rw [← card_range R]
  apply card_le_card_of_injOn (fun p => q p * 2^j p)
  · intro p hp
    obtain ⟨_,h,eq⟩ := good p hp
    have bound := codeBound (j := j p) h
    have lt := (he p hp).1
    apply mem_range.mpr
    by_contra! ge
    have := Nat.pow_le_pow_left ge 4
    omega
  · intro p hp r hr' equal
    obtain ⟨pq,lq,eq⟩ := good p hp
    obtain ⟨pr,_,er⟩ := good r hr'
    obtain ⟨a,b⟩ := codeInjective pq pr lq equal
    rw [a,b] at eq
    omega

private theorem room (k : ℕ) (hk : 7 ≤ k) :
    2^((k+3)/4) * (k+1)^2 ≤ 2 * 2^k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k < 11
    · interval_cases k <;> decide
    obtain ⟨j,rfl⟩ : ∃ j, k = j+4 := ⟨k-4,by omega⟩
    have prev := ih j (by omega) (by omega)
    rw [show (j+4+3)/4 = (j+3)/4 + 1 by omega, pow_succ, pow_add 2 j 4]
    have square : (j+4+1)^2 ≤ 4*(j+1)^2 := by nlinarith
    have bound := Nat.mul_le_mul_left (2^((j+3)/4)) square
    nlinarith only [bound,prev,Nat.zero_le (2^j)]

private theorem errorBudget {k X : ℕ} (hk : 7 ≤ k) (hx : X = 2^k) :
    (2:ℝ)^((k+3)/4) * Real.log (2*X) ^ 2 ≤ (X:ℝ) := by
  have count : (2:ℝ)^((k+3)/4) * ((k:ℝ)+1)^2 ≤ 2*(X:ℝ) := by
    rw [hx]
    exact_mod_cast room k hk
  have half : Real.log 2 ^ 2 ≤ 1/2 := by
    nlinarith [Real.log_two_lt_d9,Real.log_two_gt_d9]
  have logEq : Real.log (2*(X:ℝ)) = ((k:ℝ)+1)*Real.log 2 := by
    rw [hx,Nat.cast_pow,Nat.cast_ofNat,← pow_succ',Real.log_pow,Nat.cast_succ]
  rw [logEq,mul_pow,← mul_assoc]
  nlinarith only [mul_le_mul_of_nonneg_left half
    (by positivity : 0 ≤ (2:ℝ)^((k+3)/4) * ((k:ℝ)+1)^2), count]

private theorem logProduct {X p : ℕ} (hx : 8 ≤ X) (hp : p < X) :
    Real.log (p:ℝ) * Real.log (3*p+8 : ℕ) ≤ Real.log (2*X) ^ 2 := by
  have hX : 0 < (X:ℝ) := by positivity
  by_cases zero : p = 0
  · simp [zero,sq_nonneg]
  have bound := Real.log_le_log (by positivity : 0 < (p:ℝ)) (Nat.cast_le.mpr hp.le)
  have bound' := Real.log_le_log (by positivity : 0 < ((3*p+8 : ℕ):ℝ))
    (show ((3*p+8 : ℕ):ℝ) ≤ (4:ℝ)*X by exact_mod_cast (show 3*p+8 ≤ 4*X by omega))
  have prod := mul_le_mul bound bound' (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  refine prod.trans ?_
  rw [show (4:ℝ) = 2^2 by norm_num,Real.log_mul (by norm_num) hX.ne',
    Real.log_pow,Real.log_mul (by norm_num) hX.ne']
  norm_num
  nlinarith [sq_nonneg (Real.log 2)]

private theorem properWeight {X p : ℕ} (hx : 8 ≤ X) (lt : p < X) (hp : p.Prime)
    (bad : ¬ (3*p+8).Prime) (pp : IsPrimePow (3*p+8)) :
    Real.log p * vonMangoldt (3*p+8) ≤ Real.log (2*X) ^ 2 / 5 := by
  obtain ⟨q,j,hq,_,e⟩ := properPower hp bad pp
  have power : 5 * vonMangoldt (3*p+8) ≤ Real.log (3*p+8 : ℕ) := by
    rw [← e,vonMangoldt_apply_pow (show 5+2*j ≠ 0 by omega),vonMangoldt_apply_prime hq,Nat.cast_pow,Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 5 ≤ 5+2*j by omega)) (Real.log_natCast_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left power (Real.log_natCast_nonneg p), logProduct hx lt]

/-- Dyadic weighted correlation on primes congruent to one modulo three. -/
def H1 : Prop :=
  ∀ k : ℕ, 7 ≤ k →
    9/8 * (2:ℝ)^k ≤ ∑ p ∈ (range (2^k)).filter (fun p => p.Prime ∧ p % 3 = 1),
      Real.log p * vonMangoldt (3*p+8)

/-- Dyadic weighted correlation on primes congruent to two modulo three. -/
def H2 : Prop :=
  ∀ k : ℕ, 7 ≤ k →
    9/8 * (2:ℝ)^k ≤ ∑ p ∈ (range (2^k)).filter (fun p => p.Prime ∧ p % 3 = 2),
      Real.log p * vonMangoldt (3*p+8)

/-- Add the two disjoint residue classes and use nonnegativity at the omitted prime. -/
theorem combined (one : H1) (two : H2) {k X : ℕ} (hk : 7 ≤ k) (hx : X = 2^k) :
    9/4 * (X:ℝ) ≤ ∑ p ∈ (range X).filter Nat.Prime, Real.log p * vonMangoldt (3*p+8) := by
  subst X
  rw [Nat.cast_pow,Nat.cast_ofNat]
  have lower := add_le_add (one k hk) (two k hk)
  rw [← sum_union (by
    apply disjoint_left.mpr
    intro p hp hq
    have := (mem_filter.mp hp).2.2
    have := (mem_filter.mp hq).2.2
    omega)] at lower
  rw [show 9/4 * (2:ℝ)^k = 9/8*2^k + 9/8*2^k by ring]
  refine lower.trans (sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro p h
    rcases mem_union.mp h with h | h <;>
      exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  · intro p _ _
    exact mul_nonneg (Real.log_natCast_nonneg _) vonMangoldt_nonneg

/-- The full weighted mass at X, minus all higher-power terms, supplies
the required number of actual pairs even at the far endpoint 2X. -/
theorem dyadic (one : H1) (two : H2) (k X : ℕ) (hk : 7 ≤ k) (hx : X = 2^k) :
    2*(X:ℝ) ≤ (((range X).filter fun p => p.Prime ∧ (3*p+8).Prime).card : ℝ) *
      Real.log (2*X)^2 := by
  classical
  let S := (range X).filter Nat.Prime
  let E := S.filter fun p => ¬ (3*p+8).Prime ∧ IsPrimePow (3*p+8)
  let F := S.filter fun p => (3*p+8).Prime
  let w := fun p : ℕ => Real.log p * vonMangoldt (3*p+8)
  let L := Real.log (2*(X:ℝ))^2
  have large : 8 ≤ X := by
    rw [hx]
    exact (show 8 ≤ 2^7 by decide).trans (Nat.pow_le_pow_right (by decide) hk)
  have data (p) (hp : p ∈ E) : p < X ∧ p.Prime ∧ ¬ (3*p+8).Prime ∧ IsPrimePow (3*p+8) := by
    obtain ⟨s,rest⟩ := mem_filter.mp hp
    obtain ⟨lt,prime⟩ := mem_filter.mp s
    exact ⟨mem_range.mp lt,prime,rest⟩
  have ecount : (E.card:ℝ) ≤ (2:ℝ)^((k+3)/4) := by
    have er : X ≤ (2^((k+3)/4))^4 := by
      rw [hx,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast exceptions large er E data
  have eweight : ∑ p ∈ E, w p ≤ E.card * (L/5) := by
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro p h
    obtain ⟨lt,hp,bad,pp⟩ := data p h
    exact properWeight large lt hp bad pp
  have fweight : ∑ p ∈ F, w p ≤ F.card * L := by
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro p h
    obtain ⟨s,prime⟩ := mem_filter.mp h
    unfold w
    rw [vonMangoldt_apply_prime prime]
    exact logProduct large (mem_range.mp (mem_filter.mp s).1)
  have split : ∑ p ∈ S, w p = (∑ p ∈ F, w p) + ∑ p ∈ E, w p := by
    unfold E F
    conv_rhs =>
      lhs
      rw [sum_filter]
    conv_rhs =>
      rhs
      rw [sum_filter]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    by_cases h : (3*p+8).Prime
    · simp [h]
    · by_cases pow : IsPrimePow (3*p+8)
      · simp [h,pow]
      · simp [w,h,pow,vonMangoldt_apply]
  have mainBound : 9/4 * (X:ℝ) ≤ ∑ p ∈ S, w p := combined one two hk hx
  have budget : (2:ℝ)^((k+3)/4) * L ≤ X := errorBudget hk hx
  have corr := mul_le_mul_of_nonneg_right ecount (show 0 ≤ L by unfold L; positivity)
  have target : 2*(X:ℝ) ≤ F.card * L := by
    linarith only [mainBound,split,eweight,fweight,budget,corr]
  simpa only [F,S,filter_filter,L] using target

private theorem logEight : 2 ≤ Real.log 8 := by
  rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow]
  norm_num
  linarith [Real.log_two_gt_d9]

/-- On [8,∞) the threshold is increasing. Apply log t ≤ t−1 at
t = √y / √x to avoid differentiating at any boundary. -/
private theorem interpolate {x y : ℝ} (hx : 8 ≤ x) (hxy : x ≤ y) :
    x / Real.log x ^ 2 ≤ y / Real.log y ^ 2 := by
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have lx := logEight.trans (Real.log_le_log (by norm_num) hx)
  have ly := lx.trans (Real.log_le_log xp hxy)
  have sx := Real.sqrt_pos.mpr xp
  have sy := Real.sqrt_pos.mpr yp
  have inequality := Real.log_le_sub_one_of_pos (div_pos sy sx)
  rw [Real.log_div sy.ne' sx.ne',Real.log_sqrt yp.le,Real.log_sqrt xp.le] at inequality
  have scaled := (le_div_iff₀ sx).mp (show Real.log y/2-Real.log x/2+1 ≤
    Real.sqrt y / Real.sqrt x by linarith)
  have compare : Real.sqrt x * Real.log y ≤ Real.sqrt y * Real.log x := by
    nlinarith only [scaled,mul_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hxy))
      (sub_nonneg.mpr lx)]
  have squared := pow_le_pow_left₀ (mul_nonneg sx.le (by linarith)) compare 2
  rw [mul_pow,mul_pow,Real.sq_sqrt xp.le,Real.sq_sqrt yp.le] at squared
  exact (div_le_div_iff₀ (pow_pos (by linarith) _) (pow_pos (by linarith) _)).mpr squared

private theorem monotonePairs {m n a : ℕ} (h : m ≤ n)
    (ha : a ≤ ((range m).filter fun p => p.Prime ∧ (3*p+8).Prime).card) :
    (a:ℝ) ≤ (((range n).filter fun p => p.Prime ∧ (3*p+8).Prime).card : ℝ) := by
  exact_mod_cast ha.trans (card_le_card (filter_subset_filter _ (range_mono h)))

private theorem smallCases (n : ℕ) (hn : 5 < n) (hn' : n < 128) :
    (n:ℝ) / Real.log n ^ 2 ≤ (((range n).filter fun p => p.Prime ∧ (3*p+8).Prime).card : ℝ) := by
  by_cases small : n < 8
  · refine le_trans ?_ (monotonePairs (a := 2) (m := 6) (by omega) (by decide))
    have low : (n:ℝ) ≤ 2 * Real.log n ^ 2 := by
      interval_cases n
      · norm_num
        have h : 1.78 ≤ Real.log 6 := by
          rw [show (6:ℝ) = 2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
          linarith [Real.log_two_gt_d9,Real.log_three_gt_d9]
        nlinarith
      · norm_num
        have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^11)
          (by norm_num : (2:ℝ)^11 ≤ 7^4)
        rw [Real.log_pow,Real.log_pow] at h
        norm_num at h
        have hh : 1.9 ≤ Real.log 7 := by linarith [Real.log_two_gt_d9]
        nlinarith
    have pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    exact (div_le_iff₀ (pow_pos pos 2)).mpr (by norm_num; exact low)
  have hn8 : (8:ℝ) ≤ n := by exact_mod_cast (show 8 ≤ n by omega)
  by_cases early : n < 32
  · refine (interpolate hn8 (by exact_mod_cast early.le : (n:ℝ) ≤ 32)).trans ?_
    refine le_trans ?_ (monotonePairs (a := 3) (m := 8) (by omega) (by decide))
    rw [show (32:ℝ) = 2^5 by norm_num,Real.log_pow]
    norm_num
    apply (div_le_iff₀ (by have := Real.log_two_gt_d9; positivity)).mpr
    nlinarith [Real.log_two_gt_d9]
  · refine (interpolate hn8 (by exact_mod_cast hn'.le : (n:ℝ) ≤ 128)).trans ?_
    refine le_trans ?_ (monotonePairs (a := 7) (m := 32) (by omega) (by decide +kernel))
    rw [show (128:ℝ) = 2^7 by norm_num,Real.log_pow]
    norm_num
    apply (div_le_iff₀ (by have := Real.log_two_gt_d9; positivity)).mpr
    nlinarith [Real.log_two_gt_d9]

theorem main : H1 → H2 → OMA.R_oeis_a230243_R2.H1 := by
  intro one two n hn
  by_cases small : n < 128
  · exact smallCases n hn small
  let k := Nat.log 2 n
  let X := 2^k
  have lo : X ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hi : n < 2*X := by
    simpa only [pow_succ', X, k] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hk : 7 ≤ k := by
    by_contra! h
    have bound : 2^(k+1) ≤ 2^7 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ'] at bound
    change 2*X ≤ 128 at bound
    omega
  have dy := dyadic one two k X hk rfl
  have pos : 0 < Real.log (2*(X:ℝ)) :=
    Real.log_pos (by exact_mod_cast (show 1 < 2*X by omega))
  refine (interpolate (by exact_mod_cast (show 8 ≤ n by omega) : (8:ℝ) ≤ n)
    (by exact_mod_cast hi.le : (n:ℝ) ≤ 2*X)).trans ?_
  exact ((div_le_iff₀ (pow_pos pos 2)).mpr dy).trans (monotonePairs lo le_rfl)

end OMA.R_oeis_a230243_R2_H1_R1
