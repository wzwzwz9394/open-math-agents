import OMAReductions.R_oeis_a077085_R2

-- Step oeis-a077085.R2.H2
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A077085

/-!
# A forward invariant for φ(σ(x)+φ(x))

The divisor sum identity for φ gives σ(x)+φ(x) ≥ 2x. Each
prime p ≥ 13 satisfies p^30 ≤ (p-1)^31. Accounting once for
each exceptional prime, even if its exponent is large, gives a
global estimate n^30 ≤ C φ(n)^31. It certifies all x ≥ 35000.

Below 35000, a bit mask lists the additional even inputs needed
for closure. The finite check uses prime powers and exact integer
arithmetic. The mask need not be minimal.
-/

namespace OrbitBarrier
open Finset ArithmeticFunction OMA.S_oeis_a077085

theorem twice_le (x : ℕ) (hx : 0 < x) : 2*x ≤ sigma 1 x + x.totient := by
  have mem := Nat.mem_divisors_self x hx.ne'
  have aux : ∑ d ∈ x.divisors.erase x, d.totient ≤ ∑ d ∈ x.divisors.erase x, d :=
    Finset.sum_le_sum fun d _ => Nat.totient_le d
  have eq := Nat.sum_totient x
  rw [← Finset.add_sum_erase _ _ mem] at eq
  rw [sigma_one_apply, ← Finset.add_sum_erase _ _ mem]
  omega

private def weight (p : ℕ) : ℕ :=
  if p = 2 then 1073741824 else if p = 3 then 95876 else
  if p = 5 then 202 else if p = 7 then 17 else if p = 11 then 2 else 1

private theorem large_prime (p : ℕ) (hp : 13 ≤ p) :
    p^30 ≤ (p-1)^31 := by
  have a := Nat.pow_le_pow_left (show p*12 ≤ (p-1)*13 by omega) 30
  rw [mul_pow, mul_pow] at a
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 12^30 by decide)
  calc
    _ ≤ (p-1)^30*13^30 := a
    _ ≤ (p-1)^30*((p-1)*12^30) := by
      apply Nat.mul_le_mul_left
      exact (show 13^30 ≤ 12*12^30 by decide).trans
        (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by rw [← mul_assoc, ← pow_succ]

private theorem local_estimate (p : ℕ) (hp : Nat.Prime p) :
    p^30 ≤ weight p * (p-1)^31 := by
  by_cases e : p < 13
  · interval_cases p <;> first | exact (absurd hp (by decide)) | decide
  · have w : weight p = 1 := by unfold weight; split_ifs <;> omega
    rw [w,one_mul]
    exact large_prime p (by omega)

private theorem bound_weight (s : Finset ℕ) :
    (∏ p ∈ s, weight p) ≤ 1073741824*95876*202*17*2 := by
  let t : Finset ℕ := {2,3,5,7,11}
  have same : (∏ p ∈ s ∩ t, weight p) = ∏ p ∈ s, weight p := by
    apply Finset.prod_subset inter_subset_left
    intro p hp h
    have ht : p ∉ t := fun ht => h (mem_inter.mpr ⟨hp,ht⟩)
    simp [t] at ht
    unfold weight
    split_ifs <;> omega
  rw [← same]
  have le : (∏ p ∈ s ∩ t, weight p) ≤ ∏ p ∈ t, weight p :=
    Finset.prod_le_prod_of_subset_of_one_le' inter_subset_right
      (fun i _ _ => by unfold weight; split_ifs <;> decide)
  exact le.trans (by unfold t; decide +kernel)

theorem global_estimate (n : ℕ) (hn : 0 < n) :
    n^30 ≤ (1073741824*95876*202*17*2)*n.totient^31 := by
  let P := ∏ p ∈ n.primeFactors, p
  let Q := ∏ p ∈ n.primeFactors, (p-1)
  let C : ℕ := 1073741824*95876*202*17*2
  have step : P^30 ≤ C*Q^31 := by
    have ineq : (∏ p ∈ n.primeFactors, p^30) ≤
        ∏ p ∈ n.primeFactors, (weight p * (p-1)^31) :=
      prod_le_prod' fun p h => local_estimate p (Nat.mem_primeFactors.mp h).1
    rw [prod_mul_distrib,prod_pow,prod_pow] at ineq
    exact ineq.trans (Nat.mul_le_mul_right _ (bound_weight _))
  have dv : P ∣ n := Nat.prod_primeFactors_dvd n
  have den : 0 < n/P := Nat.div_pos (Nat.le_of_dvd hn dv) (Nat.pos_of_dvd_of_pos dv hn)
  calc
    n^30 = (n/P*P)^30 := by rw [Nat.div_mul_cancel dv]
    _ = (n/P)^30*P^30 := mul_pow _ _ _
    _ ≤ (n/P)^31 * (C*Q^31) :=
      Nat.mul_le_mul (by rw [show 31=30+1 by decide,pow_succ (n/P) 30]
                         exact Nat.le_mul_of_pos_right _ den) step
    _ = C*n.totient^31 := by
      rw [Nat.totient_eq_div_primeFactors_mul]
      change _ = C*(n/P*Q)^31
      rw [mul_pow]
      exact mul_left_comm _ _ _

theorem large_input (x : ℕ) (hx : 35000 ≤ x) : 12960 ≤ f x := by
  let m := sigma 1 x + x.totient
  have hm : 70000 ≤ m := (show 70000 ≤ 2*x by omega).trans (twice_le x (by omega))
  have h := global_estimate m (by omega)
  change 12960 ≤ m.totient
  by_contra! small
  have bad := (Nat.pow_le_pow_left hm 30).trans
    (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show m.totient ≤ 12959 by omega) 31)))
  exact absurd bad (by decide)

-- The factorial shortcut is adapted from xor2k's A365740.R1.H2.
-- It suffices to try factors up to 400 on the indicated range.
private def divisor (n : ℕ) : ℕ :=
  if n > 400 ∧ n.gcd (Nat.factorial 400) = 1 then n else n.minFac

private theorem divisor_eq {n : ℕ} (h : n ≤ 160000) : divisor n = n.minFac := by
  unfold divisor
  split
  · rename_i hyp
    obtain ⟨hn,hg⟩ := hyp
    rw [← Nat.coprime_iff_gcd_eq_one, Nat.coprime_factorial_iff (by omega : n ≠ 1)] at hg
    have prime : n.Prime := by
      by_contra bad
      have u := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega : 0 < n) bad)
      have v : n.sqrt < 401 := Nat.sqrt_lt.mpr (by omega)
      omega
    exact prime.minFac_eq.symm
  · rfl

private def evalPhi : ℕ → ℕ → ℕ
  | 0, n => n
  | k+1, n =>
    if n ≤ 1 then n else
    let p := divisor n
    let m := n/p
    (if m%p = 0 then p else p-1) * evalPhi k m

private theorem evalPhi_eq (k n : ℕ) (h : n ≤ 160000) (b : n < 2^k) :
    evalPhi k n = n.totient := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by norm_num at b; omega
    simp [this, evalPhi]
  | succ k ih =>
    rw [evalPhi]
    split
    · interval_cases n <;> simp
    · rename_i hn
      rw [divisor_eq h]
      dsimp only
      have hp := Nat.minFac_prime (show n ≠ 1 by omega)
      have hm : n/n.minFac < 2^k := by
        rw [pow_succ] at b
        exact (Nat.div_lt_iff_lt_mul hp.pos).mpr
          (lt_of_lt_of_le b (Nat.mul_le_mul_left _ hp.two_le))
      rw [ih _ ((Nat.div_le_self n n.minFac).trans h) hm]
      have prod := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      split
      · rename_i he
        rw [← Nat.totient_mul_of_prime_of_dvd hp (Nat.dvd_of_mod_eq_zero he), prod]
      · rename_i he
        rw [← Nat.totient_mul_of_prime_of_not_dvd hp (mt Nat.mod_eq_zero_of_dvd he), prod]


private def fastPhi (n : ℕ) : ℕ :=
  if n ≤ 160000 then evalPhi 18 n else n.totient

private theorem fastPhi_eq (n : ℕ) : fastPhi n = n.totient := by
  unfold fastPhi
  split
  · exact evalPhi_eq _ _ (by assumption) (by omega)
  · rfl

/-- Evaluate σ and φ simultaneously on p^(k+1) * n. The recursion
removes at least a factor of two from n on each call. -/
private def pair : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, _ => (0,0)
  | fuel+1, p, k, n =>
    if n%p = 0 then pair fuel p (k+1) (n/p)
    else
      let s := (p^(k+2)-1)/(p-1)
      let t := p^k*(p-1)
      if n = 1 then (s,t)
      else
        let q := divisor n
        let r := pair fuel q 0 (n/q)
        (s*r.1,t*r.2)

private theorem pair_spec (fuel p k n : ℕ) (hp : p.Prime) (hn : 0 < n)
    (cap : n ≤ 160000) (small : n < 2^fuel) :
    pair fuel p k n = (sigma 1 (p^(k+1)*n), Nat.totient (p^(k+1)*n)) := by
  induction fuel generalizing p k n with
  | zero => simp at small; omega
  | succ fuel ih =>
    have next (q : ℕ) (hq : Nat.Prime q) (hd : q ∣ n) (a : ℕ) :=
      ih q a (n/q) hq (Nat.div_pos (Nat.le_of_dvd hn hd) hq.pos)
        ((Nat.div_le_self n q).trans cap)
        (by rw [pow_succ] at small
            exact (Nat.div_lt_iff_lt_mul hq.pos).mpr
              (lt_of_lt_of_le small (Nat.mul_le_mul_left _ hq.two_le)))
    rw [pair]
    split
    · rename_i dv
      have dvd := Nat.dvd_of_mod_eq_zero dv
      rw [next p hp dvd (k+1), pow_succ p (k+1), mul_assoc, Nat.mul_div_cancel' dvd]
    · rename_i nd
      dsimp only
      have cp := (hp.coprime_iff_not_dvd.mpr (mt Nat.mod_eq_zero_of_dvd nd)).pow_left (k+1)
      rw [isMultiplicative_sigma.map_mul_of_coprime cp, Nat.totient_mul cp,
        sigma_one_apply_prime_pow hp, Nat.geomSum_eq hp.two_le,
        Nat.totient_prime_pow_succ hp]
      split
      · rename_i he
        subst n
        simp
      · rename_i hi
        rw [divisor_eq cap]
        rw [next n.minFac (Nat.minFac_prime hi) (Nat.minFac_dvd n) 0, pow_one,
          Nat.mul_div_cancel' (Nat.minFac_dvd n)]

private def advanceEven (i : ℕ) : ℕ :=
  let u := pair 15 2 0 i
  fastPhi (u.1+u.2)

private theorem advanceEven_eq (i : ℕ) (hi : 0 < i) (hib : i < 17500) :
    advanceEven i = f (2*i) := by
  have e := pair_spec 15 2 0 i Nat.prime_two hi (by omega) (by omega)
  unfold advanceEven
  rw [e]
  dsimp only
  rw [fastPhi_eq,pow_one]
  rfl

-- Bit j represents the even input 5000 + 2j.
private def bits : ℕ :=
  0x1111101010105110101101110110140004101110100100100011105800100500101001104110115101100102101101101010100000111115100004104011101004101110111010100110110100104010105111101114100100110111101114101111014100100000111101104010100110100010105100101115001010121110001100100110101000100110104100100111100100100010101010041110001101100104111100101010101110111000005000100000000010100101501000100110151001101015101100111000100100110000100010101110000104140100101000100010101100104000100100100110100110100100105000104004101115105000001100101014000001100100001000100000101000100000111000100010101100000000101000100000101000100010001000100000100000100000001000100100000000900000101000001100001000100000101100100000100000000000110010100110004000000000101100100000100000100000000000000000000000100000000000100000000000100000100000000000000000100000000000000000000000100000000000100000000000000000000000000000000000100000000000000010000000000000000000000000000000100000000000000000000010000000000000100000000000

private def marked (x : ℕ) : Bool :=
  decide (5000 ≤ x) && bits.testBit (x/2-2500)

private def pass (i : ℕ) : Bool :=
  if 12960 ≤ 2*i ∨ marked (2*i) = true then
    let y := advanceEven i
    (decide (12960 ≤ y) || marked y) && decide (2*i < 12982 → y ≠ 2*i)
  else true

private def test (start count : ℕ) : Bool :=
  (List.range count).all fun j => pass (start+j)

private theorem test_join (s a b : ℕ) (h : test s a = true) (k : test (s+a) b = true) :
    test s (a+b) = true := by
  rw [test, List.all_eq_true]
  intro i hi
  have bound := List.mem_range.mp hi
  by_cases e : i < a
  · exact List.all_eq_true.mp h i (List.mem_range.mpr e)
  · have v := List.all_eq_true.mp k (i-a) (List.mem_range.mpr (by omega))
    rwa [show s+a+(i-a) = s+i by omega] at v


set_option maxHeartbeats 0 in
private theorem part2500_117 : test 2500 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part2617_117 : test 2617 117 = true := by decide +kernel

private theorem part2500_234 : test 2500 234 = true :=
  test_join 2500 117 117 part2500_117 part2617_117

set_option maxHeartbeats 0 in
private theorem part2734_117 : test 2734 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part2851_117 : test 2851 117 = true := by decide +kernel

private theorem part2734_234 : test 2734 234 = true :=
  test_join 2734 117 117 part2734_117 part2851_117

private theorem part2500_468 : test 2500 468 = true :=
  test_join 2500 234 234 part2500_234 part2734_234

set_option maxHeartbeats 0 in
private theorem part2968_117 : test 2968 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part3085_117 : test 3085 117 = true := by decide +kernel

private theorem part2968_234 : test 2968 234 = true :=
  test_join 2968 117 117 part2968_117 part3085_117

set_option maxHeartbeats 0 in
private theorem part3202_117 : test 3202 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part3319_118 : test 3319 118 = true := by decide +kernel

private theorem part3202_235 : test 3202 235 = true :=
  test_join 3202 117 118 part3202_117 part3319_118

private theorem part2968_469 : test 2968 469 = true :=
  test_join 2968 234 235 part2968_234 part3202_235

private theorem part2500_937 : test 2500 937 = true :=
  test_join 2500 468 469 part2500_468 part2968_469

set_option maxHeartbeats 0 in
private theorem part3437_117 : test 3437 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part3554_117 : test 3554 117 = true := by decide +kernel

private theorem part3437_234 : test 3437 234 = true :=
  test_join 3437 117 117 part3437_117 part3554_117

set_option maxHeartbeats 0 in
private theorem part3671_117 : test 3671 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part3788_118 : test 3788 118 = true := by decide +kernel

private theorem part3671_235 : test 3671 235 = true :=
  test_join 3671 117 118 part3671_117 part3788_118

private theorem part3437_469 : test 3437 469 = true :=
  test_join 3437 234 235 part3437_234 part3671_235

set_option maxHeartbeats 0 in
private theorem part3906_117 : test 3906 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part4023_117 : test 4023 117 = true := by decide +kernel

private theorem part3906_234 : test 3906 234 = true :=
  test_join 3906 117 117 part3906_117 part4023_117

set_option maxHeartbeats 0 in
private theorem part4140_117 : test 4140 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part4257_118 : test 4257 118 = true := by decide +kernel

private theorem part4140_235 : test 4140 235 = true :=
  test_join 4140 117 118 part4140_117 part4257_118

private theorem part3906_469 : test 3906 469 = true :=
  test_join 3906 234 235 part3906_234 part4140_235

private theorem part3437_938 : test 3437 938 = true :=
  test_join 3437 469 469 part3437_469 part3906_469

private theorem part2500_1875 : test 2500 1875 = true :=
  test_join 2500 937 938 part2500_937 part3437_938

set_option maxHeartbeats 0 in
private theorem part4375_117 : test 4375 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part4492_117 : test 4492 117 = true := by decide +kernel

private theorem part4375_234 : test 4375 234 = true :=
  test_join 4375 117 117 part4375_117 part4492_117

set_option maxHeartbeats 0 in
private theorem part4609_117 : test 4609 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part4726_117 : test 4726 117 = true := by decide +kernel

private theorem part4609_234 : test 4609 234 = true :=
  test_join 4609 117 117 part4609_117 part4726_117

private theorem part4375_468 : test 4375 468 = true :=
  test_join 4375 234 234 part4375_234 part4609_234

set_option maxHeartbeats 0 in
private theorem part4843_117 : test 4843 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part4960_117 : test 4960 117 = true := by decide +kernel

private theorem part4843_234 : test 4843 234 = true :=
  test_join 4843 117 117 part4843_117 part4960_117

set_option maxHeartbeats 0 in
private theorem part5077_117 : test 5077 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part5194_118 : test 5194 118 = true := by decide +kernel

private theorem part5077_235 : test 5077 235 = true :=
  test_join 5077 117 118 part5077_117 part5194_118

private theorem part4843_469 : test 4843 469 = true :=
  test_join 4843 234 235 part4843_234 part5077_235

private theorem part4375_937 : test 4375 937 = true :=
  test_join 4375 468 469 part4375_468 part4843_469

set_option maxHeartbeats 0 in
private theorem part5312_117 : test 5312 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part5429_117 : test 5429 117 = true := by decide +kernel

private theorem part5312_234 : test 5312 234 = true :=
  test_join 5312 117 117 part5312_117 part5429_117

set_option maxHeartbeats 0 in
private theorem part5546_117 : test 5546 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part5663_118 : test 5663 118 = true := by decide +kernel

private theorem part5546_235 : test 5546 235 = true :=
  test_join 5546 117 118 part5546_117 part5663_118

private theorem part5312_469 : test 5312 469 = true :=
  test_join 5312 234 235 part5312_234 part5546_235

set_option maxHeartbeats 0 in
private theorem part5781_117 : test 5781 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part5898_117 : test 5898 117 = true := by decide +kernel

private theorem part5781_234 : test 5781 234 = true :=
  test_join 5781 117 117 part5781_117 part5898_117

set_option maxHeartbeats 0 in
private theorem part6015_117 : test 6015 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part6132_118 : test 6132 118 = true := by decide +kernel

private theorem part6015_235 : test 6015 235 = true :=
  test_join 6015 117 118 part6015_117 part6132_118

private theorem part5781_469 : test 5781 469 = true :=
  test_join 5781 234 235 part5781_234 part6015_235

private theorem part5312_938 : test 5312 938 = true :=
  test_join 5312 469 469 part5312_469 part5781_469

private theorem part4375_1875 : test 4375 1875 = true :=
  test_join 4375 937 938 part4375_937 part5312_938

private theorem part2500_3750 : test 2500 3750 = true :=
  test_join 2500 1875 1875 part2500_1875 part4375_1875

set_option maxHeartbeats 0 in
private theorem part6250_117 : test 6250 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part6367_117 : test 6367 117 = true := by decide +kernel

private theorem part6250_234 : test 6250 234 = true :=
  test_join 6250 117 117 part6250_117 part6367_117

set_option maxHeartbeats 0 in
private theorem part6484_117 : test 6484 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part6601_117 : test 6601 117 = true := by decide +kernel

private theorem part6484_234 : test 6484 234 = true :=
  test_join 6484 117 117 part6484_117 part6601_117

private theorem part6250_468 : test 6250 468 = true :=
  test_join 6250 234 234 part6250_234 part6484_234

set_option maxHeartbeats 0 in
private theorem part6718_117 : test 6718 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part6835_117 : test 6835 117 = true := by decide +kernel

private theorem part6718_234 : test 6718 234 = true :=
  test_join 6718 117 117 part6718_117 part6835_117

set_option maxHeartbeats 0 in
private theorem part6952_117 : test 6952 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part7069_118 : test 7069 118 = true := by decide +kernel

private theorem part6952_235 : test 6952 235 = true :=
  test_join 6952 117 118 part6952_117 part7069_118

private theorem part6718_469 : test 6718 469 = true :=
  test_join 6718 234 235 part6718_234 part6952_235

private theorem part6250_937 : test 6250 937 = true :=
  test_join 6250 468 469 part6250_468 part6718_469

set_option maxHeartbeats 0 in
private theorem part7187_117 : test 7187 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part7304_117 : test 7304 117 = true := by decide +kernel

private theorem part7187_234 : test 7187 234 = true :=
  test_join 7187 117 117 part7187_117 part7304_117

set_option maxHeartbeats 0 in
private theorem part7421_117 : test 7421 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part7538_118 : test 7538 118 = true := by decide +kernel

private theorem part7421_235 : test 7421 235 = true :=
  test_join 7421 117 118 part7421_117 part7538_118

private theorem part7187_469 : test 7187 469 = true :=
  test_join 7187 234 235 part7187_234 part7421_235

set_option maxHeartbeats 0 in
private theorem part7656_117 : test 7656 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part7773_117 : test 7773 117 = true := by decide +kernel

private theorem part7656_234 : test 7656 234 = true :=
  test_join 7656 117 117 part7656_117 part7773_117

set_option maxHeartbeats 0 in
private theorem part7890_117 : test 7890 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part8007_118 : test 8007 118 = true := by decide +kernel

private theorem part7890_235 : test 7890 235 = true :=
  test_join 7890 117 118 part7890_117 part8007_118

private theorem part7656_469 : test 7656 469 = true :=
  test_join 7656 234 235 part7656_234 part7890_235

private theorem part7187_938 : test 7187 938 = true :=
  test_join 7187 469 469 part7187_469 part7656_469

private theorem part6250_1875 : test 6250 1875 = true :=
  test_join 6250 937 938 part6250_937 part7187_938

set_option maxHeartbeats 0 in
private theorem part8125_117 : test 8125 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part8242_117 : test 8242 117 = true := by decide +kernel

private theorem part8125_234 : test 8125 234 = true :=
  test_join 8125 117 117 part8125_117 part8242_117

set_option maxHeartbeats 0 in
private theorem part8359_117 : test 8359 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part8476_117 : test 8476 117 = true := by decide +kernel

private theorem part8359_234 : test 8359 234 = true :=
  test_join 8359 117 117 part8359_117 part8476_117

private theorem part8125_468 : test 8125 468 = true :=
  test_join 8125 234 234 part8125_234 part8359_234

set_option maxHeartbeats 0 in
private theorem part8593_117 : test 8593 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part8710_117 : test 8710 117 = true := by decide +kernel

private theorem part8593_234 : test 8593 234 = true :=
  test_join 8593 117 117 part8593_117 part8710_117

set_option maxHeartbeats 0 in
private theorem part8827_117 : test 8827 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part8944_118 : test 8944 118 = true := by decide +kernel

private theorem part8827_235 : test 8827 235 = true :=
  test_join 8827 117 118 part8827_117 part8944_118

private theorem part8593_469 : test 8593 469 = true :=
  test_join 8593 234 235 part8593_234 part8827_235

private theorem part8125_937 : test 8125 937 = true :=
  test_join 8125 468 469 part8125_468 part8593_469

set_option maxHeartbeats 0 in
private theorem part9062_117 : test 9062 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part9179_117 : test 9179 117 = true := by decide +kernel

private theorem part9062_234 : test 9062 234 = true :=
  test_join 9062 117 117 part9062_117 part9179_117

set_option maxHeartbeats 0 in
private theorem part9296_117 : test 9296 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part9413_118 : test 9413 118 = true := by decide +kernel

private theorem part9296_235 : test 9296 235 = true :=
  test_join 9296 117 118 part9296_117 part9413_118

private theorem part9062_469 : test 9062 469 = true :=
  test_join 9062 234 235 part9062_234 part9296_235

set_option maxHeartbeats 0 in
private theorem part9531_117 : test 9531 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part9648_117 : test 9648 117 = true := by decide +kernel

private theorem part9531_234 : test 9531 234 = true :=
  test_join 9531 117 117 part9531_117 part9648_117

set_option maxHeartbeats 0 in
private theorem part9765_117 : test 9765 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part9882_118 : test 9882 118 = true := by decide +kernel

private theorem part9765_235 : test 9765 235 = true :=
  test_join 9765 117 118 part9765_117 part9882_118

private theorem part9531_469 : test 9531 469 = true :=
  test_join 9531 234 235 part9531_234 part9765_235

private theorem part9062_938 : test 9062 938 = true :=
  test_join 9062 469 469 part9062_469 part9531_469

private theorem part8125_1875 : test 8125 1875 = true :=
  test_join 8125 937 938 part8125_937 part9062_938

private theorem part6250_3750 : test 6250 3750 = true :=
  test_join 6250 1875 1875 part6250_1875 part8125_1875

private theorem part2500_7500 : test 2500 7500 = true :=
  test_join 2500 3750 3750 part2500_3750 part6250_3750

set_option maxHeartbeats 0 in
private theorem part10000_117 : test 10000 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part10117_117 : test 10117 117 = true := by decide +kernel

private theorem part10000_234 : test 10000 234 = true :=
  test_join 10000 117 117 part10000_117 part10117_117

set_option maxHeartbeats 0 in
private theorem part10234_117 : test 10234 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part10351_117 : test 10351 117 = true := by decide +kernel

private theorem part10234_234 : test 10234 234 = true :=
  test_join 10234 117 117 part10234_117 part10351_117

private theorem part10000_468 : test 10000 468 = true :=
  test_join 10000 234 234 part10000_234 part10234_234

set_option maxHeartbeats 0 in
private theorem part10468_117 : test 10468 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part10585_117 : test 10585 117 = true := by decide +kernel

private theorem part10468_234 : test 10468 234 = true :=
  test_join 10468 117 117 part10468_117 part10585_117

set_option maxHeartbeats 0 in
private theorem part10702_117 : test 10702 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part10819_118 : test 10819 118 = true := by decide +kernel

private theorem part10702_235 : test 10702 235 = true :=
  test_join 10702 117 118 part10702_117 part10819_118

private theorem part10468_469 : test 10468 469 = true :=
  test_join 10468 234 235 part10468_234 part10702_235

private theorem part10000_937 : test 10000 937 = true :=
  test_join 10000 468 469 part10000_468 part10468_469

set_option maxHeartbeats 0 in
private theorem part10937_117 : test 10937 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part11054_117 : test 11054 117 = true := by decide +kernel

private theorem part10937_234 : test 10937 234 = true :=
  test_join 10937 117 117 part10937_117 part11054_117

set_option maxHeartbeats 0 in
private theorem part11171_117 : test 11171 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part11288_118 : test 11288 118 = true := by decide +kernel

private theorem part11171_235 : test 11171 235 = true :=
  test_join 11171 117 118 part11171_117 part11288_118

private theorem part10937_469 : test 10937 469 = true :=
  test_join 10937 234 235 part10937_234 part11171_235

set_option maxHeartbeats 0 in
private theorem part11406_117 : test 11406 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part11523_117 : test 11523 117 = true := by decide +kernel

private theorem part11406_234 : test 11406 234 = true :=
  test_join 11406 117 117 part11406_117 part11523_117

set_option maxHeartbeats 0 in
private theorem part11640_117 : test 11640 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part11757_118 : test 11757 118 = true := by decide +kernel

private theorem part11640_235 : test 11640 235 = true :=
  test_join 11640 117 118 part11640_117 part11757_118

private theorem part11406_469 : test 11406 469 = true :=
  test_join 11406 234 235 part11406_234 part11640_235

private theorem part10937_938 : test 10937 938 = true :=
  test_join 10937 469 469 part10937_469 part11406_469

private theorem part10000_1875 : test 10000 1875 = true :=
  test_join 10000 937 938 part10000_937 part10937_938

set_option maxHeartbeats 0 in
private theorem part11875_117 : test 11875 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part11992_117 : test 11992 117 = true := by decide +kernel

private theorem part11875_234 : test 11875 234 = true :=
  test_join 11875 117 117 part11875_117 part11992_117

set_option maxHeartbeats 0 in
private theorem part12109_117 : test 12109 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part12226_117 : test 12226 117 = true := by decide +kernel

private theorem part12109_234 : test 12109 234 = true :=
  test_join 12109 117 117 part12109_117 part12226_117

private theorem part11875_468 : test 11875 468 = true :=
  test_join 11875 234 234 part11875_234 part12109_234

set_option maxHeartbeats 0 in
private theorem part12343_117 : test 12343 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part12460_117 : test 12460 117 = true := by decide +kernel

private theorem part12343_234 : test 12343 234 = true :=
  test_join 12343 117 117 part12343_117 part12460_117

set_option maxHeartbeats 0 in
private theorem part12577_117 : test 12577 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part12694_118 : test 12694 118 = true := by decide +kernel

private theorem part12577_235 : test 12577 235 = true :=
  test_join 12577 117 118 part12577_117 part12694_118

private theorem part12343_469 : test 12343 469 = true :=
  test_join 12343 234 235 part12343_234 part12577_235

private theorem part11875_937 : test 11875 937 = true :=
  test_join 11875 468 469 part11875_468 part12343_469

set_option maxHeartbeats 0 in
private theorem part12812_117 : test 12812 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part12929_117 : test 12929 117 = true := by decide +kernel

private theorem part12812_234 : test 12812 234 = true :=
  test_join 12812 117 117 part12812_117 part12929_117

set_option maxHeartbeats 0 in
private theorem part13046_117 : test 13046 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part13163_118 : test 13163 118 = true := by decide +kernel

private theorem part13046_235 : test 13046 235 = true :=
  test_join 13046 117 118 part13046_117 part13163_118

private theorem part12812_469 : test 12812 469 = true :=
  test_join 12812 234 235 part12812_234 part13046_235

set_option maxHeartbeats 0 in
private theorem part13281_117 : test 13281 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part13398_117 : test 13398 117 = true := by decide +kernel

private theorem part13281_234 : test 13281 234 = true :=
  test_join 13281 117 117 part13281_117 part13398_117

set_option maxHeartbeats 0 in
private theorem part13515_117 : test 13515 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part13632_118 : test 13632 118 = true := by decide +kernel

private theorem part13515_235 : test 13515 235 = true :=
  test_join 13515 117 118 part13515_117 part13632_118

private theorem part13281_469 : test 13281 469 = true :=
  test_join 13281 234 235 part13281_234 part13515_235

private theorem part12812_938 : test 12812 938 = true :=
  test_join 12812 469 469 part12812_469 part13281_469

private theorem part11875_1875 : test 11875 1875 = true :=
  test_join 11875 937 938 part11875_937 part12812_938

private theorem part10000_3750 : test 10000 3750 = true :=
  test_join 10000 1875 1875 part10000_1875 part11875_1875

set_option maxHeartbeats 0 in
private theorem part13750_117 : test 13750 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part13867_117 : test 13867 117 = true := by decide +kernel

private theorem part13750_234 : test 13750 234 = true :=
  test_join 13750 117 117 part13750_117 part13867_117

set_option maxHeartbeats 0 in
private theorem part13984_117 : test 13984 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part14101_117 : test 14101 117 = true := by decide +kernel

private theorem part13984_234 : test 13984 234 = true :=
  test_join 13984 117 117 part13984_117 part14101_117

private theorem part13750_468 : test 13750 468 = true :=
  test_join 13750 234 234 part13750_234 part13984_234

set_option maxHeartbeats 0 in
private theorem part14218_117 : test 14218 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part14335_117 : test 14335 117 = true := by decide +kernel

private theorem part14218_234 : test 14218 234 = true :=
  test_join 14218 117 117 part14218_117 part14335_117

set_option maxHeartbeats 0 in
private theorem part14452_117 : test 14452 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part14569_118 : test 14569 118 = true := by decide +kernel

private theorem part14452_235 : test 14452 235 = true :=
  test_join 14452 117 118 part14452_117 part14569_118

private theorem part14218_469 : test 14218 469 = true :=
  test_join 14218 234 235 part14218_234 part14452_235

private theorem part13750_937 : test 13750 937 = true :=
  test_join 13750 468 469 part13750_468 part14218_469

set_option maxHeartbeats 0 in
private theorem part14687_117 : test 14687 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part14804_117 : test 14804 117 = true := by decide +kernel

private theorem part14687_234 : test 14687 234 = true :=
  test_join 14687 117 117 part14687_117 part14804_117

set_option maxHeartbeats 0 in
private theorem part14921_117 : test 14921 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part15038_118 : test 15038 118 = true := by decide +kernel

private theorem part14921_235 : test 14921 235 = true :=
  test_join 14921 117 118 part14921_117 part15038_118

private theorem part14687_469 : test 14687 469 = true :=
  test_join 14687 234 235 part14687_234 part14921_235

set_option maxHeartbeats 0 in
private theorem part15156_117 : test 15156 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part15273_117 : test 15273 117 = true := by decide +kernel

private theorem part15156_234 : test 15156 234 = true :=
  test_join 15156 117 117 part15156_117 part15273_117

set_option maxHeartbeats 0 in
private theorem part15390_117 : test 15390 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part15507_118 : test 15507 118 = true := by decide +kernel

private theorem part15390_235 : test 15390 235 = true :=
  test_join 15390 117 118 part15390_117 part15507_118

private theorem part15156_469 : test 15156 469 = true :=
  test_join 15156 234 235 part15156_234 part15390_235

private theorem part14687_938 : test 14687 938 = true :=
  test_join 14687 469 469 part14687_469 part15156_469

private theorem part13750_1875 : test 13750 1875 = true :=
  test_join 13750 937 938 part13750_937 part14687_938

set_option maxHeartbeats 0 in
private theorem part15625_117 : test 15625 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part15742_117 : test 15742 117 = true := by decide +kernel

private theorem part15625_234 : test 15625 234 = true :=
  test_join 15625 117 117 part15625_117 part15742_117

set_option maxHeartbeats 0 in
private theorem part15859_117 : test 15859 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part15976_117 : test 15976 117 = true := by decide +kernel

private theorem part15859_234 : test 15859 234 = true :=
  test_join 15859 117 117 part15859_117 part15976_117

private theorem part15625_468 : test 15625 468 = true :=
  test_join 15625 234 234 part15625_234 part15859_234

set_option maxHeartbeats 0 in
private theorem part16093_117 : test 16093 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part16210_117 : test 16210 117 = true := by decide +kernel

private theorem part16093_234 : test 16093 234 = true :=
  test_join 16093 117 117 part16093_117 part16210_117

set_option maxHeartbeats 0 in
private theorem part16327_117 : test 16327 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part16444_118 : test 16444 118 = true := by decide +kernel

private theorem part16327_235 : test 16327 235 = true :=
  test_join 16327 117 118 part16327_117 part16444_118

private theorem part16093_469 : test 16093 469 = true :=
  test_join 16093 234 235 part16093_234 part16327_235

private theorem part15625_937 : test 15625 937 = true :=
  test_join 15625 468 469 part15625_468 part16093_469

set_option maxHeartbeats 0 in
private theorem part16562_117 : test 16562 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part16679_117 : test 16679 117 = true := by decide +kernel

private theorem part16562_234 : test 16562 234 = true :=
  test_join 16562 117 117 part16562_117 part16679_117

set_option maxHeartbeats 0 in
private theorem part16796_117 : test 16796 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part16913_118 : test 16913 118 = true := by decide +kernel

private theorem part16796_235 : test 16796 235 = true :=
  test_join 16796 117 118 part16796_117 part16913_118

private theorem part16562_469 : test 16562 469 = true :=
  test_join 16562 234 235 part16562_234 part16796_235

set_option maxHeartbeats 0 in
private theorem part17031_117 : test 17031 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part17148_117 : test 17148 117 = true := by decide +kernel

private theorem part17031_234 : test 17031 234 = true :=
  test_join 17031 117 117 part17031_117 part17148_117

set_option maxHeartbeats 0 in
private theorem part17265_117 : test 17265 117 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem part17382_118 : test 17382 118 = true := by decide +kernel

private theorem part17265_235 : test 17265 235 = true :=
  test_join 17265 117 118 part17265_117 part17382_118

private theorem part17031_469 : test 17031 469 = true :=
  test_join 17031 234 235 part17031_234 part17265_235

private theorem part16562_938 : test 16562 938 = true :=
  test_join 16562 469 469 part16562_469 part17031_469

private theorem part15625_1875 : test 15625 1875 = true :=
  test_join 15625 937 938 part15625_937 part16562_938

private theorem part13750_3750 : test 13750 3750 = true :=
  test_join 13750 1875 1875 part13750_1875 part15625_1875

private theorem part10000_7500 : test 10000 7500 = true :=
  test_join 10000 3750 3750 part10000_3750 part13750_3750

private theorem part2500_15000 : test 2500 15000 = true :=
  test_join 2500 7500 7500 part2500_7500 part10000_7500

private theorem certificate : test 2500 15000 = true := part2500_15000

/-- The exclusion endpoint cannot be increased. -/
theorem endpoint : f 12982 = 12982 := by
  have e := advanceEven_eq 6491 (by decide) (by decide)
  rw [show 12982 = 2*6491 by decide, ← e]
  decide +kernel

private theorem tested (i : ℕ) (lo : 2500 ≤ i) (hi : i < 17500)
    (active : 12960 ≤ 2*i ∨ marked (2*i) = true) :
    (12960 ≤ f (2*i) ∨ marked (f (2*i)) = true) ∧ (2*i < 12982 → f (2*i) ≠ 2*i) := by
  have t := List.all_eq_true.mp certificate (i-2500) (List.mem_range.mpr (by omega))
  rw [show 2500+(i-2500) = i by omega, pass, if_pos active] at t
  dsimp only at t
  rw [advanceEven_eq i (by omega) hi] at t
  simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using t

private theorem barrier : OMA.R_oeis_a077085_R2.H2 := by
  let W := (range 12960).filter (fun x => marked x)
  refine ⟨W, ?_⟩
  intro x ev good
  have info : 5000 ≤ x ∧ (12960 ≤ x ∨ marked x = true) := by
    rcases good with g | g
    · exact ⟨by omega, Or.inl g⟩
    · have m := (mem_filter.mp g).2
      exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp m).1, Or.inr m⟩
  have low := info.1
  have strong := twice_le x (by omega)
  refine ⟨Nat.totient_even (by omega : 2 < sigma 1 x + x.totient), ?_⟩
  by_cases bound : 35000 ≤ x
  · exact ⟨Or.inl (large_input _ bound), fun h => by omega⟩
  obtain ⟨i,hi⟩ := ev
  rw [← two_mul] at hi
  subst x
  obtain ⟨hit,step⟩ := tested i (by omega) (by omega) info.2
  refine ⟨?_,step⟩
  by_cases h : 12960 ≤ f (2*i)
  · exact Or.inl h
  · exact Or.inr (mem_filter.mpr ⟨mem_range.mpr (by omega),hit.resolve_left h⟩)

end OrbitBarrier

theorem OMA.solution : OMA.R_oeis_a077085_R2.H2 := by
  exact OrbitBarrier.barrier

