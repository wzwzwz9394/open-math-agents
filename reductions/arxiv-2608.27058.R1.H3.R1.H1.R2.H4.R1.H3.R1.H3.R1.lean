import OMAReductions.R_arxiv_2608_27058_R1_H3_R1_H1_R2_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R2_H4_R1_H3_R1_H3_R1

open Finset

private def powerSum (m n : ℕ) : ℤ :=
  ((List.range m).map fun i => (-1 : ℤ) ^ (i + 1) * ((i + 1 : ℕ) : ℤ) ^ n).sum

private theorem cast_powerSum (q m n : ℕ) :
    (powerSum m n : ZMod q) =
      ∑ i ∈ range m, (-1 : ZMod q) ^ (i + 1) * ((i + 1 : ℕ) : ZMod q) ^ n := by
  induction m with
  | zero => simp [powerSum]
  | succ m ih =>
    rw [powerSum, List.range_succ, List.map_append, List.sum_append, ← powerSum,
      Int.cast_add, ih, sum_range_succ]
    simp

private def base (p n : ℕ) : ℤ := powerSum (p / 2) n


private theorem signed_telescoping {R : Type*} [CommRing R] (m n : ℕ) :
    (∑ i ∈ range m, (-1 : R) ^ (i + 1) *
      ((2 * ((i + 1 : ℕ) : R) + 1) ^ n + (2 * ((i + 1 : ℕ) : R) - 1) ^ n)) =
      (-1 : R) ^ m * (2 * (m : R) + 1) ^ n - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.cast_succ,
      show 2 * ((m : R) + 1) - 1 = 2 * (m : R) + 1 by ring, pow_succ (-1 : R)]
    ring

private theorem paired_binomial {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (x + 1) ^ n + (x - 1) ^ n =
      ∑ k ∈ range (n + 1), (1 + (-1 : R) ^ k) * (n.choose k : R) * x ^ (n - k) := by
  rw [sub_eq_add_neg, add_comm x, add_comm x (-1 : R),
    add_pow (1 : R) x, add_pow (-1 : R) x, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  simp only [one_pow]
  ring

private def halfScaled {R : Type*} [CommRing R] (m n : ℕ) : R :=
  ∑ i ∈ range m, (-1 : R) ^ (i + 1) * (2 * ((i + 1 : ℕ) : R)) ^ n

private theorem half_convolution {R : Type*} [CommRing R] (m n : ℕ) :
    (∑ k ∈ range (n + 1), (1 + (-1 : R) ^ k) * (n.choose k : R) * halfScaled m (n - k)) =
      (-1 : R) ^ m * (2 * (m : R) + 1) ^ n - 1 := by
  rw [← signed_telescoping]
  simp only [paired_binomial, halfScaled, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  ring

private theorem half_convolution_mod (p n : ℕ) (ho : Odd p) (hn : n ≠ 0) :
    (∑ k ∈ range (n + 1), (1 + (-1 : ZMod p) ^ k) * (n.choose k : ZMod p) *
      halfScaled (p / 2) (n - k)) = -1 := by
  rw [half_convolution]
  have hp : (2 : ZMod p) * ((p / 2 : ℕ) : ZMod p) + 1 = 0 := by
    have h : 2 * (p / 2) + 1 = p := by obtain ⟨m, hm⟩ := ho; omega
    exact_mod_cast (show ((2 * (p / 2) + 1 : ℕ) : ZMod p) = 0 by rw [h, ZMod.natCast_self])
  rw [hp, zero_pow hn, mul_zero, zero_sub]
private def referenceSign (b : Bool) : ℤ := if b then 1 else -1

private def binomialConvolution {R : Type*} [CommRing R] (f : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ range (n + 1), (1 + (-1 : R) ^ k) * (n.choose k : R) * f (n - k)

/-- Integer coefficients of the binomial recurrence for the alternating half-sum. -/
private def coefficient (b : Bool) : ℕ → ℤ
  | 0 => referenceSign b - 1
  | n + 1 =>
    -1 - ∑ i : Fin (n + 1),
      (if Even (i.val + 1) then (((n + 1).choose (i.val + 1) : ℕ) : ℤ) else 0) *
        coefficient b (n - i.val)
termination_by n => n
decreasing_by omega

private theorem coefficient_convolution (b : Bool) (n : ℕ) :
    binomialConvolution (coefficient b) n = if n = 0 then 2 * (referenceSign b - 1) else -2 := by
  cases n with
  | zero => simp [binomialConvolution, coefficient, two_mul]
  | succ n =>
    rw [binomialConvolution, sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, mul_one,
      one_add_one_eq_two, Nat.succ_ne_zero, if_false]
    nth_rw 1 [coefficient]
    rw [← Fin.sum_univ_eq_sum_range]
    have h (i : Fin (n + 1)) :
        (1 + (-1 : ℤ) ^ (i.val + 1)) * ((n + 1).choose (i.val + 1) : ℤ) *
          coefficient b (n + 1 - (i.val + 1)) =
        2 * ((if Even (i.val + 1) then ((n + 1).choose (i.val + 1) : ℤ) else 0) *
          coefficient b (n - i.val)) := by
      rw [show n + 1 - (i.val + 1) = n - i.val by omega]
      rcases Nat.even_or_odd (i.val + 1) with he | ho
      · simp only [he, if_true, he.neg_one_pow, one_add_one_eq_two, mul_assoc]
      · simp [ho.neg_one_pow, Nat.not_even_iff_odd.mpr ho]
    simp_rw [h]
    rw [← mul_sum]
    ring

private theorem convolution_prefix_unique {R : Type*} [CommRing R]
    (cancel : Function.Injective (fun x : R => 2 * x)) {f g : ℕ → R} {N : ℕ}
    (heq : ∀ n ≤ N, binomialConvolution f n = binomialConvolution g n) :
    ∀ n ≤ N, f n = g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have same := heq n hn
    simp only [binomialConvolution, sum_range_succ', pow_zero, Nat.choose_zero_right,
      Nat.cast_one, Nat.sub_zero, mul_one, one_add_one_eq_two] at same
    have tail :
        (∑ k ∈ range n, (1 + (-1) ^ (k + 1)) * (n.choose (k + 1) : R) *
          f (n - (k + 1))) =
        ∑ k ∈ range n, (1 + (-1) ^ (k + 1)) * (n.choose (k + 1) : R) *
          g (n - (k + 1)) := by
      apply sum_congr rfl
      intro k hk
      have hk := mem_range.mp hk
      rw [ih _ (by omega) (by omega)]
    rw [tail] at same
    exact cancel (add_left_cancel same)
private theorem scaled_base (p n : ℕ) :
    (halfScaled (p / 2) n : ZMod p) = 2 ^ n * (base p n : ZMod p) := by
  rw [base, cast_powerSum, halfScaled, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_pow]
  ring

private theorem prime_reference {p : ℕ} (hp : p.Prime) (hlo : 101 ≤ p) (n : ℕ)  :
    (coefficient (decide (Even (p / 2))) n : ZMod p) = 2 * halfScaled (p / 2) n := by
  have ho := hp.odd_of_ne_two (by omega : p ≠ 2)
  have : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_two, ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  let b : Bool := decide (Even (p / 2))
  have hs : (referenceSign b : ZMod p) = (-1) ^ (p / 2) := by
    by_cases he : Even (p / 2)
    · simp [referenceSign, b, he, he.neg_one_pow]
    · have ho := Nat.not_even_iff_odd.mp he
      simp [referenceSign, b, he, ho.neg_one_pow]
  apply convolution_prefix_unique (fun _ _ h => mul_left_cancel₀ htwo h) (N := n) _ n le_rfl
  intro k _
  have href := coefficient_convolution b k
  have hc := congrArg (fun z : ℤ => (z : ZMod p)) href
  simp only [binomialConvolution, Int.cast_sum, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_one,
    Int.cast_pow, Int.cast_natCast] at hc
  rw [Int.cast_ite] at hc
  change binomialConvolution (fun j => (coefficient b j : ZMod p)) k = _ at hc
  rw [hc]
  have hsum : binomialConvolution (fun j => (2 : ZMod p) * halfScaled (p / 2) j) k =
      2 * (∑ i ∈ range (k + 1), (1 + (-1 : ZMod p) ^ i) * (k.choose i : ZMod p) *
        halfScaled (p / 2) (k - i)) := by
    rw [binomialConvolution, mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [hsum]
  by_cases kh : k = 0
  · subst k
    rw [half_convolution]
    simp [hs]
  · rw [half_convolution_mod p k ho kh]
    simp [kh]


private theorem coefficient_dvd {p : ℕ} (hp : p.Prime) (hlo : 199 ≤ p)
    (n : ℕ) (h : (base p n : ZMod p) = 0) :
    p ∣ (coefficient (decide (Even (p / 2))) n).natAbs := by
  have hz : (coefficient (decide (Even (p / 2))) n : ZMod p) = 0 := by
    rw [prime_reference hp (by omega) n, scaled_base, h, mul_zero, mul_zero]
  exact Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz)

private def intercept (p n : ℕ) : ZMod p := ((base p n / (p : ℤ) : ℤ) : ZMod p)

private def slope (p n : ℕ) : ZMod p :=
  (((base p (n + (p - 1)) - base p n) / (p : ℤ) : ℤ) : ZMod p)

private def bound (a : ℕ) : ℕ := a.factorial ^ 8 * (if a = 214 then 433 else 1)

/-- All prime factors in the finite coefficient gcd range are covered by the bound. -/
def H1 : Prop :=
  ∀ (b : Bool) (a : ℕ), 102 ≤ a → a ≤ 740 → Even a →
    Nat.gcd (coefficient b a).natAbs (coefficient b (a + 1)).natAbs ∣ bound a

theorem finite_of_tables (f : Bool → ℕ → ℤ)
    (hconv : ∀ (b : Bool) (n : ℕ), n ≤ 741 →
      binomialConvolution (f b) n = if n = 0 then 2 * (referenceSign b - 1) else -2)
    (hgcd : ∀ (b : Bool) (a : ℕ), 102 ≤ a → a ≤ 740 → Even a →
      Nat.gcd (f b a).natAbs (f b (a + 1)).natAbs ∣ bound a) : H1 := by
  intro b a ha hb he
  have eq (n : ℕ) (hn : n ≤ 741) : f b n = coefficient b n := by
    apply convolution_prefix_unique (R := ℤ) (fun _ _ h => mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h)
      (N := 741) _ n hn
    intro k hk
    exact (hconv b k hk).trans (coefficient_convolution b k).symm
  simpa only [eq a (by omega), eq (a + 1) (by omega)] using hgcd b a ha hb he


private def powBinary (q b n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let r := powBinary q b (n / 2) k
    (r * r * (if n % 2 = 0 then 1 else b)) % q

private theorem cast_powBinary (q b n k : ℕ) (hn : n < 2 ^ k) :
    (powBinary q b n k : ZMod q) = (b : ZMod q) ^ n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simp at hn; omega
    subst n
    simp [powBinary]
  | succ k ih =>
    have hhalf : n / 2 < 2 ^ k := by
      rw [pow_succ] at hn
      omega
    simp only [powBinary, ZMod.natCast_mod, Nat.cast_mul, ih _ hhalf]
    by_cases h : n % 2 = 0
    · rw [if_pos h, Nat.cast_one, mul_one, ← pow_add,
        show n / 2 + n / 2 = n by omega]
    · rw [if_neg h, ← pow_add, ← pow_succ,
        show n / 2 + n / 2 + 1 = n by omega]

private def sumBlock (q n start count k : ℕ) : ℤ :=
  ((List.range count).map fun i =>
    (-1 : ℤ) ^ (start + i + 1) * (powBinary q (start + i + 1) n k : ℤ)).sum

private theorem cast_sumBlock (q n start count k : ℕ) (hn : n < 2 ^ k) :
    (sumBlock q n start count k : ZMod q) =
      ∑ i ∈ range count, (-1 : ZMod q) ^ (start + i + 1) *
        ((start + i + 1 : ℕ) : ZMod q) ^ n := by
  induction count with
  | zero => simp [sumBlock]
  | succ count ih =>
    rw [sumBlock, List.range_succ, List.map_append, List.sum_append, ← sumBlock,
      Int.cast_add, ih, sum_range_succ]
    simp [cast_powBinary _ _ _ _ hn]

private theorem cast_block_add (q n start count k : ℕ) (hn : n < 2 ^ k) :
    (powerSum (start + count) n : ZMod q) =
      (powerSum start n : ZMod q) + (sumBlock q n start count k : ZMod q) := by
  rw [cast_powerSum, cast_powerSum, cast_sumBlock q n start count k hn, sum_range_add]

private theorem quotient_congr {p : ℕ} (hp : p ≠ 0) {z r : ℤ}
    (hz : (z : ZMod (p ^ 2)) = (r : ZMod (p ^ 2))) :
    ((z / (p : ℤ) : ℤ) : ZMod p) = ((r / (p : ℤ) : ℤ) : ZMod p) := by
  obtain ⟨d, hd⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub z r (p ^ 2)).mp hz
  have hr : r = z + ((p : ℤ) * d) * (p : ℤ) := by
    rw [Nat.cast_pow] at hd
    linear_combination hd
  rw [hr, Int.add_mul_ediv_right _ _ (by exact_mod_cast hp)]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
    add_zero]

private theorem slope_value {p a : ℕ} (hp : p ≠ 0) {r s : ℤ}
    (hnext : (base p (a + (p - 1)) : ZMod (p ^ 2)) = (r : ZMod (p ^ 2)))
    (hbase : (base p a : ZMod (p ^ 2)) = (s : ZMod (p ^ 2))) :
    slope p a = (((r - s) / (p : ℤ) : ℤ) : ZMod p) := by
  apply quotient_congr hp
  simp only [Int.cast_sub, hbase, hnext]

set_option maxRecDepth 8192 in
private theorem block_433_214_0 :
    sumBlock 187489 214 0 64 8 = 221812 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_433_214_64 :
    sumBlock 187489 214 64 64 8 = 332432 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_433_214_128 :
    sumBlock 187489 214 128 64 8 = -92366 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_433_214_192 :
    sumBlock 187489 214 192 24 8 = -163108 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem base_433_214 :
    (base 433 214 : ZMod (433 ^ 2)) = ((111281 : ℤ) : ZMod (433 ^ 2)) := by
  change (powerSum 216 214 : ZMod 187489) = ((111281 : ℤ) : ZMod 187489)
  rw [cast_block_add 187489 214 192 24 8 (by decide +kernel), block_433_214_192]
  rw [cast_block_add 187489 214 128 64 8 (by decide +kernel), block_433_214_128]
  rw [cast_block_add 187489 214 64 64 8 (by decide +kernel), block_433_214_64]
  rw [cast_block_add 187489 214 0 64 8 (by decide +kernel), block_433_214_0]
  simp only [powerSum, List.range_zero, List.map_nil, List.sum_nil, Int.cast_zero, zero_add]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_433_646_0 :
    sumBlock 187489 646 0 64 10 = 400208 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_433_646_64 :
    sumBlock 187489 646 64 64 10 = 1620 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_433_646_128 :
    sumBlock 187489 646 128 64 10 = 53122 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block_433_646_192 :
    sumBlock 187489 646 192 24 10 = 319254 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem base_433_646 :
    (base 433 646 : ZMod (433 ^ 2)) = ((24248 : ℤ) : ZMod (433 ^ 2)) := by
  change (powerSum 216 646 : ZMod 187489) = ((24248 : ℤ) : ZMod 187489)
  rw [cast_block_add 187489 646 192 24 10 (by decide +kernel), block_433_646_192]
  rw [cast_block_add 187489 646 128 64 10 (by decide +kernel), block_433_646_128]
  rw [cast_block_add 187489 646 64 64 10 (by decide +kernel), block_433_646_64]
  rw [cast_block_add 187489 646 0 64 10 (by decide +kernel), block_433_646_0]
  simp only [powerSum, List.range_zero, List.map_nil, List.sum_nil, Int.cast_zero, zero_add]
  decide +kernel

private theorem slope_433_214 : slope 433 214 ≠ 0 := by
  have hp : 433 ≠ 0 := by decide +kernel
  rw [slope_value hp base_433_646 base_433_214]
  decide +kernel

/-- Tail case: for exponents beyond the finite table, a prime dividing both consecutive
coefficients with both lift slopes zero leaves a nonzero affine constant. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 199 ≤ p → ∀ a : ℕ, 742 ≤ a → a < p - 1 → Even a →
    (base p a : ZMod p) = 0 → (base p (a + 1) : ZMod p) = 0 →
    let b := decide (Even (p / 2))
    p ∣ Nat.gcd (coefficient b a).natAbs (coefficient b (a + 1)).natAbs →
    slope p a = 0 → slope p (a + 1) = 0 →
    intercept p a ≠ 0 ∨ intercept p (a + 1) ≠ 0

theorem main : H1 → H2 → OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R2_H4_R1_H3_R1.H3 := by
  intro finite general p hp hp199 a ha hpa he hx hy hu hv
  have hx' : (base p a : ZMod p) = 0 := by with_unfolding_all exact hx
  have hy' : (base p (a + 1) : ZMod p) = 0 := by with_unfolding_all exact hy
  have hu' : slope p a = 0 := by with_unfolding_all exact hu
  have hv' : slope p (a + 1) = 0 := by with_unfolding_all exact hv
  have dleft := coefficient_dvd hp hp199 a hx'
  have dright := coefficient_dvd hp hp199 (a + 1) hy'
  have hd := Nat.dvd_gcd dleft dright
  by_cases h : a ≤ 740
  · exfalso
    have hbound := hd.trans (finite _ a ha h he)
    unfold bound at hbound
    rcases hp.dvd_mul.mp hbound with hfac | hspecial
    · have := hp.dvd_factorial.mp (hp.dvd_of_dvd_pow hfac)
      omega
    · split at hspecial
      · rename_i ha'
        have hp' := (Nat.dvd_prime_two_le (by decide +kernel : Nat.Prime 433) hp.two_le).mp hspecial
        subst hp' ha'
        exact slope_433_214 hu'
      · exact hp.not_dvd_one hspecial
  · have ha' : 742 ≤ a := by
      obtain ⟨k, hk⟩ := he
      omega
    have hres := general p hp hp199 a ha' hpa he hx' hy' hd hu' hv'
    with_unfolding_all exact hres

end OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R2_H4_R1_H3_R1_H3_R1
