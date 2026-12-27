import OMAReductions.R_wp_are_all_mersenne_numbers_of_prime_index_square_free_R1_H2_R1
import Mathlib

/-!
# Odd residues in a doubling orbit

Writing 2^i = q c_i + r_i, the next binary carry is one precisely when
r_(i+1) is odd. Dividing the quotient recurrence by 2^(i+1) in the prime
field gives a reciprocal sum. A square divisor forces that sum to vanish.

For small subgroup index the geometric filter replaces the orbit by a
short sum of power moments over all odd residues. For large index the
sum over the roots themselves is shorter.
-/

namespace OMA.R_wp_are_all_mersenne_numbers_of_prime_index_square_free_R1_H2_R1_H1_R1

open Finset

private theorem carry (q n : ℕ) (hq : Odd q) :
    2 ^ (n+1) / q = 2 * (2 ^ n / q) + if Odd (2 ^ (n+1) % q) then 1 else 0 := by
  have h := Nat.mod_add_div (2^n) q
  have h' := (Nat.mod_add_div (2^(n+1)) q).trans (pow_succ 2 n)
  have hpos : 0 < q := hq.pos
  have hr := Nat.mod_lt (2^n) hpos
  have hr' := Nat.mod_lt (2^(n+1)) hpos
  have h₀ : 2 * (2^n / q) ≤ 2^(n+1) / q := by
    by_contra! he
    have := Nat.mul_le_mul_left q (show 2^(n+1)/q + 1 ≤ 2*(2^n/q) by omega)
    rw [mul_add, mul_one, mul_left_comm q 2] at this
    omega
  have h₁ : 2^(n+1) / q ≤ 2 * (2^n / q) + 1 := by
    by_contra! he
    have := Nat.mul_le_mul_left q (show 2*(2^n/q)+2 ≤ 2^(n+1)/q by omega)
    rw [mul_add, mul_comm q 2, mul_left_comm q 2] at this
    omega
  rcases hq with ⟨a, ha⟩
  simp only [Nat.odd_iff]
  by_cases he : 2^(n+1)/q = 2*(2^n/q)
  · have hx : 2^(n+1)%q = 2*(2^n%q) := by rw [he, mul_left_comm q 2] at h'; omega
    rw [if_neg (by omega), add_zero, he]
  · have he' : 2^(n+1)/q = 2*(2^n/q)+1 := by omega
    have hx : 2^(n+1)%q + q = 2*(2^n%q) := by rw [he', mul_add, mul_one, mul_left_comm q 2] at h'; omega
    rw [if_pos (by omega), he']

private theorem quotient {q : ℕ} [Fact q.Prime] (hq : Odd q) (h : 2 < q)
    (ht : (2 : ZMod q) ≠ 0) (n : ℕ) :
    ((2^n / q : ℕ) : ZMod q) = (2 : ZMod q)^n *
      ∑ i ∈ range n, if Odd ((2 : ZMod q)^(i+1)).val then ((2 : ZMod q)^(i+1))⁻¹ else 0 := by
  induction n with
  | zero => simp [Nat.div_eq_of_lt (show 1 < q by omega)]
  | succ n ih =>
    have hv : ((2 : ZMod q)^(n+1)).val = 2^(n+1) % q := by
      simpa using ZMod.val_natCast q (2^(n+1))
    rw [carry q n hq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ih,
      sum_range_succ, hv, mul_add, mul_comm (2 : ZMod q) (_ ^ n * _), mul_right_comm]
    rw [← pow_succ]
    split
    · rw [Nat.cast_one, mul_inv_cancel₀ (pow_ne_zero _ ht)]
    · simp

private theorem prime_order {p q : ℕ} [Fact q.Prime] (hp : p.Prime)
    (hpow : (2 : ZMod q)^p = 1) : orderOf (2 : ZMod q) = p := by
  refine (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow)).resolve_left ?_
  intro he
  have h := orderOf_eq_one_iff.mp he
  exact one_ne_zero (α := ZMod q) (by linear_combination h)

private theorem orbit {p q : ℕ} [Fact q.Prime] (hp : p.Prime)
    (ht : (2 : ZMod q) ≠ 0) (hpow : (2 : ZMod q)^p = 1) :
    (∑ x ∈ (univ : Finset (ZMod q)).filter (fun x => x^p = 1),
      if Odd x.val then x⁻¹ else 0) =
    ∑ i ∈ range p, if Odd ((2 : ZMod q)^(i+1)).val then ((2 : ZMod q)^(i+1))⁻¹ else 0 := by
  have ho := prime_order hp hpow
  let f : ℕ → ZMod q := fun i => 2^(i+1)
  have hi : Set.InjOn f ↑(range p) := by
    intro i hi j hj he
    simp only [f, pow_succ] at he
    apply pow_injOn_Iio_orderOf (x := (2 : ZMod q)) _ _ (mul_right_cancel₀ ht he)
    · rw [Set.mem_Iio, ho]
      exact mem_range.mp hi
    · rw [Set.mem_Iio, ho]
      exact mem_range.mp hj
  have eq : (range p).image f = (univ : Finset (ZMod q)).filter (fun x => x^p = 1) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      simp only [mem_filter, mem_univ, true_and, f]
      rw [← pow_mul, mul_comm (i+1) p, pow_mul, hpow, one_pow]
    · rw [card_image_of_injOn hi, card_range]
      have e : (univ : Finset (ZMod q)).filter (fun x => x^p = 1) =
          Polynomial.nthRootsFinset p (1 : ZMod q) := by
        ext
        simp [Polynomial.mem_nthRootsFinset hp.pos]
      rw [e]
      exact (@Multiset.toFinset_card_le _ (Classical.decEq _) _).trans (Polynomial.card_nthRoots _ _)
  rw [← eq, sum_image hi]

private theorem moments {p q d : ℕ} [Fact q.Prime] (hp : 0 < p) (hd : p*d = q-1) :
    (∑ j ∈ range d, ∑ x ∈ (univ : Finset (ZMod q)).filter (fun x => Odd x.val),
      x^(p*j + (p-1))) =
    (d : ZMod q) * ∑ x ∈ (univ : Finset (ZMod q)).filter (fun x => x^p = 1),
      if Odd x.val then x⁻¹ else 0 := by
  rw [sum_comm, sum_filter, sum_filter, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases ho : Odd x.val
  · have hx : x ≠ 0 := by
      rintro rfl
      simp at ho
    rw [if_pos ho, if_pos ho]
    simp_rw [pow_add, pow_mul, ← sum_mul]
    by_cases he : x^p = 1
    · have hinv : x^(p-1) = x⁻¹ := by
        apply mul_right_cancel₀ hx
        rw [inv_mul_cancel₀ hx, ← pow_succ, Nat.sub_add_cancel hp, he]
      rw [if_pos he, hinv, he]
      simp
    · have hz : (∑ j ∈ range d, (x^p)^j) = 0 := by
        refine (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr he)
        rw [geom_sum_mul, ← pow_mul, hd, ZMod.pow_card_sub_one_eq_one hx, sub_self]
      rw [if_neg he, hz, zero_mul, mul_zero]
  · simp [ho]

/-- At index at most p, a sum of at most p odd-residue moments is nonzero. -/
def H1 : Prop :=
  ∀ (p q d : ℕ) [Fact q.Prime], p.Prime → 3 ≤ p → 100000 < q → q % 8 = 1 →
    p*d = q-1 → d ≤ p → (2 : ZMod q)^p = 1 →
    (∑ j ∈ range d, ∑ x ∈ (univ : Finset (ZMod q)).filter (fun x => Odd x.val),
      x^(p*j + (p-1))) ≠ 0

/-- At larger index, the odd representatives of the p-th roots have
nonzero reciprocal sum in the prime field. -/
def H2 : Prop :=
  ∀ (p q : ℕ) [Fact q.Prime], p.Prime → 3 ≤ p → 100000 < q → q % 8 = 1 →
    p*p < q-1 → (2 : ZMod q)^p = 1 →
    (∑ x ∈ (univ : Finset (ZMod q)).filter (fun x => x^p = 1),
      if Odd x.val then x⁻¹ else 0) ≠ 0

theorem main : H1 → H2 →
    OMA.R_wp_are_all_mersenne_numbers_of_prime_index_square_free_R1_H2_R1.H1 := by
  intro small large p q hp hp3 hq hbig h8 _ _ _ hdvd
  let : Fact q.Prime := ⟨hq⟩
  have ht : (2 : ZMod q) ≠ 0 := by
    intro he
    have hh : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using he)
    have := Nat.le_of_dvd (by decide) hh
    omega
  obtain ⟨a, ha⟩ := hdvd
  have hm : 2^p = 1 + q * (q*a) := by
    rw [sq, mul_assoc] at ha
    have := Nat.one_le_pow p 2 (by decide)
    omega
  have hpow : (2 : ZMod q)^p = 1 := by
    simpa using congrArg (fun x : ℕ => (x : ZMod q)) hm
  have hz : ((2^p / q : ℕ) : ZMod q) = 0 := by
    rw [hm, Nat.add_mul_div_left _ _ hq.pos, Nat.div_eq_of_lt hq.one_lt]
    simp
  rw [quotient (hq.odd_of_ne_two (by omega)) (by omega) ht, hpow, one_mul,
    ← orbit hp ht hpow] at hz
  have hdvd' : p ∣ q-1 := by
    rw [← prime_order hp hpow]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ht)
  obtain ⟨d, hd⟩ := hdvd'
  by_cases hs : d ≤ p
  · apply small p q d hp hp3 hbig h8 hd.symm hs hpow
    rw [moments hp.pos hd.symm, hz, mul_zero]
  · exact large p q hp hp3 hbig h8 ((Nat.mul_lt_mul_of_pos_left
      (lt_of_not_ge hs) hp.pos).trans_eq hd.symm) hpow hz

end OMA.R_wp_are_all_mersenne_numbers_of_prime_index_square_free_R1_H2_R1_H1_R1
