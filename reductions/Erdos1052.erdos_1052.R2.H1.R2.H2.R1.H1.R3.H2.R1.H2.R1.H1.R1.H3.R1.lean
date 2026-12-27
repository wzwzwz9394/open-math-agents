import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1

-- Credit: @ywy0728qq-eng
/-
For odd p dividing 1+q^e with e even, let 2d be the order of q modulo p.
Then d is positive and even, 2d divides p-1, and e = d*m with m odd.
At the first exponent d giving -1 the valuation is already positive.
The exact lifting formula says that the valuation at e is the valuation
at d plus the valuation of m.

H1 counts p for which the first occurrence is simple and a factor p in
the exponent supplies the extra copy. H2 counts p with a square at the
first occurrence, at an exponent at most (p-1)/2. An individual p may
be counted in both sets through different sources q.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1_H3_R1

open Finset

open scoped Classical in
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let P := n.primeFactors
    ((P.erase 2).filter (fun (p : ℕ) => p % 4 = 1 ∧ ∃ q ∈ P, q ≠ 2 ∧
        (∃ r ∈ (1 + q ^ n.factorization q).primeFactors, r ≠ 2 ∧ r ≠ p) ∧
        ∃ d m : ℕ, 0 < d ∧ Even d ∧ Odd m ∧ n.factorization q = d*m ∧
          orderOf (q : ZMod p) = 2*d ∧ 2*d ∣ p-1 ∧ p ∣ q^d+1 ∧ ¬ p^2 ∣ q^d+1 ∧ p ∣ m ∧
          2*p ∣ n.factorization q)).card ≤ A

open scoped Classical in
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let P := n.primeFactors
    ((P.erase 2).filter (fun (p : ℕ) => p % 4 = 1 ∧ ∃ q ∈ P, q ≠ 2 ∧
        (∃ r ∈ (1 + q ^ n.factorization q).primeFactors, r ≠ 2 ∧ r ≠ p) ∧
        ∃ d m : ℕ, 0 < d ∧ Even d ∧ Odd m ∧ n.factorization q = d*m ∧
          orderOf (q : ZMod p) = 2*d ∧ 2*d ∣ p-1 ∧ p^2 ∣ q^d+1)).card ≤ B

/-- Extract the first exponent giving minus one and the exact odd multiplier. -/
theorem first_minus_one {p q e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ep : 0 < e)
    (even : Even e) (hit : p ∣ 1 + q^e) :
    p % 4 = 1 ∧ ∃ d m : ℕ, 0 < d ∧ Even d ∧ Odd m ∧ e = d*m ∧
      orderOf (q : ZMod p) = 2*d ∧ 2*d ∣ p-1 ∧ p ∣ q^d+1 := by
  let : Fact p.Prime := ⟨hp⟩
  have q0 : (q : ZMod p) ≠ 0 := by
    intro h
    have dq := (ZMod.natCast_eq_zero_iff q p).mp h
    have dv : p ∣ q^e := dvd_pow dq ep.ne'
    exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_left dv).mp hit))
  have hsum := (ZMod.natCast_eq_zero_iff (1+q^e) p).mpr hit
  push_cast at hsum
  have ne : (q : ZMod p)^e ≠ 1 := by
    intro h
    rw [h] at hsum
    have dv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by
      simpa only [Nat.cast_ofNat, one_add_one_eq_two] using hsum)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp dv)
  have minus : (q : ZMod p)^e = -1 := by
    rw [add_comm] at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  let a := orderOf (q : ZMod p)
  have af : a ∣ p-1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one q0)
  have ae : a ∣ 2*e := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, minus]
    norm_num
  obtain ⟨m, hm⟩ := ae
  have mo : Odd m := by
    by_contra h
    obtain ⟨u, hu⟩ := Nat.not_odd_iff_even.mp h
    apply ne
    apply orderOf_dvd_iff_pow_eq_one.mp
    refine ⟨u, ?_⟩
    change e = a * u
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [hm, hu]
    ring
  have aev : Even a := by
    have h : Even (a*m) := ⟨e, by rw [← hm, two_mul]⟩
    exact (Nat.even_mul.mp h).resolve_right (Nat.not_even_iff_odd.mpr mo)
  obtain ⟨d, hd⟩ := aev.two_dvd
  have em : e = d*m := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [hm, hd, mul_assoc]
  have dp : 0 < d := Nat.pos_of_ne_zero (by intro h; rw [h, zero_mul] at em; omega)
  have de : Even d := by
    rw [em] at even
    exact (Nat.even_mul.mp even).resolve_right (Nat.not_even_iff_odd.mpr mo)
  have fd : 2*d ∣ p-1 := hd ▸ af
  have mod4 : p % 4 = 1 := by
    have h4 : 4 ∣ p-1 := dvd_trans (mul_dvd_mul_left 2 de.two_dvd) fd
    have := hp.two_le
    omega
  refine ⟨mod4, d, m, dp, de, mo, em, hd, fd, ?_⟩
  have sq : ((q : ZMod p)^d)^2 = 1 := by
    rw [← pow_mul, mul_comm d 2, ← hd]
    exact pow_orderOf_eq_one _
  have dm : (q : ZMod p)^d = -1 := (sq_eq_one_iff.mp sq).resolve_left (by
    intro h
    apply ne
    rw [em, pow_mul, h, one_pow])
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [dm, neg_add_cancel]

/-- In particular d is minimal: every other exponent giving -1 is a multiple of d. -/
theorem first_divides {p q d t : ℕ} (ord : orderOf (q : ZMod p) = 2*d)
    (hit : p ∣ 1 + q^t) : d ∣ t := by
  have h := (ZMod.natCast_eq_zero_iff (1+q^t) p).mpr hit
  push_cast at h
  rw [add_comm] at h
  have hm : (q : ZMod p)^t = -1 := eq_neg_of_add_eq_zero_left h
  apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
  rw [← ord, orderOf_dvd_iff_pow_eq_one, mul_comm, pow_mul, hm]
  norm_num

/-- Exact valuation at the original exponent, not just a lower bound. -/
theorem lift_value {p q d m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hit : p ∣ q^d+1) (mo : Odd m) :
    padicValNat p (1 + q^(d*m)) = padicValNat p (q^d+1) + padicValNat p m := by
  let : Fact p.Prime := ⟨hp⟩
  have nd : ¬ p ∣ q^d := fun h =>
    hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right h).mp hit))
  have val := padicValNat.pow_add_pow (hp.odd_of_ne_two hp2) hit nd mo
  rw [one_pow] at val
  rw [add_comm, pow_mul]
  exact val

/-- The square at exponent d*m has exactly two possible origins. -/
theorem square_iff {p q d m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hit : p ∣ q^d+1) (mo : Odd m) :
    p^2 ∣ 1 + q^(d*m) ↔ p^2 ∣ q^d+1 ∨ p ∣ m := by
  let : Fact p.Prime := ⟨hp⟩
  have pos : 1 ≤ padicValNat p (q^d+1) :=
    (padicValNat_dvd_iff_le (by omega : q^d+1 ≠ 0)).mp (by simpa using hit)
  have mp : (p ∣ m) ↔ 1 ≤ padicValNat p m := by
    simpa using (padicValNat_dvd_iff_le (p := p) (n := 1) mo.pos.ne')
  rw [padicValNat_dvd_iff_le (by omega : 1+q^(d*m) ≠ 0),
    padicValNat_dvd_iff_le (by omega : q^d+1 ≠ 0), mp, lift_value hp hp2 hit mo]
  omega

set_option maxHeartbeats 1100000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1.H3 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A+B, ?_⟩
  intro n hn hfour P F
  let U := (P.erase 2).filter (fun (p : ℕ) => p % 4 = 1 ∧ ∃ q ∈ P, q ≠ 2 ∧
        (∃ r ∈ (1 + q ^ n.factorization q).primeFactors, r ≠ 2 ∧ r ≠ p) ∧
        ∃ d m : ℕ, 0 < d ∧ Even d ∧ Odd m ∧ n.factorization q = d*m ∧
          orderOf (q : ZMod p) = 2*d ∧ 2*d ∣ p-1 ∧ p ∣ q^d+1 ∧ ¬ p^2 ∣ q^d+1 ∧ p ∣ m ∧
          2*p ∣ n.factorization q)
  let V := (P.erase 2).filter (fun (p : ℕ) => p % 4 = 1 ∧ ∃ q ∈ P, q ≠ 2 ∧
        (∃ r ∈ (1 + q ^ n.factorization q).primeFactors, r ≠ 2 ∧ r ≠ p) ∧
        ∃ d m : ℕ, 0 < d ∧ Even d ∧ Odd m ∧ n.factorization q = d*m ∧
          orderOf (q : ZMod p) = 2*d ∧ 2*d ∣ p-1 ∧ p^2 ∣ q^d+1)
  have ua : U.card ≤ A := hA n hn hfour
  have vb : V.card ≤ B := hB n hn hfour
  apply le_trans _ ((card_union_le U V).trans (Nat.add_le_add ua vb))
  apply card_le_card
  intro p h
  obtain ⟨hp, q, hq, q2, even, sq, other⟩ := mem_filter.mp h
  obtain ⟨hp2, pn⟩ := mem_erase.mp hp
  have pp := Nat.prime_of_mem_primeFactors (show p ∈ n.primeFactors from pn)
  have qp := Nat.prime_of_mem_primeFactors (show q ∈ n.primeFactors from hq)
  have ep := qp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hq)
  have hit : p ∣ 1 + q^n.factorization q := (dvd_pow_self p (by decide : 2 ≠ 0)).trans sq
  obtain ⟨p4, d, m, dp, de, mo, em, ord, fd, div⟩ :=
    first_minus_one pp hp2 ep even hit
  by_cases early : p^2 ∣ q^d+1
  · exact mem_union_right _ (mem_filter.mpr
      ⟨hp, p4, q, hq, q2, other, d, m, dp, de, mo, em, ord, fd, early⟩)
  · have dv : p^2 ∣ 1 + q^(d*m) := by rw [← em]; exact sq
    have late := ((square_iff pp hp2 div mo).mp dv).resolve_left early
    have high : 2*p ∣ n.factorization q := by
      rw [em]
      exact mul_dvd_mul de.two_dvd late
    exact mem_union_left _ (mem_filter.mpr
      ⟨hp, p4, q, hq, q2, other, d, m, dp, de, mo, em, ord, fd, div, early, late, high⟩)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1_H3_R1
