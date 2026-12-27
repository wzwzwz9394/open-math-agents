import OMAReductions.R_oeis_a065069_R1_H2_R1_H1_R1

/-! Quadratic-algebra proof of the neighboring-index square test.
The leading-coefficient computation also appears in the Sun square
equation argument by the same author. -/

namespace FibDescent
open Zsqrtd

variable {d : ℤ}

/-- The first two coefficients, with integral error terms. -/
theorem leading (z : ℤ√d) (k : ℕ) :
    ∃ a b : ℤ, (z^k).re = z.re^k + d*z.im^2*a ∧
      (z^k).im = z.im * ((k:ℤ)*z.re^(k-1) + d*z.im^2*b) := by
  induction k with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨a, b, hr, hi⟩ := ih
    rw [pow_succ, re_mul, im_mul, hr, hi]
    refine ⟨a*z.re + (k:ℤ)*z.re^(k-1) + d*z.im^2*b, a+b*z.re, ?_, ?_⟩
    · rw [pow_succ]; ring
    · cases k with
      | zero => simp; ring
      | succ k => simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]; ring

theorem gain (z : ℤ√d) (p : ℕ) (h : (p:ℤ) ∣ d ∨ (p:ℤ) ∣ z.im) :
    (p:ℤ) * z.im ∣ (z^p).im := by
  obtain ⟨_, b, _, hi⟩ := leading z p
  rw [hi, mul_comm (p:ℤ) z.im]
  apply mul_dvd_mul_left
  apply dvd_add (dvd_mul_right _ _)
  apply dvd_mul_of_dvd_left
  rcases h with h | h
  · exact dvd_mul_of_dvd_left h _
  · exact dvd_mul_of_dvd_right (dvd_pow h (by decide : 2 ≠ 0)) _

def u : ℤ√5 := ⟨1,1⟩

theorem fib_power (n : ℕ) :
    2*(u^n).im = 2^n*(Nat.fib n:ℤ) ∧
    (u^n).re + (u^n).im = 2^n*(Nat.fib (n+1):ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ u, re_mul, im_mul, pow_succ (2:ℤ), Nat.fib_add_two, Nat.cast_add]
    change 2*((u^n).re * 1 + (u^n).im * 1) = _ ∧
      (u^n).re*1 + 5*(u^n).im*1 + ((u^n).re*1+(u^n).im*1) = _
    constructor
    · linear_combination 2 * ih.2
    · linear_combination 2 * ih.1 + 2 * ih.2

theorem of_im {n d : ℕ} (hc : d.Coprime 2) (hd : (d:ℤ) ∣ (u^n).im) :
    d ∣ Nat.fib n := by
  have hh := dvd_mul_of_dvd_right hd (2:ℤ)
  rw [(fib_power n).1] at hh
  apply (hc.pow_right n).dvd_of_dvd_mul_left
  exact_mod_cast hh

theorem lift {p n : ℕ} (hp : p.Prime) (hb : 5 < p) (h : p ∣ Nat.fib n) :
    p^2 ∣ Nat.fib (p*n) := by
  have hc : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hi : (p:ℤ) ∣ (u^n).im := by
    have hu := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr h) ((2:ℤ)^n)
    rw [← (fib_power n).1] at hu
    exact (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hu |>.resolve_left
      (by exact_mod_cast (hp.coprime_iff_not_dvd.mp hc))
  apply of_im (hc.pow_left 2)
  rw [mul_comm p n,pow_mul,Nat.cast_pow,pow_two]
  exact dvd_trans (mul_dvd_mul_left _ hi) (gain (u^n) p (.inr hi))

theorem fresh (p : ℕ) [hp : Fact p.Prime] (t : ℕ) (ht : p = 2*t+1) :
    (((u^p).re:ℤ) : ZMod p) = 1 ∧ (((u^p).im:ℤ) : ZMod p) = (5:ZMod p)^t := by
  let v : ℤ√5 := ⟨0,1⟩
  have he : u = 1+v := by ext <;> simp [u,v]
  have hv : v^2 = ((5:ℤ) : ℤ√5) := by ext <;> simp [v,pow_two]
  have hx : v^p = (((5:ℤ)^t:ℤ) : ℤ√5)*v := by
    conv_lhs => rw [ht,pow_succ,pow_mul,hv,← Int.cast_pow]
  rw [he,add_pow_prime_eq hp.out,one_pow,hx]
  simp only [re_add, im_add, mul_assoc, im_mul, re_mul, im_intCast, re_intCast,
    im_natCast, re_natCast, re_one, im_one]
  simp [v]

theorem neighbor (p : ℕ) (hp : p.Prime) (hb : 5 < p) :
    p ∣ Nat.fib (p-1) ∨ p ∣ Nat.fib (p+1) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨t,ht⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨hr,hi⟩ := fresh p t ht
  have hc : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h5 : (5:ZMod p) ≠ 0 := by
    change ((5:ℕ) : ZMod p) ≠ 0
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hb
  have he : ((5:ZMod p)^t)^2 = 1 := by
    rw [← pow_mul,show t*2=p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one h5
  rcases sq_eq_one_iff.mp he with h|h
  · left
    have e : (u^p).re - (u^p).im = 4*(u^(p-1)).im := by
      conv_lhs => rw [show p=p-1+1 by omega,pow_succ,re_mul,im_mul]
      change (u^(p-1)).re*1+5*(u^(p-1)).im*1-((u^(p-1)).re*1+(u^(p-1)).im*1)=_
      ring
    have hd : (p:ℤ) ∣ 4*(u^(p-1)).im := by
      rw [← e, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hr,hi,h,sub_self]
    apply of_im hc
    exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd).resolve_left
      (by exact_mod_cast Nat.not_dvd_of_pos_of_lt (by decide : 0 < 4) (by omega : 4 < p))
  · right
    apply of_im hc
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,pow_succ,im_mul]
    change (((u^p).re * 1 + (u^p).im * 1 : ℤ) : ZMod p) = 0
    simp [hr,hi,h]

/-- A repeated prime on one index can be transferred to a second index
where that prime occurs once, provided the first index avoids p. -/
theorem transfer {p n m : ℕ} (hp : p.Prime) (hb : 5 < p)
    (h : p^2 ∣ Nat.fib n) (hc : p.Coprime n) (hm : p ∣ Nat.fib m) :
    p^2 ∣ Nat.fib m := by
  have hd := Nat.dvd_gcd (lift hp hb hm) h
  rw [← Nat.fib_gcd,hc.gcd_mul_left_cancel] at hd
  exact hd.trans (Nat.fib_dvd _ _ (Nat.gcd_dvd_left m n))

theorem square_iff {p n : ℕ} (hp : p.Prime) (hb : 5 < p) (hc : p.Coprime n) :
    p^2 ∣ Nat.fib n ↔ p ∣ Nat.fib n ∧
      (p^2 ∣ Nat.fib (p-1) ∨ p^2 ∣ Nat.fib (p+1)) := by
  constructor
  · intro h
    exact ⟨(dvd_pow_self p (by decide : 2 ≠ 0)).trans h,
      (neighbor p hp hb).imp (transfer hp hb h hc) (transfer hp hb h hc)⟩
  · rintro ⟨hd,h|h⟩
    · exact transfer hp hb h (hp.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))) hd
    · exact transfer hp hb h (Nat.coprime_self_add_right.mpr (by simp)) hd

end FibDescent

theorem OMA.solution : OMA.R_oeis_a065069_R1_H2_R1_H1_R1.H1 := by
  intro p n hp hb hc
  exact FibDescent.square_iff hp hb hc
