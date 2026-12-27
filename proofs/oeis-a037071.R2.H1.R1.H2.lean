import OMAReductions.R_oeis_a037071_R2_H1_R1
import Mathlib

/-!
Soundness of a Lucas N+1 primality certificate specialized to a known
factor 10^k. This is the classical Lucas order argument for N+1 tests;
see Brillhart, Lehmer and Selfridge, Math. Comp. 29 (1975), 620–647.
The quadratic roots and Frobenius argument below are proved over an
algebraic closure of the residue field of a hypothetical prime divisor.
-/
namespace NineDigitPrime

-- Binary Lucas trace evaluation: V_0=2, V_1=t, V_{j+2}=t*V_{j+1}-V_j.
private def advance {R : Type*} [CommRing R] (t : R) (bit : Bool) (p : R × R) : R × R :=
  let middle := p.1*p.2-t
  if bit then (middle,p.2^2-2) else (p.1^2-2,middle)

private def lucasPair {R : Type*} [CommRing R] (t : R) : ℕ → R × R :=
  Nat.binaryRec (2,t) (fun b _ p => advance t b p)

private theorem lucas_bit {R : Type*} [CommRing R] (t : R) (b : Bool) (n : ℕ) :
    lucasPair t (Nat.bit b n) = advance t b (lucasPair t n) := by
  unfold lucasPair
  apply Nat.binaryRec_eq
  left
  simp [advance,Prod.ext_iff]
  constructor <;> ring

private theorem lucas_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (t : R) (n : ℕ) :
    (lucasPair (f t) n).1 = f (lucasPair t n).1 ∧
    (lucasPair (f t) n).2 = f (lucasPair t n).2 := by
  induction n using Nat.binaryRec with
  | zero => exact ⟨(map_natCast f 2).symm,rfl⟩
  | bit b n ih =>
    rw [lucas_bit,lucas_bit]
    cases b <;> simp [advance,ih.1,ih.2,show f 2 = 2 from map_natCast f 2]

private theorem lucas_roots {K : Type*} [Field K] {a b t : K}
    (hab : a*b=1) (ht : a+b=t) (n : ℕ) :
    (lucasPair t n).1 = a^n+b^n ∧ (lucasPair t n).2 = a^(n+1)+b^(n+1) := by
  have pair (j : ℕ) : a^j*b^j = 1 := by rw [← mul_pow,hab,one_pow]
  have evenTrace (j : ℕ) : (a^j+b^j)^2-2 = a^(2*j)+b^(2*j) := by
    rw [two_mul j,pow_add,pow_add]
    linear_combination 2*(pair j)
  have oddTrace (j : ℕ) : (a^j+b^j)*(a^(j+1)+b^(j+1))-t = a^(2*j+1)+b^(2*j+1) := by
    simp only [two_mul,pow_add,pow_one,← ht]
    linear_combination (a+b)*(pair j)
  induction n using Nat.binaryRec with
  | zero => change (2:K)=a^0+b^0 ∧ t=a^(0+1)+b^(0+1); simp [ht]; ring
  | bit bit n ih =>
    rw [lucas_bit]
    cases bit
    · simp only [advance, Bool.false_eq_true, if_false, Nat.bit_false_apply, ih.1,ih.2]
      exact ⟨evenTrace _,oddTrace _⟩
    · simp only [advance, if_true,Nat.bit_true_apply, ih.1,ih.2]
      exact ⟨oddTrace _,by simpa [show 2*(n+1)=2*n+1+1 by omega] using evenTrace (n+1)⟩

private theorem full_part {N k d : ℕ} (hd : d ∣ N+1)
    (hp : 10^k ∣ N+1) (h2 : ¬ d ∣ (N+1)/2) (h5 : ¬ d ∣ (N+1)/5) : 10^k ∣ d := by
  obtain ⟨c,hc⟩ := hd
  have aux (r : ℕ) (hr : 0 < r) (h : ¬ d ∣ (N+1)/r) : ¬ r ∣ c := by
    rintro ⟨b,rfl⟩
    apply h
    rw [hc,show d*(r*b) = (d*b)*r by ring,Nat.mul_div_cancel _ hr]
    exact dvd_mul_right .. 
  have cop : Nat.Coprime 10 c := by
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (aux 2 (by decide) h2)).mul_left
      ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr (aux 5 (by decide) h5))
  exact (cop.pow_left k).dvd_of_dvd_mul_right (hc ▸ hp)

private theorem order_bound {K : Type*} [Field K] {r : ℕ} [Fact r.Prime]
    [CharP K r] {T : ℤ} {a b : K} (hab : a*b=1) (ht : a+b=(T:K)) :
    orderOf a ∣ r-1 ∨ orderOf a ∣ r+1 := by
  have ha : a ≠ 0 := fun h => by simp [h] at hab
  have hs : a^r+b^r = a+b := by
    rw [← add_pow_char, ht]
    exact map_intCast (frobenius K r) T
  have hp : a^r*b^r=1 := by rw [← mul_pow,hab,one_pow]
  have hz : (a^r-a)*(a^r-b)=0 := by
    linear_combination (a^r)*hs - hp + hab
  rcases mul_eq_zero.mp hz with h | h
  · left
    apply orderOf_dvd_of_pow_eq_one
    have hr := (Fact.out : Nat.Prime r).pos
    have he := sub_eq_zero.mp h
    rw [← Nat.sub_add_cancel (show 1≤r by omega), pow_succ] at he
    exact (mul_right_cancel₀ ha (he.trans (one_mul a).symm))
  · right
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ,sub_eq_zero.mp h,mul_comm,hab]

open Polynomial in
/-- A Lucas N+1 test specialized to the known factor 10^k. -/
private theorem prime_of_lucas {N k : ℕ} (hN : 1 < N) (T : ℤ) (hF : 10^k ∣ N+1)
    (hsize : N < (10^k-1)^2)
    (hfull : (lucasPair (T:ZMod N) (N+1)).1 = 2)
    (h2 : IsUnit ((lucasPair (T:ZMod N) ((N+1)/2)).1 - 2))
    (h5 : IsUnit ((lucasPair (T:ZMod N) ((N+1)/5)).1 - 2)) : N.Prime := by
  by_contra hn
  let r := N.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  let : Fact r.Prime := ⟨hr⟩
  let K := AlgebraicClosure (ZMod r)
  let lift : ZMod N →+* K := ZMod.castHom (Nat.minFac_dvd N) K
  let poly : K[X] := C 1 * X^2 + C (-(T:K)) * X + C 1
  have hdeg : poly.degree ≠ 0 := by
    rw [show poly.degree = 2 from Polynomial.degree_quadratic one_ne_zero]
    decide
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root poly hdeg
  have ha' : a^2 + -((T:K)*a) + 1 = 0 := by simpa [poly,Polynomial.IsRoot] using ha
  let b := (T:K)-a
  have hab : a*b=1 := by dsimp [b]; linear_combination -ha'
  have ht : a+b=(T:K) := by dsimp [b]; ring
  have htrace (e : ℕ) : lift (lucasPair (T:ZMod N) e).1 = a^e+b^e := by
    have he := (lucas_map lift (T:ZMod N) e).1
    rw [map_intCast] at he
    exact he.symm.trans (lucas_roots hab ht e).1
  have iff_one (e : ℕ) : a^e = 1 ↔ lift (lucasPair (T:ZMod N) e).1 = 2 := by
    have hp : a^e*b^e=1 := by rw [← mul_pow,hab,one_pow]
    rw [htrace]
    constructor
    · intro h
      rw [h,one_mul] at hp
      rw [h,hp]
      norm_num
    · intro h
      have hsq : (a^e-1)^2 = 0 := by linear_combination a^e*h-hp
      exact sub_eq_zero.mp ((sq_eq_zero_iff).mp hsq)
  have of_coprime (e : ℕ) (hc : IsUnit ((lucasPair (T:ZMod N) e).1-2)) :
      ¬ orderOf a ∣ e := by
    intro he
    have hz := (iff_one e).mp (orderOf_dvd_iff_pow_eq_one.mp he)
    have hu := (hc.map lift).ne_zero
    rw [map_sub, hz, show lift 2 = 2 from map_natCast lift 2,sub_self] at hu
    exact hu rfl
  have full : orderOf a ∣ N+1 := by
    apply orderOf_dvd_of_pow_eq_one
    exact (iff_one _).mpr (by rw [hfull]; exact map_natCast lift 2)
  have div := full_part full hF (of_coprime _ h2) (of_coprime _ h5)
  have hl : 10^k ≤ r+1 := by
    rcases order_bound hab ht with u | u
    · have h := Nat.le_of_dvd (show 0 < r-1 by have := hr.two_le; omega) (div.trans u)
      omega
    · exact Nat.le_of_dvd (by omega) (div.trans u)
  have hpow := Nat.pow_le_pow_left (by omega : 10^k-1 ≤ r) 2
  exact (not_lt_of_ge (hpow.trans (Nat.minFac_sq_le_self (by omega) hn))) hsize

end NineDigitPrime

theorem OMA.solution : OMA.R_oeis_a037071_R2_H1_R1.H2 := by
  intro q k t hq hd hsize hcert
  exact NineDigitPrime.prime_of_lucas hq t hd hsize hcert.1 hcert.2.1 hcert.2.2
