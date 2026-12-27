import OMAStatements.S_oeis_a366278
import Mathlib

/-!
Separate the exponent-four and odd-prime obstructions on odd inputs.
This implements the odd-part idea from the project notes of @thejaytang,
@perturbedmuffin and @goncalomsdias. Appending a power of two cannot hide
a common exponent. Pure powers of two have different exponents at the
two ends of the permutation.
-/
namespace OMA.R_oeis_a366278_R1

open OMA.S_oeis_a366278

private theorem rule_exists : ∃ f, HasPermutationRule f := by
  classical
  let step (n : ℕ) (prev : ∀ k : ℕ, k < n → ℕ) : ℕ :=
    if h : n < 2 then n+1 else if n%2 = 0 then 2 * prev (n/2) (by omega)
      else shiftPrimes (prev (n/2) (by omega))
  let f := Nat.strongRec (motive := fun _ => ℕ) step
  have hf (n : ℕ) : f n = (if n < 2 then n+1 else if n%2=0 then
      2 * f (n/2) else shiftPrimes (f (n/2))) := by
    change Nat.strongRec (motive := fun _ => ℕ) step n = _
    rw [Nat.strongRec_eq]
    unfold step
    split <;> rfl
  refine ⟨f,?_,?_,?_⟩
  · rw [hf 0]; decide
  · rw [hf 1]; decide
  · intro n hn
    constructor
    · rw [hf (2*n)]
      simp [show ¬2*n<2 by omega]
    · rw [hf (2*n+1)]
      simp [show ¬2*n+1<2 by omega, show (2*n+1)%2=1 by omega,
        show (2*n+1)/2=n by omega]

private theorem doubled {f : ℕ → ℕ} (hf : HasPermutationRule f) (a t : ℕ) (ht : 0<t) :
    f (2^a*t) = 2^a*f t := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', Nat.mul_assoc, (hf.2.2 _ (by positivity)).1, ih, Nat.mul_assoc]

private theorem dvd_exponent {d n : ℕ} :
    d ∣ powerExponent n ↔ ∀ p : ℕ, d ∣ n.factorization p := by
  rw [powerExponent, Finset.dvd_gcd_iff]
  constructor
  · intro h p
    by_cases hp : p ∈ n.primeFactors
    · exact h p hp
    · have hz : n.factorization p = 0 := by
        simpa [Nat.support_factorization] using (Finsupp.notMem_support_iff.mp
          (show p ∉ n.factorization.support by simpa [Nat.support_factorization] using hp))
      simp [hz]
  · intro h p _; exact h p

private theorem exponent_two_pow (a : ℕ) : powerExponent (2^a) = a := by
  cases a with
  | zero => simp [powerExponent]
  | succ a =>
    simp [powerExponent, Nat.primeFactors_prime_pow (Nat.succ_ne_zero a) Nat.prime_two,
      Nat.prime_two.factorization_self]

private theorem strip_two {d a t : ℕ} (ha : d ∣ a) (ht : t ≠ 0)
    (h : d ∣ powerExponent (2^a*t)) : d ∣ powerExponent t := by
  apply dvd_exponent.mpr
  intro p
  have hv := dvd_exponent.mp h p
  rw [Nat.factorization_mul (by positivity) ht, Finsupp.add_apply,
    Nat.prime_two.factorization_pow] at hv
  by_cases heq : 2 = p
  · subst p
    simpa using (Nat.dvd_add_iff_right ha).mpr (by simpa using hv : d ∣ a + t.factorization 2)
  · simpa [Finsupp.single_eq_of_ne (Ne.symm heq)] using hv

private theorem prime_or_four {d : ℕ} (hd : 2 < d) :
    4 ∣ d ∨ ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ d := by
  by_cases he : 2 ∣ d
  · obtain ⟨k,rfl⟩ := he
    by_cases h4 : 2 ∣ k
    · obtain ⟨l,rfl⟩ := h4; exact Or.inl ⟨l,by omega⟩
    · have hk : k ≠ 1 := by omega
      have hp := Nat.minFac_prime hk
      have hf := Nat.minFac_dvd k
      refine Or.inr ⟨k.minFac,hp,hp.odd_of_ne_two ?_,hf.trans (dvd_mul_left ..)⟩
      rintro hh; exact h4 (hh ▸ hf)
  · have hp := Nat.minFac_prime (by omega : d≠1)
    have hf := Nat.minFac_dvd d
    refine Or.inr ⟨_,hp,hp.odd_of_ne_two ?_,hf⟩
    rintro hh; exact he (hh ▸ hf)

private theorem odd_core {f : ℕ → ℕ} (hf : HasPermutationRule f) {n : ℕ}
    (hd : 2 < powerExponent n)
    (he : powerExponent n = powerExponent (f (reverseOddPart n))) :
    ∃ m : ℕ, 1 < m ∧ Odd m ∧ powerExponent n ∣ powerExponent m ∧
      powerExponent n ∣ powerExponent (f (reverseOddPart m)) := by
  have hn : n ≠ 0 := by rintro rfl; simp [powerExponent] at hd
  let a := n.factorization 2
  let m := n / 2^a
  have hmul : 2^a*m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hm0 : m ≠ 0 := by intro h; simp [h] at hmul; omega
  have hnd : ¬2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn
  have hmfac : m.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hnd
  have hrev : reverseOddPart n = 2^a * reverseOddPart m := by
    simp [reverseOddPart, hmfac, a, m]
  have hrev1 : reverseOddPart 1 = 1 := by simp [reverseOddPart, Nat.ofDigits_singleton]
  have hm1 : m ≠ 1 := by
    intro h
    have hn' : n = 2^a := by simpa [h] using hmul.symm
    have hv : powerExponent n = a := hn' ▸ exponent_two_pow a
    rw [h,hrev1] at hrev
    rw [hrev,doubled hf a 1 (by decide),hf.2.1,← pow_succ,exponent_two_pow] at he
    omega
  have ha : powerExponent n ∣ a := dvd_exponent.mp dvd_rfl 2
  have hin : powerExponent n ∣ powerExponent (2^a*m) := hmul ▸ dvd_rfl
  by_cases hz : reverseOddPart m = 0
  · rw [hrev,hz,mul_zero,hf.1] at he
    rw [show powerExponent 1 = 0 by simp [powerExponent]] at he
    omega
  have himg : powerExponent n = powerExponent (2^a * f (reverseOddPart m)) := by
    simpa [hrev,doubled hf a _ (Nat.pos_of_ne_zero hz)] using he
  have hval : f (reverseOddPart m) ≠ 0 := by
    intro hh; rw [hh,mul_zero,show powerExponent 0 = 0 by simp [powerExponent]] at himg; omega
  exact ⟨m,Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hm0,hm1⟩,Nat.odd_iff.mpr (by omega),strip_two ha hm0 hin,
    strip_two ha hval (himg ▸ dvd_rfl)⟩

def H1 : Prop := ∀ (f : ℕ → ℕ), HasPermutationRule f → ∀ m : ℕ, 1 < m → Odd m →
  4 ∣ powerExponent m → ¬4 ∣ powerExponent (f (reverseOddPart m))

def H2 : Prop := ∀ (f : ℕ → ℕ), HasPermutationRule f → ∀ m p : ℕ, 1 < m → Odd m →
  p.Prime → Odd p → p ∣ powerExponent m → ¬p ∣ powerExponent (f (reverseOddPart m))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a366278.main := by
  intro hfour hprime
  obtain ⟨f,hf⟩ := rule_exists
  refine ⟨f,hf,?_⟩
  intro n hn he
  by_contra hne
  obtain ⟨m,hm,ho,hx,hy⟩ := odd_core hf (by omega) he
  rcases prime_or_four (by omega : 2 < powerExponent n) with h | ⟨p,hp,hop,h⟩
  · exact hfour f hf m hm ho (h.trans hx) (h.trans hy)
  · exact hprime f hf m p hm ho hp hop (h.trans hx) (h.trans hy)

end OMA.R_oeis_a366278_R1
