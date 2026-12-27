import OMAReductions.R_oeis_a107655_R1_H2_R1
import Mathlib

namespace TotientCounts

/-- A prime whose square divides `m` divides the base of any power equal to `φ(m)`. -/
theorem prime_dvd_of_sq_dvd_of_totient_eq_pow {m d n p : ℕ}
    (hp : p.Prime) (hpm : p ^ 2 ∣ m) (hφ : Nat.totient m = d ^ n) : p ∣ d := by
  apply hp.dvd_of_dvd_pow (n := n)
  rw [← hφ]
  have hdvd := Nat.totient_dvd_of_dvd hpm
  rw [show Nat.totient (p ^ 2) = p * (p - 1) by
    simpa only [pow_one] using Nat.totient_prime_pow_succ hp 1] at hdvd
  exact (dvd_mul_right p (p - 1)).trans hdvd

/-- Every odd prime divisor of a number with power-of-two totient is a Fermat prime
and occurs to the first power. -/
theorem odd_prime_structure_of_totient_eq_two_pow {m s p : ℕ}
    (hφ : Nat.totient m = 2 ^ s) (hp : p.Prime) (hpodd : p ≠ 2) (hpm : p ∣ m) :
    ¬ p ^ 2 ∣ m ∧ ∃ j : ℕ, p = 2 ^ (2 ^ j) + 1 := by
  constructor
  · intro hsq
    exact hpodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (prime_dvd_of_sq_dvd_of_totient_eq_pow hp hsq hφ))
  · have hdvd := Nat.totient_dvd_of_dvd hpm
    rw [Nat.totient_prime hp, hφ] at hdvd
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    have hpk : p = 2 ^ k + 1 := (Nat.sub_add_cancel hp.one_lt.le).symm.trans
      (congrArg (· + 1) hk)
    have hk0 : k ≠ 0 := by
      intro heq
      exact hpodd (by simpa only [heq, pow_zero] using hpk)
    obtain ⟨j, hj⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < (2 : ℕ)) hk0 (hpk ▸ hp)
    exact ⟨j, hpk.trans (congrArg (fun e : ℕ => 2 ^ e + 1) hj)⟩

end TotientCounts
namespace TotientCounts
open Finset

private theorem squarefree_form (S : Finset ℕ) (h : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S,p).divisors.card = 2^S.card ∧ (∏ p ∈ S,p).totient = ∏ p ∈ S,(p-1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have pp := h p (mem_insert_self ..)
    have ps (q) (hq : q ∈ S) := h q (mem_insert_of_mem hq)
    obtain ⟨hc,ht⟩ := ih ps
    have co : p.Coprime (∏ q ∈ S,q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes pp (ps q hq)).mpr (fun he => hp (he ▸ hq))
    rw [prod_insert hp,prod_insert hp,card_insert_of_notMem hp,co.card_divisors_mul,
      Nat.totient_mul co,Nat.totient_prime pp,hc,ht,pp.divisors,pow_succ]
    simp [pp.ne_one,Ne.symm pp.ne_one,mul_comm]

/-- For fixed d, the core runs over divisors of one integer independent of n;
there are at most v₂(d) primes outside it, all shifted divisors of d^n. -/
theorem certificate {d n : ℕ} (hd : 1 < d) :
    (∃ m : ℕ, 1 < m ∧ m.divisors.card = d ∧ m.totient = d^n) ↔
    ∃ c : ℕ, c ∣ d^(d-1) ∧ ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ ¬ p ∣ d) ∧
      c.divisors.card * 2^S.card = d ∧ c.totient * (∏ p ∈ S, (p-1)) = d^n := by
  classical
  have hd0 : d ≠ 0 := by omega
  have common (c : ℕ) (hc : c ∣ d^(d-1)) (S : Finset ℕ)
      (hS : ∀ p ∈ S, Nat.Prime p ∧ ¬p ∣ d) :
      (c*(∏ p ∈ S,p)).divisors.card = c.divisors.card * 2^S.card ∧
      (c*(∏ p ∈ S,p)).totient = c.totient * (∏ p ∈ S,(p-1)) := by
    have co : c.Coprime (∏ p ∈ S,p) := Nat.coprime_prod_right_iff.mpr fun p hp =>
      ((hS p hp).1.coprime_iff_not_dvd.mpr fun hpc => (hS p hp).2 ((hS p hp).1.dvd_of_dvd_pow (hpc.trans hc))).symm
    obtain ⟨ha,hb⟩ := squarefree_form S (fun p hp => (hS p hp).1)
    rw [co.card_divisors_mul,Nat.totient_mul co,ha,hb]; exact ⟨rfl,rfl⟩
  constructor
  · rintro ⟨m,hm,hτ,hφ⟩
    have hm0 : m ≠ 0 := by omega
    let A := m.primeFactors ∩ d.primeFactors
    let S := m.primeFactors \ d.primeFactors
    let c := ∏ p ∈ A,p^(m.factorization p)
    have hS (p) (hp : p ∈ S) : Nat.Prime p ∧ ¬ p ∣ d := by
      obtain ⟨hpm,hdp⟩ := mem_sdiff.mp hp
      have pp := Nat.prime_of_mem_primeFactors hpm
      exact ⟨pp,fun hh => hdp (Nat.mem_primeFactors.mpr ⟨pp,hh,hd0⟩)⟩
    have split : c * (∏ p ∈ S,p) = m := by
      have he (p) (hp : p ∈ S) : m.factorization p = 1 := by
        have hpm := (mem_sdiff.mp hp).1
        have hpos : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hpm
        have hpp := (hS p hp).1
        have hlt : ¬ 2 ≤ m.factorization p := fun h => (hS p hp).2
          (prime_dvd_of_sq_dvd_of_totient_eq_pow hpp ((hpp.pow_dvd_iff_le_factorization hm0).mpr h) hφ)
        omega
      calc
        _ = c * ∏ p ∈ S,p^m.factorization p := by congr 1; exact prod_congr rfl fun p hp => by rw [he p hp,pow_one]
        _ = _ := (prod_inter_mul_prod_sdiff m.primeFactors d.primeFactors (fun p => p^m.factorization p)).trans (Nat.prod_factorization_pow_eq_self hm0)
    have hc : c ∣ d^(d-1) := by
      have hrad : (∏ p ∈ A,p) ∣ d := (Finset.prod_dvd_prod_of_subset A d.primeFactors id (Finset.inter_subset_right ..)).trans (Nat.prod_primeFactors_dvd d)
      apply dvd_trans _ (pow_dvd_pow_of_dvd hrad (d-1))
      rw [← Finset.prod_pow]
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      have hpd := dvd_prod_of_mem (fun p => m.factorization p+1) (mem_inter.mp hp).1
      rw [← Nat.card_divisors hm0,hτ] at hpd
      exact pow_dvd_pow _ (by have := Nat.le_of_dvd (by omega : 0<d) hpd; omega)
    have hc' := common c hc S hS
    rw [split] at hc'
    exact ⟨c,hc,S,hS,hc'.1.symm.trans hτ,hc'.2.symm.trans hφ⟩
  · rintro ⟨c,hc,S,hS,hτ,hφ⟩
    obtain ⟨ha,hb⟩ := common c hc S hS
    refine ⟨_,?_,ha.trans hτ,hb.trans hφ⟩
    exact lt_of_lt_of_le (hd.trans_eq (ha.trans hτ).symm) (Nat.card_divisors_le_self _)

end TotientCounts
namespace TotientCounts
open Finset

private theorem primePowerCard {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p^a).divisors.card = a+1 := by
  simp [Nat.divisors_prime_pow hp]

private theorem exponents {p c A B : ℕ} (hp : p.Prime) (hne : 2 ≠ p)
    (h : c ∣ 2^A*p^B) : ∃ a b : ℕ, c = 2^a*p^b ∧ c.divisors.card = (a+1)*(b+1) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
  obtain ⟨a,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu
  obtain ⟨b,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hv
  exact ⟨a,b,rfl,by rw [((Nat.coprime_primes Nat.prime_two hp).mpr hne |>.pow a b).card_divisors_mul,
    primePowerCard Nat.prime_two,primePowerCard hp]⟩

def mixedCores (d : ℕ) : Finset (ℕ × ℕ) :=
  if d=6 then {(4,1),(9,1)} else if d=10 then {(16,1),(625,1)} else
    {(32,1),(243,1),(12,1),(18,1),(4,2),(9,2)}

private theorem table : ∀ (d : Fin 13) (a b k : Fin 12),
    (d.val=6 ∨ d.val=10 ∨ d.val=12) → k.val≠0 →
    (a.val+1)*(b.val+1)*2^k.val=d.val →
    (2^a.val*(if d.val=10 then 5 else 3)^b.val,k.val) ∈ mixedCores d.val := by decide +kernel

theorem mixed {d n : ℕ} (hd : d=6 ∨ d=10 ∨ d=12) (hn : d ≤ n) :
    (∃ m : ℕ, 1 < m ∧ m.divisors.card=d ∧ m.totient=d^n) ↔
    ∃ c : ℕ, ∃ S : Finset ℕ, (c,S.card) ∈ mixedCores d ∧
      (∀ p ∈ S, Nat.Prime p ∧ ¬p ∣ d) ∧ c.totient*(∏ p ∈ S,(p-1))=d^n := by
  have hd' : 1 < d := by omega
  rw [certificate hd']
  constructor
  · rintro ⟨c,hc,S,hS,hcard,hprod⟩
    have hcpos : 0 < c := Nat.pos_of_dvd_of_pos hc (by positivity)
    have hk : S.card ≠ 0 := by
      intro he
      have he' := Finset.card_eq_zero.mp he
      rw [he'] at hprod; simp only [Finset.prod_empty,mul_one] at hprod
      have hle := (Nat.totient_le c).trans (Nat.le_of_dvd (by positivity) hc)
      rw [hprod] at hle
      exact (not_lt_of_ge hle) (pow_lt_pow_right₀ hd' (by omega))
    have ex : ∃ a b : ℕ, c=2^a*(if d=10 then 5 else 3)^b ∧ c.divisors.card=(a+1)*(b+1) := by
      rcases hd with rfl|rfl|rfl
      · exact exponents (p:=3) (A:=5) (B:=5) (by decide) (by decide) hc
      · exact exponents (p:=5) (A:=9) (B:=9) (by decide) (by decide) hc
      · exact exponents (p:=3) (A:=22) (B:=11) (by decide) (by decide) hc
    obtain ⟨a,b,ha,hb⟩ := ex
    rw [hb] at hcard
    have hd12 : d ≤ 12 := by omega
    have h1 : (a+1)*(b+1) ≤ d := by rw [← hcard]; exact Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : 2^S.card ≤ d := by rw [← hcard]; exact Nat.le_mul_of_pos_left _ (by positivity)
    have hk' := Nat.lt_two_pow_self (n:=S.card)
    have ha' : a+1 ≤ (a+1)*(b+1) := Nat.le_mul_of_pos_right _ (by omega)
    have hb' : b+1 ≤ (a+1)*(b+1) := Nat.le_mul_of_pos_left _ (by omega)
    refine ⟨c,S,?_,hS,hprod⟩
    rw [ha]
    exact table ⟨d,by omega⟩ ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨S.card,by omega⟩ hd hk hcard
  · rintro ⟨c,S,hcs,hS,hprod⟩
    have valid : ∀ z ∈ mixedCores d, z.1 ∣ d^(d-1) ∧ z.1.divisors.card*2^z.2=d := by
      rcases hd with rfl|rfl|rfl <;> decide +kernel
    obtain ⟨hc,hc'⟩ := valid _ hcs
    exact ⟨c,hc,S,hS,hc',hprod⟩

end TotientCounts

theorem OMA.solution : OMA.R_oeis_a107655_R1_H2_R1.H1 := fun _ _ hd hn => TotientCounts.mixed hd hn
