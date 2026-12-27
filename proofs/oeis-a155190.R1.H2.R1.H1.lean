import OMAReductions.R_oeis_a155190_R1_H2_R1

/-! Mark proper multiples by geometric binary masks. Each composite
has a least prime divisor in the sieved range. A balanced union of
shifts by positive triangular numbers covers the required interval.
The auxiliary bit at zero permits triangular inputs and is removed
using the nontriangular hypothesis. -/

namespace PrimeCover

def run (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => let a := run d e; a ||| (a <<< (d*2^e))

def cross (B d : ℕ) := run d ((B/d).log2+1) <<< (2*d)

def sieve (B : ℕ) : ℕ → ℕ → ℕ
  | 0, d => if Nat.gcd d 30030 = 1 || d ≤ 13 then cross B d else 0
  | e+1,d => sieve B e d ||| sieve B e (d+2^e)

def primes (B e : ℕ) :=
  ((run 4 e <<< 3) &&& ((2^B-1) ^^^ (sieve B 10 2)))

def tri (k : ℕ) := k*(k+1)/2

def sums (s : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => s
  | e+1,a =>
    let b := a+2^e
    sums s e a ||| (sums s e b <<< (tri b-tri a))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem certified :
  ((sums (primes 1048576 18 ||| 1) 11 1 <<< 1) ||| (2^90442-1)) % (2^1048576) = 2^1048576-1 := by decide +kernel

lemma run_bit (d e j : ℕ) (h : j < 2^e) : (run d e).testBit (d*j) = true := by
  induction e generalizing j with
  | zero =>
    have : j = 0 := by simpa using h
    simp [run,this]
  | succ e ih =>
    rw [run,Nat.testBit_or,Bool.or_eq_true]
    rw [pow_succ] at h
    by_cases hj : j < 2^e
    · exact Or.inl (ih j hj)
    right
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,← Nat.mul_sub]
    exact ⟨Nat.mul_le_mul_left d (by omega),ih _ (by omega)⟩

lemma run_read (d e n : ℕ) (h : (run d e).testBit n = true) :
    ∃ j < 2^e, n = d*j := by
  induction e generalizing n with
  | zero =>
    have he := Nat.testBit_two_pow (n:=0) (m:=n)
    change (1:ℕ).testBit n = true at h
    rw [pow_zero,h,eq_comm,decide_eq_true_eq] at he
    exact ⟨0,by decide,by omega⟩
  | succ e ih =>
    rw [run,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq] at h
    rw [pow_succ]
    rcases h with h | ⟨hl,hh⟩
    · obtain ⟨j,hj,he⟩ := ih _ h
      exact ⟨j,by omega,he⟩
    · obtain ⟨j,hj,he⟩ := ih _ hh
      exact ⟨j+2^e,by omega,by rw [mul_add];omega⟩

lemma crossed {B d n : ℕ} (hd : d.Prime) (h : d ∣ n) (hlt : d < n) (hn : n < B) :
    (cross B d).testBit n = true := by
  obtain ⟨j,rfl⟩ := h
  have hj : 2 ≤ j := by
    by_contra! h
    have := Nat.mul_le_mul_left d (show j ≤ 1 by omega)
    omega
  have hu : j ≤ B/d := (Nat.le_div_iff_mul_le hd.pos).mpr (by rw [mul_comm];omega)
  have he : 2*d ≤ d*j := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hj
  rw [cross,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,mul_comm 2 d,
    ← Nat.mul_sub]
  exact ⟨by rwa [mul_comm] at he,run_bit d _ _ (by have := Nat.lt_log2_self (n:=B/d);omega)⟩

lemma sieve_bit {B d n : ℕ} (hd : d.Prime) (h : d ∣ n) (hlt : d < n) (hn : n < B)
    (e a : ℕ) (hl : a ≤ d) (hu : d < a+2^e) : (sieve B e a).testBit n = true := by
  induction e generalizing a with
  | zero =>
    have he : a=d := by simp at hu;omega
    subst a
    have ok : Nat.gcd d 30030 = 1 ∨ d ≤ 13 := by
      by_cases ht : d ≤ 13
      · exact Or.inr ht
      left
      apply hd.coprime_iff_not_dvd.mpr
      rw [show 30030=2*3*5*7*11*13 by decide]
      intro hh
      simp only [hd.dvd_mul] at hh
      rcases hh with ((((h|h)|h)|h)|h)|h <;> have := Nat.le_of_dvd (by decide) h <;> omega
    simpa only [sieve,Bool.or_eq_true,decide_eq_true_eq,if_pos ok] using crossed hd h hlt hn
  | succ e ih =>
    rw [sieve,Nat.testBit_or,Bool.or_eq_true]
    rw [pow_succ] at hu
    by_cases hc : d < a+2^e
    · exact Or.inl (ih a hl hc)
    exact Or.inr (ih _ (by omega) (by omega))

lemma sieve_off {n B s : ℕ} (h : ((2^B-1) ^^^ s).testBit n = true)
    (hn : n < B) (hs : s.testBit n = true) : False := by
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true hn,hs] at h
  contradiction

lemma read_prime {n : ℕ} (h : (primes 1048576 18).testBit n = true) :
    n.Prime ∧ n%4 = 3 := by
  rw [primes,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftLeft,
    Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hl,hr⟩,hu⟩ := h
  obtain ⟨j,hj,he⟩ := run_read _ _ _ hr
  have hn : n < 1048576 := by omega
  refine ⟨?_,by omega⟩
  by_contra hp
  have hf := Nat.minFac_prime (show n ≠ 1 by omega)
  have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hp
  have hlt := (Nat.not_prime_iff_minFac_lt (by omega : 2 ≤ n)).mp hp
  have hd : n.minFac < 2 + 2^10 := by nlinarith
  have hv := sieve_bit hf (Nat.minFac_dvd n) hlt hn 10 2 hf.two_le hd
  exact sieve_off hu hn hv

lemma tri_mono : Monotone tri := by
  intro i j h
  exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

lemma read_sums (s e a n : ℕ) (h : (sums s e a).testBit n = true) :
    ∃ k p, a ≤ k ∧ s.testBit p = true ∧ p+tri k=n+tri a := by
  induction e generalizing a n with
  | zero => exact ⟨a,n,le_rfl,h,rfl⟩
  | succ e ih =>
    simp only [sums,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h | ⟨hl,hh⟩
    · exact ih _ _ h
    obtain ⟨k,p,hk,hp,he⟩ := ih _ _ hh
    have := tri_mono (Nat.le_add_right a (2^e))
    exact ⟨k,p,(Nat.le_add_right a _).trans hk,hp,by omega⟩

lemma high_bit {B s n b : ℕ} (h : (s ||| (2^b-1)) % (2^B) = 2^B-1)
    (hn : n < B) (hl : b ≤ n) : s.testBit n = true := by
  have he := congrArg (fun v : ℕ => v.testBit n) h
  rw [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,decide_eq_true hn,
    Bool.true_and,Nat.testBit_or,Nat.testBit_two_pow_sub_one,
    decide_eq_false (not_lt.mpr hl),Bool.or_false] at he
  exact he

lemma finite {n : ℕ} (hn : 90441 < n) (hu : n < 1048576)
    (ht : ¬∃ k : ℕ, n=tri k) :
    ∃ p k : ℕ, p.Prime ∧ p % 4 = 3 ∧ 0 < k ∧ p + k*(k+1)/2 = n := by
  have h := high_bit certified hu hn
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨k,p,hk,hp,he⟩ := read_sums _ _ _ _ h.2
  rw [show tri 1=1 by rfl,Nat.sub_add_cancel h.1] at he
  rw [Nat.testBit_or,Bool.or_eq_true] at hp
  rcases hp with hp|hp
  · exact ⟨p,k,(read_prime hp).1,(read_prime hp).2,hk,he⟩
  · have hb := Nat.testBit_two_pow (n:=0) (m:=p)
    rw [pow_zero,hp,eq_comm,decide_eq_true_eq] at hb
    exact (ht ⟨k,by omega⟩).elim

end PrimeCover

theorem OMA.solution : OMA.R_oeis_a155190_R1_H2_R1.H1 := by
  intro n hn hu ht
  exact PrimeCover.finite hn hu ht
