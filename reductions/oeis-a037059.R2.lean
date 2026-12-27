import OMAStatements.S_oeis_a037059
import Mathlib

/-! For a given number of threes, it suffices to find any prime of width
at most one more than that count. The hypothesis needs no minimality test.
The converse below shows that this numerical search condition is necessary. -/
namespace OMA.R_oeis_a037059_R2
open OMA.S_oeis_a037059

/-- If primes with this many threes exist, at least one fits into n+1 digits. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → (∃ p : ℕ, p.Prime ∧ countDigit 3 p = n) →
  ∃ q : ℕ, q < 10^(n+1) ∧ q.Prime ∧ countDigit 3 q = n

/-- A prime with this many threes and at most one further digit has the
specified form. This is a statement about any such prime. -/
def H2 : Prop := ∀ n p : ℕ, 2 ≤ n → p.Prime → countDigit 3 p = n → p < 10^(n+1) →
  ∃ k c : ℕ, k ≤ n ∧ c ∈ ({1,2,4,5,7,8} : Finset ℕ) ∧
    (p : ℤ) = ((10^(n+1)/3 : ℕ) : ℤ) + ((c : ℤ)-3)*10^k

theorem shortWidth_necessary (root : type_of% @OMA.S_oeis_a037059.main) : H1 := by
  classical
  intro n hn hex
  let p := Nat.find hex
  have hp : IsLeastPrimeWithDigits 3 n p := by
    refine ⟨(Nat.find_spec hex).1,(Nat.find_spec hex).2,?_⟩
    exact fun q hq prime eqn => Nat.find_min hex hq ⟨prime,eqn⟩
  obtain ⟨k,c,hk,hc,he⟩ := root n p (by omega) hp
  refine ⟨p,?_,hp.1,hp.2.1⟩
  have hc8 : c ≤ 8 := by simp at hc; omega
  have hsmall : (10:ℤ)^k ≤ (10:ℤ)^n := pow_le_pow_right₀ (by decide) hk
  have hh : ((c:ℤ)-3)*10^k ≤ 5*(10:ℤ)^n := by
    calc
      _ ≤ 5*(10:ℤ)^k := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      _ ≤ _ := by linarith
  have hdiv := Nat.div_mul_le_self (10^(n+1)) 3
  rw [pow_succ] at hdiv ⊢ he
  have ht : 0 < (10:ℕ)^n := by positivity
  zify at hdiv ht ⊢
  push_cast at hdiv he ⊢
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a037059.main := by
  intro h1 h2 n p hn hp
  by_cases hz : n = 0
  · subst n
    have hp2 : p = 2 := by
      have hl := hp.1.two_le
      by_contra! h
      exact hp.2.2 2 (by omega) (by decide) (by decide)
    subst p
    exact ⟨0,2,by decide,by decide,by decide⟩
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨q,hq,hprime,hcount⟩ := h1 n hn2 ⟨p,hp.1,hp.2.1⟩
    have hle : p ≤ q := le_of_not_gt (fun lt => hp.2.2 q lt hprime hcount)
    exact h2 n p hn2 hp.1 hp.2.1 (hle.trans_lt hq)

end OMA.R_oeis_a037059_R2
