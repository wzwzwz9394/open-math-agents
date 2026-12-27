import OMAReductions.R_oeis_a037071_R2
import Mathlib

/-! Lucas N+1 certificates for high-position replacements in Hasler’s digit-nine conjecture. -/
namespace OMA.R_oeis_a037071_R2_H1_R1

-- Binary Lucas trace evaluation: V_0=2, V_1=t, V_{j+2}=t*V_{j+1}-V_j.
private def advance {R : Type*} [CommRing R] (t : R) (bit : Bool) (p : R × R) : R × R :=
  let middle := p.1*p.2-t
  if bit then (middle,p.2^2-2) else (p.1^2-2,middle)

private def lucasPair {R : Type*} [CommRing R] (t : R) : ℕ → R × R :=
  Nat.binaryRec (2,t) (fun b _ p => advance t b p)


private def certificate (q : ℕ) (t : ℤ) : Prop :=
  (lucasPair (t:ZMod q) (q+1)).1 = 2 ∧
  IsUnit ((lucasPair (t:ZMod q) ((q+1)/2)).1 - 2) ∧
  IsUnit ((lucasPair (t:ZMod q) ((q+1)/5)).1 - 2)

/-- Find a short prime when its trailing nines supply a small power of ten,
or give a bounded Lucas trace when that power exceeds the square-root threshold.
Changing position k of an all-nines word makes q+1 divisible by 10^k. -/
def H1 : Prop := ∀ n p : ℕ, 0 < n → p.Prime → OMA.S_oeis_a037071.countDigit 9 p = n →
  10^(n+1) ≤ p → ∃ q : ℕ, 1 < q ∧ q < 10^(n+1) ∧ OMA.S_oeis_a037071.countDigit 9 q = n ∧
  ((q.Prime ∧ ∀ k : ℕ, 10^k ∣ q+1 → (10^k-1)^2 ≤ q) ∨
   ∃ k t : ℕ, t < q ∧ 10^k ∣ q+1 ∧ q < (10^k-1)^2 ∧ certificate q t)

/-- Soundness of the binary Lucas test using the known factor 10^k of q+1. -/
def H2 : Prop := ∀ (q k : ℕ) (t : ℤ), 1 < q → 10^k ∣ q+1 →
  q < (10^k-1)^2 → certificate q t → q.Prime

theorem main : H1 → H2 → OMA.R_oeis_a037071_R2.H1 := by
  intro search sound n p hn hp hc hlong
  obtain ⟨q,hq,hsize,hcount,hw⟩ := search n p hn hp hc hlong
  refine ⟨q,hsize,?_,hcount⟩
  rcases hw with hlow | ⟨k,t,_,hd,hbound,hcert⟩
  · exact hlow.1
  · exact sound q k t hq hd hbound hcert

end OMA.R_oeis_a037071_R2_H1_R1
