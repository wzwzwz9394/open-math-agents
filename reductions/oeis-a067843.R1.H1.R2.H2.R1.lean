import OMAReductions.R_oeis_a067843_R1_H1_R2

/-!
For a fixed number of prime factors, search up to an explicit bound. The
companion proof obtains that bound by adjoining the least remaining prime:
with r factors left and prefix product M, the next prime is at most 2*M*r.
-/
namespace OMA.R_oeis_a067843_R1_H1_R2_H2_R1

/-- A finite exclusion problem for each fixed cardinality k. -/
def H1 : Prop :=
  let limit := Nat.rec (motive := fun _ => ℕ → ℕ) id (fun r next m => next (m * (2*m*(r+1))))
  ∀ k : ℕ, 33 < k → Odd k → ∀ N ≤ limit k 1,
    Squarefree N → N.Coprime 6 → (∀ p ∈ N.primeFactors, p%3=2) →
    N%24=11 → N.primeFactors.card=k → N ≠ 2*N.totient+3

/-- Effective finiteness for all squarefree solutions with prime factors at least five. -/
def H2 : Prop :=
  let limit := Nat.rec (motive := fun _ => ℕ → ℕ) id (fun r next m => next (m * (2*m*(r+1))))
  ∀ N : ℕ, Squarefree N → (∀ p ∈ N.primeFactors, 5 ≤ p) →
    N = 2*N.totient+3 → N ≤ limit N.primeFactors.card 1

theorem main : H1 → H2 → OMA.R_oeis_a067843_R1_H1_R2.H2 := by
  intro finite bound N sq cop res modN odd card eq
  have large (p : ℕ) (hp : p ∈ N.primeFactors) : 5 ≤ p := by
    have prime := (Nat.prime_of_mem_primeFactors hp).two_le
    have cls := res p hp
    have ne : p ≠ 2 := by
      rintro rfl
      have := Nat.dvd_of_mem_primeFactors hp
      omega
    omega
  exact finite _ card odd N (bound N sq large eq) sq cop res modN rfl eq

end OMA.R_oeis_a067843_R1_H1_R2_H2_R1
