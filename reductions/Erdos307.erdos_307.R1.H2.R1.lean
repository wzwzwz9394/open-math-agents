import OMAReductions.R_Erdos307_erdos_307_R1

namespace OMA.R_Erdos307_erdos_307_R1_H2_R1

/-- Distinct primes dividing a number can be collected into a single divisor. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (n : ℕ), (∀ p ∈ S, p.Prime) →
    (∀ p ∈ S, p ∣ n) → (∏ p ∈ S, p) ∣ n

/-- Each prime must annihilate the opposite cofactor sum modulo itself.
Only an upper bound on the product of the two normalized sums is needed. -/
def H2 : Prop :=
  ∃ P Q : Finset ℕ, P.Nonempty ∧ Q.Nonempty ∧
    (∀ p ∈ P, p.Prime) ∧ (∀ q ∈ Q, q.Prime) ∧
    (∀ p ∈ P, p ∣ (∑ q ∈ Q, ∏ s ∈ Q.erase q, s)) ∧
    (∀ q ∈ Q, q ∣ (∑ p ∈ P, ∏ r ∈ P.erase p, r)) ∧
    (∑ p ∈ P, ∏ r ∈ P.erase p, r) * (∑ q ∈ Q, ∏ s ∈ Q.erase q, s) <
      2 * ((∏ p ∈ P, p) * (∏ q ∈ Q, q))

theorem main : H1 → H2 → OMA.R_Erdos307_erdos_307_R1.H2 := by
  intro collect witness
  obtain ⟨P, Q, hp, hq, pp, pq, dp, dq, bound⟩ := witness
  have pos : ∀ (S : Finset ℕ), S.Nonempty → (∀ p ∈ S, p.Prime) →
      0 < (∑ p ∈ S, ∏ r ∈ S.erase p, r) := by
    intro S hs primes
    exact Finset.sum_pos (fun p _ => Finset.prod_pos fun r hr =>
      (primes r (Finset.mem_of_mem_erase hr)).pos) hs
  refine ⟨P, Q, hp, hq, pp, pq, ?_⟩
  have divides := Nat.mul_dvd_mul (collect Q _ pq dq) (collect P _ pp dp)
  rw [mul_comm] at divides
  symm
  exact Nat.eq_of_dvd_of_lt_two_mul (Nat.mul_pos (pos P hp pp) (pos Q hq pq)).ne'
    divides bound

end OMA.R_Erdos307_erdos_307_R1_H2_R1
