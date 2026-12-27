import OMAStatements.S_oeis_a242720

-- Reduction oeis-a242720.R1 of A242720: Smallest even k such that the pair {k-3,k-1} is not a twin prime pair and lpf(k-1) > lpf(k-3) >= prime(n), where lpf = least prime
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a242720_R1

/-- Finite coverage for all roughness thresholds through `2^70`. -/
def H1 : Prop := ∀ p : ℕ, 3 ≤ p → p ≤ 2^70 → ∃ k : ℕ, Even k ∧ k ≤ p^4 ∧
  ¬ ((k-3).Prime ∧ (k-1).Prime) ∧ (k-3).minFac < (k-1).minFac ∧ p ≤ (k-3).minFac

/-- Sieve for a cofactor avoiding two residue classes at each smaller prime. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 2^70 < p → ∃ q t : ℕ, q.Prime ∧ p ≤ q ∧
  1 < t ∧ q*t+3 ≤ p^4 ∧ (t*(q*t+2)).Coprime (primorial (q-1))

/-- Translating the single primorial coprimality test to consecutive least factors. -/
def H3 : Prop := ∀ q t : ℕ, q.Prime → 3 ≤ q → 1 < t →
  (t*(q*t+2)).Coprime (primorial (q-1)) →
  Even (q*t+3) ∧ ¬ (q*t).Prime ∧ (q*t).minFac = q ∧ q < (q*t+2).minFac

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a242720.main := by
  intro small sieve translate n hn
  let p := OMA.S_oeis_a242720.pr n
  have hp : p.Prime := Nat.prime_nth_prime _
  have hp3 : 3 ≤ p := by
    change 3 ≤ Nat.nth Nat.Prime (n-1)
    rw [← Nat.nth_prime_one_eq_three]
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
  by_cases h : p ≤ 2^70
  · exact small p hp3 h
  obtain ⟨q,t,hq,hpq,ht,hk,hg⟩ := sieve p hp (by omega)
  obtain ⟨he,hc,hl,hr⟩ := translate q t hq (hp3.trans hpq) ht hg
  refine ⟨q*t+3, he, hk, ?_, ?_, ?_⟩
  · simpa only [Nat.add_sub_cancel] using fun z : (q*t).Prime ∧ (q*t+3-1).Prime => hc z.1
  · simpa only [Nat.add_sub_cancel, show q*t+3-1 = q*t+2 by omega, hl] using hr
  · simpa only [Nat.add_sub_cancel, hl] using hpq

end OMA.R_oeis_a242720_R1
