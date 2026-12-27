import OMAReductions.R_Erdos420_erdos_420_parts_i_R2

/-!
For each new integer m choose one prime divisor p. Its contribution to the
relative divisor count gain is at least 1/(v_p((m-1)!)+1), hence at least
p/(2m) by Legendre's bound. Summing the absolute gains with the initial
divisor count as a common lower bound leaves a short interval problem
involving only prime divisors. The same prime may be chosen repeatedly.
-/

open scoped ArithmeticFunction.sigma

namespace OMA.R_Erdos420_erdos_420_parts_i_R2_H2_R1

/-- The elementary gain from one prime dividing the next integer. -/
def H1 : Prop :=
  ∀ m p : ℕ, p.Prime → p ∣ m + 1 →
    p * σ 0 m.factorial ≤ 2 * (m + 1) * (σ 0 (m + 1).factorial - σ 0 m.factorial)

/-- Prime divisors selected from consecutive integers have arbitrarily
large total weight relative to the right endpoint in a polylogarithmic window. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ A : ℕ, ∃ N : ℕ, ∀ n ≥ N,
    ∃ p : ℕ → ℕ, (∀ i < (Nat.log 2 n) ^ C, (p i).Prime ∧ p i ∣ n + i + 1) ∧
      A * (n + (Nat.log 2 n) ^ C) ≤ ∑ i ∈ Finset.range ((Nat.log 2 n) ^ C), p i

theorem main : H1 → H2 → OMA.R_Erdos420_erdos_420_parts_i_R2.H2 := by
  intro gain mass
  obtain ⟨C, hC⟩ := mass
  refine ⟨C, fun M => ?_⟩
  obtain ⟨N, hN⟩ := hC (2 * M)
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨p, hp, hs⟩ := hN n (by omega)
  let L := (Nat.log 2 n) ^ C
  let t := fun i : ℕ => σ 0 (n + i).factorial
  have mono : Monotone t := by
    intro i j hij
    simp only [t, ArithmeticFunction.sigma_zero_apply]
    exact Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.factorial_ne_zero _)
      (Nat.factorial_dvd_factorial (Nat.add_le_add_left hij n)))
  have bound (k : ℕ) (hk : k ≤ L) :
      (∑ i ∈ Finset.range k, p i) * t 0 ≤ 2 * (n + L) * (t k - t 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨hprime, hdvd⟩ := hp k hk
      have step : p k * t 0 ≤ 2 * (n + L) * (t (k + 1) - t k) := by
        calc
          _ ≤ p k * t k := Nat.mul_le_mul_left _ (mono (Nat.zero_le k))
          _ ≤ 2 * (n + k + 1) * (t (k + 1) - t k) := by
            simpa only [t, Nat.add_assoc] using gain (n + k) (p k) hprime hdvd
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega))
      rw [Finset.sum_range_succ, add_mul]
      refine (Nat.add_le_add (ih (by omega)) step).trans_eq ?_
      rw [← mul_add]
      have h₀ : t 0 ≤ t k := mono (Nat.zero_le k)
      have h₁ : t k ≤ t (k + 1) := mono (Nat.le_succ k)
      congr 1
      omega
  change M * t 0 ≤ t L
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * (n + L) by omega)
  calc
    _ = 2 * M * (n + L) * t 0 := by ring
    _ ≤ _ := Nat.mul_le_mul_right (t 0) hs
    _ ≤ _ := bound L le_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sub_le _ _)

end OMA.R_Erdos420_erdos_420_parts_i_R2_H2_R1
