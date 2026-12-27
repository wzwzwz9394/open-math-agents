import OMAReductions.R_Erdos386_erdos_386_R1

namespace OMA.R_Erdos386_erdos_386_R1_H2_R1

/-- A finite set of primes determines the support of its squarefree product. -/
def H1 : Prop :=
  ∀ s : Finset ℕ, (∀ r ∈ s, Nat.Prime r) →
    Squarefree (∏ r ∈ s, r) ∧ (∏ r ∈ s, r).primeFactors = s

/-- Find a consecutive block whose product exceeds half the coefficient
and for which adding k and n-k has a carry in each prime base in the block.
No constraints on other bases or on additional carries are needed. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ n k p q : ℕ, N ≤ n ∧ 2 ≤ k ∧ 2 * k ≤ n ∧ p < q ∧
    let s := (Finset.Ico p q).image (Nat.nth Nat.Prime)
    n.choose k < 2 * (∏ r ∈ s, r) ∧
      ∀ r ∈ s, ∃ j ∈ Finset.Ico 1 (Nat.log r n + 1),
        r ^ j ≤ k % (r ^ j) + (n - k) % (r ^ j)

theorem main : H1 → H2 → OMA.R_Erdos386_erdos_386_R1.H2 := by
  intro hprod hcarry N
  obtain ⟨n, k, p, q, hn, hk, hkn, hpq, h⟩ := hcarry N
  refine ⟨n, hn, k, hk, hkn, p, q, hpq, ?_⟩
  let s := (Finset.Ico p q).image (Nat.nth Nat.Prime)
  have prime : ∀ r ∈ s, Nat.Prime r := by
    intro r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    exact Nat.prime_nth_prime i
  have lekn : k ≤ n := by omega
  have dvd : (∏ r ∈ s, r) ∣ n.choose k := by
    apply Finset.prod_primes_dvd _ (fun r hr => (prime r hr).prime)
    intro r hr
    obtain ⟨j, hj, hc⟩ := h.2 r hr
    by_contra hd
    have hz := Nat.factorization_eq_zero_of_not_dvd hd
    rw [Nat.factorization_choose (prime r hr) lekn (Nat.lt_succ_self _)] at hz
    exact (Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hc⟩⟩).ne' hz
  have eq : n.choose k = ∏ r ∈ s, r := by
    obtain ⟨m, hm⟩ := dvd
    have pos := Nat.choose_pos lekn
    have bound : n.choose k < 2 * (∏ r ∈ s, r) := h.1
    rw [hm, Nat.mul_comm] at bound
    have small : m < 2 := by
      by_contra! ht
      exact bound.not_ge (Nat.mul_le_mul_right _ ht)
    have nz : m ≠ 0 := by
      intro he
      simp [hm, he] at pos
    rw [hm, show m = 1 by omega, Nat.mul_one]
  rw [eq]
  exact hprod s prime

end OMA.R_Erdos386_erdos_386_R1_H2_R1
