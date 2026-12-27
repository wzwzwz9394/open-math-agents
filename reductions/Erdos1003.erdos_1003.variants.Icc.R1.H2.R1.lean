import OMAReductions.R_Erdos1003_erdos_1003_variants_Icc_R1

namespace OMA.R_Erdos1003_erdos_1003_variants_Icc_R1_H2_R1

/-- A row of positive multiples of d with less than one extra unit of d
above its minimum possible sum must be constant. -/
def H1 : Prop :=
  ∀ (f : ℕ → ℕ) (m d : ℕ), 0 < d →
    (∀ i : ℕ, i < m → 0 < f i ∧ d ∣ f i) →
    (∑ i ∈ Finset.range m, f i) < (m + 1) * d →
    ∀ i : ℕ, i < m → f i = d

/-- Seek a common divisor on an interval of r rows of width m, with
average totient strictly below (1 + 1/m) times that divisor. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ a r d : ℕ, 0 < a ∧ 0 < r ∧ 0 < d ∧
    (∀ t : ℕ, t < r * m → d ∣ Nat.totient (a + t)) ∧
    (∑ j ∈ Finset.range r, ∑ i ∈ Finset.range m,
      Nat.totient (a + j * m + i)) < r * ((m + 1) * d)

theorem main : H1 → H2 → OMA.R_Erdos1003_erdos_1003_variants_Icc_R1.H2 := by
  intro rigid intervals k hk N
  let m := N + k + 1
  obtain ⟨a, r, d, ha, _, hd, hdiv, hsum⟩ := intervals m (by unfold m; omega)
  obtain ⟨j, hj, small⟩ : ∃ j ∈ Finset.range r,
      (∑ i ∈ Finset.range m, Nat.totient (a + j * m + i)) < (m + 1) * d := by
    by_contra! h
    apply (not_le_of_gt hsum)
    simpa using Finset.sum_le_sum h
  have row := rigid (fun i => Nat.totient (a + j * m + i)) m d hd (by
    intro i hi
    refine ⟨Nat.totient_pos.mpr (by omega), ?_⟩
    rw [Nat.add_assoc]
    apply hdiv
    have bound := Nat.mul_le_mul_right m (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
    rw [Nat.succ_mul] at bound
    omega) small
  let n := a + j * m + N
  refine ⟨n, by unfold n; omega, by unfold n; omega, ?_⟩
  intro i hi
  have equal : Nat.totient (n + i) = Nat.totient (n + i + 1) := by
    unfold n
    rw [Nat.add_assoc (a + j * m) N i, Nat.add_assoc (a + j * m) (N + i) 1]
    exact (row (N + i) (by unfold m; omega)).trans
      (row (N + i + 1) (by unfold m; omega)).symm
  rw [← Nat.totient_mul_prod_primeFactors, ← Nat.totient_mul_prod_primeFactors, equal]
  exact mul_right_comm _ _ _

end OMA.R_Erdos1003_erdos_1003_variants_Icc_R1_H2_R1
