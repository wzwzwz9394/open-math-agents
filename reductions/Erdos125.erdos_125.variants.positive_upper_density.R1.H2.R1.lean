import OMAReductions.R_Erdos125_erdos_125_variants_positive_upper_density_R1

open scoped Pointwise Classical

namespace OMA.R_Erdos125_erdos_125_variants_positive_upper_density_R1_H2_R1

/-- The first k powers give distinct subset sums below b^k by positional uniqueness. -/
def H1 : Prop :=
  ∀ b k N : ℕ, 2 ≤ b → b ^ k ≤ N →
    2 ^ k ≤ ((Finset.range N).filter fun n =>
      ∃ s : Finset ℕ, n = ∑ i ∈ s, b ^ i).card

/-- At arbitrarily large common cutoffs, bound the number of equal-sum quadruples
by a constant times the squared number of full digit-block pairs divided by N. -/
def H2 : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ ∀ M : ℕ, ∃ N k l : ℕ, M ≤ N ∧ 3 ^ k ≤ N ∧ 4 ^ l ≤ N ∧
    N * Finset.addEnergy
      ((Finset.range N).filter fun n => ∃ s : Finset ℕ, n = ∑ i ∈ s, 3 ^ i)
      ((Finset.range N).filter fun n => ∃ t : Finset ℕ, n = ∑ j ∈ t, 4 ^ j)
      ≤ c * ((2 ^ k) ^ 2 * (2 ^ l) ^ 2)

theorem main : H1 → H2 → OMA.R_Erdos125_erdos_125_variants_positive_upper_density_R1.H2 := by
  rintro h ⟨c, hc, scales⟩
  refine ⟨2 * c, by omega, fun M => ?_⟩
  obtain ⟨N, k, l, hM, hk, hl, he⟩ := scales M
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hk
  refine ⟨2 * N, by omega, by omega, ?_⟩
  let A := (Finset.range N).filter fun n => ∃ s : Finset ℕ, n = ∑ i ∈ s, 3 ^ i
  let B := (Finset.range N).filter fun n => ∃ t : Finset ℕ, n = ∑ j ∈ t, 4 ^ j
  have ha : 2 ^ k ≤ A.card := h 3 k N (by decide) hk
  have hb : 2 ^ l ≤ B.card := h 4 l N (by decide) hl
  let P := (2 ^ k : ℕ) ^ 2 * (2 ^ l) ^ 2
  have lower : P ≤ (A + B).card * Finset.addEnergy A B :=
    (Nat.mul_le_mul (Nat.pow_le_pow_left ha 2) (Nat.pow_le_pow_left hb 2)).trans
      (Finset.le_card_add_mul_addEnergy A B)
  have bound : N ≤ c * (A + B).card := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < P by unfold P; positivity)
    calc
      N * P ≤ N * ((A + B).card * Finset.addEnergy A B) := Nat.mul_le_mul_left N lower
      _ = (A + B).card * (N * Finset.addEnergy A B) := mul_left_comm _ _ _
      _ ≤ (A + B).card * (c * P) := Nat.mul_le_mul_left _ he
      _ = c * (A + B).card * P := by ring
  rw [mul_assoc]
  refine Nat.mul_le_mul_left 2 (bound.trans (Nat.mul_le_mul_left c (Finset.card_le_card ?_)))
  intro n hnmem
  obtain ⟨a, ha', b, hb', rfl⟩ := Finset.mem_add.mp hnmem
  obtain ⟨haN, s, hs⟩ := Finset.mem_filter.mp ha'
  obtain ⟨hbN, t, ht⟩ := Finset.mem_filter.mp hb'
  rw [Finset.mem_range] at haN hbN
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), s, t, congrArg₂ (· + ·) hs ht⟩

end OMA.R_Erdos125_erdos_125_variants_positive_upper_density_R1_H2_R1
