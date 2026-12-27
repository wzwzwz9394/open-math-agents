import OMAReductions.R_Erdos313_erdos_313_R1_H2_R1

/-!
# Exact Sylvester-Set Discharge of `k ≤ 3` (`{2, 3, 7}`), Dyadic Cardinality Reduction (`2^m`), and `k = 4` vs. `k ≥ 5` Split for `Erdos313.erdos_313.R1.H2.R1.H1`

Unconditionally proves:
1. **Exact discharge of `k ≤ 3`**: the Sylvester prime set `P = {2, 3, 7}` satisfies
   `P.card = 3`, every `p ∈ P` is prime, every `p ∈ P` divides `(∏ q ∈ P.erase p, q) + 1`
   (`2 ∣ 22`, `3 ∣ 15`, `7 ∣ 7`), and `1/2 + 1/3 + 1/7 = 41/42 < 3/2`.
2. **Dyadic cardinality monotonicity**: since `k ≤ 2 ^ k`, any valid set `P` of size at least
   `2 ^ k` also has size at least `k`.

Splits the remaining `4 ≤ k` regime cleanly into:
- `H1`: cardinality threshold `k = 4`;
- `H2`: dyadic cardinality thresholds `2 ^ m` (`3 ≤ m`: `8, 16, 32, ...`).
-/

namespace OMA.R_Erdos313_erdos_313_R1_H2_R1_H1_R2

private lemma sylvester_three :
    ∃ P : Finset ℕ, 3 ≤ P.card ∧
      (∀ p ∈ P, p.Prime) ∧
      (∀ p ∈ P, p ∣ (∏ q ∈ P.erase p, q) + 1) ∧
      (∑ p ∈ P, (1 : ℚ) / p) < 3 / 2 := by
  refine ⟨{2, 3, 7}, by decide, ?_, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · norm_num

/-- Cardinality threshold `k = 4` for primary pseudoperfect prime sets with reciprocal sum `< 3/2`. -/
def H1 : Prop :=
  ∃ P : Finset ℕ, 4 ≤ P.card ∧
    (∀ p ∈ P, p.Prime) ∧
    (∀ p ∈ P, p ∣ (∏ q ∈ P.erase p, q) + 1) ∧
    (∑ p ∈ P, (1 : ℚ) / p) < 3 / 2

/-- Dyadic cardinality thresholds `2 ^ m` (`3 ≤ m`) for primary pseudoperfect prime sets. -/
def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ P : Finset ℕ, 2 ^ m ≤ P.card ∧
    (∀ p ∈ P, p.Prime) ∧
    (∀ p ∈ P, p ∣ (∏ q ∈ P.erase p, q) + 1) ∧
    (∑ p ∈ P, (1 : ℚ) / p) < 3 / 2

theorem main : H1 → H2 → OMA.R_Erdos313_erdos_313_R1_H2_R1.H1 := by
  intro h4 hdyad k
  by_cases hle3 : k ≤ 3
  · obtain ⟨P, hcard, hpr, hdvd, hsum⟩ := sylvester_three
    exact ⟨P, le_trans hle3 hcard, hpr, hdvd, hsum⟩
  · by_cases hk4 : k = 4
    · subst hk4
      exact h4
    · obtain ⟨P, hcard, hpr, hdvd, hsum⟩ := hdyad k (by omega)
      have hle : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
      exact ⟨P, le_trans hle hcard, hpr, hdvd, hsum⟩

end OMA.R_Erdos313_erdos_313_R1_H2_R1_H1_R2
