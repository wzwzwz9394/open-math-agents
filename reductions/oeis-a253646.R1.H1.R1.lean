import OMAReductions.R_oeis_a253646_R1

/-!
# Reduction of oeis-a253646.R1.H1 by absorbing the prime set and pruning base-10/base-50 classes

Because `p ^ 0 = 1` is zeroless, the prime set A253646 is unconditionally contained in A253647.
Moreover, for every `n ≥ 100` in A253647, `Zeroless n` rules out `n % 10 = 0` and `(n / 10) % 10 = 0`,
while `Zeroless (n ^ 2)` rules out `n % 50 ∈ {5, 45}` because `(50 * q ± 5) ^ 2 ≡ 025 (mod 1000)`
always has hundreds digit `0`.
-/

namespace OMA.R_oeis_a253646_R1_H1_R1

open OMA.S_oeis_a253646

/-- Inclusion of A253646 in A253647 and elimination of `n % 10 = 0`, `(n / 10) % 10 = 0`, and `n % 50 ∈ {5, 45}` for `n ≥ 100`. -/
def H1 : Prop :=
  ({p : ℕ | p.Prime ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 6 → Zeroless (p ^ k)} ⊆
    {n : ℕ | ∀ k : ℕ, k ≤ 6 → Zeroless (n ^ k)}) ∧
  (∀ n : ℕ, 100 ≤ n → (∀ k : ℕ, k ≤ 6 → Zeroless (n ^ k)) →
    1 ≤ n % 10 ∧ 1 ≤ (n / 10) % 10 ∧ n % 50 ≠ 5 ∧ n % 50 ≠ 45)

/-- Explicit upper bound on the residue-filtered tail `n ≥ 100` of A253647. -/
def H2 : Prop :=
  ∃ N : ℕ, 100 ≤ N ∧
    {n : ℕ | 100 ≤ n ∧ 1 ≤ n % 10 ∧ 1 ≤ (n / 10) % 10 ∧ n % 50 ≠ 5 ∧ n % 50 ≠ 45 ∧
      ∀ k : ℕ, k ≤ 6 → Zeroless (n ^ k)} ⊆ Set.Iic N

theorem main : H1 → H2 → OMA.R_oeis_a253646_R1.H1 := by
  rintro ⟨hsub, hmod⟩ ⟨N, hN100, hbound⟩
  have hB : {n : ℕ | ∀ k : ℕ, k ≤ 6 → Zeroless (n ^ k)} ⊆ Set.Iic N := by
    intro n hn
    simp only [Set.mem_setOf_eq, Set.mem_Iic] at hn ⊢
    by_cases h100 : 100 ≤ n
    · obtain ⟨hd0, hd1, h5, h45⟩ := hmod n h100 hn
      exact hbound ⟨h100, hd0, hd1, h5, h45, hn⟩
    · omega
  exact ⟨N, hsub.trans hB, hB⟩

end OMA.R_oeis_a253646_R1_H1_R1
