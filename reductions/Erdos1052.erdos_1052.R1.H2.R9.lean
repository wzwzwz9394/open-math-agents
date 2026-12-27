import OMAReductions.R_Erdos1052_erdos_1052_R1

/-!
# Reduction R9 of Erdos1052.erdos_1052.R1.H2

Parent H2: ∃ A, v₂(n) ≤ A for every unitary perfect n whose odd part is not squarefree.

Split on whether `5² ∣ n`:
* H1 — `25 ∣ n`. Contains Wall's example `2^18 · 3 · 5^4 · …`.
* H2 — `25 ∤ n` but the odd part is still not squarefree. Contains `90 = 2 · 3² · 5`.

Proving both closes the parent via `A = max(A₁, A₂)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R9

/-- Bound v₂ on unitary perfect numbers with non-squarefree odd part and `25 ∣ n`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    5 ^ 2 ∣ n →
    padicValNat 2 n ≤ A

/-- Bound v₂ on unitary perfect numbers with non-squarefree odd part and `25 ∤ n`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ¬ (5 ^ 2 ∣ n) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1.H2 := by
  intro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n hn hnsq => ?_⟩
  by_cases h25 : 5 ^ 2 ∣ n
  · exact le_max_of_le_left (h1 n hn hnsq h25)
  · exact le_max_of_le_right (h2 n hn hnsq h25)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R9
