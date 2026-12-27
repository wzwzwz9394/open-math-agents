import OMAReductions.R_Erdos153_erdos_153_R1_H2_R1

/-!
# Exact `M = 0` Discharge, Monotonicity in `M`, and `M = 1` vs. Dyadic `2^r` Split for `Erdos153.erdos_153.R1.H2.R1.H1`

Unconditionally proves:
1. `M = 0`: `0 * (n * (n + 1) / 2) = 0 ≤ ∑ gaps²` holds for every `n` and `A`.
2. **Full monotonicity in `M`**: if `M₁ ≤ M₂`, then `Nat.sqrt M₁ ≤ Nat.sqrt M₂`, so the dense
   diameter hypothesis `4 * D < (Nat.sqrt M₁ + 1) * n * (n + 1)` implies the `M₂` diameter
   hypothesis, while `M₁ * T ≤ M₂ * T` transfers the lower bound back from `M₂` to `M₁`.

Using `M ≤ 2 ^ M`, splits the dense open core `OMA.R_Erdos153_erdos_153_R1_H2_R1.H1` cleanly into:
- `H1`: unit-constant gap-energy bound `M = 1` (`4 * D < 2 * n * (n + 1)`);
- `H2`: dyadic gap-energy bounds `M = 2 ^ r` (`1 ≤ r`).
-/

namespace OMA.R_Erdos153_erdos_153_R1_H2_R1_H1_R1

open scoped Pointwise

/-- Unit-constant (`M = 1`) dense gap-energy lower bound (`4 * D < 2 * n * (n + 1)`). -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Finset ℕ) (hA : A.Nonempty),
    A.card = n → IsSidon (A : Set ℕ) →
    4 * (A.max' hA - A.min' hA) < 2 * n * (n + 1) →
    n * (n + 1) / 2 ≤
      ∑ i : Fin ((A + A).card - 1),
        (((A + A).orderIsoOfFin rfl ⟨i.1 + 1, by omega⟩ : ℕ) -
         ((A + A).orderIsoOfFin rfl ⟨i.1, by omega⟩ : ℕ)) ^ 2

/-- Dyadic (`M = 2 ^ r`, `1 ≤ r`) dense gap-energy lower bounds. -/
def H2 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Finset ℕ) (hA : A.Nonempty),
    A.card = n → IsSidon (A : Set ℕ) →
    4 * (A.max' hA - A.min' hA) < (Nat.sqrt (2 ^ r) + 1) * n * (n + 1) →
    2 ^ r * (n * (n + 1) / 2) ≤
      ∑ i : Fin ((A + A).card - 1),
        (((A + A).orderIsoOfFin rfl ⟨i.1 + 1, by omega⟩ : ℕ) -
         ((A + A).orderIsoOfFin rfl ⟨i.1, by omega⟩ : ℕ)) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos153_erdos_153_R1_H2_R1.H1 := by
  intro h1 hdyad M
  by_cases hM0 : M = 0
  · subst hM0
    exact ⟨0, fun n _ A _ _ _ _ => by simp⟩
  · by_cases hM1 : M = 1
    · subst hM1
      obtain ⟨N, hN⟩ := h1
      refine ⟨N, fun n hn A hA hcard hS hdiam => ?_⟩
      simpa using hN n hn A hA hcard hS (by simpa using hdiam)
    · obtain ⟨N, hN⟩ := hdyad M (by omega)
      have hle : M ≤ 2 ^ M := Nat.le_of_lt Nat.lt_two_pow_self
      have hsq : Nat.sqrt M ≤ Nat.sqrt (2 ^ M) := Nat.sqrt_le_sqrt hle
      refine ⟨N, fun n hn A hA hcard hS hdiam => ?_⟩
      have hdiam' :
          4 * (A.max' hA - A.min' hA) < (Nat.sqrt (2 ^ M) + 1) * n * (n + 1) := by
        have hmul : (Nat.sqrt M + 1) * n * (n + 1) ≤ (Nat.sqrt (2 ^ M) + 1) * n * (n + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right hsq 1))
        exact lt_of_lt_of_le hdiam hmul
      exact le_trans (Nat.mul_le_mul_right _ hle) (hN n hn A hA hcard hS hdiam')

end OMA.R_Erdos153_erdos_153_R1_H2_R1_H1_R1
