import OMAReductions.R_mo_327108_R1_H2_R2

/-!
Split H1 at M = 300.
-/

namespace OMA.R_mo_327108_R1_H2_R2_H1_R1

open PowerSeries
open scoped PowerSeries.WithPiTopology

def H1 : Prop :=
  ∀ (M : ℕ), M ≤ 300 → ∀ [NeZero M], 109 < M → ¬ IsPrimePow M → ¬ 16 ∣ M →
    (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ^ 3 ∣ M) →
    ∃ U : Finset (ZMod M)ˣ, Fintype.card (ZMod M)ˣ < 2 * U.card ∧
      ∀ a ∈ U, ∃ i : ℕ, (Fintype.card (Nat.Partition i) : ZMod M) = a.val

def H2 : Prop :=
  ∀ (M : ℕ), 300 < M → ∀ [NeZero M], 109 < M → ¬ IsPrimePow M → ¬ 16 ∣ M →
    (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ^ 3 ∣ M) →
    ∃ U : Finset (ZMod M)ˣ, Fintype.card (ZMod M)ˣ < 2 * U.card ∧
      ∀ a ∈ U, ∃ i : ℕ, (Fintype.card (Nat.Partition i) : ZMod M) = a.val

theorem main : H1 → H2 → OMA.R_mo_327108_R1_H2_R2.H1 := by
  intro h1 h2 M
  by_cases h : M ≤ 300
  · exact h1 M h
  · exact h2 M (Nat.lt_of_not_ge h)

end OMA.R_mo_327108_R1_H2_R2_H1_R1
