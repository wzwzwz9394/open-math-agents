import OMAReductions.R_Green87_green_87_decreasing_R1

/-!
# Probability Bounds (`0 ≤ p k ≤ 1`) and Parity Split (`Even k` vs. `Odd k`) for Cameron's Fixed-Set Monotonicity Conjecture (`Green87.R1.H2`)

Unconditionally proves:
1. For every `n, k : ℕ`, the finite proportion `Green87.i n k` satisfies `0 ≤ Green87.i n k ≤ 1`
   (by `Nat.card_le_card_of_injective Subtype.val`).
2. Hence any limiting sequence `p : ℕ → ℝ` with `Green87.i n k → p k` satisfies
   `0 ≤ p k ∧ p k ≤ 1` for every `k : ℕ` (via `ge_of_tendsto'` / `le_of_tendsto'`).

Splits `Green87.green_87.decreasing.R1.H2` (`∀ k ≥ 2, p (k + 1) < p k`) cleanly by the parity of
`k` into:
- `H1`: even set sizes `Even k` (`2 ≤ k`), equipped with `∀ j, 0 ≤ p j ∧ p j ≤ 1`;
- `H2`: odd set sizes `Odd k` (`3 ≤ k`), equipped with `∀ j, 0 ≤ p j ∧ p j ≤ 1`.
-/

namespace OMA.R_Green87_green_87_decreasing_R1_H2_R1

open Filter Topology

private lemma green87_i_bounds (n k : ℕ) : 0 ≤ Green87.i n k ∧ Green87.i n k ≤ 1 := by
  unfold Green87.i
  have hden_pos : (0 : ℝ) < (Nat.card (Equiv.Perm (Fin n)) : ℝ) := by
    have hpos : 0 < Nat.card (Equiv.Perm (Fin n)) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      exact Nat.factorial_pos n
    exact_mod_cast hpos
  have hle : Nat.card {σ : Equiv.Perm (Fin n) // Green87.FixesSet σ k} ≤
      Nat.card (Equiv.Perm (Fin n)) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hle_r : (Nat.card {σ : Equiv.Perm (Fin n) // Green87.FixesSet σ k} : ℝ) ≤
      (Nat.card (Equiv.Perm (Fin n)) : ℝ) := by exact_mod_cast hle
  exact ⟨by positivity, (div_le_one hden_pos).mpr hle_r⟩

/-- Strict decrease `p (k + 1) < p k` for even `k ≥ 2` with unit-interval limit bounds. -/
def H1 : Prop :=
  ∀ p : ℕ → ℝ, (∀ k, Tendsto (fun n ↦ Green87.i n k) atTop (𝓝 (p k))) →
    (∀ j, 0 ≤ p j ∧ p j ≤ 1) →
    ∀ k : ℕ, 2 ≤ k → Even k → p (k + 1) < p k

/-- Strict decrease `p (k + 1) < p k` for odd `k ≥ 3` with unit-interval limit bounds. -/
def H2 : Prop :=
  ∀ p : ℕ → ℝ, (∀ k, Tendsto (fun n ↦ Green87.i n k) atTop (𝓝 (p k))) →
    (∀ j, 0 ≤ p j ∧ p j ≤ 1) →
    ∀ k : ℕ, 3 ≤ k → Odd k → p (k + 1) < p k

theorem main : H1 → H2 → OMA.R_Green87_green_87_decreasing_R1.H2 := by
  intro hev hodd p hp k hk
  have hp_bounds : ∀ j, 0 ≤ p j ∧ p j ≤ 1 := fun j =>
    ⟨ge_of_tendsto' (hp j) (fun n => (green87_i_bounds n j).1),
     le_of_tendsto' (hp j) (fun n => (green87_i_bounds n j).2)⟩
  rcases Nat.even_or_odd k with hk_ev | hk_odd
  · exact hev p hp hp_bounds k hk hk_ev
  · have hk3 : 3 ≤ k := by
      obtain ⟨m, hm⟩ := hk_odd
      omega
    exact hodd p hp hp_bounds k hk3 hk_odd

end OMA.R_Green87_green_87_decreasing_R1_H2_R1
