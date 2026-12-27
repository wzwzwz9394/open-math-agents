import OMAReductions.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open UniqueFactorizationMonoid
open scoped BigOperators

namespace OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

-- The abc conjecture of Masser and Oesterle.
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c →
    Nat.Coprime a b → (c : ℝ) ≤ K * (radical (a * b * c) : ℝ) ^ (1 + ε)

-- Langevin (1993), by a Belyi map: under abc, a polynomial F with d distinct
-- rational roots has rad F(a) at least a constant times a^(d - 2 - eps).
-- Here F is the product of the 49 shifts, so d - 2 = 47 exceeds 37.
def H2 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c →
    Nat.Coprime a b → (c : ℝ) ≤ K * (radical (a * b * c) : ℝ) ^ (1 + ε)) →
  ∀ z : Fin 49 → ℕ, Function.Injective z →
    ∃ C : ℕ, ∀ a : ℕ, (∀ i, z i < a) →
      a ^ 37 ≤ C * radical (∏ i, (a - z i))

theorem main : H1 → H2 →
    OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro habc hlang z hz
  obtain ⟨C, hC⟩ := hlang habc z hz
  refine ⟨C, fun a ha => (hC a ha).trans (Nat.mul_le_mul_left C ?_)⟩
  exact Nat.le_of_dvd (Finset.prod_pos fun i _ => Nat.radical_pos _) radical_prod_dvd

end OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
