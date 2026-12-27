import OMAReductions.R_oeis_a072190_R1

/-!
# Reduction of oeis-a072190.R1.H1 via quadratic reciprocity modulo 8

Whenever `p` is prime and `p % 8 = 1` or `p % 8 = 7`, `2` is a quadratic residue modulo `p`
(`jacobiSym 2 p = 1`), so `(2 : ZMod p) ^ (p / 2) = 1` and `orderOf (2 : ZMod p) ≤ p / 2 < p - 1`;
likewise `p = 2` has `orderOf (2 : ZMod 2) = 0 ≠ 1`. Thus every prime below `N` with primitive
root `2` lies strictly in `p % 8 = 3 ∨ p % 8 = 5`.
-/

namespace OMA.R_oeis_a072190_R1_H1_R1

open Filter
open scoped Topology

/-- Quadratic-reciprocity elimination of `p = 2` and `p ≡ ±1 (mod 8)` from base-2 primitive roots. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → orderOf (2 : ZMod p) = p - 1 → p % 8 = 3 ∨ p % 8 = 5

/-- Artin's base-2 density conjecture restricted to primes `p ≡ 3, 5 (mod 8)`. -/
def H2 : Prop :=
  Tendsto (fun N : ℕ => (((Finset.range N).filter
      (fun p => p.Prime ∧ (p % 8 = 3 ∨ p % 8 = 5) ∧ orderOf (2 : ZMod p) = p - 1)).card : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop
    (𝓝 (∏' p : Nat.Primes, (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)))))

theorem main : H1 → H2 → OMA.R_oeis_a072190_R1.H1 := by
  intro hmod8 hdens
  refine hdens.congr fun N => ?_
  have hf :
      (Finset.range N).filter (fun p => p.Prime ∧ (p % 8 = 3 ∨ p % 8 = 5) ∧ orderOf (2 : ZMod p) = p - 1) =
      (Finset.range N).filter (fun p => p.Prime ∧ orderOf (2 : ZMod p) = p - 1) := by
    apply Finset.filter_congr
    intro p _
    constructor
    · rintro ⟨hp, _, hord⟩
      exact ⟨hp, hord⟩
    · rintro ⟨hp, hord⟩
      exact ⟨hp, hmod8 p hp hord, hord⟩
  rw [hf]


end OMA.R_oeis_a072190_R1_H1_R1
