import FormalConjectures.Wikipedia.Dickson

-- Reduction Dickson.dickson_conjecture.R2 of Dickson's conjecture:
-- Eliminates ℤ[X], ℤ, .natAbs, and Infinite by shifting linear forms to an admissible
-- Finset (ℕ × ℕ) of positive coprime linear forms a * m + b (1 ≤ a, 1 ≤ b, Nat.Coprime a b)
-- and reducing infinitude to existence of a single simultaneous prime witness.

namespace OMA.R_Dickson_dickson_conjecture_R2

open Polynomial

/-- **Positive-`ℕ` linear-form canonicalization and shift reduction.**
For every finite family `fs : Finset ℤ[X]` of degree-`1` Bunyakovsky polynomials satisfying
`SchinzelCondition fs` and every threshold `K : ℕ`, there exist a shift `N ≥ K` and a finite set
`S : Finset (ℕ × ℕ)` of positive coprime linear forms `(a, b)` such that:
1. Every `(a, b) ∈ S` satisfies `1 ≤ a`, `1 ≤ b`, and `Nat.Coprime a b`;
2. `S` has no fixed prime divisor (`∀ p, p.Prime → ∃ m, ∀ ab ∈ S, ¬ (p ∣ ab.1 * m + ab.2)`); and
3. Any simultaneous prime witness `m : ℕ` for `S` yields `m + N ≥ K` at which every `f ∈ fs` takes
   a prime value `(f.eval ((m + N : ℕ) : ℤ)).natAbs.Prime`. -/
def H1 : Prop :=
  ∀ (fs : Finset ℤ[X]),
    (∀ f ∈ fs, f.degree = 1 ∧ BunyakovskyCondition f) →
    SchinzelCondition fs →
    ∀ K : ℕ, ∃ (N : ℕ) (S : Finset (ℕ × ℕ)),
      K ≤ N ∧
      (∀ ab ∈ S, 1 ≤ ab.1 ∧ 1 ≤ ab.2 ∧ Nat.Coprime ab.1 ab.2) ∧
      (∀ p : ℕ, p.Prime → ∃ m : ℕ, ∀ ab ∈ S, ¬ (p ∣ ab.1 * m + ab.2)) ∧
      (∀ m : ℕ, (∀ ab ∈ S, (ab.1 * m + ab.2).Prime) →
        ∀ f ∈ fs, (f.eval ((m + N : ℕ) : ℤ)).natAbs.Prime)

/-- **Single-witness Dickson conjecture for positive coprime natural linear forms.**
Every finite admissible family `S : Finset (ℕ × ℕ)` of positive coprime linear forms
`a * m + b` (`1 ≤ a`, `1 ≤ b`, `Nat.Coprime a b`) with no fixed prime divisor attains simultaneous
prime values at some `m : ℕ`.

Given `H1`, this hypothesis is logically equivalent to the full Dickson conjecture while
completely eliminating `ℤ[X]`, `ℤ`, `.natAbs`, and `Infinite`. -/
def H2 : Prop :=
  ∀ S : Finset (ℕ × ℕ),
    (∀ ab ∈ S, 1 ≤ ab.1 ∧ 1 ≤ ab.2 ∧ Nat.Coprime ab.1 ab.2) →
    (∀ p : ℕ, p.Prime → ∃ m : ℕ, ∀ ab ∈ S, ¬ (p ∣ ab.1 * m + ab.2)) →
    ∃ m : ℕ, ∀ ab ∈ S, (ab.1 * m + ab.2).Prime

theorem main : H1 → H2 → type_of% @Dickson.dickson_conjecture := by
  intro h1 h2 fs hfs hfs'
  apply Set.infinite_coe_iff.mpr
  apply Set.infinite_of_forall_exists_gt
  intro K
  obtain ⟨N, S, hKN, hSpos, hSadm, hSback⟩ := h1 fs hfs hfs' (K + 1)
  obtain ⟨m, hm⟩ := h2 S hSpos hSadm
  exact ⟨m + N, hSback m hm, by omega⟩

end OMA.R_Dickson_dickson_conjecture_R2
