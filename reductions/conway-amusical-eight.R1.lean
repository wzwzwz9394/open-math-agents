import OMAStatements.S_conway_amusical_eight
import Mathlib

-- Reduction conway-amusical-eight.R1 of Conway's amusical permutation problem:
-- Eliminates Option, Option.bind, step, and run by proving that any stop corresponds to a
-- positive return g^[k] 8 = 8 of the underlying total map g : ℕ → ℕ, and any such return forces
-- the forward orbit {g^[m] 8} to be periodic and bounded. Because g is a bijection on ℕ,
-- unboundedness of the orbit of 8 (H2) is logically equivalent to never returning to 8.

namespace OMA.R_conway_amusical_eight_R1

/-- **Option-to-orbit equivalence and periodic orbit boundedness.**
Let `g : ℕ → ℕ` be Conway's amusical permutation (`3*(x/2)` for even `x`, `3*(x/4)+1` for
`x ≡ 1 (mod 4)`, `3*(x/4)+2` for `x ≡ 3 (mod 4)`):
1. Whenever `run n = none`, some positive iterate returns to `8`: `∃ k ≥ 1, g^[k] 8 = 8`.
2. Whenever `g^[k] 8 = 8` for some `k ≥ 1`, the entire forward orbit `{g^[m] 8 | m : ℕ}` is
   periodic modulo `k` and hence uniformly bounded above by some `M : ℕ`. -/
def H1 : Prop :=
  let g : ℕ → ℕ := fun x =>
    if x % 2 = 0 then 3 * (x / 2)
    else if x % 4 = 1 then 3 * (x / 4) + 1
    else 3 * (x / 4) + 2
  (∀ n : ℕ, OMA.S_conway_amusical_eight.run n = none →
    ∃ k : ℕ, 1 ≤ k ∧ g^[k] 8 = 8) ∧
  (∀ k : ℕ, 1 ≤ k → g^[k] 8 = 8 →
    ∃ M : ℕ, ∀ m : ℕ, g^[m] 8 ≤ M)

/-- **Unboundedness of Conway's orbit of `8`.**
The forward orbit of `8` under Conway's amusical permutation `g` is unbounded in `ℕ`.
Because `g` is a bijection on `ℕ`, an orbit is unbounded if and only if it never returns to its
starting point, so `H2` is logically equivalent to the full conjecture while eliminating `Option`,
`step`, and `run`. -/
def H2 : Prop :=
  let g : ℕ → ℕ := fun x =>
    if x % 2 = 0 then 3 * (x / 2)
    else if x % 4 = 1 then 3 * (x / 4) + 1
    else 3 * (x / 4) + 2
  ∀ M : ℕ, ∃ m : ℕ, M < g^[m] 8

theorem main : H1 → H2 → type_of% @OMA.S_conway_amusical_eight.main := by
  rintro ⟨hret, hbdd⟩ hunbdd n hnone
  obtain ⟨k, hk1, hk8⟩ := hret n hnone
  obtain ⟨M, hM⟩ := hbdd k hk1 hk8
  obtain ⟨m, hm⟩ := hunbdd M
  exact absurd (hM m) (not_le_of_gt hm)

end OMA.R_conway_amusical_eight_R1
