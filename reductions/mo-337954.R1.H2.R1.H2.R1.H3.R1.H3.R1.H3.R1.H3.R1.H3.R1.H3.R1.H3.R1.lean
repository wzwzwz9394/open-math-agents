import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Lossless quadratic-discriminant `256`-descent and decoupled cubic-root elimination of `k`
for `mo-337954.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3`.

In the 3-variable cubic-quadratic equation
`t * ((9 * r + 1) ^ 2 + 81 * (9 * r + 1) * t + 2187 * t ^ 2) + 2 * r ^ 2 =`
`(k + 1) * (36 * r + 1) * (4 * r + 64 * k + 63)`,
the exact polynomial identity
`5184 * L - (9 * (108 * t + 1) ^ 3 - 1) = (36 * r + 1) * (4 * (81 * t + 2) * (36 * r + 324 * t - 1))`
together with `Nat.Coprime (36 * r + 1) 5184` shows that `(36 * r + 1) ∣ L` is equivalent to the
`r`-decoupled cubic-root divisibility `(36 * r + 1) ∣ 9 * (108 * t + 1) ^ 3 - 1`.
Completing the square in `k` via
`256 * (k + 1) * (4 * r + 64 * k + 63) + (4 * r - 1) ^ 2 = (128 * k + 4 * r + 127) ^ 2`
eliminates `k` completely: whenever `Q = (4 * r - 1) ^ 2 + 256 * (L / (36 * r + 1))` is a
perfect square with `Nat.sqrt Q % 4 = 3`, 2-adic descent forces `Nat.sqrt Q = 128 * k + 4 * r + 127`
for a unique `k : ℕ` solving the 3-variable equation.

* `H1`: decoupled cubic-root divisibility `(36 * r + 1) ∣ 9 * (108 * t + 1) ^ 3 - 1` implies
  `(36 * r + 1) ∣ L` and strict positivity of the quotient `L / (36 * r + 1)`.
* `H2`: 2-adic square-root descent from `IsSquare ((4 * r - 1) ^ 2 + 256 * q)` and
  `Nat.sqrt ((4 * r - 1) ^ 2 + 256 * q) % 4 = 3` to `∃ k : ℕ, (k + 1) * (4 * r + 64 * k + 63) = q`.
* `H3` (open core): existence of a 2-variable witness `(r, t : ℕ)` with `Squarefree (36 * r + 1)`,
  `0 < r`, decoupled cubic-root divisibility `(36 * r + 1) ∣ 9 * (108 * t + 1) ^ 3 - 1`, and
  `IsSquare Q ∧ Nat.sqrt Q % 4 = 3`.
-/

namespace OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

/-- Decoupled cubic-root divisibility and quotient positivity: for `0 < r`,
`(36 * r + 1) ∣ 9 * (108 * t + 1) ^ 3 - 1` implies `(36 * r + 1) ∣ L` and `0 < L / (36 * r + 1)`. -/
def H1 : Prop :=
  ∀ r t : ℕ, 0 < r →
    (36 * r + 1) ∣ 9 * (108 * t + 1) ^ 3 - 1 →
    let L : ℕ := t * ((9 * r + 1) ^ 2 + 81 * (9 * r + 1) * t + 2187 * t ^ 2) + 2 * r ^ 2
    (36 * r + 1) ∣ L ∧ 0 < L / (36 * r + 1)

/-- Exact 2-adic square-root descent: for `0 < r` and `0 < q`, if `(4 * r - 1) ^ 2 + 256 * q`
is a square whose integer square root is `3 (mod 4)`, then `q = (k + 1) * (4 * r + 64 * k + 63)`
for some `k : ℕ`. -/
def H2 : Prop :=
  ∀ r q : ℕ, 0 < r → 0 < q →
    IsSquare ((4 * r - 1) ^ 2 + 256 * q) →
    Nat.sqrt ((4 * r - 1) ^ 2 + 256 * q) % 4 = 3 →
    ∃ k : ℕ, (k + 1) * (4 * r + 64 * k + 63) = q

/-- Existence of a 2-variable witness `(r, t : ℕ)` with `Squarefree (36 * r + 1)`, `0 < r`,
decoupled cubic-root divisibility `(36 * r + 1) ∣ 9 * (108 * t + 1) ^ 3 - 1`, and a
`3 (mod 4)` square discriminant `Q = (4 * r - 1) ^ 2 + 256 * (L / (36 * r + 1))`. -/
def H3 : Prop :=
  ∃ r t : ℕ,
    Squarefree (36 * r + 1) ∧ 0 < r ∧
    (36 * r + 1) ∣ 9 * (108 * t + 1) ^ 3 - 1 ∧
    let L : ℕ := t * ((9 * r + 1) ^ 2 + 81 * (9 * r + 1) * t + 2187 * t ^ 2) + 2 * r ^ 2
    let Q : ℕ := (4 * r - 1) ^ 2 + 256 * (L / (36 * r + 1))
    IsSquare Q ∧ Nat.sqrt Q % 4 = 3

theorem main :
    H1 → H2 → H3 → OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3
  rcases h3 with ⟨r, t, hsq, hr0, hcub, hsqQ, hmod4⟩
  obtain ⟨hdvd, hqpos⟩ := h1 r t hr0 hcub
  set L : ℕ := t * ((9 * r + 1) ^ 2 + 81 * (9 * r + 1) * t + 2187 * t ^ 2) + 2 * r ^ 2
  obtain ⟨k, hk⟩ := h2 r (L / (36 * r + 1)) hr0 hqpos hsqQ hmod4
  refine ⟨r, k, t, hsq, hr0, ?_⟩
  calc
    L = (36 * r + 1) * (L / (36 * r + 1)) := (Nat.mul_div_cancel' hdvd).symm
    _ = (36 * r + 1) * ((k + 1) * (4 * r + 64 * k + 63)) := by rw [hk]
    _ = (k + 1) * (36 * r + 1) * (4 * r + 64 * k + 63) := by ring

end OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
