import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Lossless `81`-scaled discriminant collapse and symmetric triple-factorization of
`9 * (108 * t + 1) ^ 3 - 1` for
`mo-337954.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3`.

For `d = 36 * r + 1` (`0 < r`) and `u = 108 * t + 1`, whenever `d ∣ 9 * u ^ 3 - 1`, the
discriminant `Q = (4 * r - 1) ^ 2 + 256 * (L / d)` satisfies the exact `81`-scaled identity
`81 * Q = (d + 6 * u) ^ 2 + 4 * ((9 * u ^ 3 - 1) / d)`.
Writing the quotient `(9 * u ^ 3 - 1) / d` as a product `a * (a + d + 6 * u)` turns
`81 * Q` into the exact square `(2 * a + d + 6 * u) ^ 2`. Modulo `27` and `4`, every even
factor `a` satisfies `a ≡ 28 (mod 36)`, so writing `a = 36 * m + 28` forces
`2 * a + d + 6 * u = 9 * (8 * m + 4 * r + 72 * t + 7)`, whence `Q = (8 * m + 4 * r + 72 * t + 7) ^ 2`
and `Nat.sqrt Q % 4 = 3` hold automatically. This eliminates `L`, `Q`, natural division,
divisibility, `IsSquare`, `Nat.sqrt`, `% 4`, and natural subtraction completely.

* `H1`: exact `81`-scaled discriminant identity
  `81 * Q = (d + 6 * u) ^ 2 + 4 * ((9 * u ^ 3 - 1) / d)` whenever `0 < r` and `d ∣ 9 * u ^ 3 - 1`.
* `H2`: exact `9`-scaled square-root and mod-4 reconstruction from
  `81 * Q = (d + 6 * u) ^ 2 + 4 * ((36 * m + 28) * (36 * m + 36 * r + 648 * t + 35))`.
* `H3` (open core): existence of `(r, t, m : ℕ)` with `Squarefree (36 * r + 1)`, `0 < r`, and
  `(36 * r + 1) * (36 * m + 28) * (36 * m + 36 * r + 648 * t + 35) + 1 = 9 * (108 * t + 1) ^ 3`.
-/

namespace OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

/-- Exact `81`-scaled discriminant identity collapsing `Q = (4 * r - 1) ^ 2 + 256 * (L / d)`
to `(d + 6 * u) ^ 2 + 4 * ((9 * u ^ 3 - 1) / d)` for `d = 36 * r + 1` and `u = 108 * t + 1`. -/
def H1 : Prop :=
  ∀ r t : ℕ, 0 < r →
    (36 * r + 1) ∣ 9 * (108 * t + 1) ^ 3 - 1 →
    let d : ℕ := 36 * r + 1
    let u : ℕ := 108 * t + 1
    let L : ℕ := t * ((9 * r + 1) ^ 2 + 81 * (9 * r + 1) * t + 2187 * t ^ 2) + 2 * r ^ 2
    let Q : ℕ := (4 * r - 1) ^ 2 + 256 * (L / d)
    81 * Q = (d + 6 * u) ^ 2 + 4 * ((9 * u ^ 3 - 1) / d)

/-- Exact `9`-scaled square-root and mod-4 reconstruction: from the completed-square identity
for `81 * Q`, deduce `IsSquare Q` and `Nat.sqrt Q % 4 = 3`. -/
def H2 : Prop :=
  ∀ r t m Q : ℕ,
    81 * Q = (36 * r + 1 + 6 * (108 * t + 1)) ^ 2 +
      4 * ((36 * m + 28) * (36 * m + 36 * r + 648 * t + 35)) →
    IsSquare Q ∧ Nat.sqrt Q % 4 = 3

/-- Existence of a subtraction-free, division-free triple factorization of
`9 * (108 * t + 1) ^ 3 - 1` with `Squarefree (36 * r + 1)` and `0 < r`. -/
def H3 : Prop :=
  ∃ r t m : ℕ,
    Squarefree (36 * r + 1) ∧ 0 < r ∧
    (36 * r + 1) * (36 * m + 28) * (36 * m + 36 * r + 648 * t + 35) + 1 =
      9 * (108 * t + 1) ^ 3

theorem main :
    H1 → H2 → H3 →
      OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3
  rcases h3 with ⟨r, t, m, hsq, hr0, hfac⟩
  have hfac' :
      (36 * r + 1) * ((36 * m + 28) * (36 * m + 36 * r + 648 * t + 35)) + 1 =
        9 * (108 * t + 1) ^ 3 := by
    simpa [Nat.mul_assoc] using hfac
  have hsub :
      9 * (108 * t + 1) ^ 3 - 1 =
        (36 * r + 1) * ((36 * m + 28) * (36 * m + 36 * r + 648 * t + 35)) := by
    omega
  have hdvd : (36 * r + 1) ∣ 9 * (108 * t + 1) ^ 3 - 1 := ⟨_, hsub⟩
  have hquot :
      (9 * (108 * t + 1) ^ 3 - 1) / (36 * r + 1) =
        (36 * m + 28) * (36 * m + 36 * r + 648 * t + 35) := by
    rw [hsub, Nat.mul_div_cancel_left _ (by omega)]
  have h81 := h1 r t hr0 hdvd
  dsimp only at h81
  rw [hquot] at h81
  obtain ⟨hsqQ, hmod4⟩ := h2 r t m _ h81
  exact ⟨r, t, hsq, hr0, hdvd, hsqQ, hmod4⟩

end OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
