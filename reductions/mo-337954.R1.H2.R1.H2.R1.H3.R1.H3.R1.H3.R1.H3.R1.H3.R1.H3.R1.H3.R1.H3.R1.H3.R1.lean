import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Lossless dual conductor-9 Eisenstein-norm fibration and automatic 2-adic/3-adic
`324`-descent for
`mo-337954.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3`.

Setting `A = 9 * m + 7`, `S = 2 * r + m + 18 * t + 1`, and `y = 36 * m + 324 * t + 31`
switches from the `d = z - y = 36 * r + 1` fibration to the dual `a = z - x = 4 * A`
fibration, transforming the triple factorization of `9 * (108 * t + 1) ^ 3 - 1` into the
pure cubic-to-Eisenstein norm equation `y ^ 3 = 16 * A * (A ^ 2 + 243 * S ^ 2) + 3`.
Under `A % 9 = 7` and `(A + S) % 2 = 0`, the 2-adic congruence forces `y % 64 = 59`
and the 3-adic identity `(4 * A + 3) ^ 3 ≡ 16 * A ^ 3 + 3 (mod 243)` forces
`81 ∣ y - (4 * A + 3)`, recovering `324 ∣ y - (4 * A + 3)` and
`36 ∣ (18 * S + 2 * A - y) - 1` automatically.

* `H1`: automatic 2-adic (`mod 64`) and 3-adic (`mod 243`) Hensel descent recovering
  `324 ∣ y - (4 * A + 3)`, `36 ∣ (18 * S + 2 * A - y) - 1`, and strict positivity of
  `r = (18 * S + 2 * A - y - 1) / 36`.
* `H2`: exact polynomial identity lifting `y ^ 3 = 16 * A * (A ^ 2 + 243 * S ^ 2) + 3`
  back to `(36 * r + 1) * (36 * m + 28) * (36 * m + 36 * r + 648 * t + 35) + 1 =
  9 * (108 * t + 1) ^ 3`.
* `H3` (open core): existence of `(A, S, y : ℕ)` with `A % 9 = 7`, `(A + S) % 2 = 0`,
  `4 * A + 3 ≤ y`, `y + 1 < 18 * S + 2 * A`, `Squarefree (18 * S + 2 * A - y)`, and
  `y ^ 3 = 16 * A * (A ^ 2 + 243 * S ^ 2) + 3`.
-/

namespace OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

/-- Automatic 2-adic and 3-adic Hensel descent for the dual conductor-9 Eisenstein-norm
equation `y ^ 3 = 16 * A * (A ^ 2 + 243 * S ^ 2) + 3`: whenever `A % 9 = 7`,
`(A + S) % 2 = 0`, `4 * A + 3 ≤ y`, and `y + 1 < 18 * S + 2 * A`, we obtain
`324 ∣ y - (4 * A + 3)`, `36 ∣ (18 * S + 2 * A - y) - 1`, and positivity of the quotient. -/
def H1 : Prop :=
  ∀ A S y : ℕ,
    A % 9 = 7 →
    (A + S) % 2 = 0 →
    4 * A + 3 ≤ y →
    y + 1 < 18 * S + 2 * A →
    y ^ 3 = 16 * A * (A ^ 2 + 243 * S ^ 2) + 3 →
    324 ∣ y - (4 * A + 3) ∧
      36 ∣ (18 * S + 2 * A - y) - 1 ∧
      0 < (18 * S + 2 * A - y - 1) / 36

/-- Exact dual norm-to-triple-factorization identity recovering
`(36 * r + 1) * (36 * m + 28) * (36 * m + 36 * r + 648 * t + 35) + 1 = 9 * (108 * t + 1) ^ 3`
from `y ^ 3 = 16 * A * (A ^ 2 + 243 * S ^ 2) + 3`. -/
def H2 : Prop :=
  ∀ r t m A S y : ℕ,
    A = 9 * m + 7 →
    y = 4 * A + 324 * t + 3 →
    18 * S + 2 * A = y + 36 * r + 1 →
    y ^ 3 = 16 * A * (A ^ 2 + 243 * S ^ 2) + 3 →
    (36 * r + 1) * (36 * m + 28) * (36 * m + 36 * r + 648 * t + 35) + 1 =
      9 * (108 * t + 1) ^ 3

/-- Existence of a dual conductor-9 Eisenstein-norm witness `(A, S, y : ℕ)` satisfying
`y ^ 3 = 16 * A * (A ^ 2 + 243 * S ^ 2) + 3` with `A % 9 = 7`, `(A + S) % 2 = 0`,
`4 * A + 3 ≤ y`, `y + 1 < 18 * S + 2 * A`, and `Squarefree (18 * S + 2 * A - y)`. -/
def H3 : Prop :=
  ∃ A S y : ℕ,
    A % 9 = 7 ∧
    (A + S) % 2 = 0 ∧
    4 * A + 3 ≤ y ∧
    y + 1 < 18 * S + 2 * A ∧
    Squarefree (18 * S + 2 * A - y) ∧
    y ^ 3 = 16 * A * (A ^ 2 + 243 * S ^ 2) + 3

theorem main :
    H1 → H2 → H3 →
      OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3
  rcases h3 with ⟨A, S, y, hA9, hAS, hle, hlt, hsq, heq⟩
  obtain ⟨h324, h36, hrpos⟩ := h1 A S y hA9 hAS hle hlt heq
  set m : ℕ := A / 9
  set t : ℕ := (y - (4 * A + 3)) / 324
  set r : ℕ := (18 * S + 2 * A - y - 1) / 36
  have hA : A = 9 * m + 7 := by omega
  have ht_mul : 324 * t = y - (4 * A + 3) := Nat.mul_div_cancel' h324
  have hy : y = 4 * A + 324 * t + 3 := by omega
  have hr_mul : 36 * r = (18 * S + 2 * A - y) - 1 := Nat.mul_div_cancel' h36
  have hS : 18 * S + 2 * A = y + 36 * r + 1 := by omega
  have hd_eq : 36 * r + 1 = 18 * S + 2 * A - y := by omega
  have hsq' : Squarefree (36 * r + 1) := by
    rw [hd_eq]
    exact hsq
  have hfac := h2 r t m A S y hA hy hS heq
  exact ⟨r, t, m, hsq', hrpos, hfac⟩

end OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
