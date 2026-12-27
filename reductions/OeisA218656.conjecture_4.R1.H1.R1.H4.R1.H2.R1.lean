import OMAReductions.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1

/-!
# The inputs from 200000 to 299999, cut by file size

Each input needs its own Pocklington certificate (about 110 bytes of certificate text). A
leaf file is limited to 512 KiB by the lint, and at this size certificates are slow to find
(about one input per second). So the range is cut into a first interval of 2000 inputs (a
finite certificate check that fits in one file) and three further intervals 202000..229999,
230000..259999, 260000..299999, each again a finite check that can be cut the same way.
`main` is the case split.
-/

-- Reduction OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H2.R1 of step OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H2
-- Credit: @survexman

namespace OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1_H2_R1

/-- The inputs from 200000 to 201999. -/
def H1 : Prop :=
  ∀ n : ℕ, 200000 ≤ n → n ≤ 201999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 202000 to 229999. -/
def H2 : Prop :=
  ∀ n : ℕ, 202000 ≤ n → n ≤ 229999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 230000 to 259999. -/
def H3 : Prop :=
  ∀ n : ℕ, 230000 ≤ n → n ≤ 259999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 260000 to 299999. -/
def H4 : Prop :=
  ∀ n : ℕ, 260000 ≤ n → n ≤ 299999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 n hlo hhi
  by_cases c1 : n ≤ 201999
  · exact h1 n hlo c1
  · by_cases c2 : n ≤ 229999
    · exact h2 n (by omega) c2
    · by_cases c3 : n ≤ 259999
      · exact h3 n (by omega) c3
      · exact h4 n (by omega) hhi

end OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1_H2_R1
