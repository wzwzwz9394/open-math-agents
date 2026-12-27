import OMAReductions.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1

/-!
# The inputs from 100000 to 199999, cut by file size

Each input needs its own Pocklington certificate (about 110 bytes of certificate text). A
leaf file is limited to 512 KiB by the lint, and at this size certificates are slow to find
(about one input per second). So the range is cut into a first interval of 2000 inputs (a
finite certificate check that fits in one file) and three further intervals 102000..129999,
130000..159999, 160000..199999, each again a finite check that can be cut the same way.
`main` is the case split.
-/

-- Reduction OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1.R1 of step OeisA218656.conjecture_4.R1.H1.R1.H4.R1.H1
-- Credit: @survexman

namespace OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1_H1_R1

/-- The inputs from 100000 to 101999. -/
def H1 : Prop :=
  ∀ n : ℕ, 100000 ≤ n → n ≤ 101999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 102000 to 129999. -/
def H2 : Prop :=
  ∀ n : ℕ, 102000 ≤ n → n ≤ 129999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 130000 to 159999. -/
def H3 : Prop :=
  ∀ n : ℕ, 130000 ≤ n → n ≤ 159999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 160000 to 199999. -/
def H4 : Prop :=
  ∀ n : ℕ, 160000 ≤ n → n ≤ 199999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 n hlo hhi
  by_cases c1 : n ≤ 101999
  · exact h1 n hlo c1
  · by_cases c2 : n ≤ 129999
    · exact h2 n (by omega) c2
    · by_cases c3 : n ≤ 159999
      · exact h3 n (by omega) c3
      · exact h4 n (by omega) hhi

end OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1_H1_R1
