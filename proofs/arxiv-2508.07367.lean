import OMAStatements.S_arxiv_2508_07367

-- Credit: @marcusbuffett
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/55767
-- Shorter proof by @micmor624, following Ghermoul's formulas.

/-!
The polynomial witnesses come from Bilal Ghermoul's paper (arXiv:2508.07367) and
the existing formalization. Treating multiples of 2, 3 and 5 uniformly leaves
fourteen polynomial families for the remaining residue classes.
-/

namespace UnitFrac

/-- `5 / a` is a sum of three unit fractions. -/
def E (a : ℕ) : Prop := ∃ b c d : ℕ, 0 < b ∧ 0 < c ∧ 0 < d ∧ (5 : ℚ) / a = 1 / b + 1 / c + 1 / d

theorem go {a : ℕ} (b c d : ℕ)
    (ha : 0 < a := by positivity) (hb : 0 < b := by positivity)
    (hc : 0 < c := by positivity) (hd : 0 < d := by positivity)
    (h : 5 * (b * c * d) = a * (c * d + b * d + b * c) := by ring) : E a := by
  refine ⟨b, c, d, hb, hc, hd, ?_⟩
  have e : (5 : ℚ) * (b * c * d) = a * (c * d + b * d + b * c) := by exact_mod_cast h
  field_simp
  linarith

theorem residue {a m r : ℕ} (h : a % m = r) : ∃ x, a = m * x + r :=
  ⟨a / m, by rw [← h, Nat.div_add_mod]⟩

end UnitFrac

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4000 in
open UnitFrac in
theorem OMA.solution : type_of% @OMA.S_arxiv_2508_07367.main := by
  intro a ha hex
  change E a
  -- Split by quotient modulo 3, 7 or 12 as appropriate.
  obtain h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h :
      a % 2 = 0 ∨ a % 3 = 0 ∨ a % 5 = 0 ∨ a % 10 = 7 ∨ a % 5 = 3 ∨ a % 5 = 4 ∨
      a % 60 = 11 ∨ a % 60 = 31 ∨ a % 60 = 41 ∨ a % 420 = 61 ∨ a % 420 = 121 ∨
      a % 420 = 181 ∨ a % 420 = 241 ∨ a % 420 = 301 ∨ a % 420 = 361 ∨
      a % 1260 = 421 ∨ a % 1260 = 841 := by
    by_cases k : a % 420 = 1
    · have : a / 420 % 3 < 3 := by omega
      interval_cases t : a / 420 % 3 <;> omega
    by_cases l : a % 60 = 1
    · have : a / 60 % 7 < 7 := by omega
      interval_cases t : a / 60 % 7 <;> omega
    have : a / 5 % 12 < 12 := by omega
    interval_cases t : a / 5 % 12 <;> omega
  all_goals obtain ⟨x, rfl⟩ := residue h
  -- Only the first three classes have zero remainder, hence positive quotient.
  all_goals try have : 0 < x := by omega
  · exact go x x (2 * x)
  · exact go x (3 * x) (3 * x)
  · exact go (2 * x) (3 * x) (6 * x)
  -- Remaining residue classes in the same order as above.
  · exact go (10 * x ^ 2 + 17 * x + 7) (20 * x ^ 2 + 34 * x + 14) (2 * x + 2)
  · exact go (5 * x ^ 2 + 8 * x + 3) (5 * x ^ 2 + 8 * x + 3) (x + 1)
  · exact go (5 * (x + 1) ^ 2 * (5 * x + 4)) (5 * (x + 1) ^ 2) (x + 1)
  · exact go (3 * (1 + 4 * x) * (3 + 16 * x)) (3 * (3 + 16 * x) * (11 + 60 * x)) (3 * (1 + 4 * x))
  · exact go ((7 + 12 * x) * (8 + 15 * x)) ((7 + 12 * x) * (8 + 15 * x) * (31 + 60 * x)) (7 + 12 * x)
  · exact go (3 * (3 + 4 * x) * (11 + 16 * x)) (3 * (11 + 16 * x) * (41 + 60 * x)) (3 * (3 + 4 * x))
  · exact go (84 * x + 14) (7 * (48 * x + 7) * (420 * x + 61)) (14 * (6 * x + 1) * (48 * x + 7))
  · exact go (2 * (3 * x + 1) * (420 * x + 121)) (6 * (3 * x + 1) * (28 * x + 9) * (420 * x + 121)) (3 * (28 * x + 9))
  · exact go (84 * x + 39) (3 * (28 * x + 13) * (30 * x + 13) * (420 * x + 181)) (3 * (28 * x + 13) * (30 * x + 13))
  · exact go (8820 * x ^ 2 + 10353 * x + 3038) ((12 * x + 7) * (105 * x + 62) * (420 * x + 241)) (84 * x + 49)
  · exact go (2520 * x ^ 2 + 3714 * x + 1368) (14 * (4 * x + 3) * (60 * x + 43) * (105 * x + 76)) (84 * x + 63)
  · exact go (2520 * x ^ 2 + 4434 * x + 1950) (2 * (15 * x + 13) * (28 * x + 25) * (420 * x + 361)) (84 * x + 75)
  · exact go ((126 * x + 43) * (140 * x + 47) * (1260 * x + 421)) (35280 * x ^ 2 + 23884 * x + 4042) (252 * x + 86)
  · exact go ((28 * x + 19) * (1260 * x + 841)) (2 * (28 * x + 19) * (126 * x + 85) * (1260 * x + 841)) (252 * x + 170)
