import OMAStatements.S_oeis_a288665

namespace A9

open OMA.S_oeis_a288665

/-- Each block expands to a word: none is 00, some false is 0110, some true is 010. -/
def e : Option Bool → List Bool
  | none => [false, false]
  | some false => [false, true, true, false]
  | some true => [false, true, false]

/-- What one scan pass does to each block. -/
def s : Option Bool → List (Option Bool)
  | none => [some false]
  | some false => [some true, none]
  | some true => [none, none]

theorem h : ∀ l : List (Option Bool), scan (l.flatMap e) = (l.flatMap s).flatMap e ∧
    ((((l.flatMap s).flatMap s).flatMap s).flatMap e).length =
      ((l.flatMap s).flatMap e).length + 2 * (l.flatMap e).length
  | [] => ⟨rfl, rfl⟩
  | a :: l => by
    obtain ⟨hs, hl⟩ := h l
    rcases a with _ | (_ | _) <;> simp [e, s, scan, hs] at * <;> omega

def b : ℕ → List (Option Bool)
  | 0 => [none]
  | n + 1 => (b n).flatMap s

theorem w (n : ℕ) : word n = (b n).flatMap e := by
  induction n <;> simp_all [word, b, e, fun l => (h l).1]

theorem k : ∀ n, (word n).length = a288668 n
  | 0 | 1 | 2 => by decide
  | n + 3 => by
    rw [a288668, ← k n, ← k (n + 1)]
    simp only [w]
    exact (h _).2

end A9

theorem OMA.solution : type_of% @OMA.S_oeis_a288665.main := A9.k
