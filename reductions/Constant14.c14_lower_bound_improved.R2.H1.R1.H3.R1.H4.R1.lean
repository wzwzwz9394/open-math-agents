import OMAReductions.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1
import Mathlib.Tactic

/-!
The machines on the list, split by the kind of argument that shows that they never halt.
A number `c` codes a partial table: the digit of `c` in base 21 at place `2 * q + a` is 0 if the entry for state `q` and
symbol `a` is free, and `4 * t + 2 * b + d + 1` if the machine writes `b`, moves right (`d = 1`) or left (`d = 0`) and enters
state `t`. None of the steps needs the conditions on the first 47,176,870 steps.
-/

namespace OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H4_R1

open Turing BusyBeaver FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- The machines known as Finned 1 to 5 and Skelet 17. -/
def H1 : Prop := ∀ P : Machine (Fin 2) (Fin 5),
  (∃ c ∈ ([2395152811598, 10360215118982, 1616230345766, 16053506662670, 16053420896549, 1828495576160] : List ℕ),
    ∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) →
  Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts P)

/-- The machines known as Skelet 10, 15, 26, 33, 34 and 35. -/
def H2 : Prop := ∀ P : Machine (Fin 2) (Fin 5),
  (∃ c ∈ ([4790103050048, 8118191086496, 419531751647, 16000706127533, 3292225382237, 909385242494] : List ℕ),
    ∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) →
  Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts P)

/-- Seventeen machines whose tape halves are described by finite automata with integer weights. -/
def H3 : Prop := ∀ P : Machine (Fin 2) (Fin 5),
  (∃ c ∈ ([13607104622210, 13607104631471, 13607104585166, 13592695950926, 2460240730298, 15168721475594, 3254520776879, 5637361027754, 14365428048665, 13607088295067, 3254435011094, 3254520777215, 7177565807987, 7177565809751, 7414937242490, 11385046843409, 7309077538274] : List ℕ),
    ∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) →
  Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts P)

theorem main : H1 → H2 → H3 → OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1.H4 := by
  intro h1 h2 h3 P hc
  intros
  obtain ⟨c, hc, h⟩ := hc
  have split := (by decide +kernel : ∀ c ∈ _, c ∈ ([2395152811598, 10360215118982, 1616230345766, 16053506662670, 16053420896549, 1828495576160] : List ℕ) ∨ c ∈ ([4790103050048, 8118191086496, 419531751647, 16000706127533, 3292225382237, 909385242494] : List ℕ) ∨
    c ∈ ([13607104622210, 13607104631471, 13607104585166, 13592695950926, 2460240730298, 15168721475594, 3254520776879, 5637361027754, 14365428048665, 13607088295067, 3254435011094, 3254520777215, 7177565807987, 7177565809751, 7414937242490, 11385046843409, 7309077538274] : List ℕ)) c hc
  rcases split with hc | hc | hc
  · exact h1 P ⟨c, hc, h⟩
  · exact h2 P ⟨c, hc, h⟩
  · exact h3 P ⟨c, hc, h⟩

end OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H4_R1
