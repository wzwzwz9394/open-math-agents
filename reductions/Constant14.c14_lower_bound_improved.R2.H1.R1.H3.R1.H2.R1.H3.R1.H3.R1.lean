import OMAReductions.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H2_R1_H3_R1
import Mathlib.Tactic

/-!
The machine `1RB1RD_1LC0RC_1RA1LD_0RE0LB_---1RC`, known as Skelet 1, runs for more than `10 ^ 51` steps before it enters a loop.
The run is cut here at three intermediate configurations. The free entry of the table (state `E` reading a blank) is never used,
so all steps are about every machine `P` that extends the table.

Notation. `T z` is the tape word of a list `z` of pairs `(i, r)`. Every pair stands for word number `i` followed by `r` copies of
the word `110110`. The words are given by the lengths of their blocks of ones, each block followed by one `0`: `[1, 0, 2]` is
`100110`. Number 7 is not in the list and stands for the empty word. In `Tape.mk₂ l r` the head reads the first symbol of `r`, and
`l` is the left half of the tape, nearest cell first. The word `u` is a part of the left half that the rest of the run does not
visit. The list `w` in the third configuration stands for words `11010` with `r` copies of `110110` behind them, for `r` in `w`;
the machine only passes over them, and in the end uses that every `r` is positive.
A certificate consists of two finite automata, one for each half of the tape, and a set of local configurations that contains the
start and is closed under the step of the machine.
-/

namespace OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1

open Turing BusyBeaver

/-- From the blank tape the machine reaches the first intermediate configuration, with some word `u` far to the left. -/
def H1 : Prop := ∀ P : Machine (Fin 2) (Fin 5), (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), 9541971929099 / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
    P q a = some (some (Fin.ofNat 5 (x / 4)),
      Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) →
  ∀ T : List (ℕ × ℕ) → List (Fin 2), (∀ z, T z = z.flatMap fun p =>
    (([[2], [1, 2], [2, 1], [1, 1], [1, 0, 2], [2, 3, 2], [2, 4]] : List (List ℕ)).getD p.1 [] ++
      List.replicate (2 * p.2) 2).flatMap fun k => List.replicate k 1 ++ [0]) →
  ∃ n u, P.multiStep (Machine.init []) n =
    some ⟨some 0, Tape.mk₂ (T [(7, 11451365037), (1, 0)] ++ u)
      (T [(0, 0), (2, 1761748356), (2, 880874178), (2, 176174828), (2, 16724027312), (2, 17620994834), (2, 8804840148), (2, 4401527796), (2, 1574085612), (2, 3679892306), (2, 1839946004), (2, 834668044), (2, 748360258), (2, 232146236), (2, 178505706), (2, 44116556), (2, 62020208), (2, 11642436), (2, 5821218), (2, 1164236), (2, 9442318), (2, 1452516), (2, 726258), (2, 145246), (2, 23340706774141302086), (3, 7323790239148532879), (2, 34767850172101763714), (0, 0)])⟩

/-- From the first intermediate configuration, for every word `u` far to the left, the machine reaches the second one. -/
def H2 : Prop := ∀ P : Machine (Fin 2) (Fin 5), (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), 9541971929099 / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
    P q a = some (some (Fin.ofNat 5 (x / 4)),
      Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) →
  ∀ T : List (ℕ × ℕ) → List (Fin 2), (∀ z, T z = z.flatMap fun p =>
    (([[2], [1, 2], [2, 1], [1, 1], [1, 0, 2], [2, 3, 2], [2, 4]] : List (List ℕ)).getD p.1 [] ++
      List.replicate (2 * p.2) 2).flatMap fun k => List.replicate k 1 ++ [0]) →
  ∀ u, ∃ n v, P.multiStep ⟨some 0, Tape.mk₂ (T [(7, 11451365037), (1, 0)] ++ u)
      (T [(0, 0), (2, 1761748356), (2, 880874178), (2, 176174828), (2, 16724027312), (2, 17620994834), (2, 8804840148), (2, 4401527796), (2, 1574085612), (2, 3679892306), (2, 1839946004), (2, 834668044), (2, 748360258), (2, 232146236), (2, 178505706), (2, 44116556), (2, 62020208), (2, 11642436), (2, 5821218), (2, 1164236), (2, 9442318), (2, 1452516), (2, 726258), (2, 145246), (2, 23340706774141302086), (3, 7323790239148532879), (2, 34767850172101763714), (0, 0)])⟩ n =
    some ⟨some 0, Tape.mk₂ (T [(7, 90), (6, 2882584432222386676628), (1, 4), (6, 423), (1, 1), (3, 299), (1, 0), (4, 1537), (1, 0), (4, 3073), (1, 0), (4, 4203), (1, 0), (4, 14947), (1, 0), (4, 36057), (1, 0), (4, 12411), (1, 0), (4, 62097), (1, 0), (4, 124195), (1, 0), (4, 509691), (1, 0), (4, 1019395), (1, 0)] ++ v)
      (T [(0, 0), (2, 6172921052606492321676), (3, 287), (2, 1439333575038749351547), (3, 1149), (2, 27183584647483218839637), (3, 4597), (0, 0)])⟩

/-- From the second intermediate configuration the machine reaches the third one, whose right half contains a list `w` of positive numbers. -/
def H3 : Prop := ∀ P : Machine (Fin 2) (Fin 5), (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), 9541971929099 / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
    P q a = some (some (Fin.ofNat 5 (x / 4)),
      Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) →
  ∀ T : List (ℕ × ℕ) → List (Fin 2), (∀ z, T z = z.flatMap fun p =>
    (([[2], [1, 2], [2, 1], [1, 1], [1, 0, 2], [2, 3, 2], [2, 4]] : List (List ℕ)).getD p.1 [] ++
      List.replicate (2 * p.2) 2).flatMap fun k => List.replicate k 1 ++ [0]) →
  ∀ u, ∃ n v, ∃ w : List ℕ, (∀ r ∈ w, 0 < r) ∧ P.multiStep ⟨some 0, Tape.mk₂ (T [(7, 90), (6, 2882584432222386676628), (1, 4), (6, 423), (1, 1), (3, 299), (1, 0), (4, 1537), (1, 0), (4, 3073), (1, 0), (4, 4203), (1, 0), (4, 14947), (1, 0), (4, 36057), (1, 0), (4, 12411), (1, 0), (4, 62097), (1, 0), (4, 124195), (1, 0), (4, 509691), (1, 0), (4, 1019395), (1, 0)] ++ u)
      (T [(0, 0), (2, 6172921052606492321676), (3, 287), (2, 1439333575038749351547), (3, 1149), (2, 27183584647483218839637), (3, 4597), (0, 0)])⟩ n =
    some ⟨some 0, Tape.mk₂ (T [(7, 1), (3, 299), (1, 0), (4, 1537), (1, 0), (4, 3073), (1, 0), (4, 4107), (1, 0), (4, 11905), (1, 0), (4, 19835), (1, 0), (4, 42443), (1, 0), (4, 48421), (1, 0), (4, 2795), (1, 0), (4, 14017), (1, 0), (4, 28035), (1, 0)] ++ v)
      (T ([(2, 424), (3, 3), (2, 130955107687834575), (3, 13), (2, 9), (3, 53), (2, 197693308440496081), (3, 213), (2, 141325785003105899), (3, 853), (2, 147949462413733927), (3, 3413), (2, 5528058626031423), (3, 13653), (2, 91858040873238409), (3, 54613), (2, 411511560510645583), (3, 218453), (2, 5673346767643314484128), (3, 873811)] ++
        w.map (Prod.mk 2) ++ [(2, 124196), (2, 62098), (2, 12412), (2, 36058), (2, 14948), (2, 4204), (2, 3074), (2, 1538), (2, 300), (2, 426), (2, 17718), (2, 30679007858051784433354), (3, 10328999954217102945889), (2, 73167558514715122058483), (3, 41315999816868411783555), (2, 1182851400658467335252764), (3, 116692452779391938560541), (0, 0)]))⟩

/-- If the machine reaches the third intermediate configuration, for any `u` and any list `w` of positive numbers, it has a finite certificate. -/
def H4 : Prop := ∀ P : Machine (Fin 2) (Fin 5), (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), 9541971929099 / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
    P q a = some (some (Fin.ofNat 5 (x / 4)),
      Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) →
  ∀ T : List (ℕ × ℕ) → List (Fin 2), (∀ z, T z = z.flatMap fun p =>
    (([[2], [1, 2], [2, 1], [1, 1], [1, 0, 2], [2, 3, 2], [2, 4]] : List (List ℕ)).getD p.1 [] ++
      List.replicate (2 * p.2) 2).flatMap fun k => List.replicate k 1 ++ [0]) →
  ∀ n u (w : List ℕ), (∀ r ∈ w, 0 < r) → P.multiStep (Machine.init []) n =
    some ⟨some 0, Tape.mk₂ (T [(7, 1), (3, 299), (1, 0), (4, 1537), (1, 0), (4, 3073), (1, 0), (4, 4107), (1, 0), (4, 11905), (1, 0), (4, 19835), (1, 0), (4, 42443), (1, 0), (4, 48421), (1, 0), (4, 2795), (1, 0), (4, 14017), (1, 0), (4, 28035), (1, 0)] ++ u)
      (T ([(2, 424), (3, 3), (2, 130955107687834575), (3, 13), (2, 9), (3, 53), (2, 197693308440496081), (3, 213), (2, 141325785003105899), (3, 853), (2, 147949462413733927), (3, 3413), (2, 5528058626031423), (3, 13653), (2, 91858040873238409), (3, 54613), (2, 411511560510645583), (3, 218453), (2, 5673346767643314484128), (3, 873811)] ++
        w.map (Prod.mk 2) ++ [(2, 124196), (2, 62098), (2, 12412), (2, 36058), (2, 14948), (2, 4204), (2, 3074), (2, 1538), (2, 300), (2, 426), (2, 17718), (2, 30679007858051784433354), (3, 10328999954217102945889), (2, 73167558514715122058483), (3, 41315999816868411783555), (2, 1182851400658467335252764), (3, 116692452779391938560541), (0, 0)]))⟩ →
  ∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin 5 → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S 0 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      (P q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      (P q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r))

theorem steps_add (P : Machine (Fin 2) (Fin 5)) (c : Turing.BusyBeaver.Cfg (Fin 2) (Fin 5)) (i j : ℕ) :
    P.multiStep c (i + j) = (P.multiStep c i).bind fun c' => P.multiStep c' j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have succ : ∀ (c : Turing.BusyBeaver.Cfg (Fin 2) (Fin 5)) (n : ℕ), P.multiStep c (n + 1) = (P.multiStep c n).bind P.step := fun c n =>
      Function.iterate_succ_apply' _ _ _
    rw [← Nat.add_assoc, succ, ih, Option.bind_assoc]
    exact congrArg _ (funext fun c' => (succ c' j).symm)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 P hP
  obtain ⟨n₁, u, e₁⟩ := h1 P hP _ fun _ => rfl
  obtain ⟨n₂, v, e₂⟩ := h2 P hP _ (fun _ => rfl) u
  obtain ⟨n₃, v', w, hw, e₃⟩ := h3 P hP _ (fun _ => rfl) v
  refine h4 P hP _ (fun _ => rfl) (n₁ + n₂ + n₃) v' w hw ?_
  rw [steps_add, steps_add, e₁, Option.bind_some, e₂, Option.bind_some]
  exact e₃

end OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
