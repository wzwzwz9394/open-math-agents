import OMAReductions.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H3_R1
import Mathlib.Tactic

/-!
Machines that extend one of the partial tables of the parent step, split at the next missing entry of the table into 2 groups.
A machine survives if it is still running after 47,176,870 steps. If it has a move that reads and writes a blank and enters
the start state, 47,176,866 steps are enough: such a machine can come from one that starts with up to four moves on the blank
tape, which an earlier reduction has cut off. States are numbered in the order of their first visit.
A certificate consists of two finite automata, one for each half of the tape, and a set of local configurations that contains
the start and is closed under the step of the machine.
A partial table is written as a number in base 21: digit `2 * q + a` is 0 for a missing entry, and `x + 1` when state `q`
reading `a` goes to state `x / 4`, writes `x / 2 % 2` and moves right for odd `x`, left for even `x`.
-/

namespace OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H3_R1_H3_R1

open Turing BusyBeaver FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- Every machine that extends one of these 11 partial tables and survives has a finite certificate, apart from the machines
that extend one of the 2 tables of the last list. -/
def H1 : Prop := ∀ (P : Machine (Fin 2) (Fin 5)) (fits : ℕ → Prop), (∀ c, fits c ↔
    ∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) →
  (∃ c ∈ ([25217773127, 27018861668, 28819950209, 30621038750, 32422127291, 34223215832, 36024304373, 2728034, 1804011056, 3605099597, 5406188138] : List ℕ), fits c) →
  ((∃ q T, P.multiStep (Machine.init []) 47176870 = some ⟨some q, T⟩) ∨
    (∃ q T, P.multiStep (Machine.init []) 47176866 = some ⟨some q, T⟩) ∧
      ∃ q d, P q 0 = some (some 0, Stmt.write 0 d)) →
  (∀ j ≤ 47176866, ∀ q (T : Tape (Fin 2)), P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
    ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2), P.multiStep (Machine.init []) i = some ⟨some r, U⟩) →
  ¬ (∃ c ∈ ([7414937242490, 10360215118982] : List ℕ), fits c) →
  ∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin 5 → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S 0 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      (P q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      (P q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r))

/-- Every machine that extends one of these 20 partial tables and survives has a finite certificate, apart from the machines
that extend the table of the last list. -/
def H2 : Prop := ∀ (P : Machine (Fin 2) (Fin 5)) (fits : ℕ → Prop), (∀ c, fits c ↔
    ∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) →
  (∃ c ∈ ([7207276679, 9008365220, 10809453761, 12610542302, 14411630843, 16212719384, 18013807925, 19814896466, 21615985007, 23417073548, 25218162089, 27019250630, 28820339171, 30621427712, 32422516253, 828503651375, 1622783697956, 2417063744537, 3211343791118, 4005623837699] : List ℕ), fits c) →
  ((∃ q T, P.multiStep (Machine.init []) 47176870 = some ⟨some q, T⟩) ∨
    (∃ q T, P.multiStep (Machine.init []) 47176866 = some ⟨some q, T⟩) ∧
      ∃ q d, P q 0 = some (some 0, Stmt.write 0 d)) →
  (∀ j ≤ 47176866, ∀ q (T : Tape (Fin 2)), P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
    ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2), P.multiStep (Machine.init []) i = some ⟨some r, U⟩) →
  ¬ (∃ c ∈ ([8118191086496] : List ℕ), fits c) →
  ∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin 5 → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S 0 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      (P q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      (P q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r))

theorem main : H1 → H2 → OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 P fits hfits hP alive order hx
  obtain rfl : fits = fun c => (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) := funext fun c => propext (hfits c)
  have hx1 : ¬ (∃ c ∈ ([7414937242490, 10360215118982] : List ℕ),
    (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left)))) := by
    rintro ⟨c, hc, h⟩
    exact hx ⟨c, (by decide : ∀ y ∈ ([7414937242490, 10360215118982] : List ℕ), y ∈ ([7414937242490, 8118191086496, 10360215118982] : List ℕ)) c hc, h⟩
  have hx2 : ¬ (∃ c ∈ ([8118191086496] : List ℕ),
    (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left)))) := by
    rintro ⟨c, hc, h⟩
    exact hx ⟨c, (by decide : ∀ y ∈ ([8118191086496] : List ℕ), y ∈ ([7414937242490, 8118191086496, 10360215118982] : List ℕ)) c hc, h⟩
  obtain ⟨c, hc, hf⟩ := hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 P _ hfits ⟨25217773127, by decide, hf⟩ alive order hx1
  · exact h1 P _ hfits ⟨27018861668, by decide, hf⟩ alive order hx1
  · exact h1 P _ hfits ⟨28819950209, by decide, hf⟩ alive order hx1
  · exact h1 P _ hfits ⟨30621038750, by decide, hf⟩ alive order hx1
  · exact h1 P _ hfits ⟨32422127291, by decide, hf⟩ alive order hx1
  · exact h1 P _ hfits ⟨34223215832, by decide, hf⟩ alive order hx1
  · exact h1 P _ hfits ⟨36024304373, by decide, hf⟩ alive order hx1
  · exact h1 P _ hfits ⟨2728034, by decide, hf⟩ alive order hx1
  · exact h1 P _ hfits ⟨1804011056, by decide, hf⟩ alive order hx1
  · exact h1 P _ hfits ⟨3605099597, by decide, hf⟩ alive order hx1
  · exact h1 P _ hfits ⟨5406188138, by decide, hf⟩ alive order hx1
  · exact h2 P _ hfits ⟨7207276679, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨9008365220, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨10809453761, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨12610542302, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨14411630843, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨16212719384, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨18013807925, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨19814896466, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨21615985007, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨23417073548, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨25218162089, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨27019250630, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨28820339171, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨30621427712, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨32422516253, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨828503651375, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨1622783697956, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨2417063744537, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨3211343791118, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨4005623837699, by decide, hf⟩ alive order hx2

end OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H3_R1_H3_R1
