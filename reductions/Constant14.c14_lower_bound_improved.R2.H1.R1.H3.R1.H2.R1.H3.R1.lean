import OMAReductions.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H2_R1
import Mathlib.Tactic

/-!
Machines that extend one of the partial tables of the parent step, split at the next missing entry of the table into 2 groups.
The last hypothesis is about the single table 9541971929099 (`1RB1RD_1LC0RC_1RA1LD_0RE0LB_---1RC`, known as Skelet 1).
A machine survives if it is still running after 47,176,870 steps. If it has a move that reads and writes a blank and enters
the start state, 47,176,866 steps are enough: such a machine can come from one that starts with up to four moves on the blank
tape, which an earlier reduction has cut off. States are numbered in the order of their first visit.
A certificate consists of two finite automata, one for each half of the tape, and a set of local configurations that contains
the start and is closed under the step of the machine.
A partial table is written as a number in base 21: digit `2 * q + a` is 0 for a missing entry, and `x + 1` when state `q`
reading `a` goes to state `x / 4`, writes `x / 2 % 2` and moves right for odd `x`, left for even `x`.
-/

namespace OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H2_R1_H3_R1

open Turing BusyBeaver FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- Every machine that extends one of these 14 partial tables and survives has a finite certificate. -/
def H1 : Prop := ∀ (P : Machine (Fin 2) (Fin 5)) (fits : ℕ → Prop), (∀ c, fits c ↔
    ∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) →
  (∃ c ∈ ([824993261, 910759382, 996525503, 1082291624, 1168057745, 1253823866, 1339589987, 1425356108, 1511122229, 1596888350, 1682654471, 1768420592, 57182273, 147032495] : List ℕ), fits c) →
  ((∃ q T, P.multiStep (Machine.init []) 47176870 = some ⟨some q, T⟩) ∨
    (∃ q T, P.multiStep (Machine.init []) 47176866 = some ⟨some q, T⟩) ∧
      ∃ q d, P q 0 = some (some 0, Stmt.write 0 d)) →
  (∀ j ≤ 47176866, ∀ q (T : Tape (Fin 2)), P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
    ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2), P.multiStep (Machine.init []) i = some ⟨some r, U⟩) →
  ∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin 5 → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S 0 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      (P q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      (P q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r))

/-- Every machine that extends one of these 17 partial tables and survives has a finite certificate, apart from the machines
that extend the table of the last list. -/
def H2 : Prop := ∀ (P : Machine (Fin 2) (Fin 5)) (fits : ℕ → Prop), (∀ c, fits c ↔
    ∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) →
  (∃ c ∈ ([232798616, 318564737, 404330858, 490096979, 575863100, 661629221, 747395342, 833161463, 918927584, 1004693705, 1090459826, 1176225947, 1261992068, 1347758189, 1433524310, 1519290431, 1605056552] : List ℕ), fits c) →
  ((∃ q T, P.multiStep (Machine.init []) 47176870 = some ⟨some q, T⟩) ∨
    (∃ q T, P.multiStep (Machine.init []) 47176866 = some ⟨some q, T⟩) ∧
      ∃ q d, P q 0 = some (some 0, Stmt.write 0 d)) →
  (∀ j ≤ 47176866, ∀ q (T : Tape (Fin 2)), P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
    ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2), P.multiStep (Machine.init []) i = some ⟨some r, U⟩) →
  ¬ (∃ c ∈ ([9541971929099] : List ℕ), fits c) →
  ∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin 5 → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S 0 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      (P q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      (P q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r))

/-- Every machine that extends the table `1RB1RD_1LC0RC_1RA1LD_0RE0LB_---1RC`, known as Skelet 1, has a finite certificate. -/
def H3 : Prop := ∀ P : Machine (Fin 2) (Fin 5),
  (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), 9541971929099 / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) →
  ∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin 5 → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S 0 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      (P q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      (P q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r))

theorem main : H1 → H2 → H3 → OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 h3 P fits hfits hP alive order
  obtain rfl : fits = fun c => (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) := funext fun c => propext (hfits c)
  by_cases hs : (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), 9541971929099 / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left)))
  · exact h3 P hs
  have hx2 : ¬ (∃ c ∈ ([9541971929099] : List ℕ),
    (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left)))) := by
    rintro ⟨c, hc, h⟩
    obtain rfl := List.mem_singleton.mp hc
    exact hs h
  obtain ⟨c, hc, hf⟩ := hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 P _ hfits ⟨824993261, by decide, hf⟩ alive order
  · exact h1 P _ hfits ⟨910759382, by decide, hf⟩ alive order
  · exact h1 P _ hfits ⟨996525503, by decide, hf⟩ alive order
  · exact h1 P _ hfits ⟨1082291624, by decide, hf⟩ alive order
  · exact h1 P _ hfits ⟨1168057745, by decide, hf⟩ alive order
  · exact h1 P _ hfits ⟨1253823866, by decide, hf⟩ alive order
  · exact h1 P _ hfits ⟨1339589987, by decide, hf⟩ alive order
  · exact h1 P _ hfits ⟨1425356108, by decide, hf⟩ alive order
  · exact h1 P _ hfits ⟨1511122229, by decide, hf⟩ alive order
  · exact h1 P _ hfits ⟨1596888350, by decide, hf⟩ alive order
  · exact h1 P _ hfits ⟨1682654471, by decide, hf⟩ alive order
  · exact h1 P _ hfits ⟨1768420592, by decide, hf⟩ alive order
  · exact h1 P _ hfits ⟨57182273, by decide, hf⟩ alive order
  · exact h1 P _ hfits ⟨147032495, by decide, hf⟩ alive order
  · exact h2 P _ hfits ⟨232798616, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨318564737, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨404330858, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨490096979, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨575863100, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨661629221, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨747395342, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨833161463, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨918927584, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨1004693705, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨1090459826, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨1176225947, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨1261992068, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨1347758189, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨1433524310, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨1519290431, by decide, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨1605056552, by decide, hf⟩ alive order hx2

end OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H2_R1_H3_R1
