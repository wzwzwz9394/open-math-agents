import OMAReductions.R_mo_506971_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_506971
open OMA.R_mo_506971_R1_H2_R1
open private
  notF
  andF
  IsSuccessor
  from OMAReductions.R_mo_506971_R1_H2_R1

namespace OMA.P_mo_506971_R1_H2_R1_H3

private def exI {L A : List ℕ} {n : ℕ} (f : Formula L (n + 1) A) : Formula L n A :=
  notF (.allIndividuals (notF f))

private theorem holds_exI {L A : List ℕ} {n : ℕ} (R : Relations ℕ L) (v : Fin n → ℕ)
    (rs : Relations ℕ A) (f : Formula L (n + 1) A) :
    (exI f).holds R v rs ↔ ∃ x, f.holds R (Fin.cons x v) rs := by
  classical
  change (¬ ∀ x, ¬ f.holds R (Fin.cons x v) rs) ↔ _
  simp only [not_forall, not_not]

private abbrev emptyR : Relations ℕ [] := fun i => Fin.elim0 i

private def edge {n : ℕ} (i j : Fin n) : Formula [] n [2] := .boundRelation 0 ![i, j]

private def stepEdge {n : ℕ} (i j : Fin n) : Formula [] n [1, 2] := .boundRelation 1 ![i, j]

private def mark {n : ℕ} (i : Fin n) : Formula [] n [1, 2] :=
  .boundRelation 0 (fun _ => i)

private theorem pair_comp {n : ℕ} (v : Fin n → ℕ) (i j : Fin n) :
    v ∘ ![i, j] = ![v i, v j] := by
  funext k
  fin_cases k <;> rfl

private theorem edge_holds {n : ℕ} (s : (Fin 2 → ℕ) → Prop)
    (v : Fin n → ℕ) (i j : Fin n) :
    (edge i j).holds emptyR v (pushRelation s emptyR) ↔ s ![v i, v j] := by
  change s (v ∘ ![i, j]) ↔ _
  rw [pair_comp]

private theorem stepEdge_holds {n : ℕ} (s : (Fin 2 → ℕ) → Prop)
    (P : (Fin 1 → ℕ) → Prop) (v : Fin n → ℕ) (i j : Fin n) :
    (stepEdge i j).holds emptyR v (pushRelation P (pushRelation s emptyR)) ↔ s ![v i, v j] := by
  change s (v ∘ ![i, j]) ↔ _
  rw [pair_comp]

private theorem mark_holds {n : ℕ} (s : (Fin 2 → ℕ) → Prop)
    (P : (Fin 1 → ℕ) → Prop) (v : Fin n → ℕ) (i : Fin n) :
    (mark i).holds emptyR v (pushRelation P (pushRelation s emptyR)) ↔ P (fun _ => v i) :=
  Iff.rfl

private def total : Formula [] 0 [2] := .allIndividuals (exI (edge 1 0))

private def functional : Formula [] 0 [2] :=
  .allIndividuals (.allIndividuals (.allIndividuals
    (.implies (edge 2 1) (.implies (edge 2 0) (.equal 1 0)))))

private def injective : Formula [] 0 [2] :=
  .allIndividuals (.allIndividuals (.allIndividuals
    (.implies (edge 2 0) (.implies (edge 1 0) (.equal 2 1)))))

private def stepInduction : Formula [] 1 [2] :=
  .allRelations 1
    (.implies (mark 0)
      (.implies (.allIndividuals (.allIndividuals
        (.implies (mark 1) (.implies (stepEdge 1 0) (mark 0)))))
        (.allIndividuals (mark 0))))

private def rootInduction : Formula [] 0 [2] :=
  exI (andF (.allIndividuals (notF (edge 0 1))) stepInduction)

private def peano : Formula [] 0 [2] := andF total (andF functional (andF injective rootInduction))

private def Peano (s : (Fin 2 → ℕ) → Prop) : Prop :=
  (∀ x : ℕ, ∃ y : ℕ, s ![x, y]) ∧
  (∀ x y z : ℕ, s ![x, y] → s ![x, z] → y = z) ∧
  (∀ x y z : ℕ, s ![x, z] → s ![y, z] → x = y) ∧
  ∃ z : ℕ, (∀ x : ℕ, ¬ s ![x, z]) ∧
    ∀ P : ℕ → Prop, P z → (∀ x y : ℕ, P x → s ![x, y] → P y) → ∀ x : ℕ, P x

private theorem peano_holds (s : (Fin 2 → ℕ) → Prop) :
    peano.holds emptyR Fin.elim0 (pushRelation s emptyR) ↔ Peano s := by
  simp only [peano, holds_andF, total, functional, injective, rootInduction,
    Peano, holds_exI, stepInduction]
  simp only [holds_exI, Formula.holds, edge_holds, stepEdge_holds, mark_holds,
    holds_notF, Fin.cons_zero, Fin.cons_one, Fin.isValue]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun z => and_congr_right fun _ => ?_
  constructor
  · intro h P hz hstep x
    exact h (fun v => P (v 0)) hz hstep x
  · intro h P hz hstep x
    exact h (fun z => P (fun _ => z)) hz hstep x

private theorem peano_iff (s : (Fin 2 → ℕ) → Prop) : Peano s ↔ IsSuccessor s := by
  constructor
  · rintro ⟨ht, hf, hi, z, hz, hind⟩
    choose next hn using ht
    let u : ℕ → ℕ := Nat.rec z (fun _ x => next x)
    have hs (n : ℕ) : s ![u n, u (n + 1)] := hn (u n)
    have hj : Function.Injective u := by
      intro n
      induction n with
      | zero =>
        intro m hm
        cases m with
        | zero => rfl
        | succ m =>
          have hh : u (m + 1) = z := hm.symm
          exact False.elim (hz (u m) (by simpa only [hh] using hs m))
      | succ n ih =>
        intro m hm
        cases m with
        | zero =>
          have hh : u (n + 1) = z := hm
          exact False.elim (hz (u n) (by simpa only [hh] using hs n))
        | succ m =>
          exact congrArg Nat.succ (ih (hi (u n) (u m) (u (n + 1)) (hs n) (hm.symm ▸ hs m)))
    have hsurj : Function.Surjective u := by
      apply hind (fun x => ∃ n, u n = x) ⟨0, rfl⟩
      rintro x y ⟨n, rfl⟩ hxy
      exact ⟨n + 1, hf (u n) (u (n + 1)) y (hs n) hxy⟩
    refine ⟨Equiv.ofBijective u ⟨hj, hsurj⟩, fun n m => ?_⟩
    change s ![u n, u m] ↔ _
    exact ⟨fun h => hj (hf (u n) (u m) (u (n + 1)) h (hs n)), fun h => h.symm ▸ hs n⟩
  · rintro ⟨e, he⟩
    refine ⟨?_, ?_, ?_, e 0, ?_, ?_⟩
    · intro x
      obtain ⟨n, rfl⟩ := e.surjective x
      exact ⟨e (n + 1), (he n _).mpr rfl⟩
    · intro x y z hxy hxz
      obtain ⟨a, rfl⟩ := e.surjective x
      obtain ⟨b, rfl⟩ := e.surjective y
      obtain ⟨c, rfl⟩ := e.surjective z
      exact congrArg e (((he a b).mp hxy).trans ((he a c).mp hxz).symm)
    · intro x y z hxz hyz
      obtain ⟨a, rfl⟩ := e.surjective x
      obtain ⟨b, rfl⟩ := e.surjective y
      obtain ⟨c, rfl⟩ := e.surjective z
      exact congrArg e (Nat.succ.inj (((he a c).mp hxz).symm.trans ((he b c).mp hyz)))
    · intro x hx
      obtain ⟨n, rfl⟩ := e.surjective x
      exact Nat.succ_ne_zero n ((he n 0).mp hx).symm
    · intro P h₀ hstep x
      obtain ⟨n, rfl⟩ := e.surjective x
      induction n with
      | zero => exact h₀
      | succ n ih => exact hstep (e n) (e (n + 1)) ih ((he n _).mpr rfl)

end OMA.P_mo_506971_R1_H2_R1_H3

theorem OMA.solution : OMA.R_mo_506971_R1_H2_R1.H3 :=
  ⟨OMA.P_mo_506971_R1_H2_R1_H3.peano,
    fun s => (OMA.P_mo_506971_R1_H2_R1_H3.peano_holds s).trans
      (OMA.P_mo_506971_R1_H2_R1_H3.peano_iff s)⟩
