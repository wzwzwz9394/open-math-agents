import OMAReductions.R_mo_506971_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_506971
open private
  CodeLanguage
  Presentation
  IsSuccessor
  Slot
  Slot.mk
  rebind
  andF
  exR
  from OMAReductions.R_mo_506971_R1_H2_R1
open OMA.R_mo_506971_R1_H2_R1 (holds_andF holds_exR)
open private rebind_holds from OMAReductions.R_mo_506971_R1_H2_R1

namespace OMA.R_mo_506971_R1_H2_R1_H2_R1

private abbrev noRelations : Relations ℕ [] := fun i => Fin.elim0 i

private def Arithmetic (s : (Fin 2 → ℕ) → Prop) (a m : (Fin 3 → ℕ) → Prop) : Prop :=
  ∃ e : ℕ ≃ ℕ,
    (∀ x y, s ![x, y] ↔ e.symm y = e.symm x + 1) ∧
    (∀ x y z, a ![x, y, z] ↔ e.symm z = e.symm x + e.symm y) ∧
    (∀ x y z, m ![x, y, z] ↔ e.symm z = e.symm x * e.symm y)

def H1 : Prop :=
  ∃ q : Formula [] 0 [3, 3, 2],
    ∀ (s : (Fin 2 → ℕ) → Prop) (a m : (Fin 3 → ℕ) → Prop),
      IsSuccessor s →
        (q.holds noRelations Fin.elim0
          (pushRelation m (pushRelation a (pushRelation s noRelations))) ↔ Arithmetic s a m)

-- Arithmetic can describe a finite tuple by its length and a pair of
-- Gödel beta parameters. Codes can be redundant: the orbit kernel compares
-- decoded entries, so it enforces the same image for all codes of a tuple.
def H2 : Prop :=
  ∀ L : List ℕ, ∃ p : Formula L 0 (3 :: 3 :: 2 :: CodeLanguage),
    ∀ (R : Relations ℕ L) (T : Relations ℕ CodeLanguage) (s : (Fin 2 → ℕ) → Prop)
      (a m : (Fin 3 → ℕ) → Prop),
      Arithmetic s a m →
        (p.holds R Fin.elim0 (pushRelation m (pushRelation a (pushRelation s T))) ↔
          Nonempty (Presentation R T))

theorem main : H1 → H2 → OMA.R_mo_506971_R1_H2_R1.H2 := by
  intro ha hp L
  obtain ⟨q, hq⟩ := ha
  obtain ⟨p, hp⟩ := hp L
  let ρ : ∀ i : Fin ([3, 3, 2] : List ℕ).length,
      Slot (3 :: 3 :: 2 :: CodeLanguage) ([3, 3, 2].get i) :=
    Fin.cases (Slot.mk 0 rfl) (Fin.cases (Slot.mk 1 rfl) (Fin.cases (Slot.mk 2 rfl) (fun i => Fin.elim0 i)))
  let q' := rebind (L := L) q (fun i => Fin.elim0 i) ρ
  refine ⟨exR (exR (andF q' p)), ?_⟩
  intro R T s hs
  simp only [holds_exR, holds_andF]
  have hc (a m : (Fin 3 → ℕ) → Prop) :
      q'.holds R Fin.elim0 (pushRelation m (pushRelation a (pushRelation s T))) ↔
        Arithmetic s a m := by
    refine (rebind_holds R noRelations q (fun i => Fin.elim0 i) ρ Fin.elim0
      (pushRelation m (pushRelation a (pushRelation s noRelations)))
      (pushRelation m (pushRelation a (pushRelation s T))) (fun i => Fin.elim0 i) ?_).trans
      (hq s a m hs)
    intro i
    exact Fin.cases (fun _ => Iff.rfl) (Fin.cases (fun _ => Iff.rfl)
      (Fin.cases (fun _ => Iff.rfl) (fun j => Fin.elim0 j))) i
  constructor
  · rintro ⟨a, m, hq', hp'⟩
    exact (hp R T s a m ((hc a m).mp hq')).mp hp'
  · intro hT
    obtain ⟨e, he⟩ := hs
    let a : (Fin 3 → ℕ) → Prop := fun x => e.symm (x 2) = e.symm (x 0) + e.symm (x 1)
    let m : (Fin 3 → ℕ) → Prop := fun x => e.symm (x 2) = e.symm (x 0) * e.symm (x 1)
    have harith : Arithmetic s a m := by
      refine ⟨e, ?_, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
      intro x y
      simpa only [e.apply_symm_apply] using he (e.symm x) (e.symm y)
    exact ⟨a, m, (hc a m).mpr harith, (hp R T s a m harith).mpr hT⟩

end OMA.R_mo_506971_R1_H2_R1_H2_R1
