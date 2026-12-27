import OMAReductions.R_mo_506971_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_506971
open OMA.R_mo_506971_R1_H2_R1 (holds_andF holds_notF)
open private notF andF IsSuccessor from OMAReductions.R_mo_506971_R1_H2_R1
open private Arithmetic noRelations from OMAReductions.R_mo_506971_R1_H2_R1_H2_R1

namespace OMA.P_mo_506971_R1_H2_R1_H2_R1_H1

private def someI {n : ℕ} (f : Formula [] (n + 1) [3, 3, 2]) : Formula [] n [3, 3, 2] :=
  notF (.allIndividuals (notF f))

private theorem some_holds {n : ℕ} (v : Fin n → ℕ) (rs : Relations ℕ [3, 3, 2])
    (f : Formula [] (n + 1) [3, 3, 2]) :
    (someI f).holds noRelations v rs ↔ ∃ x, f.holds noRelations (Fin.cons x v) rs := by
  classical
  change (¬ ∀ x, ¬ f.holds noRelations (Fin.cons x v) rs) ↔ _
  simp only [not_forall, not_not]

private def sAtom {n : ℕ} (x y : Fin n) : Formula [] n [3, 3, 2] :=
  .boundRelation 2 ![x, y]

private def opAtom {n : ℕ} (b : Bool) (x y z : Fin n) : Formula [] n [3, 3, 2] :=
  match b with
  | false => .boundRelation 1 ![x, y, z]
  | true => .boundRelation 0 ![x, y, z]

private abbrev arithmeticRels (s : (Fin 2 → ℕ) → Prop) (a m : (Fin 3 → ℕ) → Prop) :
    Relations ℕ [3, 3, 2] := pushRelation m (pushRelation a (pushRelation s noRelations))

private theorem sAtom_holds {n : ℕ} (x y : Fin n) (v : Fin n → ℕ)
    (s : (Fin 2 → ℕ) → Prop) (a m : (Fin 3 → ℕ) → Prop) :
    (sAtom x y).holds noRelations v (arithmeticRels s a m) ↔ s ![v x, v y] := by
  change s (v ∘ ![x, y]) ↔ _
  have he : v ∘ ![x, y] = ![v x, v y] := by
    funext i
    fin_cases i <;> rfl
  rw [he]

private theorem opAtom_holds {n : ℕ} (b : Bool) (x y z : Fin n) (v : Fin n → ℕ)
    (s : (Fin 2 → ℕ) → Prop) (a m : (Fin 3 → ℕ) → Prop) :
    (opAtom b x y z).holds noRelations v (arithmeticRels s a m) ↔
      (if b then m else a) ![v x, v y, v z] := by
  have he : v ∘ ![x, y, z] = ![v x, v y, v z] := by
    funext i
    fin_cases i <;> rfl
  cases b
  · change a (v ∘ ![x, y, z]) ↔ a ![v x, v y, v z]
    rw [he]
  · change m (v ∘ ![x, y, z]) ↔ m ![v x, v y, v z]
    rw [he]

private def single (b : Bool) : Formula [] 0 [3, 3, 2] :=
  .allIndividuals (.allIndividuals (.allIndividuals (.allIndividuals
    (.implies (opAtom b 3 2 1) (.implies (opAtom b 3 2 0) (.equal 1 0))))))

private def plusStep : Formula [] 0 [3, 3, 2] :=
  .allIndividuals (.allIndividuals (.allIndividuals (.allIndividuals (.allIndividuals
    (.implies (opAtom false 4 3 2) (.implies (sAtom 3 1)
      (.implies (sAtom 2 0) (opAtom false 4 1 0))))))))

private def mulStep : Formula [] 0 [3, 3, 2] :=
  .allIndividuals (.allIndividuals (.allIndividuals (.allIndividuals (.allIndividuals
    (.implies (opAtom true 4 3 2) (.implies (sAtom 3 1)
      (.implies (opAtom false 2 4 0) (opAtom true 4 1 0))))))))

private def base : Formula [] 0 [3, 3, 2] :=
  someI (andF (.allIndividuals (notF (sAtom 0 1)))
    (.allIndividuals (andF (opAtom false 0 1 0) (opAtom true 0 1 1))))

private def certificate : Formula [] 0 [3, 3, 2] :=
  andF (single false) (andF (single true) (andF plusStep (andF mulStep base)))

private def Recurrences (s : (Fin 2 → ℕ) → Prop) (a m : (Fin 3 → ℕ) → Prop) : Prop :=
  (∀ x y z w : ℕ, a ![x, y, z] → a ![x, y, w] → z = w) ∧
  (∀ x y z w : ℕ, m ![x, y, z] → m ![x, y, w] → z = w) ∧
  (∀ x y z v w : ℕ, a ![x, y, z] → s ![y, v] → s ![z, w] → a ![x, v, w]) ∧
  (∀ x y z v w : ℕ, m ![x, y, z] → s ![y, v] → a ![z, x, w] → m ![x, v, w]) ∧
  ∃ o : ℕ, (∀ x : ℕ, ¬ s ![x, o]) ∧ ∀ x : ℕ, a ![x, o, x] ∧ m ![x, o, o]

private theorem certificate_holds (s : (Fin 2 → ℕ) → Prop) (a m : (Fin 3 → ℕ) → Prop) :
    certificate.holds noRelations Fin.elim0 (arithmeticRels s a m) ↔ Recurrences s a m := by
  simp only [certificate, holds_andF, single, plusStep, mulStep, base, some_holds, Recurrences]
  simp only [Formula.holds, opAtom_holds, sAtom_holds, holds_notF, holds_andF,
    Bool.false_eq_true, ↓reduceIte, Fin.cons_zero, Fin.cons_one, Fin.isValue]
  rfl

private theorem recurrences_iff (s : (Fin 2 → ℕ) → Prop) (a m : (Fin 3 → ℕ) → Prop)
    (hs : IsSuccessor s) : Recurrences s a m ↔ Arithmetic s a m := by
  constructor
  · rintro ⟨ha, hm, hstepA, hstepM, o, ho, hbase⟩
    obtain ⟨e, he⟩ := hs
    have hzero : o = e 0 := by
      obtain ⟨n, rfl⟩ := e.surjective o
      cases n with
      | zero => rfl
      | succ n => exact False.elim (ho (e n) ((he n (n + 1)).mpr rfl))
    subst o
    have hA (x y : ℕ) : a ![e x, e y, e (x + y)] := by
      induction y with
      | zero => exact (hbase (e x)).1
      | succ y ih =>
        exact hstepA (e x) (e y) (e (x + y)) (e (y + 1)) (e (x + y + 1))
          ih ((he y (y + 1)).mpr rfl) ((he (x + y) (x + y + 1)).mpr rfl)
    have hM (x y : ℕ) : m ![e x, e y, e (x * y)] := by
      induction y with
      | zero => exact (hbase (e x)).2
      | succ y ih =>
        simpa only [Nat.mul_succ] using hstepM (e x) (e y) (e (x * y)) (e (y + 1))
          (e (x * y + x)) ih ((he y (y + 1)).mpr rfl) (hA (x * y) x)
    refine ⟨e, ?_, ?_, ?_⟩
    · intro x y
      simpa only [e.apply_symm_apply] using he (e.symm x) (e.symm y)
    · intro x y z
      have h : a ![x, y, e (e.symm x + e.symm y)] := by
        simpa only [e.apply_symm_apply] using hA (e.symm x) (e.symm y)
      exact ⟨fun hz => by rw [ha x y z _ hz h, e.symm_apply_apply],
        fun hz => by simpa only [← hz, e.apply_symm_apply] using h⟩
    · intro x y z
      have h : m ![x, y, e (e.symm x * e.symm y)] := by
        simpa only [e.apply_symm_apply] using hM (e.symm x) (e.symm y)
      exact ⟨fun hz => by rw [hm x y z _ hz h, e.symm_apply_apply],
        fun hz => by simpa only [← hz, e.apply_symm_apply] using h⟩
  · rintro ⟨e, hs, ha, hm⟩
    refine ⟨?_, ?_, ?_, ?_, e 0, ?_, ?_⟩
    · intro x y z w hz hw
      exact e.symm.injective (((ha x y z).mp hz).trans ((ha x y w).mp hw).symm)
    · intro x y z w hz hw
      exact e.symm.injective (((hm x y z).mp hz).trans ((hm x y w).mp hw).symm)
    · intro x y z v w hz hv hw
      exact (ha x v w).mpr (by
        rw [(hs z w).mp hw, (ha x y z).mp hz, (hs y v).mp hv, Nat.add_assoc])
    · intro x y z v w hz hv hw
      exact (hm x v w).mpr (by rw [(ha z x w).mp hw, (hm x y z).mp hz, (hs y v).mp hv, Nat.mul_succ])
    · intro x hx
      exact Nat.succ_ne_zero _ (by simpa only [e.symm_apply_apply] using ((hs x (e 0)).mp hx).symm)
    · intro x
      exact ⟨(ha x _ x).mpr (by simp), (hm x _ _).mpr (by simp)⟩

end OMA.P_mo_506971_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_506971_R1_H2_R1_H2_R1.H1 :=
  ⟨OMA.P_mo_506971_R1_H2_R1_H2_R1_H1.certificate, fun s a m hs =>
    (OMA.P_mo_506971_R1_H2_R1_H2_R1_H1.certificate_holds s a m).trans
      (OMA.P_mo_506971_R1_H2_R1_H2_R1_H1.recurrences_iff s a m hs)⟩
