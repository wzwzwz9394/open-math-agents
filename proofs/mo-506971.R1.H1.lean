import OMAReductions.R_mo_506971_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_506971 OMA.R_mo_506971_R1

namespace OMA.P_mo_506971_R1_H1

private def neg {L : List ℕ} {n : ℕ} (p : Formula L n []) : Formula L n [] :=
  .implies p .falsum

private def conj {L : List ℕ} {n : ℕ} (p q : Formula L n []) : Formula L n [] :=
  neg (.implies p (neg q))

private theorem neg_holds {L : List ℕ} {M : Type} {n : ℕ} {R : Relations M L}
    {v : Fin n → M} {rs : Relations M []} {p : Formula L n []} :
    (neg p).holds R v rs ↔ ¬ p.holds R v rs := Iff.rfl

private theorem conj_holds {L : List ℕ} {M : Type} {n : ℕ} {R : Relations M L}
    {v : Fin n → M} {rs : Relations M []} {p q : Formula L n []} :
    (conj p q).holds R v rs ↔ p.holds R v rs ∧ q.holds R v rs := by
  classical
  change (¬ (p.holds R v rs → ¬ q.holds R v rs)) ↔ _
  tauto

private def allList {L : List ℕ} {n : ℕ} {α : Type} (f : α → Formula L n []) :
    List α → Formula L n []
  | [] => neg .falsum
  | x :: xs => conj (f x) (allList f xs)

private theorem allList_holds {L : List ℕ} {M α : Type} {n : ℕ} (R : Relations M L)
    (v : Fin n → M) (rs : Relations M []) (f : α → Formula L n []) (xs : List α) :
    (allList f xs).holds R v rs ↔ ∀ x ∈ xs, (f x).holds R v rs := by
  induction xs with
  | nil => simp [allList, neg_holds, Formula.holds]
  | cons x xs ih => simp [allList, conj_holds, ih]

private noncomputable def allFinite {L : List ℕ} {n : ℕ} {α : Type} [Fintype α]
    (f : α → Formula L n []) : Formula L n [] := allList f Finset.univ.toList

private theorem allFinite_holds {L : List ℕ} {M α : Type} {n : ℕ} [Fintype α]
    {R : Relations M L} {v : Fin n → M} {rs : Relations M []} {f : α → Formula L n []} :
    (allFinite f).holds R v rs ↔ ∀ x, (f x).holds R v rs := by
  simp [allFinite, allList_holds]

private def close {L : List ℕ} : {n : ℕ} → Formula L n [] → Formula L 0 []
  | 0, f => f
  | _ + 1, f => close (neg (.allIndividuals (neg f)))

private theorem close_holds {L : List ℕ} {M : Type} {R : Relations M L}
    {rs : Relations M []} {n : ℕ} (f : Formula L n []) :
    (close f).holds R Fin.elim0 rs ↔ ∃ v, f.holds R v rs := by
  induction n with
  | zero =>
    constructor
    · intro h
      exact ⟨Fin.elim0, h⟩
    · rintro ⟨v, h⟩
      rw [Subsingleton.elim v Fin.elim0] at h
      exact h
  | succ n ih =>
    rw [close, ih]
    simp only [neg_holds, Formula.holds, not_forall, not_not]
    constructor
    · rintro ⟨v, x, hx⟩
      exact ⟨Fin.cons x v, hx⟩
    · rintro ⟨v, hv⟩
      exact ⟨Fin.tail v, v 0, by simpa using hv⟩

private noncomputable def injection {L : List ℕ} (n : ℕ) : Formula L n [] :=
  allFinite fun i : Fin n => allFinite fun j : Fin n =>
    if i = j then neg .falsum else neg (.equal i j)

private theorem injection_holds {L : List ℕ} {M : Type} {n : ℕ}
    {R : Relations M L} {v : Fin n → M} {rs : Relations M []} :
    (injection n).holds R v rs ↔ Function.Injective v := by
  simp only [injection, allFinite_holds]
  constructor
  · intro h i j hv
    by_contra hn
    simpa [hn, neg_holds, Formula.holds, hv] using h i j
  · intro h i j
    by_cases hij : i = j
    · simp [hij, neg_holds, Formula.holds]
    · simpa [hij, neg_holds, Formula.holds] using (fun hv => hij (h hv) : v i ≠ v j)

private noncomputable def onto {L : List ℕ} (n : ℕ) : Formula L n [] :=
  .allIndividuals (neg (allFinite fun i : Fin n => neg (.equal i.succ 0)))

private theorem onto_holds {L : List ℕ} {M : Type} {n : ℕ}
    {R : Relations M L} {v : Fin n → M} {rs : Relations M []} :
    (onto n).holds R v rs ↔ Function.Surjective v := by
  classical
  simp only [onto, Formula.holds, neg_holds, allFinite_holds, not_forall, not_not,
    Fin.cons_succ, Fin.cons_zero, Function.Surjective]

private noncomputable def diagram {L : List ℕ} {M : Type} {n : ℕ}
    (R : Relations M L) (v : Fin n → M) : Formula L n [] := by
  classical
  exact allFinite fun i : Fin L.length => allFinite fun t : Fin (L.get i) → Fin n =>
    if R i (v ∘ t) then .namedRelation i t else neg (.namedRelation i t)

private theorem diagram_holds {L : List ℕ} {M N : Type} {n : ℕ}
    {R : Relations M L} {S : Relations N L} {v : Fin n → M} {w : Fin n → N}
    {rs : Relations N []} :
    (diagram R v).holds S w rs ↔ ∀ i t, R i (v ∘ t) ↔ S i (w ∘ t) := by
  classical
  simp only [diagram, allFinite_holds]
  refine forall_congr' fun i => forall_congr' fun t => ?_
  by_cases h : R i (v ∘ t) <;> simp [h, neg_holds, Formula.holds]

theorem finite_case : H1 := by
  classical
  intro L M N _ R S h
  let := Fintype.ofFinite M
  let v := (Fintype.equivFin M).symm
  let f := conj (injection (Fintype.card M)) (conj (onto (Fintype.card M)) (diagram R v))
  have hm : (close f).holds R Fin.elim0 (fun i => Fin.elim0 i) :=
    close_holds f |>.mpr ⟨v, by
      simp only [f, conj_holds, injection_holds, onto_holds, diagram_holds]
      exact ⟨v.injective, v.surjective, fun _ _ => trivial⟩⟩
  obtain ⟨w, hw⟩ := (close_holds f).mp ((h (close f)).mp hm)
  simp only [f, conj_holds, injection_holds, onto_holds, diagram_holds] at hw
  let e := Equiv.ofBijective w ⟨hw.1, hw.2.1⟩
  refine ⟨v.symm.trans e, fun i x => ?_⟩
  change R i x ↔ S i (w ∘ (v.symm ∘ x))
  simpa [Function.comp_def] using hw.2.2 i (v.symm ∘ x)

end OMA.P_mo_506971_R1_H1

theorem OMA.solution : OMA.R_mo_506971_R1.H1 := OMA.P_mo_506971_R1_H1.finite_case
