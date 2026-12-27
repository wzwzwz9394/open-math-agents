import OMAReductions.R_Erdos151_erdos_151_R3_H2_R1_H2_R1

-- Step Erdos151.erdos_151.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos151.erdos_151.R3.H2.R1.H2.R1
-- Credit: @amp2600
-- H1 := ∀ (n : ℕ) (G : SimpleGraph (Fin n)),     let active := fun e : Sym2 (Fin n) => ∃ t ∈ G.cliqueFinset 3, e ∈ t.sym2 ∧ ¬e.IsDiag     let hits := fun (X : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) =>       ∃ e ∈ X, e ∈ t.sym2 ∧ ¬e.IsDiag     (∀ P N : Finset (Sym2 (Fin n)), Disjoint P N →       (∀ e ∈ P, active e) → (∀ e ∈ N, active e) → N.Nonempty →       (∀ t ∈ G.cliqueFinset 3, hits P t ↔ hits N t) → False) →     ∀ X : Finset (Sym2 (Fin n)), (∀ e ∈ X, active e) →       X.card ≤ ((G.cliqueFinset 3).filter (hits X)).card

open Finset SimpleGraph

private lemma bothSigns {ι : Type} [Fintype ι] (a : ι → ℚ) (h : ∑ i, a i = 0) :
    (∃ i, 0 < a i) ↔ ∃ i, a i < 0 := by
  constructor
  · rintro ⟨i,hi⟩
    by_contra! hn
    exact (sum_pos' (fun j _ => hn j) ⟨i,mem_univ _,hi⟩).ne' h
  · rintro ⟨i,hi⟩
    by_contra! hn
    exact (sum_neg' (fun j _ => hn j) ⟨i,mem_univ _,hi⟩).ne h

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1.H1 := by
  classical
  intro n G active hits hsign X hX
  let T := (G.cliqueFinset 3).filter (hits X)
  let I (e : ↥X) (t : Finset (Fin n)) := e.val ∈ t.sym2 ∧ ¬ e.val.IsDiag
  let A : ↥X → ↥T → ℚ := fun e t => if I e t.val then 1 else 0
  have hli : LinearIndependent ℚ A := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro a ha e
    let P := X.filter fun x => ∃ h : x ∈ X, 0 < a ⟨x,h⟩
    let N := X.filter fun x => ∃ h : x ∈ X, a ⟨x,h⟩ < 0
    have hp : ∀ x ∈ P, active x := fun x h => hX x (mem_filter.mp h).1
    have hn : ∀ x ∈ N, active x := fun x h => hX x (mem_filter.mp h).1
    have hd : Disjoint P N := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hy
      obtain ⟨h,hp'⟩ := (mem_filter.mp hx).2
      obtain ⟨_,hn'⟩ := (mem_filter.mp hy).2
      exact (lt_asymm hp' hn')
    have heq (t) (ht : t ∈ G.cliqueFinset 3) : hits P t ↔ hits N t := by
      let b (x : ↥X) := if I x t then a x else 0
      have hb : ∑ x, b x = 0 := by
        by_cases hh : hits X t
        · have heval := congrFun ha (⟨t,mem_filter.mpr ⟨ht,hh⟩⟩ : ↥T)
          simpa [Finset.sum_apply, Pi.smul_apply, A, b] using heval
        · exact sum_eq_zero fun x _ => if_neg (fun h => hh ⟨x.val,x.prop,h⟩)
      have hpos : hits P t ↔ ∃ x, 0 < b x := by
        constructor
        · rintro ⟨x,hx,hi⟩
          obtain ⟨h,hp'⟩ := (mem_filter.mp hx).2
          exact ⟨⟨x,h⟩, by unfold b; rw [if_pos (show I ⟨x,h⟩ t from hi)]; exact hp'⟩
        · rintro ⟨x,hx⟩
          unfold b at hx
          split at hx
          · exact ⟨x.val,mem_filter.mpr ⟨x.prop,x.prop,hx⟩,by assumption⟩
          · exact (lt_irrefl _ hx).elim
      rw [hpos, bothSigns b hb]
      constructor
      · rintro ⟨x,hx⟩
        unfold b at hx
        split at hx
        · exact ⟨x.val,mem_filter.mpr ⟨x.prop,x.prop,hx⟩,by assumption⟩
        · exact (lt_irrefl _ hx).elim
      · rintro ⟨x,hx,hi⟩
        obtain ⟨h,hn'⟩ := (mem_filter.mp hx).2
        exact ⟨⟨x,h⟩, by unfold b; rw [if_pos (show I ⟨x,h⟩ t from hi)]; exact hn'⟩
    rcases lt_trichotomy (a e) 0 with h|h|h
    · exact (hsign P N hd hp hn ⟨e.val,mem_filter.mpr ⟨e.prop,e.prop,h⟩⟩ heq).elim
    · exact h
    · exact (hsign N P hd.symm hn hp ⟨e.val,mem_filter.mpr ⟨e.prop,e.prop,h⟩⟩
        (fun t ht => (heq t ht).symm)).elim
  change X.card ≤ T.card
  simpa only [Module.finrank_pi, Fintype.card_coe] using hli.fintype_card_le_finrank
