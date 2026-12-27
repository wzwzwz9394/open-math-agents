import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Apply Hall's theorem to the copies of vertices counted by their weights. -/

open Set
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G w S C mass hall
  let Copies := fun Q : Set V => Σ x : Q, Fin (w x)
  have cardCopies (Q : Set V) : Nat.card (Copies Q) = mass Q := by
    change Nat.card (Σ x : Q, Fin (w x)) = _
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact (Finset.sum_subtype Q.toFinite.toFinset (fun _ => Q.toFinite.mem_toFinset) w).symm
  let rel := fun (x : Copies S) (y : Copies C) => G.Adj x.1 y.1
  suffices ∃ f : Copies S → Copies C, Function.Injective f ∧ ∀ x, rel x (f x) by
    obtain ⟨f, hf, hadj⟩ := this
    exact ⟨⟨f, hf⟩, hadj⟩
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective rel).mp
  intro t
  let U : Set V := {x | ∃ p ∈ t, (p.1 : V) = x}
  let K : Set V := {y ∈ C | ∃ x ∈ U, G.Adj x y}
  let B : Finset (Copies C) := Finset.univ.filter (fun y => ∃ x ∈ t, rel x y)
  change t.card ≤ B.card
  have hUS : U ⊆ S := by
    rintro x ⟨p, _, rfl⟩
    exact p.1.2
  let makeLeft (p : t) : U := ⟨p.1.1, p.1, p.2, rfl⟩
  let left : t → Copies U := fun p => ⟨makeLeft p, p.1.2⟩
  have hLeft : t.card ≤ mass U := by
    rw [← cardCopies, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    apply Nat.card_le_card_of_injective left
    intro p q hpq
    apply Subtype.ext
    let recover (r : Copies U) : Copies S := ⟨⟨r.1, hUS r.1.2⟩, r.2⟩
    exact congrArg recover hpq
  let makeRight (p : Copies K) : Copies C := ⟨⟨p.1, p.1.2.1⟩, p.2⟩
  have rightMem (p : Copies K) : makeRight p ∈ B := by
    rcases p.1.2.2 with ⟨x, ⟨q, hqt, rfl⟩, hxy⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hqt, hxy⟩
  let right : Copies K → B := fun p => ⟨makeRight p, rightMem p⟩
  have hRight : mass K ≤ B.card := by
    rw [← cardCopies, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    apply Nat.card_le_card_of_injective right
    intro p q hpq
    let recover (r : B) : Copies K := by
      have hr : (r.1.1 : V) ∈ K := by
        rcases (Finset.mem_filter.mp r.2).2 with ⟨x, hxt, hxy⟩
        exact ⟨r.1.1.2, x.1, ⟨x, hxt, rfl⟩, hxy⟩
      exact ⟨⟨r.1.1, hr⟩, r.1.2⟩
    exact congrArg recover hpq
  exact hLeft.trans ((hall U hUS).trans hRight)
