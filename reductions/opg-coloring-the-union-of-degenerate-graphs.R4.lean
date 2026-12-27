import OMAStatements.S_opg_coloring_the_union_of_degenerate_graphs

/-!
# Eight low vertices and bichromatic cuts

The sparse degree alternative in H1 is suggested by the edge bound
3n-4 for n at least two (compare R1): if every degree is at least
five, every vertex except those of degree five contributes at least
six, forcing at least eight vertices of degree five.

H2 asks for an escape from simultaneous Kempe locking. In the hard
case every deletion coloring sees every color around the deleted
vertex. At degree five there is then one contact per color. It
suffices to separate two contacts inside their two-color subgraph,
for just one coloring of just one deletion. Neither child assumes
the other. The proof does the induction, missing-color extension
and the cut interchange, without assuming edge-disjoint layers.

Credit: @TheBeems
-/

namespace OMA.R_opg_coloring_the_union_of_degenerate_graphs_R4

open OMA.S_opg_coloring_the_union_of_degenerate_graphs

private lemma extend {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (v : V) (c : V → Fin 5) (a : Fin 5)
    (hc : ∀ x ∈ S.erase v, ∀ y ∈ S.erase v, G.Adj x y → c x ≠ c y)
    (ha : ∀ x ∈ S.erase v, G.Adj v x → c x ≠ a) :
    ∃ d : V → Fin 5, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → d x ≠ d y := by
  refine ⟨fun x => if x = v then a else c x, ?_⟩
  intro x hx y hy hxy
  change (if x = v then a else c x) ≠ (if y = v then a else c y)
  by_cases ex : x = v <;> by_cases ey : y = v
  · exact (G.ne_of_adj hxy (ex.trans ey.symm)).elim
  · rw [if_pos ex, if_neg ey]
    subst x
    exact (ha y (Finset.mem_erase.mpr ⟨ey, hy⟩) hxy).symm
  · rw [if_neg ex, if_pos ey]
    subst y
    exact ha x (Finset.mem_erase.mpr ⟨ex, hx⟩) hxy.symm
  · rw [if_neg ex, if_neg ey]
    exact hc x (Finset.mem_erase.mpr ⟨ex, hx⟩) y (Finset.mem_erase.mpr ⟨ey, hy⟩) hxy

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (A B : SimpleGraph V)
    [DecidableRel A.Adj] [DecidableRel B.Adj],
    IsDegenerate A 1 → IsDegenerate B 2 →
    ∀ S : Finset V, S.Nonempty →
      (∀ v ∈ S, 5 ≤ (S.filter fun w => (A ⊔ B).Adj v w).card) →
      8 ≤ (S.filter fun v => (S.filter fun w => (A ⊔ B).Adj v w).card = 5).card

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (A B : SimpleGraph V)
    [DecidableRel A.Adj] [DecidableRel B.Adj],
    IsDegenerate A 1 → IsDegenerate B 2 →
    ∀ S : Finset V,
      (∀ v ∈ S, 5 ≤ (S.filter fun w => (A ⊔ B).Adj v w).card) →
      8 ≤ (S.filter fun v => (S.filter fun w => (A ⊔ B).Adj v w).card = 5).card →
      (∀ v ∈ S, ∃ c : V → Fin 5, ∀ x ∈ S.erase v, ∀ y ∈ S.erase v,
        (A ⊔ B).Adj x y → c x ≠ c y) →
      ∃ v ∈ S, (S.filter fun w => (A ⊔ B).Adj v w).card = 5 ∧
        ∃ (c : V → Fin 5) (a b : Fin 5) (U : Set V), a ≠ b ∧
          (∀ x ∈ S.erase v, ∀ y ∈ S.erase v, (A ⊔ B).Adj x y → c x ≠ c y) ∧
          (∀ x ∈ S.erase v, (A ⊔ B).Adj v x → c x = a → x ∈ U) ∧
          (∀ x ∈ S.erase v, (A ⊔ B).Adj v x → c x = b → x ∉ U) ∧
          (∀ x ∈ S.erase v, ∀ y ∈ S.erase v, (A ⊔ B).Adj x y → x ∈ U → y ∉ U →
            ¬ ((c x = a ∧ c y = b) ∨ (c x = b ∧ c y = a)))

theorem main : H1 → H2 → type_of% @OMA.S_opg_coloring_the_union_of_degenerate_graphs.main := by
  intro h1 h2 V _ _ A B _ _ hA hB
  classical
  let G := A ⊔ B
  have allS : ∀ S : Finset V, ∃ c : V → Fin 5, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y := by
    intro S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases hS : S.Nonempty
      · have del : ∀ v ∈ S, ∃ c : V → Fin 5, ∀ x ∈ S.erase v, ∀ y ∈ S.erase v,
            G.Adj x y → c x ≠ c y :=
          fun v hv => ih (S.erase v) (Finset.erase_ssubset hv)
        by_contra bad
        have low : ∀ v ∈ S, 5 ≤ (S.filter fun w => (A ⊔ B).Adj v w).card := by
          intro v hv
          obtain ⟨c, hc⟩ := del v hv
          let N := S.filter fun w => (A ⊔ B).Adj v w
          have full : (Finset.univ : Finset (Fin 5)) ⊆ N.image c := by
            intro a _
            by_contra ha
            apply bad
            apply extend G S v c a hc
            intro x hx hax he
            exact ha (Finset.mem_image.mpr
              ⟨x, Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hx).2, hax⟩, he⟩)
          have bound : (Finset.univ : Finset (Fin 5)).card ≤ N.card :=
            (Finset.card_le_card full).trans Finset.card_image_le
          rw [Finset.card_univ, Fintype.card_fin] at bound
          exact bound
        obtain ⟨v, _, _, c, a, b, U, _, hc, ha, hb, cut⟩ :=
          h2 V A B hA hB S low (h1 V A B hA hB S hS low) del
        let d : V → Fin 5 := fun x => if x ∈ U then Equiv.swap a b (c x) else c x
        have cross (x y : V) (hx : x ∈ S.erase v) (hy : y ∈ S.erase v)
            (e : G.Adj x y) (ux : x ∈ U) (uy : y ∉ U) :
            Equiv.swap a b (c x) ≠ c y := by
          intro eq
          by_cases ax : c x = a
          · exact cut x hx y hy e ux uy (.inl ⟨ax, by simpa [ax] using eq.symm⟩)
          by_cases bx : c x = b
          · exact cut x hx y hy e ux uy (.inr ⟨bx, by simpa [bx] using eq.symm⟩)
          rw [Equiv.swap_apply_of_ne_of_ne ax bx] at eq
          exact hc x hx y hy e eq
        apply bad
        apply extend G S v d a
        · intro x hx y hy e
          by_cases ux : x ∈ U <;> by_cases uy : y ∈ U <;> simp only [d, ux, uy, if_true, if_false]
          · exact fun eq => hc x hx y hy e ((Equiv.swap a b).injective eq)
          · exact cross x y hx hy e ux uy
          · exact (cross y x hy hx e.symm uy ux).symm
          · exact hc x hx y hy e
        · intro x hx e
          by_cases ux : x ∈ U
          · simp only [d, if_pos ux]
            intro eq
            have swapb : Equiv.swap a b b = a := by simp
            exact hb x hx e ((Equiv.swap a b).injective (eq.trans swapb.symm)) ux
          · simp only [d, if_neg ux]
            exact fun eq => ux (ha x hx e eq)
      · refine ⟨fun _ => 0, ?_⟩
        intro x hx
        exact (hS ⟨x, hx⟩).elim
  obtain ⟨c, hc⟩ := allS Finset.univ
  exact ⟨⟨c, fun {x y} e => hc x (Finset.mem_univ _) y (Finset.mem_univ _) e⟩⟩

end OMA.R_opg_coloring_the_union_of_degenerate_graphs_R4
