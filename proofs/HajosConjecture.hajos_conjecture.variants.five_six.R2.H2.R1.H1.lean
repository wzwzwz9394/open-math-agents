import OMAReductions.R_HajosConjecture_hajos_conjecture_variants_five_six_R2_H2_R1

/-!
# Proof of HajosConjecture.hajos_conjecture.variants.five_six.R2.H2.R1.H1

Glues two `r`-colorings `cA`, `cB` of the induced subgraphs on `A` and `B` across a
clique separator `A ∩ B`. Both colorings are injective on the clique `A ∩ B`, so
`Equiv.Perm.exists_extending_pair` gives a permutation `σ` of `Fin r` with
`σ ∘ cB = cA` there; the coloring `cA` on `A` and `σ ∘ cB` elsewhere is proper,
since every edge lies inside `A` or inside `B`.
-/

theorem OMA.solution :
    OMA.R_HajosConjecture_hajos_conjecture_variants_five_six_R2_H2_R1.H1 := by
  classical
  intro V _ G r A B hU hK hN ⟨cA⟩ ⟨cB⟩
  simp [Finset.ext_iff, or_iff_not_imp_left] at hN hU hK
  have ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun x : ↥(A ∩ B : Set V) => cB ⟨x, x.2.2⟩) (fun x => cA ⟨x, x.2.1⟩) ?_ ?_
  -- both colorings are injective on the clique `A ∩ B`
  any_goals exact fun x y =>
    not_imp_not.1 (SimpleGraph.Coloring.valid _ <| hK x.2 y.2 <| mt Subtype.ext ·)
  let c v := if h : v ∈ A then cA ⟨v, h⟩ else σ (cB ⟨v, hU v h⟩)
  -- an edge `x y` with `y ∉ A` lies inside `B`, where `c = σ ∘ cB` is proper
  have W : ∀ {x y}, G.Adj x y → c x = c y → y ∈ A := fun {x y} h e => not_not.1 fun hy =>
    have hx : x ∈ B := not_not.1 fun hx => hN x (not_not.1 (hx ∘ hU x)) hx y (hU y hy) hy h
    absurd (σ.injective ((if hv : x ∈ A then (dif_pos hv).trans (hσ ⟨x, hv, hx⟩).symm
      else dif_neg hv : c x = σ (cB ⟨x, hx⟩)).symm.trans (e.trans (dif_neg hy)))) (cB.valid h)
  exact ⟨.mk c fun h e =>
    absurd ((dif_pos (W h.symm e.symm)).symm.trans (e.trans (dif_pos (W h e)))) (cA.valid h)⟩
