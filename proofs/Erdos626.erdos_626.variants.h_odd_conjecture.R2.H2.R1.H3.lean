import OMAReductions.R_Erdos626_erdos_626_variants_h_odd_conjecture_R2_H2_R1

open Erdos626 SimpleGraph

theorem OMA.solution : OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R2_H2_R1.H3 := by
  intro m n N hn
  unfold h
  apply csSup_le'
  rintro c ⟨G, hg, hc⟩
  let f : Fin n ↪ Fin N := Fin.castLEEmb hn
  let F := G.map f
  let e : G ↪g F := SimpleGraph.Embedding.map f G
  have girth : G.egirth ≤ F.egirth := by
    apply le_egirth.mpr
    intro a w hw
    have hs : ∀ x ∈ w.support, x ∈ Set.range e := by
      intro x hx
      have adj := (w.rotate x hx).adj_snd (hw.rotate hx).not_nil
      obtain ⟨u, _, _, hu, _⟩ := (SimpleGraph.map_adj f G _ _).mp adj
      exact ⟨u, hu⟩
    have cyc : (w.induce (Set.range e) hs).IsCycle := by
      apply Walk.IsCycle.of_map (f := (SimpleGraph.Embedding.induce _).toHom)
      simpa using hw
    rw [e.isoInduceRange.egirth_eq]
    have bound := egirth_le_length cyc
    have len := Walk.length_map (SimpleGraph.Embedding.induce (Set.range e)).toHom
      (w.induce (Set.range e) hs)
    rw [Walk.map_induce] at len
    exact bound.trans_eq (congrArg (fun k : ℕ => (k : ℕ∞)) len.symm)
  have fin : F.chromaticNumber ≠ ⊤ :=
    (F.chromaticNumber_le_card.trans_lt (ENat.coe_lt_top _)).ne
  have eq := ENat.natCast_toNat fin
  have le := chromaticNumber_mono_of_hom e.toHom
  rw [hc, ← eq] at le
  refine (show c ≤ F.chromaticNumber.toNat by exact_mod_cast le).trans
    (le_csSup ?_ ⟨F, hg.trans_le girth, eq.symm⟩)
  refine ⟨N, ?_⟩
  rintro b ⟨H, -, hb⟩
  have bound := H.chromaticNumber_le_card
  rw [hb, Fintype.card_fin] at bound
  exact_mod_cast bound
