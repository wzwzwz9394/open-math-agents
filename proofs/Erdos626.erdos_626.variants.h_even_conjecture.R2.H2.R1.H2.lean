import OMAReductions.R_Erdos626_erdos_626_variants_h_even_conjecture_R2_H2_R1

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R2_H2_R1.H2 := by
  intro m n k hnk
  unfold Erdos626.h
  apply csSup_le'
  rintro c ⟨G, hg, hc⟩
  let f : Fin n ↪ Fin k := Fin.castLEEmb hnk
  let F : G →g G.map f := ⟨f, fun {_ _} h => map_adj_apply.mpr h⟩
  have liftWalk {x y : Fin k} (w : (G.map f).Walk x y) (i j : Fin n)
      (hi : f i = x) (hj : f j = y) :
      ∃ p : G.Walk i j, HEq (p.map F) w := by
    induction w generalizing i j with
    | nil =>
      obtain rfl := f.injective (hi.trans hj.symm)
      subst_vars
      exact ⟨.nil, HEq.rfl⟩
    | @cons a b d h w ih =>
      obtain ⟨u, v, huv, hu, hv⟩ := (map_adj f G a b).mp h
      obtain rfl := f.injective (hu.trans hi.symm)
      obtain ⟨p, hp⟩ := ih v j hv hj
      subst_vars
      exact ⟨.cons huv p, HEq.rfl⟩
  have girth : G.egirth ≤ (G.map f).egirth := by
    apply le_egirth.mpr
    intro a w hw
    have ha : ∃ i, f i = a := by
      cases w with
      | nil => exact False.elim (hw.ne_nil rfl)
      | cons h _ =>
        obtain ⟨i, _, _, hi, _⟩ := (map_adj f G _ _).mp h
        exact ⟨i, hi⟩
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨p, hp⟩ := liftWalk w i i rfl rfl
    have he : p.map F = w := eq_of_heq hp
    subst w
    rw [Walk.length_map]
    exact egirth_le_length (Walk.IsCycle.of_map hw)
  have fin : (G.map f).chromaticNumber ≠ ⊤ :=
    (lt_of_le_of_lt (G.map f).chromaticNumber_le_card (ENat.natCast_lt_top _)).ne
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp fin
  have le : c ≤ d := by
    have h := chromaticNumber_mono_of_hom F
    rw [hc, ← hd] at h
    exact_mod_cast h
  refine le.trans (le_csSup ?_ ⟨G.map f, hg.trans_le girth, hd.symm⟩)
  refine ⟨k, ?_⟩
  rintro b ⟨H, -, hb⟩
  have h := H.chromaticNumber_le_card
  rw [hb, Fintype.card_fin] at h
  exact_mod_cast h
