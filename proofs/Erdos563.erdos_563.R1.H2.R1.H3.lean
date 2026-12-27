import OMAReductions.R_Erdos563_erdos_563_R1_H2_R1

open scoped Classical

theorem OMA.solution : OMA.R_Erdos563_erdos_563_R1_H2_R1.H3 := by
  intro α n N m hn h
  obtain ⟨G, hG⟩ := h
  let e : Fin n ↪ Fin N := Fin.castLEEmb hn
  refine ⟨G.comap e, ?_⟩
  intro X hX
  have bounds := hG (X.map e) (by simpa using hX)
  rw [Finset.card_map, ← Finset.prodMap_map_product, Finset.filter_map, Finset.card_map] at bounds
  exact bounds
