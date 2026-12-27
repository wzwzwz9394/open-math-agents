import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Bound the common neighborhood of the matched vertices by counting their union. -/

open Set

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G w S A B
  dsimp only
  intro free degreeFloor unionCeiling matchA matchB
  obtain ⟨f, hf⟩ := matchA
  obtain ⟨h, hh⟩ := matchB
  refine ⟨f, h, ?_⟩
  intro x
  let a : V := (f x).1
  let b : V := (h x).1
  have hxa : G.Adj x.1 a := hf x
  have hxb : G.Adj x.1 b := hh x
  have hab : ¬G.Adj a b :=
    fun edge => (G.isIndepSet_neighborSet_of_triangleFree free x.1) hxa hxb edge.ne edge
  refine ⟨hxa, hxb, hab, ?_⟩
  have floorA := degreeFloor x.1 a hxa
  have floorB := degreeFloor x.1 b hxb
  have ceiling := unionCeiling a b hab
  have count := Set.ncard_union_add_ncard_inter (G.neighborSet a) (G.neighborSet b)
  change Fintype.card V <
    4 * (G.neighborSet (x.1 : V)).ncard + 2 * (G.neighborSet a ∩ G.neighborSet b).ncard
  omega
