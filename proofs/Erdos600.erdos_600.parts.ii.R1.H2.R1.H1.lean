import OMAReductions.R_Erdos600_erdos_600_parts_ii_R1_H2_R1

open scoped Classical

theorem OMA.solution : OMA.R_Erdos600_erdos_600_parts_ii_R1_H2_R1.H1 := by
  intro r n _ G good
  let C := fun x y : Fin n => Finset.univ.filter fun z => G.Adj x z ∧ G.Adj y z
  have cs (x y : Fin n) : C x y = C y x := by simp [C, and_comm]
  let B := G.edgeFinset.filter fun a => ∃ x y, a = s(x,y) ∧ (C x y).card = r
  let P := fun x y => G.Adj x y ∧ (C x y).card < r
  have ps {x y : Fin n} (h : P x y) : P y x :=
    ⟨h.1.symm, by rw [cs]; exact h.2⟩
  let F : SimpleGraph (Fin n) := {
    Adj := fun x y => P x y ∧ ∃ z, P x z ∧ P y z
    symm := by
      constructor
      rintro x y ⟨h,z,a,b⟩
      exact ⟨ps h,z,b,a⟩
    loopless := by exact ⟨fun x h => h.1.1.ne rfl⟩ }
  letI : DecidableRel F.Adj := fun _ _ => Classical.propDecidable _
  refine ⟨F, fun _ _ h => h.1.1, ?_, ?_⟩
  · -- Count each saturated edge together with both sides of every incident triangle.
    let sides := fun x y : Fin n =>
      (C x y).image (fun z => s(x,z)) ∪ (C x y).image (fun z => s(y,z))
    let fan : Sym2 (Fin n) → Finset (Sym2 (Fin n)) :=
      Sym2.lift ⟨fun x y => insert s(x,y) (sides x y), by
        intro x y
        dsimp only [sides]
        rw [cs x y, Sym2.eq_swap, Finset.union_comm]⟩
    have bound : (B.biUnion fan).card ≤ B.card * (2*r+1) := by
      apply Finset.card_biUnion_le_card_mul
      intro e he
      obtain ⟨x,y,rfl,h⟩ := (Finset.mem_filter.mp he).2
      change (insert s(x,y) (sides x y)).card ≤ _
      apply (Finset.card_insert_le _ _).trans
      apply Nat.add_le_add_right
      unfold sides
      apply (Finset.card_union_le _ _).trans
      rw [two_mul, ← h]
      exact Nat.add_le_add Finset.card_image_le Finset.card_image_le
    have hit (x y : Fin n) (a : G.Adj x y) (b : ¬ P x y) :
        fan s(x,y) ⊆ B.biUnion fan := by
      have hi : (C x y).card ≤ r := (Finset.mem_Icc.mp (good x y a)).2
      have eq := hi.antisymm (Nat.le_of_not_gt fun h => b ⟨a,h⟩)
      have mem : s(x,y) ∈ B := Finset.mem_filter.mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr a, x,y,rfl,eq⟩
      exact fun _ he => Finset.mem_biUnion.mpr ⟨_,mem,he⟩
    have sub : G.edgeFinset ⊆ F.edgeFinset ∪ B.biUnion fan := by
      intro e
      induction e using Sym2.inductionOn with
      | _ x y =>
        intro he
        have a : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he
        apply Finset.mem_union.mpr
        by_cases p : P x y
        · have pos : 0 < (C x y).card := (Finset.mem_Icc.mp (good x y a)).1
          obtain ⟨z,hz⟩ := Finset.card_pos.mp pos
          obtain ⟨u,v⟩ := (Finset.mem_filter.mp hz).2
          by_cases q : P x z
          · by_cases t : P y z
            · exact Or.inl (SimpleGraph.mem_edgeFinset.mpr ⟨p,z,q,t⟩)
            · right
              apply hit y z v t
              change s(x,y) ∈ insert s(y,z) (sides y z)
              exact Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _,a.symm,u.symm⟩,Sym2.eq_swap⟩))
          · right
            apply hit x z u q
            change s(x,y) ∈ insert s(x,z) (sides x z)
            exact Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr
                ⟨Finset.mem_univ _,a,v.symm⟩,rfl⟩))
        · exact Or.inr (hit x y a p (Finset.mem_insert_self _ _))
    rw [Nat.mul_comm B.card] at bound
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left bound _))
  · rintro x y ⟨p,z,q,t⟩
    apply Finset.mem_Ico.mpr
    constructor
    · exact Finset.card_pos.mpr ⟨z,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,⟨q,y,p,ps t⟩,⟨t,x,ps p,ps q⟩⟩⟩
    · apply lt_of_le_of_lt _ p.2
      apply Finset.card_le_card
      intro w hw
      obtain ⟨m,a,b⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨m,a.1.1,b.1.1⟩
