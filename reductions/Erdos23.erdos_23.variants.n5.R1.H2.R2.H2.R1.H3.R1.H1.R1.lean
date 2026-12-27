import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1

-- Reduction Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H3.R1.H1.R1 of step Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H3.R1.H1
-- Credit: @AvPrince26

namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1

open SimpleGraph Finset

/- Work with an arbitrary failed cut, independently of the distinguished
   maximum-weight set. The neighborhood sum restrictions below will then
   hold simultaneously for every choice of center. -/
open scoped Classical in
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj],
    G.CliqueFree 3 →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    97 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
    (∀ v, 3 ≤ G.degree v ∧ G.degree v ≤ 11) →
    (∀ I : Finset (Fin 25), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      I.card ≤ 11 ∧ (∑ x ∈ I, G.degree x) + 26 ≤ G.edgeFinset.card) →
    (∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card) →
    (∀ X Y : Finset (Fin 25), Disjoint X Y →
      26 ≤ (∑ x ∈ X, (G.neighborFinset x ∩ X).card) / 2 +
        (∑ y ∈ Y, (G.neighborFinset y ∩ Y).card) / 2 +
        ∑ z ∈ (X ∪ Y)ᶜ, G.degree z / 2) →
    (∀ x y, G.Adj x y → G.degree x + G.degree y ≤ 19) →
    ∀ B : Finset (Fin 25), (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) →
    B.card = 11 → False

open scoped Classical in
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj],
    G.CliqueFree 3 →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    97 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
    (∀ v, 3 ≤ G.degree v ∧ G.degree v ≤ 10) →
    (∀ I : Finset (Fin 25), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      I.card ≤ 10 ∧ (∑ x ∈ I, G.degree x) + 26 ≤ G.edgeFinset.card) →
    (∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card) →
    (∀ X Y : Finset (Fin 25), Disjoint X Y →
      26 ≤ (∑ x ∈ X, (G.neighborFinset x ∩ X).card) / 2 +
        (∑ y ∈ Y, (G.neighborFinset y ∩ Y).card) / 2 +
        ∑ z ∈ (X ∪ Y)ᶜ, G.degree z / 2) →
    (∀ x y, G.Adj x y → G.degree x + G.degree y ≤ 19) →
    (univ.filter fun z => G.degree z = 10).card ≤ 7 →
    (∀ x y, G.Adj x y → G.degree x = 10 → G.degree y = 9 →
      2 ≤ ((univ.filter fun z => G.degree z = 10) \ G.neighborFinset y).card) →
    ∀ v, G.degree v = 10 →
    (∀ x, G.degree x = 10 →
      (∑ a ∈ G.neighborFinset x, G.degree a) ≤ ∑ a ∈ G.neighborFinset v, G.degree a) →
    False

open scoped Classical in
def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj],
    G.CliqueFree 3 →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    97 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
    (∀ v, 3 ≤ G.degree v ∧ G.degree v ≤ 9) →
    (∀ I : Finset (Fin 25), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      I.card ≤ 10 ∧ (∑ x ∈ I, G.degree x) + 26 ≤ G.edgeFinset.card) →
    (∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card) →
    (∀ X Y : Finset (Fin 25), Disjoint X Y →
      26 ≤ (∑ x ∈ X, (G.neighborFinset x ∩ X).card) / 2 +
        (∑ y ∈ Y, (G.neighborFinset y ∩ Y).card) / 2 +
        ∑ z ∈ (X ∪ Y)ᶜ, G.degree z / 2) →
    ∀ u v, G.Adj u v → G.degree u = 9 → G.degree v = 9 →
    let R := (G.neighborFinset u ∪ G.neighborFinset v)ᶜ
    R.card = 7 →
    (∀ S : Finset (Fin 25), S ⊆ R →
      52 + 2 * (∑ x ∈ S, (G.neighborFinset x ∩ (R \ S)).card) ≤ ∑ x ∈ R, G.degree x) →
    (∀ S : Finset (Fin 25), S ⊆ R →
      (∑ x ∈ S, (G.neighborFinset x ∩ (R \ S)).card) ≤ 5) →
    False

open scoped Classical in
def H4 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj],
    G.CliqueFree 3 →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    97 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
    (∀ v, 3 ≤ G.degree v ∧ G.degree v ≤ 9) →
    (∀ I : Finset (Fin 25), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      I.card ≤ 10 ∧ (∑ x ∈ I, G.degree x) + 26 ≤ G.edgeFinset.card) →
    (∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card) →
    (∀ X Y : Finset (Fin 25), Disjoint X Y →
      26 ≤ (∑ x ∈ X, (G.neighborFinset x ∩ X).card) / 2 +
        (∑ y ∈ Y, (G.neighborFinset y ∩ Y).card) / 2 +
        ∑ z ∈ (X ∪ Y)ᶜ, G.degree z / 2) →
    (∀ x y, G.Adj x y → G.degree x = 9 → G.degree y ≤ 8) →
    9 * (univ.filter fun z => G.degree z = 9).card + 26 ≤ G.edgeFinset.card →
    ∀ u v, G.Adj u v → G.degree u = 9 → G.degree v = 8 →
    (∀ x, G.degree x = 9 →
      let R := ((G.neighborFinset x)ᶜ).erase x
      (∑ y ∈ R, (8 - G.degree y)) + 2 * G.edgeFinset.card + 1 =
        129 + (∑ a ∈ G.neighborFinset x, G.degree a) +
          (univ.filter fun z => G.degree z = 9).card) →
    False

-- Cut identities adapted from earlier work by @AvPrince26.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/378348
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/375009
lemma sum_flip (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (X Y : Finset (Fin 25)) :
    (∑ x ∈ X, (G.neighborFinset x ∩ Y).card) = ∑ y ∈ Y, (G.neighborFinset y ∩ X).card := by
  simp_rw [inter_comm (G.neighborFinset _), ← filter_mem_eq_inter, card_filter,
    mem_neighborFinset]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun a _ => by simp [adj_comm]

lemma independent_neighbors (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3) (v) : ∀ x ∈ G.neighborFinset v, ∀ y ∈ G.neighborFinset v, ¬ G.Adj x y := by
  intro x hx y hy xy
  rw [mem_neighborFinset] at hx hy
  exact tf {v,x,y} (is3Clique_triple_iff.mpr ⟨hx,hy,xy⟩)

lemma all_outside (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (B : Finset (Fin 25)) (bi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) (x) (hx : x ∈ B) :
    G.neighborFinset x ⊆ Bᶜ := by
  intro y hy
  rw [mem_neighborFinset] at hy
  exact mem_compl.mpr fun h => bi x hx y h hy

lemma transfer_cut (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (A S : Finset (Fin 25)) (ind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (good : G.edgeFinset.card ≤ 25 + ∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) :
    ∃ T : Finset (Fin 25), Disjoint A T ∧ 2 * T.card ≤ 25 - A.card ∧
      G.edgeFinset.card + 2 * (∑ x ∈ T, (G.neighborFinset x ∩ A).card) +
        (∑ x ∈ T, (G.neighborFinset x ∩ T).card) ≤
      25 + (∑ x ∈ A, G.degree x) + (∑ x ∈ T, G.degree x) +
        (∑ a ∈ A, (2 * (G.neighborFinset a ∩ T).card - G.degree a)) := by
  obtain ⟨P, small, win⟩ : ∃ P : Finset (Fin 25), 2 * (P \ A).card ≤ 25 - A.card ∧
      G.edgeFinset.card ≤ 25 + ∑ x ∈ P, (G.neighborFinset x ∩ Pᶜ).card := by
    by_cases h : 2 * (S \ A).card ≤ 25 - A.card
    · exact ⟨S, h, good⟩
    refine ⟨Sᶜ, ?_, ?_⟩
    · have h₁ : Aᶜ ∩ S = S \ A := by ext x; simp [and_comm]
      have h₂ : Aᶜ \ S = Sᶜ \ A := by ext x; simp [and_comm]
      have hs := card_sdiff_add_card_inter Aᶜ S
      rw [h₁, h₂, Finset.card_compl, Fintype.card_fin] at hs
      omega
    · rw [compl_compl, sum_flip G Sᶜ S]
      exact good
  let T := P \ A
  have dis : Disjoint A T := disjoint_left.mpr fun _ h hT => (mem_sdiff.mp hT).2 h
  refine ⟨T, dis, small, ?_⟩
  apply (OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1.cut_score G A T dis).mp
  have parts (U V : Finset (Fin 25)) (f : Fin 25 → ℕ) :
      (∑ x ∈ U \ V, f x) + (∑ x ∈ U ∩ V, f x) = ∑ x ∈ U, f x := by
    rw [← sum_union (disjoint_sdiff_inter U V), sdiff_union_inter]
  have outside : (∑ x ∈ T, (G.neighborFinset x ∩ Pᶜ).card) =
      (∑ x ∈ T, (G.neighborFinset x \ (A ∪ T)).card) +
      (∑ a ∈ A \ P, (G.neighborFinset a ∩ T).card) := by
    rw [← sum_flip G T (A \ P), ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have h₁ : (G.neighborFinset x ∩ Pᶜ) \ A = G.neighborFinset x \ (A ∪ T) := by
      ext y
      simp only [T, mem_sdiff, mem_inter, mem_compl, mem_union]
      tauto
    have h₂ : (G.neighborFinset x ∩ Pᶜ) ∩ A = G.neighborFinset x ∩ (A \ P) := by
      ext y
      simp only [mem_sdiff, mem_inter, mem_compl]
      tauto
    rw [← h₁, ← h₂, card_sdiff_add_card_inter]
  let loss := fun a => min (G.neighborFinset a ∩ T).card (G.neighborFinset a \ T).card
  have left : (∑ a ∈ A \ P, (G.neighborFinset a ∩ T).card) +
      (∑ a ∈ A \ P, loss a) ≤ ∑ a ∈ A \ P, G.degree a := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    have h := card_sdiff_add_card_inter (G.neighborFinset a) T
    rw [card_neighborFinset_eq_degree] at h
    dsimp [loss]
    omega
  have right : (∑ a ∈ A ∩ P, (G.neighborFinset a ∩ Pᶜ).card) +
      (∑ a ∈ A ∩ P, loss a) ≤ ∑ a ∈ A ∩ P, G.degree a := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun a ha => ?_
    have eq : G.neighborFinset a ∩ Pᶜ = G.neighborFinset a \ T := by
      ext y
      by_cases hy : y ∈ G.neighborFinset a
      · have hn := fun hA : y ∈ A => ind a (mem_inter.mp ha).1 y hA (by simpa only [mem_neighborFinset] using hy)
        simp only [T, mem_inter, mem_compl, mem_sdiff]
        tauto
      · simp only [mem_inter, mem_sdiff]
        tauto
    rw [eq]
    have h := card_sdiff_add_card_inter (G.neighborFinset a) T
    rw [card_neighborFinset_eq_degree] at h
    dsimp [loss]
    omega
  rw [← parts P A (fun x => (G.neighborFinset x ∩ Pᶜ).card), inter_comm P A, outside] at win
  change G.edgeFinset.card + (∑ a ∈ A, loss a) ≤
    25 + (∑ a ∈ A, G.degree a) + (∑ x ∈ T, (G.neighborFinset x \ (A ∪ T)).card)
  rw [← parts A P loss, ← parts A P (fun x => G.degree x)]
  omega

/- Fix an independent side A. Removing U and adjoining T leaves an
   exact accounting of gains, including both ends of internal edges. -/
lemma move_bound (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (A : Finset (Fin 25)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (bad : ∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card)
    (U T : Finset (Fin 25)) (ua : U ⊆ A) (at' : Disjoint A T) :
    (∑ x ∈ A, G.degree x) + 26 +
      (∑ x ∈ T, (G.degree x + 2 * (G.neighborFinset x ∩ U).card)) ≤
    G.edgeFinset.card + (∑ a ∈ U, G.degree a) +
      (∑ x ∈ T, (2 * (G.neighborFinset x ∩ A).card +
        (G.neighborFinset x ∩ T).card)) := by
  let B := A \ U
  have bu : Disjoint B U := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h'
  have bt : Disjoint B T := at'.mono_left sdiff_subset
  have ba : B ⊆ A := sdiff_subset
  have h := bad (B ∪ T)
  rw [sum_union bt] at h
  have old : (∑ x ∈ B, (G.neighborFinset x ∩ (B ∪ T)ᶜ).card) +
      (∑ x ∈ T, (G.neighborFinset x ∩ B).card) = ∑ x ∈ B, G.degree x := by
    rw [sum_flip G T B, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have eq : G.neighborFinset x ∩ (B ∪ T)ᶜ = G.neighborFinset x \ T := by
      ext y
      have n : y ∈ G.neighborFinset x → y ∉ B := fun hy hB =>
        ai x (ba hx) y (ba hB) (by simpa only [mem_neighborFinset] using hy)
      simp only [mem_inter, mem_compl, mem_union, mem_sdiff]
      tauto
    rw [eq, card_sdiff_add_card_inter, card_neighborFinset_eq_degree]
  have split : (∑ x ∈ T, (G.neighborFinset x ∩ B).card) +
      (∑ x ∈ T, (G.neighborFinset x ∩ U).card) =
      ∑ x ∈ T, (G.neighborFinset x ∩ A).card := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← card_union_of_disjoint
      (show Disjoint (G.neighborFinset x ∩ B) (G.neighborFinset x ∩ U) from
        bu.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left, show B ∪ U = A from sdiff_union_of_subset ua]
  have new : (∑ x ∈ T, (G.neighborFinset x ∩ (B ∪ T)ᶜ).card) +
      ((∑ x ∈ T, (G.neighborFinset x ∩ B).card) +
       (∑ x ∈ T, (G.neighborFinset x ∩ T).card)) = ∑ x ∈ T, G.degree x := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have eq : G.neighborFinset x ∩ (B ∪ T)ᶜ = G.neighborFinset x \ (B ∪ T) := by
      ext; simp
    rw [← card_union_of_disjoint (bt.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left, eq, card_sdiff_add_card_inter, card_neighborFinset_eq_degree]
  have weight : (∑ x ∈ B, G.degree x) + (∑ x ∈ U, G.degree x) =
      ∑ x ∈ A, G.degree x := by
    rw [← sum_union bu,
      show B ∪ U = A from sdiff_union_of_subset ua]
  simp only [sum_add_distrib, ← mul_sum]
  omega

lemma pinned_best (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (X Y : Finset (Fin 25)) (dis : Disjoint X Y) :
    ∃ S : Finset (Fin 25), X ⊆ S ∧ Y ⊆ Sᶜ ∧ ∀ z ∈ (X ∪ Y)ᶜ,
      (if z ∈ S then (G.neighborFinset z ∩ S).card
       else (G.neighborFinset z ∩ Sᶜ).card) ≤ G.degree z / 2 := by
  let cut := fun U : Finset (Fin 25) => ∑ x ∈ U, (G.neighborFinset x ∩ Uᶜ).card
  have inv (U : Finset (Fin 25)) : cut Uᶜ = cut U := by
    dsimp only [cut]
    rw [compl_compl, sum_flip G Uᶜ U]
  have stable (U : Finset (Fin 25)) (z : Fin 25) (hz : z ∈ U)
      (opt : cut (U.erase z) ≤ cut U) :
      (G.neighborFinset z ∩ U).card ≤ G.degree z / 2 := by
    have co : (U.erase z)ᶜ = insert z Uᶜ := by
      ext w
      by_cases hw : w = z <;> simp [hw]
    have out : z ∉ Uᶜ := fun h => mem_compl.mp h hz
    have same : G.neighborFinset z ∩ U.erase z = G.neighborFinset z ∩ U := by
      ext w
      by_cases hw : w = z
      · subst w
        simp [G.notMem_neighborFinset_self z]
      · simp [hw]
    dsimp only [cut] at opt
    rw [sum_flip G (U.erase z) (U.erase z)ᶜ, co, sum_insert out, same,
      sum_flip G Uᶜ (U.erase z)] at opt
    have old := sum_erase_add U (fun x => (G.neighborFinset x ∩ Uᶜ).card) hz
    have split := card_sdiff_add_card_inter (G.neighborFinset z) U
    have eq : G.neighborFinset z \ U = G.neighborFinset z ∩ Uᶜ := by
      ext w
      simp
    rw [eq, card_neighborFinset_eq_degree] at split
    omega
  let A := univ.filter fun U : Finset (Fin 25) => X ⊆ U ∧ Y ⊆ Uᶜ
  have hx : X ∈ A := mem_filter.mpr ⟨mem_univ _, fun _ h => h,
    fun _ hy => mem_compl.mpr fun h => disjoint_left.mp dis h hy⟩
  obtain ⟨S, hS, best⟩ := exists_max_image A cut ⟨X, hx⟩
  obtain ⟨xs, ys⟩ := (mem_filter.mp hS).2
  refine ⟨S, xs, ys, ?_⟩
  intro z hz
  have nx : z ∉ X := fun h => mem_compl.mp hz (mem_union_left _ h)
  have ny : z ∉ Y := fun h => mem_compl.mp hz (mem_union_right _ h)
  by_cases h : z ∈ S
  · rw [if_pos h]
    apply stable S z h
    apply best
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · exact fun w hw => mem_erase.mpr ⟨fun e => nx (e ▸ hw), xs hw⟩
    · exact fun w hw => mem_compl.mpr fun hw' => mem_compl.mp (ys hw) (mem_erase.mp hw').2
  · rw [if_neg h]
    apply stable Sᶜ z (mem_compl.mpr h)
    rw [← inv (Sᶜ.erase z), inv S]
    apply best
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · exact fun w hw => mem_compl.mpr fun hw' => mem_compl.mp (mem_erase.mp hw').2 (xs hw)
    · rw [compl_compl]
      exact fun w hw => mem_erase.mpr ⟨fun e => ny (e ▸ hw), ys hw⟩

lemma pinned (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (bad : ∀ S : Finset (Fin 25), (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤
      G.edgeFinset.card)
    (X Y : Finset (Fin 25)) (dis : Disjoint X Y) :
    26 ≤ (∑ x ∈ X, (G.neighborFinset x ∩ X).card) / 2 +
      (∑ x ∈ Y, (G.neighborFinset x ∩ Y).card) / 2 +
      ∑ x ∈ (X ∪ Y)ᶜ, G.degree x / 2 := by
  have twice (U : Finset (Fin 25)) :
      ∃ k : ℕ, (∑ z ∈ U, (G.neighborFinset z ∩ U).card) = 2 * k := by
    induction U using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert z U hz ih =>
      obtain ⟨k, hk⟩ := ih
      have same : G.neighborFinset z ∩ insert z U = G.neighborFinset z ∩ U := by
        ext w
        by_cases hw : w = z
        · subst w
          simp [G.notMem_neighborFinset_self z]
        · simp
      refine ⟨(G.neighborFinset z ∩ U).card + k, ?_⟩
      rw [sum_insert hz, same, sum_flip G U (insert z U), sum_insert hz, hk]
      omega
  have side (T U : Finset (Fin 25)) (sub : U ⊆ T)
      (pay : ∀ z ∈ T \ U, (G.neighborFinset z ∩ T).card ≤ G.degree z / 2) :
      (∑ z ∈ T, G.degree z) ≤ (∑ z ∈ T, (G.neighborFinset z ∩ Tᶜ).card) +
        (∑ z ∈ U, (G.neighborFinset z ∩ U).card) + 2 * ∑ z ∈ T \ U, G.degree z / 2 := by
    have split : (∑ z ∈ T, G.degree z) =
        (∑ z ∈ T, (G.neighborFinset z ∩ T).card) +
        (∑ z ∈ T, (G.neighborFinset z ∩ Tᶜ).card) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun z _ => ?_
      rw [← Finset.sdiff_eq_inter_compl (G.neighborFinset z) T, card_inter_add_card_sdiff,
        card_neighborFinset_eq_degree]
    have outside : (∑ z ∈ T \ U, (G.neighborFinset z ∩ T).card) ≤
        ∑ z ∈ T \ U, G.degree z / 2 := sum_le_sum pay
    have inside : (∑ z ∈ T \ U, (G.neighborFinset z ∩ U).card) ≤
        ∑ z ∈ T \ U, G.degree z / 2 := by
      refine le_trans ?_ outside
      refine sum_le_sum fun z _ => card_le_card ?_
      exact fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1, sub (mem_inter.mp h).2⟩
    rw [← sum_sdiff sub (f := fun z => (G.neighborFinset z ∩ T).card),
      sum_flip G U T, ← sum_sdiff sub (f := fun z => (G.neighborFinset z ∩ U).card)] at split
    omega
  obtain ⟨S, xs, ys, opt⟩ := pinned_best G X Y dis
  have cover : (S \ X) ∪ (Sᶜ \ Y) ⊆ (X ∪ Y)ᶜ := by
    intro z hz
    refine mem_compl.mpr fun h => ?_
    rcases mem_union.mp hz with h₁ | h₂
    · obtain ⟨hzS, hzX⟩ := mem_sdiff.mp h₁
      exact (mem_union.mp h).elim hzX (fun hy => mem_compl.mp (ys hy) hzS)
    · obtain ⟨hzS, hzY⟩ := mem_sdiff.mp h₂
      exact (mem_union.mp h).elim (fun hx => mem_compl.mp hzS (xs hx)) hzY
  have left := side S X xs (by
    intro z hz
    have h := opt z (cover (mem_union.mpr (Or.inl hz)))
    rwa [if_pos (mem_sdiff.mp hz).1] at h)
  have right := side Sᶜ Y ys (by
    intro z hz
    have h := opt z (cover (mem_union.mpr (Or.inr hz)))
    rwa [if_neg (mem_compl.mp (mem_sdiff.mp hz).1)] at h)
  rw [compl_compl, sum_flip G Sᶜ S] at right
  have separate : Disjoint (S \ X) (Sᶜ \ Y) :=
    disjoint_left.mpr fun _ h k => mem_compl.mp (mem_sdiff.mp k).1 (mem_sdiff.mp h).1
  have bound : (∑ z ∈ S \ X, G.degree z / 2) + (∑ z ∈ Sᶜ \ Y, G.degree z / 2) ≤
      ∑ z ∈ (X ∪ Y)ᶜ, G.degree z / 2 := by
    rw [← sum_union separate]
    exact sum_le_sum_of_subset cover
  have whole := sum_add_sum_compl S (fun z => G.degree z)
  rw [sum_degrees_eq_twice_card_edges] at whole
  obtain ⟨a, ha⟩ := twice X
  obtain ⟨b, hb⟩ := twice Y
  have fail := bad S
  omega

lemma inside_zero (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (X : Finset (Fin 25)) (h : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) :
    (∑ x ∈ X, (G.neighborFinset x ∩ X).card) = 0 := by
  refine sum_eq_zero fun x hx => card_eq_zero.mpr ?_
  refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
  exact h x hx y (mem_inter.mp hy).2 ((G.mem_neighborFinset x y).mp (mem_inter.mp hy).1)

lemma independent_cap (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (bad : ∀ S : Finset (Fin 25), (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card)
    (X : Finset (Fin 25)) (h : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) :
    (∑ x ∈ X, G.degree x) + 26 ≤ G.edgeFinset.card := by
  have eq : (∑ x ∈ X, G.degree x) = ∑ x ∈ X, (G.neighborFinset x ∩ Xᶜ).card := by
    refine sum_congr rfl fun x hx => ?_
    rw [inter_eq_left.mpr (all_outside G X h x hx), card_neighborFinset_eq_degree]
  rw [eq]
  exact bad X

lemma two_sides (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (deg : ∀ x, G.degree x ≤ 11)
    (bad : ∀ S : Finset (Fin 25), (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card)
    (X Y : Finset (Fin 25)) (dis : Disjoint X Y)
    (hx : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) (hy : ∀ x ∈ Y, ∀ y ∈ Y, ¬ G.Adj x y) :
    X.card + Y.card ≤ 19 := by
  have h := pinned G bad X Y dis
  rw [inside_zero G X hx, inside_zero G Y hy] at h
  have high : (∑ x ∈ (X ∪ Y)ᶜ, G.degree x / 2) ≤ ∑ _x ∈ (X ∪ Y)ᶜ, 5 := by
    refine sum_le_sum fun x _ => ?_
    have := deg x
    omega
  rw [sum_const, smul_eq_mul, Finset.card_compl, Fintype.card_fin,
    card_union_of_disjoint dis] at high
  omega

lemma degree_pair (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (deg : ∀ x, G.degree x ≤ 11)
    (bad : ∀ S : Finset (Fin 25), (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card)
    (tf : G.CliqueFree 3) (x y) (xy : G.Adj x y) :
    G.degree x + G.degree y ≤ 19 := by
  have dis : Disjoint (G.neighborFinset x) (G.neighborFinset y) := by
    refine disjoint_left.mpr fun z hx hy => ?_
    exact independent_neighbors G tf x y ((G.mem_neighborFinset x y).mpr xy) z hx
      ((G.mem_neighborFinset y z).mp hy)
  simpa only [card_neighborFinset_eq_degree] using two_sides G deg bad _ _ dis
    (independent_neighbors G tf x) (independent_neighbors G tf y)

lemma cover_weight (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (sat : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (deg : ∀ x, G.degree x ≤ 11) (x) :
    24 ≤ (∑ a ∈ G.neighborFinset x, G.degree a) ∧ 3 ≤ G.degree x := by
  let A := G.neighborFinset x
  let R := (Aᶜ).erase x
  have xa : x ∈ Aᶜ := mem_compl.mpr (G.notMem_neighborFinset_self x)
  have size : R.card + A.card = 24 := by
    dsimp only [R]
    rw [card_erase_of_mem xa, Finset.card_compl, Fintype.card_fin]
    have h : A.card ≤ 11 := (G.card_neighborFinset_eq_degree x).trans_le (deg x)
    omega
  have cover : (∑ _y ∈ R, 1) ≤ ∑ y ∈ R, (G.neighborFinset y ∩ A).card := by
    refine sum_le_sum fun y hy => ?_
    have hn : ¬ G.Adj x y := fun e => mem_compl.mp (mem_erase.mp hy).2
      ((G.mem_neighborFinset x y).mpr e)
    obtain ⟨z, hxz, hyz⟩ := sat x y (mem_erase.mp hy).1.symm hn
    exact card_pos.mpr ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset y z).mpr hyz,
      (G.mem_neighborFinset x z).mpr hxz⟩⟩
  rw [sum_const, smul_eq_mul, mul_one, sum_flip] at cover
  have cap : (∑ a ∈ A, ((G.neighborFinset a ∩ R).card + 1)) ≤
      ∑ a ∈ A, G.degree a := by
    refine sum_le_sum fun a ha => ?_
    have h : x ∈ G.neighborFinset a :=
      (G.mem_neighborFinset a x).mpr ((G.mem_neighborFinset x a).mp ha).symm
    rw [← card_neighborFinset_eq_degree, ← card_erase_add_one h]
    exact Nat.add_le_add_right (card_le_card fun z hz => mem_erase.mpr
      ⟨(mem_erase.mp (mem_inter.mp hz).2).1,(mem_inter.mp hz).1⟩) 1
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at cap
  have high : (∑ a ∈ A, G.degree a) ≤ ∑ _a ∈ A, 11 := sum_le_sum fun a _ => deg a
  rw [sum_const, smul_eq_mul] at high
  have ax : A.card = G.degree x := G.card_neighborFinset_eq_degree x
  change 24 ≤ (∑ a ∈ A, G.degree a) ∧ _
  omega

lemma near_max (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (lo : 97 ≤ G.edgeFinset.card) (hi : G.edgeFinset.card ≤ 99)
    (bound : ∀ x, G.degree x ≤ 9) (dv : ∃ v, G.degree v = 9)
    (cap : ∀ B : Finset (Fin 25), (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) →
      (∑ x ∈ B, G.degree x) + 26 ≤ G.edgeFinset.card)
    (tf : G.CliqueFree 3) :
    ∃ u v, G.Adj u v ∧ G.degree u = 9 ∧ 8 ≤ G.degree v := by
  by_contra absent
  let H := univ.filter fun x => G.degree x = 9
  let M := univ.filter fun x => G.degree x = 8
  let L := (H ∪ M)ᶜ
  have hd : ∀ x ∈ H, G.degree x = 9 := fun _ h => (mem_filter.mp h).2
  have md : ∀ x ∈ M, G.degree x = 8 := fun _ h => (mem_filter.mp h).2
  have ld : ∀ x ∈ L, G.degree x ≤ 7 := by
    intro x hx
    have h₉ : G.degree x ≠ 9 := fun h =>
      mem_compl.mp hx (mem_union_left M (mem_filter.mpr ⟨mem_univ _, h⟩ : x ∈ H))
    have h₈ : G.degree x ≠ 8 := fun h =>
      mem_compl.mp hx (mem_union_right H (mem_filter.mpr ⟨mem_univ _, h⟩ : x ∈ M))
    have hb := bound x
    omega
  have sep : Disjoint H M := by
    refine disjoint_left.mpr fun x hh hm => ?_
    have a := hd x hh
    have b := md x hm
    omega
  have avoid : ∀ x ∈ H, ∀ y ∈ H ∪ M, ¬ G.Adj x y := by
    intro x hx y hy edge
    refine absent ⟨x, y, edge, hd x hx, ?_⟩
    rcases mem_union.mp hy with h | h
    · rw [hd y h]
      exact Nat.le_succ 8
    · exact (md y h).ge
  have outside : ∀ x ∈ H, G.neighborFinset x ⊆ L := by
    intro x hx y hy
    exact mem_compl.mpr fun h => avoid x hx y h ((G.mem_neighborFinset x y).mp hy)
  have many : 9 ≤ L.card := by
    obtain ⟨v, hv⟩ := dv
    have hvH : v ∈ H := mem_filter.mpr ⟨mem_univ _, hv⟩
    have h := card_le_card (outside v hvH)
    rwa [card_neighborFinset_eq_degree, hv] at h
  have weight (U : Finset (Fin 25)) (k : ℕ) (u : ∀ x ∈ U, G.degree x = k) :
      (∑ x ∈ U, G.degree x) = U.card * k := by
    calc
      _ = ∑ _x ∈ U, k := sum_congr rfl u
      _ = _ := by rw [sum_const, smul_eq_mul]
  have hweight := weight H 9 hd
  have mweight := weight M 8 md
  have lweight : (∑ x ∈ L, G.degree x) ≤ L.card * 7 := by
    calc
      _ ≤ ∑ _x ∈ L, 7 := sum_le_sum ld
      _ = _ := by rw [sum_const, smul_eq_mul]
  have order : L.card = 25 - (H.card + M.card) := by
    unfold L
    rw [Finset.card_compl, Fintype.card_fin, card_union_of_disjoint sep]
  have total : H.card * 9 + M.card * 8 + (∑ x ∈ L, G.degree x) =
      2 * G.edgeFinset.card := by
    have h := sum_add_sum_compl (H ∪ M) (fun x => G.degree x)
    rw [sum_degrees_eq_twice_card_edges, sum_union sep, hweight, mweight] at h
    exact h
  have hcap := cap H (fun x hx y hy => avoid x hx y (mem_union_left M hy))
  rw [hweight] at hcap
  have rangeH : 3 ≤ H.card ∧ H.card ≤ 8 := by omega
  -- H and the degree-eight neighbors of any x in M form an independent set.
  have need : ∀ x ∈ M, H.card ≤ (G.neighborFinset x ∩ L).card := by
    intro x hx
    let T := G.neighborFinset x ∩ M
    have tm : T ⊆ M := fun _ h => (mem_inter.mp h).2
    have ht : Disjoint H T := disjoint_left.mpr fun _ h t =>
      disjoint_left.mp sep h (tm t)
    have ind : ∀ y ∈ H ∪ T, ∀ z ∈ H ∪ T, ¬ G.Adj y z := by
      intro y hy z hz
      rcases mem_union.mp hy with yh | yt <;> rcases mem_union.mp hz with zh | zt
      · exact avoid y yh z (mem_union_left M zh)
      · exact avoid y yh z (mem_union_right H (tm zt))
      · exact fun edge => avoid z zh y (mem_union_right H (tm yt)) edge.symm
      · exact independent_neighbors G tf x y (mem_inter.mp yt).1 z (mem_inter.mp zt).1
    have small := cap (H ∪ T) ind
    have tw := weight T 8 (fun z hz => md z (tm hz))
    rw [sum_union ht, hweight, tw] at small
    have eq : G.neighborFinset x ∩ (H ∪ M) = T := by
      ext y
      refine ⟨fun h => ?_, fun h => mem_inter.mpr
        ⟨(mem_inter.mp h).1, mem_union_right H (tm h)⟩⟩
      obtain ⟨adj, hm⟩ := mem_inter.mp h
      rcases mem_union.mp hm with yh | ym
      · exact (avoid y yh x (mem_union_right H hx) ((G.mem_neighborFinset x y).mp adj).symm).elim
      · exact mem_inter.mpr ⟨adj, ym⟩
    have split : T.card + (G.neighborFinset x ∩ L).card = 8 := by
      have h := card_inter_add_card_sdiff (G.neighborFinset x) (H ∪ M)
      rw [eq, Finset.sdiff_eq_inter_compl, card_neighborFinset_eq_degree, md x hx] at h
      exact h
    omega
  have high : (∑ x ∈ H, (G.neighborFinset x ∩ L).card) = H.card * 9 := by
    rw [← hweight]
    refine sum_congr rfl fun x hx => ?_
    rw [inter_eq_left.mpr (outside x hx), card_neighborFinset_eq_degree]
  have middle : M.card * H.card ≤ ∑ x ∈ M, (G.neighborFinset x ∩ L).card := by
    calc
      _ = ∑ _x ∈ M, H.card := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := sum_le_sum need
  have edges : (∑ x ∈ H ∪ M, (G.neighborFinset x ∩ L).card) ≤
      ∑ y ∈ L, G.degree y := by
    rw [sum_flip G (H ∪ M) L]
    refine sum_le_sum fun y _ => ?_
    rw [← card_neighborFinset_eq_degree]
    exact card_le_card inter_subset_left
  rw [sum_union sep, high] at edges
  have types : H.card = 3 ∨ H.card = 4 ∨ H.card = 5 ∨ H.card = 6 ∨
      H.card = 7 ∨ H.card = 8 := by omega
  rcases types with h | h | h | h | h | h <;> rw [h] at middle <;> omega

/- The two cuts X ∪ S and Y ∪ S count every crossing of the
   residual cut twice, besides the degrees of X and Y. -/
lemma exterior_bound (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (bad : ∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card)
    (X Y : Finset (Fin 25)) (dis : Disjoint X Y)
    (xi : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y)
    (yi : ∀ x ∈ Y, ∀ y ∈ Y, ¬ G.Adj x y)
    (S : Finset (Fin 25)) (h : S ⊆ (X ∪ Y)ᶜ) :
    52 + 2 * (∑ x ∈ S, (G.neighborFinset x ∩ ((X ∪ Y)ᶜ \ S)).card) ≤
      ∑ x ∈ (X ∪ Y)ᶜ, G.degree x := by
  have xs : Disjoint X S := disjoint_left.mpr fun _ hx hs =>
    mem_compl.mp (h hs) (mem_union_left Y hx)
  have ys : Disjoint Y S := disjoint_left.mpr fun _ hy hs =>
    mem_compl.mp (h hs) (mem_union_right X hy)
  have a := move_bound G X xi bad ∅ S (empty_subset _) xs
  have b := move_bound G Y yi bad ∅ S (empty_subset _) ys
  simp only [inter_empty,card_empty,sum_empty,mul_zero,Nat.add_zero,
    sum_add_distrib,← mul_sum] at a b
  have total := sum_add_sum_compl (X ∪ Y) (fun x => G.degree x)
  rw [sum_union dis,sum_degrees_eq_twice_card_edges] at total
  have eq : (∑ x ∈ S, (G.neighborFinset x ∩ ((X ∪ Y)ᶜ \ S)).card) +
      (∑ x ∈ S, (G.neighborFinset x ∩ S).card) +
      ((∑ x ∈ S, (G.neighborFinset x ∩ X).card) +
       (∑ x ∈ S, (G.neighborFinset x ∩ Y).card)) = ∑ x ∈ S, G.degree x := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have split : G.neighborFinset x ∩ ((X ∪ Y)ᶜ \ S) =
        (G.neighborFinset x ∩ (X ∪ Y)ᶜ) \ S := by ext; simp [and_assoc]
    have same : G.neighborFinset x ∩ S = (G.neighborFinset x ∩ (X ∪ Y)ᶜ) ∩ S := by
      rw [inter_assoc, inter_eq_right.mpr h]
    rw [split,same,card_sdiff_add_card_inter,← card_union_of_disjoint
      (dis.mono inter_subset_right inter_subset_right),← inter_union_distrib_left,
      ← Finset.sdiff_eq_inter_compl,card_sdiff_add_card_inter,card_neighborFinset_eq_degree]
  omega

lemma opposite (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3) {x y} (e : G.Adj x y) :
    Disjoint (G.neighborFinset x) (G.neighborFinset y) := by
  refine disjoint_left.mpr fun z hx hy => ?_
  exact independent_neighbors G tf x y ((G.mem_neighborFinset x y).mpr e) z hx
    ((G.mem_neighborFinset y z).mp hy)

lemma avoid_tens (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3) (deg : ∀ x, G.degree x ≤ 10)
    (bad : ∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card)
    (x y) (e : G.Adj x y) (dx : G.degree x = 10) (dy : G.degree y = 9) :
    2 ≤ ((univ.filter fun z => G.degree z = 10) \ G.neighborFinset y).card := by
  let R := (G.neighborFinset x ∪ G.neighborFinset y)ᶜ
  have nr : R.card = 6 := by
    dsimp only [R]
    rw [Finset.card_compl, Fintype.card_fin,card_union_of_disjoint (opposite G tf e),
      card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,dx,dy]
  have low := pinned G bad _ _ (opposite G tf e)
  rw [inside_zero G _ (independent_neighbors G tf x),
    inside_zero G _ (independent_neighbors G tf y)] at low
  have high : (∑ z ∈ R, G.degree z / 2) ≤
      ∑ z ∈ R, (4 + if G.degree z = 10 then 1 else 0) := by
    refine sum_le_sum fun z _ => ?_
    have := deg z
    split <;> omega
  rw [sum_add_distrib, sum_const, smul_eq_mul, nr, ← card_filter] at high
  have sub : (R.filter fun z => G.degree z = 10) ⊆
      ((univ.filter fun z => G.degree z = 10) \ G.neighborFinset y) := by
    intro z hz
    obtain ⟨hr,hd⟩ := mem_filter.mp hz
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hd⟩,
      fun hy => mem_compl.mp hr (mem_union_right _ hy)⟩
  apply le_trans _ (card_le_card sub)
  change 26 ≤ 0 / 2 + 0 / 2 + ∑ z ∈ R, G.degree z / 2 at low
  omega

lemma high_count (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (cap : ∀ B : Finset (Fin 25), (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) →
      (∑ x ∈ B, G.degree x) + 26 ≤ G.edgeFinset.card)
    (d : ℕ) (sep : ∀ x y, G.Adj x y → G.degree x = d → G.degree y ≠ d) :
    d * (univ.filter fun z => G.degree z = d).card + 26 ≤ G.edgeFinset.card := by
  let H := univ.filter fun z => G.degree z = d
  have hd : ∀ x ∈ H, G.degree x = d := fun _ h => (mem_filter.mp h).2
  have h := cap H (fun x hx y hy adj => sep x y adj (hd x hx) (hd y hy))
  have eq : (∑ x ∈ H, G.degree x) = ∑ _x ∈ H, d := sum_congr rfl hd
  rw [eq, sum_const, smul_eq_mul, mul_comm] at h
  exact h

lemma deficit_nine (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (bound : ∀ x, G.degree x ≤ 9)
    (sep : ∀ x y, G.Adj x y → G.degree x = 9 → G.degree y ≤ 8)
    (x) (dx : G.degree x = 9) :
    let R := ((G.neighborFinset x)ᶜ).erase x
    (∑ y ∈ R, (8 - G.degree y)) + 2 * G.edgeFinset.card + 1 =
      129 + (∑ a ∈ G.neighborFinset x, G.degree a) +
        (univ.filter fun z => G.degree z = 9).card := by
  let A := G.neighborFinset x
  let R := (Aᶜ).erase x
  let H := univ.filter fun z => G.degree z = 9
  have hx : x ∈ Aᶜ := mem_compl.mpr (G.notMem_neighborFinset_self x)
  have size : R.card = 15 := by
    dsimp only [R,A]
    rw [card_erase_of_mem hx,Finset.card_compl,Fintype.card_fin,
      card_neighborFinset_eq_degree,dx]
  have equal : (R.filter fun z => G.degree z = 9) = H.erase x := by
    ext z
    constructor
    · intro hz
      obtain ⟨hr, hd⟩ := mem_filter.mp hz
      exact mem_erase.mpr ⟨(mem_erase.mp hr).1,mem_filter.mpr ⟨mem_univ _,hd⟩⟩
    · intro hz
      obtain ⟨ne, hh⟩ := mem_erase.mp hz
      have hd := (mem_filter.mp hh).2
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨ne,mem_compl.mpr fun ha => ?_⟩,hd⟩
      have := sep x z ((G.mem_neighborFinset x z).mp ha) dx
      omega
  have sum : (∑ y ∈ R, (8 - G.degree y + G.degree y)) =
      ∑ y ∈ R, (8 + if G.degree y = 9 then 1 else 0) := by
    refine sum_congr rfl fun y _ => ?_
    have := bound y
    split <;> omega
  rw [sum_add_distrib, sum_add_distrib,sum_const,smul_eq_mul, size,← card_filter,equal] at sum
  have count := card_erase_add_one (show x ∈ H from mem_filter.mpr ⟨mem_univ _,dx⟩)
  have total := sum_add_sum_compl A (fun x => G.degree x)
  rw [sum_degrees_eq_twice_card_edges, ← sum_erase_add _ _ hx, dx] at total
  change (∑ a ∈ A, G.degree a) + ((∑ y ∈ R, G.degree y) + 9) = _ at total
  change (∑ y ∈ R, (8 - G.degree y)) + 2 * G.edgeFinset.card + 1 =
    129 + (∑ a ∈ A, G.degree a) + H.card
  omega

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1.H1 := by
  intro eleven tens adjacent separate G _ A tf sat lo hi _edge independent _max _lower _upper
    _degrees big B bi maxB _size _sub rangeB _moves
  by_cases win : ∃ S : Finset (Fin 25),
      G.edgeFinset.card ≤ 25 + ∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card
  · obtain ⟨S,h⟩ := win
    exact transfer_cut G A S independent h
  exfalso
  have bad (S : Finset (Fin 25)) :
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card := by
    have l : 25 + (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) < G.edgeFinset.card :=
      Nat.lt_of_not_ge (fun h => win ⟨S,h⟩)
    omega
  have cap := independent_cap G bad
  have nb (v) : G.degree v ≤ B.card :=
    (G.card_neighborFinset_eq_degree v).symm.trans_le
      (maxB _ (independent_neighbors G tf v))
  have top (v) : G.degree v ≤ 11 := (nb v).trans (by omega)
  have low (v) := (cover_weight G sat top v).2
  have pair := degree_pair G top bad tf
  by_cases n11 : B.card = 11
  · exact eleven G tf sat lo hi (fun x => ⟨low x,top x⟩)
      (fun I h => ⟨(maxB I h).trans (le_of_eq n11),cap I h⟩)
      bad (pinned G bad) pair B bi n11
  have small : B.card ≤ 10 := by omega
  have allI (I : Finset (Fin 25)) (h : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :=
    And.intro ((maxB I h).trans small) (cap I h)
  have ten (v) := (nb v).trans small
  by_cases has : ∃ v, G.degree v = 10
  · have count := high_count G cap 10 (by
      intro x y e dx dy
      have := pair x y e
      omega)
    let H := univ.filter fun z => G.degree z = 10
    have pos : H.Nonempty := by
      obtain ⟨v,hv⟩ := has
      exact ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
    obtain ⟨v,hv,best⟩ := exists_max_image H
      (fun x => ∑ y ∈ G.neighborFinset x, G.degree y) pos
    exact tens G tf sat lo hi (fun x => ⟨low x,ten x⟩) allI bad (pinned G bad)
      pair (by omega) (avoid_tens G tf ten bad) v (mem_filter.mp hv).2
      (fun x hx => best x (mem_filter.mpr ⟨mem_univ _,hx⟩))
  have nine (v) : G.degree v ≤ 9 := by
    have := ten v
    have ne : G.degree v ≠ 10 := fun h => has ⟨v,h⟩
    omega
  by_cases edge : ∃ u v, G.Adj u v ∧ G.degree u = 9 ∧ G.degree v = 9
  · obtain ⟨u,v,e,du,dv⟩ := edge
    let R := (G.neighborFinset u ∪ G.neighborFinset v)ᶜ
    have nr : R.card = 7 := by
      dsimp only [R]
      rw [Finset.card_compl, Fintype.card_fin,card_union_of_disjoint (opposite G tf e),
        card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,du,dv]
    have bound := exterior_bound G bad _ _ (opposite G tf e)
      (independent_neighbors G tf u) (independent_neighbors G tf v)
    refine adjacent G tf sat lo hi (fun x => ⟨low x,nine x⟩) allI bad (pinned G bad)
      u v e du dv nr bound ?_
    have wt : (∑ x ∈ R, G.degree x) ≤ ∑ _x ∈ R, 9 := sum_le_sum fun x _ => nine x
    rw [sum_const,smul_eq_mul,nr] at wt
    intro S h
    have lim := bound S h
    dsimp only [R] at wt
    omega
  have sep (x y) (e : G.Adj x y) (dx : G.degree x = 9) : G.degree y ≤ 8 := by
    have ne : G.degree y ≠ 9 := fun h => edge ⟨x,y,e,dx,h⟩
    have := nine y
    omega
  have count := high_count G cap 9 fun x y e dx => Nat.ne_of_lt
    (Nat.lt_succ_of_le (sep x y e dx))
  obtain ⟨z,hz⟩ := big
  obtain ⟨u,v,e,du,lv⟩ := near_max G lo hi nine ⟨z,le_antisymm (nine z) hz⟩ cap tf
  exact separate G tf sat lo hi (fun x => ⟨low x,nine x⟩) allI bad (pinned G bad)
    sep count u v e du (le_antisymm (sep u v e du) lv) (deficit_nine G nine sep)

end OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1
