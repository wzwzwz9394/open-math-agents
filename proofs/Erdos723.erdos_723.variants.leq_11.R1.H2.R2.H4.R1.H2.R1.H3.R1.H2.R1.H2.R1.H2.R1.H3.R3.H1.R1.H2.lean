import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3_H1_R1

-- Step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R3.H1.R1.H2: hypothesis H2 of reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R3.H1.R1
-- Credit: @huurou
-- H2 := let P := Fin 19   let S := Finset (Finset P)   let W : Finset P := {9,10,11,12,13,14,15,16}   let Z : Finset P := {0,17,18}   let D (p : P) := (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],     [0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset   let A (p q : P) := Disjoint (D p) (D q)   let V (T : S) :=     (∀ t ∈ T, t.card = 3) ∧     (∀ p q : P, p ≠ q → (T.filter fun t => p ∈ t ∧ q ∈ t).card = if A p q then 1 else 0) ∧     Z ∈ T ∧ (T.filter (· ⊆ W)).card = 4 ∧ ((T.filter (· ⊆ W)).biUnion id).card = 6   let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)   let B (c : Finset R) := univ.filter fun b : Fin 37 => Sum.inr (Sum.inl b) ∈ c   let H (c : Finset R) := univ.filter fun a : Fin 6 => Sum.inl a ∈ c   let Q := P ⊕ Fin 23   let T (C : Q → Finset R) := univ.image fun b : Fin 37 => univ.filter fun p : P => b ∈ B (C (.inl p))   ∀ C : Q → Finset R,     (∀ p q, p ≠ q → (C p ∩ C q).card = 1) →     (∀ p, H (C (.inl p)) = D p) →     (∀ b : Fin 37, (univ.filter fun p : P => b ∈ B (C (.inl p))).card = 3) →     (∀ c : Fin 68, (univ.filter fun p : P => Sum.inr (Sum.inr c) ∈ C (.inl p)).card = 1) →     (∀ p : P, 0 ∈ B (C (.inl p)) ↔ p=0 ∨ p=17 ∨ p=18) →     let G := fun p => B (C (.inl p))     let F := univ \ (({1,3,5,7,17} : Finset P).biUnion G ∪ ({2,4,6,8,18} : Finset P).biUnion G)     F.card = 4 → (univ.filter fun p => ¬ Disjoint (G p) F).card = 6 → V (T C)

open Finset

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3_H1_R1.H2 := by
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3_H1_R1.H2
  dsimp only
  intro C hpair hD hthree hone hcenter hF hcovered
  let W : Finset (Fin 19) := {9, 10, 11, 12, 13, 14, 15, 16}
  let Z : Finset (Fin 19) := {0, 17, 18}
  let D (p : Fin 19) :=
    (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],
      [0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset
  let E₁ : Finset (Fin 19) := {1, 3, 5, 7, 17}
  let E₂ : Finset (Fin 19) := {2, 4, 6, 8, 18}
  let G (p : Fin 19) := univ.filter fun b : Fin 37 => Sum.inr (Sum.inl b) ∈ C (.inl p)
  let F := univ \ (E₁.biUnion G ∪ E₂.biUnion G)
  let U (b : Fin 37) := univ.filter fun p : Fin 19 => b ∈ G p
  let T := univ.image U
  change F.card = 4 at hF
  change (univ.filter fun p => ¬ Disjoint (G p) F).card = 6 at hcovered
  change (∀ t ∈ T, t.card = 3) ∧
    (∀ p q : Fin 19, p ≠ q →
      (T.filter fun t => p ∈ t ∧ q ∈ t).card = if Disjoint (D p) (D q) then 1 else 0) ∧
    Z ∈ T ∧ (T.filter (· ⊆ W)).card = 4 ∧ ((T.filter (· ⊆ W)).biUnion id).card = 6
  have mem_U (p : Fin 19) (b : Fin 37) :
      p ∈ U b ↔ Sum.inr (Sum.inl b) ∈ C (.inl p) := by
    simp [U, G]
  have mem_D (p : Fin 19) (a : Fin 6) :
      a ∈ D p ↔ Sum.inl a ∈ C (.inl p) := by
    have h := hD p
    change (univ.filter fun a : Fin 6 => Sum.inl a ∈ C (.inl p)) = D p at h
    rw [← h]
    simp
  have hthree' (b : Fin 37) : (U b).card = 3 := hthree b
  have pair_card {p q : Fin 19} (hpq : p ≠ q) :
      (C (.inl p) ∩ C (.inl q)).card = 1 :=
    hpair _ _ (fun h => hpq (Sum.inl.inj h))
  have pair_unique {p q : Fin 19} (hpq : p ≠ q) {x y}
      (hx : x ∈ C (.inl p) ∩ C (.inl q)) (hy : y ∈ C (.inl p) ∩ C (.inl q)) : x = y :=
    card_le_one_iff.mp (pair_card hpq).le hx hy
  have common_middle {p q : Fin 19} (hpq : p ≠ q) {b : Fin 37}
      (hp : p ∈ U b) (hq : q ∈ U b) : Disjoint (D p) (D q) := by
    apply disjoint_left.mpr
    intro a ha hq'
    have h := pair_unique hpq (mem_inter.mpr ⟨(mem_D p a).mp ha, (mem_D q a).mp hq'⟩)
      (mem_inter.mpr ⟨(mem_U p b).mp hp, (mem_U q b).mp hq⟩)
    cases h
  have middle_unique {p q : Fin 19} (hpq : p ≠ q) {b c : Fin 37}
      (hp : p ∈ U b) (hq : q ∈ U b) (hp' : p ∈ U c) (hq' : q ∈ U c) : b = c :=
    Sum.inl.inj (Sum.inr.inj
      (pair_unique hpq (mem_inter.mpr ⟨(mem_U p b).mp hp, (mem_U q b).mp hq⟩)
        (mem_inter.mpr ⟨(mem_U p c).mp hp', (mem_U q c).mp hq'⟩)))
  have middle_exists {p q : Fin 19} (hpq : p ≠ q) (hdisj : Disjoint (D p) (D q)) :
      ∃ b, p ∈ U b ∧ q ∈ U b := by
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [pair_card hpq]; decide :
      0 < (C (.inl p) ∩ C (.inl q)).card)
    obtain ⟨hxp, hxq⟩ := mem_inter.mp hx
    rcases x with a | (b | c)
    · exact False.elim (disjoint_left.mp hdisj ((mem_D p a).mpr hxp) ((mem_D q a).mpr hxq))
    · exact ⟨b, (mem_U p b).mpr hxp, (mem_U q b).mpr hxq⟩
    · let I := univ.filter fun r : Fin 19 => Sum.inr (Sum.inr c) ∈ C (.inl r)
      have hI : I.card = 1 := hone c
      have hp : p ∈ I := by simp [I, hxp]
      have hq : q ∈ I := by simp [I, hxq]
      exact False.elim (hpq (card_le_one_iff.mp hI.le hp hq))
  have U_inj : Function.Injective U := by
    intro b c hbc
    obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp (by rw [hthree']; decide : 1 < (U b).card)
    exact middle_unique hpq hp hq (hbc ▸ hp) (hbc ▸ hq)
  have extract_W : (T.filter (· ⊆ W)) = F.image U := by
    have classify : ∀ p : Fin 19, p ∈ W ↔ p ≠ 0 ∧ p ∉ E₁ ∧ p ∉ E₂ := by decide
    have neighbors : ∀ p : Fin 19, p ≠ 0 → Disjoint (D 0) (D p) → p = 17 ∨ p = 18 := by
      decide
    have in_F (b : Fin 37) : b ∈ F ↔ ∀ p ∈ U b, p ∉ E₁ ∧ p ∉ E₂ := by
      simp only [F, mem_sdiff, mem_univ, true_and, mem_union, mem_biUnion, not_or]
      constructor
      · rintro ⟨h₁, h₂⟩ p hp
        exact ⟨fun he => h₁ ⟨p, he, (mem_filter.mp hp).2⟩,
          fun he => h₂ ⟨p, he, (mem_filter.mp hp).2⟩⟩
      · intro h
        exact ⟨fun ⟨p, he, hb⟩ => (h p (mem_filter.mpr ⟨mem_univ _, hb⟩)).1 he,
          fun ⟨p, he, hb⟩ => (h p (mem_filter.mpr ⟨mem_univ _, hb⟩)).2 he⟩
    have subset_W (b : Fin 37) : U b ⊆ W ↔ b ∈ F := by
      constructor
      · exact fun h => (in_F b).mpr fun p hp => ((classify p).mp (h hp)).2
      · intro hb
        have hout := (in_F b).mp hb
        have h0 : (0 : Fin 19) ∉ U b := by
          intro h0
          have hsmall : U b ⊆ ({0} : Finset (Fin 19)) := by
            intro p hp
            rw [mem_singleton]
            by_contra hp0
            rcases neighbors p hp0 (common_middle (fun h => hp0 h.symm) h0 hp) with rfl | rfl
            · exact (hout _ hp).1 (by decide)
            · exact (hout _ hp).2 (by decide)
          have hle := card_le_card hsmall
          rw [hthree', card_singleton] at hle
          omega
        intro p hp
        exact (classify p).mpr ⟨fun hp0 => h0 (hp0 ▸ hp), hout _ hp⟩
    ext t
    constructor
    · intro ht
      obtain ⟨b, _, rfl⟩ := mem_image.mp (mem_filter.mp ht).1
      exact mem_image.mpr ⟨b, (subset_W b).mp (mem_filter.mp ht).2, rfl⟩
    · rintro ht
      obtain ⟨b, hb, rfl⟩ := mem_image.mp ht
      exact mem_filter.mpr ⟨mem_image.mpr ⟨b, mem_univ _, rfl⟩, (subset_W b).mpr hb⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨b, _, rfl⟩ := mem_image.mp ht
    exact hthree' b
  · intro p q hpq
    by_cases hd : Disjoint (D p) (D q)
    · rw [if_pos hd, card_eq_one_iff_existsUnique]
      obtain ⟨b, hp, hq⟩ := middle_exists hpq hd
      refine ⟨U b, mem_filter.mpr ⟨mem_image.mpr ⟨b, mem_univ _, rfl⟩, hp, hq⟩, ?_⟩
      intro t ht
      obtain ⟨c, _, rfl⟩ := mem_image.mp (mem_filter.mp ht).1
      exact congrArg U (middle_unique hpq (mem_filter.mp ht).2.1 (mem_filter.mp ht).2.2 hp hq)
    · rw [if_neg hd, card_eq_zero, eq_empty_iff_forall_notMem]
      intro t ht
      obtain ⟨b, _, rfl⟩ := mem_image.mp (mem_filter.mp ht).1
      exact hd (common_middle hpq (mem_filter.mp ht).2.1 (mem_filter.mp ht).2.2)
  · have hz : U 0 = Z := by
      ext p
      simpa [U, G, Z] using hcenter p
    exact mem_image.mpr ⟨0, mem_univ _, hz⟩
  · rw [extract_W, card_image_of_injective F U_inj]
    exact hF
  · have heq : ((F.image U).biUnion id) = univ.filter fun p => ¬ Disjoint (G p) F := by
      ext p
      simp only [mem_biUnion, mem_image, id_eq, mem_filter, mem_univ, true_and,
        Finset.not_disjoint_iff]
      constructor
      · rintro ⟨t, ⟨b, hb, rfl⟩, hp⟩
        exact ⟨b, (mem_filter.mp hp).2, hb⟩
      · rintro ⟨b, hp, hb⟩
        exact ⟨U b, ⟨b, hb, rfl⟩, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
    rw [extract_W, heq]
    exact hcovered

