import OMAStatements.S_mo_449164

open OMA.S_mo_449164 Finset
open scoped Classical

private theorem ie {α : Type*} [Fintype α] (F : Finset (Finset α)) :
    ((univ.filter fun S => ∀ A ∈ F, ¬ A ⊆ S).card : ℤ) = countSum F := by
  unfold countSum
  rw [sum_congr rfl fun T _ => show (-1 : ℤ) ^ T.card * 2 ^ (Fintype.card α - (T.biUnion id).card) =
      ∑ S : Finset α, if T.biUnion id ⊆ S then (-1 : ℤ) ^ T.card else 0 by
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm,
      show univ.filter (T.biUnion id ⊆ ·) = Icc (T.biUnion id) univ by ext; simp,
      card_Icc_finset (subset_univ _), card_univ]
    norm_cast, sum_comm, card_filter]
  push_cast
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_filter, show F.powerset.filter (fun T => T.biUnion id ⊆ S) =
      (F.filter (· ⊆ S)).powerset by
    ext T; simp only [mem_filter, mem_powerset, biUnion_subset, id]
    exact ⟨fun ⟨hT, hS⟩ x hx => mem_filter.2 ⟨hT hx, hS x hx⟩,
      fun h => ⟨fun x hx => (mem_filter.1 (h hx)).1, fun x hx => (mem_filter.1 (h hx)).2⟩⟩,
    sum_powerset_neg_one_pow_card]
  by_cases h : ∀ A ∈ F, ¬ A ⊆ S
  · rw [if_pos h, if_pos (filter_eq_empty_iff.2 h)]
  · rw [if_neg h, if_neg fun h' => h (filter_eq_empty_iff.1 h')]

private theorem obs_map {U V : Type*} {p : U → U → Prop} {h h' : V → V → Prop}
    (σ : V ≃ V) (hσ : ∀ v w, h v w → h' (σ v) (σ w)) : minorModel p h → minorModel p h' := by
  rintro ⟨b, hne, hdis, hcon, hadj⟩
  exact ⟨fun i => σ '' b i, fun i => (hne i).image _,
    fun i j hij => (Set.disjoint_image_iff σ.injective).2 (hdis i j hij),
    by rintro i _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
       exact (hcon i x hx y hy).lift σ fun _ _ t =>
         ⟨Set.mem_image_of_mem _ t.1, Set.mem_image_of_mem _ t.2.1, hσ _ _ t.2.2⟩,
    fun i j hij => let ⟨x, hx, y, hy, t⟩ := hadj i j hij
      ⟨σ x, Set.mem_image_of_mem _ hx, σ y, Set.mem_image_of_mem _ hy, hσ _ _ t⟩⟩

private theorem obs_of {m n : ℕ} {A B : Finset (Edge m n)} (σ : Vertex m n ≃ Vertex m n)
    (k : ∀ v w, adj A v w → adj B (σ v) (σ w)) : obstructed A → obstructed B :=
  Or.imp (obs_map σ k) (obs_map σ k)

private theorem obs_mono {m n : ℕ} {A B : Finset (Edge m n)} (h : A ⊆ B) :
    obstructed A → obstructed B :=
  obs_of (Equiv.refl _) fun v w t => by
    cases v <;> cases w <;> simp only [adj, Equiv.refl_apply] at t ⊢ <;> exact h t

private theorem obs_ren {m n : ℕ} (g : Relabel m n) {A : Finset (Edge m n)} :
    obstructed A → obstructed (A.map (rename m n g).toEmbedding) :=
  obs_of (Equiv.sumCongr g.1 g.2) fun v w t => by
    cases v <;> cases w <;>
      simp only [adj, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr] at t ⊢ <;>
      exact mem_map_of_mem _ t

private theorem map_one_ren {m n : ℕ} (B : Finset (Edge m n)) :
    B.map (rename m n 1).toEmbedding = B := by
  ext; simp only [mem_map_equiv, map_one]; exact Iff.rfl

private theorem map_mul_ren {m n : ℕ} (g h : Relabel m n) (B : Finset (Edge m n)) :
    (B.map (rename m n g).toEmbedding).map (rename m n h).toEmbedding =
      B.map (rename m n (h * g)).toEmbedding := by rw [map_map]; congr 1

private theorem part1 (m n : ℕ) (B : Finset (Edge m n)) : admissible B ↔ ¬ obstructed B := by
  constructor
  · intro ha hob
    have ⟨A, hAB, hmin⟩ : ∃ A ⊆ B, minimalObstruction A := by
      clear ha
      induction B using strongInduction with
      | H B ih =>
        by_cases h : ∀ C ⊂ B, ¬ obstructed C
        · exact ⟨B, subset_rfl, hob, h⟩
        · push Not at h
          obtain ⟨C, hC, hCo⟩ := h
          obtain ⟨A, hA, hmin⟩ := ih C hC hCo
          exact ⟨A, hA.trans hC.subset, hmin⟩
    exact ha A (by simp only [forbidden, mem_filter, mem_univ, true_and]
                   exact ⟨1, A, hmin, (map_one_ren A).symm⟩) hAB
  · intro hn A hA hAB
    simp only [forbidden, mem_filter, mem_univ, true_and] at hA
    obtain ⟨g, A', hm, rfl⟩ := hA
    exact hn (obs_mono hAB (obs_ren g hm.1))

private noncomputable instance act (m n : ℕ) :
    MulAction (Relabel m n) {B : Finset (Edge m n) // admissible B} where
  smul g B := ⟨B.1.map (rename m n g).toEmbedding, (part1 m n _).2 fun hob =>
    (part1 m n B.1).1 B.2 (by
      have h := obs_ren g⁻¹ hob
      rwa [map_mul_ren, inv_mul_cancel, map_one_ren] at h)⟩
  one_smul B := Subtype.ext (map_one_ren B.1)
  mul_smul g h B := Subtype.ext (map_mul_ren h g B.1).symm

theorem OMA.solution : type_of% @OMA.S_mo_449164.main := by
  intro m n
  have P1 := part1 m n
  refine ⟨P1, by
      rw [← ie (forbidden m n)]; congr 2; ext B; simp only [mem_filter, mem_univ, true_and]; exact (P1 B).symm,
    MulAction.orbitRel (Relabel m n) {B : Finset (Edge m n) // admissible B}, ?_, ?_⟩
  · intro B C
    change B ∈ MulAction.orbit _ C ↔ _
    rw [MulAction.mem_orbit_iff]
    exact ⟨fun ⟨g, hg⟩ => ⟨g, congrArg Subtype.val hg⟩, fun ⟨g, hg⟩ => ⟨g, Subtype.ext hg⟩⟩
  · have hG : Fintype.card (Relabel m n) = m.factorial * n.factorial := by
      simp [Fintype.card_prod, Fintype.card_perm]
    rw [Nat.card_eq_fintype_card, ← hG, ← Nat.cast_mul,
      ← MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Relabel m n)
          {B : Finset (Edge m n) // admissible B}, Nat.cast_sum]
    refine sum_congr rfl fun g _ => ?_
    let q : Edge m n → EdgeOrbit g := Quotient.mk _
    have hq_symm : ∀ e, q ((rename m n g).symm e) = q e := fun e =>
      Quotient.sound ⟨1, by simp⟩
    have hiff : ∀ B : Finset (Edge m n), B.map (rename m n g).toEmbedding = B →
        ∀ e, e ∈ B ↔ q e ∈ B.image q := by
      intro B hB e
      refine ⟨mem_image_of_mem q, fun h => ?_⟩
      obtain ⟨e', he', heq⟩ := mem_image.1 h
      obtain ⟨k, rfl⟩ := Quotient.exact heq
      have step : ∀ z, z ∈ B ↔ rename m n g z ∈ B := fun z => by
        conv_rhs => rw [← hB]
        rw [mem_map_equiv, Equiv.symm_apply_apply]
      refine Int.induction_on k (by simpa using he')
        (fun i ih => by rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ← step]; exact ih)
        (fun i ih => by
          rw [step, ← Equiv.Perm.mul_apply, ← zpow_one_add,
            show (1 : ℤ) + (-(i : ℤ) - 1) = -(i : ℤ) by ring]
          exact ih)
    let inv (O : Finset (EdgeOrbit g)) : Finset (Edge m n) := univ.filter fun e => q e ∈ O
    let e : MulAction.fixedBy {B : Finset (Edge m n) // admissible B} g ≃
        {O : Finset (EdgeOrbit g) // ∀ P ∈ projected g, ¬ P ⊆ O} :=
      { toFun := fun B => ⟨B.1.1.image q, fun P hP hPO => by
          obtain ⟨A, hA, rfl⟩ := mem_image.1 hP
          exact B.1.2 A hA fun x hx =>
            (hiff _ (congrArg Subtype.val (MulAction.mem_fixedBy.1 B.2)) x).2
              (hPO (mem_image_of_mem q hx))⟩
        invFun := fun O => ⟨⟨inv O.1, fun A hA hAB =>
          O.2 (A.image q) (mem_image_of_mem _ hA) fun x hx => by
            obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
            exact (mem_filter.1 (hAB hy)).2⟩, by
          rw [MulAction.mem_fixedBy]; apply Subtype.ext; ext x
          change x ∈ (inv O.1).map (rename m n g).toEmbedding ↔ x ∈ inv O.1
          simp only [inv, mem_map_equiv, mem_filter, mem_univ, true_and, hq_symm]⟩
        left_inv := fun B => Subtype.ext <| Subtype.ext <| by
          ext x; simp only [inv, mem_filter, mem_univ, true_and]
          exact (hiff _ (congrArg Subtype.val (MulAction.mem_fixedBy.1 B.2)) x).symm
        right_inv := fun O => Subtype.ext <| by
          ext x; simp only [inv, mem_image, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => let ⟨y, hy⟩ := Quotient.exists_rep x
            ⟨y, by change Quotient.mk _ y ∈ O.1; rwa [hy], hy⟩⟩ }
    rw [← ie (projected g), ← Fintype.card_subtype]
    exact congrArg Nat.cast (Fintype.card_congr e)
