import OMAReductions.R_ReconstructionConjecture_edge_reconstruction_conjecture_R2

/-!
# Proof of ReconstructionConjecture.edge_reconstruction_conjecture.R2.H1

Self-contained proof of Lovász's (1972) dense-half edge reconstruction theorem via Kelly's
edge-deletion counting lemma and alternating inclusion–exclusion over subsets of `G.edgeFinset`:

1. For any `S : Finset (Sym2 V)` and `Y : SimpleGraph V`, let `embCount S Y` be the number of
   permutations `π : Equiv.Perm V` sending every edge in `S` into `Y.edgeFinset`.
2. `embCount S Y` is invariant under graph isomorphism `Y₁ ≃g Y₂`.
3. Double counting pairs `(π, e)` yields Kelly's edge-deletion formula
   `(Y.edgeFinset.card - S.card) * embCount S Y = ∑ e ∈ Y.edgeFinset, embCount S (Y - e)`.
   Under `EdgeHypomorphic G H`, this gives `embCount S G = embCount S H` for every proper
   subset `S ⊂ G.edgeFinset`.
4. Alternating inclusion–exclusion over `S ⊆ G.edgeFinset` gives
   `(embCount G.edgeFinset Yᶜ : ℤ) = ∑ S ∈ G.edgeFinset.powerset, (-1) ^ S.card * embCount S Y`.
5. Since `2 * m > n.choose 2`, both `Gᶜ` and `Hᶜ` have fewer than `m` edges, so
   `embCount G.edgeFinset Gᶜ = 0 = embCount G.edgeFinset Hᶜ`. Subtracting the two identities
   cancels all proper subsets `S ⊂ G.edgeFinset` and leaves `embCount G.edgeFinset G =
   embCount G.edgeFinset H`. Since `1 : Equiv.Perm V` witnesses `0 < embCount G.edgeFinset G`,
   some permutation maps `G.edgeFinset` onto `H.edgeFinset`, yielding `G ≃g H`.
-/

namespace OMA.P_ReconstructionConjecture_edge_reconstruction_conjecture_R2_H1

open scoped Classical

private lemma sum_powerset_neg_one {α : Type*} [DecidableEq α] (B : Finset α) :
    ∑ S ∈ B.powerset, (-1 : ℤ) ^ S.card = if B = ∅ then 1 else 0 := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert a s ha _ =>
    have hne : insert a s ≠ ∅ := Finset.insert_ne_empty a s
    rw [if_neg hne, Finset.powerset_insert]
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      rw [Finset.mem_powerset] at hT1
      obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT2
      exact ha (hT1 (Finset.mem_insert_self a U))
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := by
      intro U hU V hV heq
      have haU : a ∉ U := fun h => ha ((Finset.mem_powerset.mp hU) h)
      have haV : a ∉ V := fun h => ha ((Finset.mem_powerset.mp hV) h)
      ext x
      by_cases hx : x = a
      · subst hx; simp [haU, haV]
      · have hmem : x ∈ insert a U ↔ x ∈ insert a V := by rw [heq]
        simpa [Finset.mem_insert, hx] using hmem
    rw [Finset.sum_union hdisj, Finset.sum_image (fun U hU V hV h => hinj hU hV h)]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro U hU
    have haU : a ∉ U := fun h => ha ((Finset.mem_powerset.mp hU) h)
    rw [Finset.card_insert_of_notMem haU, pow_succ]
    ring

private lemma card_edgeFinset_add_compl {V : Type} [Fintype V] (Y : SimpleGraph V) :
    Y.edgeFinset.card + Yᶜ.edgeFinset.card = (Fintype.card V).choose 2 := by
  have hdisj : Disjoint Y.edgeFinset Yᶜ.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he1 he2
      exact he2.2 he1
  have hunion : Y.edgeFinset ∪ Yᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.compl_adj, SimpleGraph.top_adj]
      exact ⟨fun h => h.elim Y.ne_of_adj And.left,
        fun h => by by_cases hadj : Y.Adj u v; exact Or.inl hadj; exact Or.inr ⟨h, hadj⟩⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]

private noncomputable def embCount {V : Type} [Fintype V] (S : Finset (Sym2 V))
    (Y : SimpleGraph V) : ℕ :=
  (Finset.univ.filter fun π : Equiv.Perm V => ∀ e ∈ S, Sym2.map π e ∈ Y.edgeFinset).card

private lemma map_iso_mem_edgeFinset {V : Type} [Fintype V] {Y₁ Y₂ : SimpleGraph V}
    (φ : Y₁ ≃g Y₂) (e : Sym2 V) :
    Sym2.map φ.toEquiv e ∈ Y₂.edgeFinset ↔ e ∈ Y₁.edgeFinset := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Sym2.map_pair_eq, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact φ.map_rel_iff

private lemma embCount_iso {V : Type} [Fintype V] (S : Finset (Sym2 V))
    {Y₁ Y₂ : SimpleGraph V} (φ : Y₁ ≃g Y₂) :
    embCount S Y₁ = embCount S Y₂ := by
  unfold embCount
  refine Finset.card_bij (fun π _ => φ.toEquiv * π) ?_ ?_ ?_
  · intro π hπ
    rw [Finset.mem_filter] at hπ ⊢
    refine ⟨Finset.mem_univ _, fun e he => ?_⟩
    have hmap : Sym2.map (φ.toEquiv * π) e = Sym2.map φ.toEquiv (Sym2.map π e) := by
      rw [Sym2.map_map]
      rfl
    rw [hmap, map_iso_mem_edgeFinset φ]
    exact hπ.2 e he
  · intro π₁ _ π₂ _ h
    exact mul_left_cancel h
  · intro ρ hρ
    rw [Finset.mem_filter] at hρ
    refine ⟨φ.toEquiv⁻¹ * ρ, ?_, by simp⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun e he => ?_⟩
    rw [← map_iso_mem_edgeFinset φ]
    have hmap : Sym2.map φ.toEquiv (Sym2.map (φ.toEquiv⁻¹ * ρ) e) = Sym2.map ρ e := by
      rw [Sym2.map_map]
      have hcomp : (φ.toEquiv : V → V) ∘ (φ.toEquiv⁻¹ * ρ : Equiv.Perm V) = ρ := by
        funext x
        exact φ.toEquiv.apply_symm_apply (ρ x)
      rw [hcomp]
    rw [hmap]
    exact hρ.2 e he

private lemma kelly_edge {V : Type} [Fintype V] (S : Finset (Sym2 V)) (Y : SimpleGraph V) :
    embCount S Y * (Y.edgeFinset.card - S.card) =
      ∑ e ∈ Y.edgeFinset, embCount S (Y.deleteEdges {e}) := by
  let P : Finset (Equiv.Perm V) :=
    Finset.univ.filter fun π : Equiv.Perm V => ∀ a ∈ S, Sym2.map π a ∈ Y.edgeFinset
  have hL :
      ∑ π : Equiv.Perm V, ∑ e ∈ Y.edgeFinset,
        (if (∀ a ∈ S, Sym2.map π a ∈ Y.edgeFinset ∧ Sym2.map π a ≠ e) then 1 else 0) =
      embCount S Y * (Y.edgeFinset.card - S.card) := by
    have hinner : ∀ π : Equiv.Perm V,
        (∑ e ∈ Y.edgeFinset,
          if (∀ a ∈ S, Sym2.map π a ∈ Y.edgeFinset ∧ Sym2.map π a ≠ e) then 1 else 0) =
        if π ∈ P then Y.edgeFinset.card - S.card else 0 := by
      intro π
      by_cases hπ : π ∈ P
      · rw [if_pos hπ]
        have hπ' : ∀ a ∈ S, Sym2.map π a ∈ Y.edgeFinset := (Finset.mem_filter.mp hπ).2
        have hsub : S.image (Sym2.map π) ⊆ Y.edgeFinset := by
          intro x hx
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
          exact hπ' a ha
        have hfilt :
            (Y.edgeFinset.filter fun e =>
              ∀ a ∈ S, Sym2.map π a ∈ Y.edgeFinset ∧ Sym2.map π a ≠ e) =
            Y.edgeFinset \ S.image (Sym2.map π) := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image]
          constructor
          · rintro ⟨he, h⟩
            refine ⟨he, ?_⟩
            rintro ⟨a, ha, rfl⟩
            exact (h a ha).2 rfl
          · rintro ⟨he, hne⟩
            refine ⟨he, fun a ha => ⟨hπ' a ha, fun heq => hne ⟨a, ha, heq⟩⟩⟩
        rw [← Finset.card_filter, hfilt, Finset.card_sdiff_of_subset hsub,
          Finset.card_image_of_injective S (Sym2.map.injective π.injective)]
      · rw [if_neg hπ]
        apply Finset.sum_eq_zero
        intro e _
        have hnot : ¬ (∀ a ∈ S, Sym2.map π a ∈ Y.edgeFinset ∧ Sym2.map π a ≠ e) := fun h =>
          hπ (Finset.mem_filter.mpr ⟨Finset.mem_univ π, fun a ha => (h a ha).1⟩)
        exact if_neg hnot
    simp_rw [hinner]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    congr 1
    unfold embCount
    congr 1
    ext π
    simp [P]
  have hR :
      ∑ e ∈ Y.edgeFinset, ∑ π : Equiv.Perm V,
        (if (∀ a ∈ S, Sym2.map π a ∈ Y.edgeFinset ∧ Sym2.map π a ≠ e) then 1 else 0) =
      ∑ e ∈ Y.edgeFinset, embCount S (Y.deleteEdges {e}) := by
    apply Finset.sum_congr rfl
    intro e _
    unfold embCount
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro π _
    have hiff :
        (∀ a ∈ S, Sym2.map π a ∈ Y.edgeFinset ∧ Sym2.map π a ≠ e) ↔
        (∀ a ∈ S, Sym2.map π a ∈ (Y.deleteEdges {e}).edgeFinset) := by
      apply forall_congr'
      intro a
      apply imp_congr_right
      intro _
      simp [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, Set.mem_diff,
        Set.mem_singleton_iff]
    simp only [hiff]
    by_cases hc : ∀ a ∈ S, Sym2.map π a ∈ (Y.deleteEdges {e}).edgeFinset <;> simp [hc]
  rw [← hL, Finset.sum_comm, hR]

private lemma lovasz_ie {V : Type} [Fintype V] (G Y : SimpleGraph V) :
    (embCount G.edgeFinset Yᶜ : ℤ) =
      ∑ S ∈ G.edgeFinset.powerset, (-1 : ℤ) ^ S.card * (embCount S Y : ℤ) := by
  have hstep :
      (∑ S ∈ G.edgeFinset.powerset, (-1 : ℤ) ^ S.card * (embCount S Y : ℤ)) =
      ∑ π : Equiv.Perm V, ∑ S ∈ G.edgeFinset.powerset,
        if (∀ e ∈ S, Sym2.map π e ∈ Y.edgeFinset) then (-1 : ℤ) ^ S.card else 0 := by
    calc (∑ S ∈ G.edgeFinset.powerset, (-1 : ℤ) ^ S.card * (embCount S Y : ℤ))
        = ∑ S ∈ G.edgeFinset.powerset, ∑ π : Equiv.Perm V,
            if (∀ e ∈ S, Sym2.map π e ∈ Y.edgeFinset) then (-1 : ℤ) ^ S.card else 0 := by
          apply Finset.sum_congr rfl
          intro S _
          unfold embCount
          rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro π _
          split_ifs <;> simp
      _ = _ := Finset.sum_comm
  rw [hstep]
  have hinner : ∀ π : Equiv.Perm V,
      (∑ S ∈ G.edgeFinset.powerset,
        if (∀ e ∈ S, Sym2.map π e ∈ Y.edgeFinset) then (-1 : ℤ) ^ S.card else 0) =
      if (∀ e ∈ G.edgeFinset, Sym2.map π e ∈ Yᶜ.edgeFinset) then (1 : ℤ) else 0 := by
    intro π
    let B : Finset (Sym2 V) := G.edgeFinset.filter fun e => Sym2.map π e ∈ Y.edgeFinset
    have hsub_pow : B.powerset ⊆ G.edgeFinset.powerset :=
      Finset.powerset_mono.mpr (Finset.filter_subset _ _)
    have hsumB :
        (∑ S ∈ G.edgeFinset.powerset,
          if (∀ e ∈ S, Sym2.map π e ∈ Y.edgeFinset) then (-1 : ℤ) ^ S.card else 0) =
        ∑ S ∈ B.powerset, (-1 : ℤ) ^ S.card := by
      rw [← Finset.sum_subset hsub_pow]
      · apply Finset.sum_congr rfl
        intro S hS
        rw [Finset.mem_powerset] at hS
        have hcond : ∀ e ∈ S, Sym2.map π e ∈ Y.edgeFinset := fun e he =>
          (Finset.mem_filter.mp (hS he)).2
        rw [if_pos hcond]
      · intro S hSG hSB
        have hnot : ¬ (∀ e ∈ S, Sym2.map π e ∈ Y.edgeFinset) := by
          intro hcond
          apply hSB
          rw [Finset.mem_powerset]
          intro e he
          exact Finset.mem_filter.mpr ⟨(Finset.mem_powerset.mp hSG) he, hcond e he⟩
        exact if_neg hnot
    rw [hsumB, sum_powerset_neg_one B]
    have hiff : B = ∅ ↔ ∀ e ∈ G.edgeFinset, Sym2.map π e ∈ Yᶜ.edgeFinset := by
      constructor
      · intro hB e he
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
          have huv : u ≠ v := G.ne_of_adj he
          have hnotY : Sym2.map π s(u, v) ∉ Y.edgeFinset := by
            intro hmem
            have : s(u, v) ∈ B := Finset.mem_filter.mpr
              ⟨(SimpleGraph.mem_edgeFinset).mpr (G.mem_edgeSet.mpr he), hmem⟩
            rw [hB] at this
            exact Finset.notMem_empty _ this
          simp only [Sym2.map_pair_eq, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
            SimpleGraph.compl_adj] at hnotY ⊢
          exact ⟨π.injective.ne huv, hnotY⟩
      · intro hC
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e heB
        obtain ⟨heG, heY⟩ := Finset.mem_filter.mp heB
        have heC := hC e heG
        induction e using Sym2.ind with
        | _ u v =>
          simp only [Sym2.map_pair_eq, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
            SimpleGraph.compl_adj] at heY heC
          exact heC.2 heY
    by_cases h : B = ∅
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  simp_rw [hinner]
  unfold embCount
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro π _
  by_cases h : ∀ e ∈ G.edgeFinset, Sym2.map π e ∈ Yᶜ.edgeFinset <;> simp [h]

private lemma embCount_eq_zero_of_lt {V : Type} [Fintype V] (S : Finset (Sym2 V))
    (Y : SimpleGraph V) (hlt : Y.edgeFinset.card < S.card) :
    embCount S Y = 0 := by
  unfold embCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro π _ hπ
  have hsub : S.image (Sym2.map π) ⊆ Y.edgeFinset := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    exact hπ e he
  have hle : S.card ≤ Y.edgeFinset.card := by
    rw [← Finset.card_image_of_injective S (Sym2.map.injective π.injective)]
    exact Finset.card_le_card hsub
  omega

lemma lovasz_dense_half : OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R2.H1 := by
  intro V _ G H hE hhyp
  obtain ⟨σ, hσ⟩ := hhyp
  have hm_ncard : G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' G.edgeSet
  have hm_eq : G.edgeFinset.card = H.edgeFinset.card := by
    rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card]
    exact Fintype.card_congr σ
  have hGc_lt : Gᶜ.edgeFinset.card < G.edgeFinset.card := by
    have hsum := card_edgeFinset_add_compl G
    omega
  have hHc_lt : Hᶜ.edgeFinset.card < G.edgeFinset.card := by
    have hsum := card_edgeFinset_add_compl H
    omega
  have hGc_zero : embCount G.edgeFinset Gᶜ = 0 :=
    embCount_eq_zero_of_lt G.edgeFinset Gᶜ (by convert hGc_lt)
  have hHc_zero : embCount G.edgeFinset Hᶜ = 0 :=
    embCount_eq_zero_of_lt G.edgeFinset Hᶜ (by convert hHc_lt)
  have hproper : ∀ S ∈ G.edgeFinset.powerset, S ≠ G.edgeFinset → embCount S G = embCount S H := by
    intro S hS hne
    have hsub : S ⊆ G.edgeFinset := Finset.mem_powerset.mp hS
    have hssub : S ⊂ G.edgeFinset := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    have hlt : S.card < G.edgeFinset.card := Finset.card_lt_card hssub
    have hpos : 0 < G.edgeFinset.card - S.card := by omega
    have hsum_eq :
        ∑ e ∈ G.edgeFinset, embCount S (G.deleteEdges {e}) =
        ∑ e ∈ H.edgeFinset, embCount S (H.deleteEdges {e}) := by
      have hG_sum :
          ∑ e ∈ G.edgeFinset, embCount S (G.deleteEdges {e}) =
          ∑ e : G.edgeSet, embCount S (G.deleteEdges {(e : Sym2 V)}) := by
        rw [← Finset.sum_coe_sort G.edgeFinset]
        refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun e => SimpleGraph.mem_edgeFinset)
          _ _ (fun _ => rfl)
      have hH_sum :
          ∑ e ∈ H.edgeFinset, embCount S (H.deleteEdges {e}) =
          ∑ e : H.edgeSet, embCount S (H.deleteEdges {(e : Sym2 V)}) := by
        rw [← Finset.sum_coe_sort H.edgeFinset]
        refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun e => SimpleGraph.mem_edgeFinset)
          _ _ (fun _ => rfl)
      rw [hG_sum, hH_sum]
      refine Fintype.sum_equiv σ _ _ fun e => ?_
      obtain ⟨φ⟩ := hσ e
      exact embCount_iso S φ
    have hmul :
        embCount S G * (G.edgeFinset.card - S.card) =
        embCount S H * (G.edgeFinset.card - S.card) := by
      rw [kelly_edge S G, hsum_eq, ← kelly_edge S H, hm_eq]
    exact Nat.mul_right_cancel hpos hmul
  have hdiff :
      (embCount G.edgeFinset Gᶜ : ℤ) - (embCount G.edgeFinset Hᶜ : ℤ) =
      (-1 : ℤ) ^ G.edgeFinset.card *
        ((embCount G.edgeFinset G : ℤ) - (embCount G.edgeFinset H : ℤ)) := by
    rw [lovasz_ie G G, lovasz_ie G H, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single G.edgeFinset]
    · ring
    · intro S hS hne
      rw [hproper S hS hne, sub_self]
    · intro h
      exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl _)) h
  rw [hGc_zero, hHc_zero] at hdiff
  simp only [Nat.cast_zero, sub_self] at hdiff
  have hpow_ne : (-1 : ℤ) ^ G.edgeFinset.card ≠ 0 := pow_ne_zero _ (by decide)
  have hsub_eq : (embCount G.edgeFinset G : ℤ) - (embCount G.edgeFinset H : ℤ) = 0 :=
    (mul_eq_zero.mp hdiff.symm).resolve_left hpow_ne
  have hemb_eq : embCount G.edgeFinset G = embCount G.edgeFinset H := by
    have : (embCount G.edgeFinset G : ℤ) = (embCount G.edgeFinset H : ℤ) := sub_eq_zero.mp hsub_eq
    exact_mod_cast this
  have hpos_G : 0 < embCount G.edgeFinset G := by
    unfold embCount
    apply Finset.card_pos.mpr
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, fun e he => ?_⟩⟩
    have h1 : Sym2.map (1 : Equiv.Perm V) e = e := by
      change Sym2.map id e = e
      rw [Sym2.map_id]
      rfl
    rwa [h1]
  have hpos_H : 0 < embCount G.edgeFinset H := hemb_eq ▸ hpos_G
  obtain ⟨π, hπ⟩ := Finset.card_pos.mp hpos_H
  have hπ_mem : ∀ e ∈ G.edgeFinset, Sym2.map π e ∈ H.edgeFinset := (Finset.mem_filter.mp hπ).2
  have himg_sub : G.edgeFinset.image (Sym2.map π) ⊆ H.edgeFinset := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    exact hπ_mem e he
  have himg_eq : G.edgeFinset.image (Sym2.map π) = H.edgeFinset := by
    apply Finset.eq_of_subset_of_card_le himg_sub
    rw [Finset.card_image_of_injective G.edgeFinset (Sym2.map.injective π.injective), hm_eq]
  refine ⟨⟨π, ?_⟩⟩
  intro u v
  have hiff : Sym2.map π s(u, v) ∈ H.edgeFinset ↔ s(u, v) ∈ G.edgeFinset := by
    rw [← himg_eq, Finset.mem_image]
    constructor
    · rintro ⟨e, he, heq⟩
      have : e = s(u, v) := Sym2.map.injective π.injective heq
      rwa [← this]
    · intro h
      exact ⟨s(u, v), h, rfl⟩
  simpa only [Sym2.map_pair_eq, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hiff

end OMA.P_ReconstructionConjecture_edge_reconstruction_conjecture_R2_H1

theorem OMA.solution : OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R2.H1 :=
  OMA.P_ReconstructionConjecture_edge_reconstruction_conjecture_R2_H1.lovasz_dense_half
