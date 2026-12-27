import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1

open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1 (packing_edges)

private lemma greedy_embed_rooted_tree :
    ∀ (m : ℕ) {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
      (G : SimpleGraph V) (F : SimpleGraph (Fin n)) (A : Finset (Fin n))
      (Δ : ℕ) (r : V) (u₀ : Fin n),
      G.IsTree →
      Fintype.card V = m + 1 →
      u₀ ∈ A →
      (∀ v : Fin n, F.degree v ≤ Δ) →
      m + 1 + Δ + A.card ≤ n →
      ∃ f : V → Fin n,
        Function.Injective f ∧
        f r = u₀ ∧
        (∀ v : V, v ≠ r → f v ∉ A) ∧
        (∀ a b : V, G.Adj a b → ¬ F.Adj (f a) (f b)) := by
  intro m
  induction m with
  | zero =>
    intro V _ _ n G F A Δ r u₀ _ hcard _ _ _
    have hss : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    refine ⟨fun _ => u₀, fun a b _ => Subsingleton.elim a b, rfl, ?_, ?_⟩
    · intro v hv
      exact absurd (Subsingleton.elim v r) hv
    · intro a b hab
      exact absurd (Subsingleton.elim a b) hab.ne
  | succ m ih =>
    intro V _ _ n G F A Δ r u₀ hG hcard hu₀ hFdeg hbound
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x₁, x₂, hxne, hx1deg, hx2deg⟩ := hG.exists_ne_and_degree_eq_one
    have hex_leaf : ∃ x : V, x ≠ r ∧ G.degree x = 1 := by
      by_cases h1 : x₁ = r
      · exact ⟨x₂, fun h2 => hxne (h1.trans h2.symm), hx2deg⟩
      · exact ⟨x₁, h1, hx1deg⟩
    obtain ⟨x, hxr, hxdeg⟩ := hex_leaf
    obtain ⟨p, hxp, hp_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hxdeg
    have hpx : p ≠ x := hxp.ne.symm
    let V' := ({x}ᶜ : Set V)
    let G' := G.induce V'
    have hV' : Fintype.card V' = m + 1 := by
      have eV' : V' ≃ ↥(Finset.univ.erase x) :=
        ⟨fun v => ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩⟩,
         fun v => ⟨v.1, (Finset.mem_erase.mp v.2).1⟩,
         fun _ => rfl, fun _ => rfl⟩
      rw [Fintype.card_congr eV', Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ x),
        Finset.card_univ, hcard]
      omega
    have hG' : G'.IsTree :=
      ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hxdeg, hG.isAcyclic.induce V'⟩
    let r' : V' := ⟨r, hxr.symm⟩
    let p' : V' := ⟨p, hpx⟩
    obtain ⟨f', hf'_inj, hf'_r, hf'_out, hf'_disj⟩ :=
      ih G' F A Δ r' u₀ hG' hV' hu₀ hFdeg (by omega)
    let forb : Finset (Fin n) := A ∪ Finset.univ.image f' ∪ F.neighborFinset (f' p')
    have hforb_lt : forb.card < (Finset.univ : Finset (Fin n)).card := by
      have h1 : forb.card ≤ (A ∪ Finset.univ.image f').card + (F.neighborFinset (f' p')).card :=
        Finset.card_union_le _ _
      have h2 : (A ∪ Finset.univ.image f').card ≤ A.card + (Finset.univ.image f').card :=
        Finset.card_union_le _ _
      have h3 : (Finset.univ.image f').card ≤ m + 1 := by
        calc (Finset.univ.image f').card ≤ (Finset.univ : Finset V').card := Finset.card_image_le
          _ = m + 1 := by rw [Finset.card_univ, hV']
      have h4 : (F.neighborFinset (f' p')).card ≤ Δ := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact hFdeg (f' p')
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    have hex_y : ∃ y : Fin n, y ∉ forb := by
      by_contra h
      push Not at h
      have hsub : (Finset.univ : Finset (Fin n)) ⊆ forb := fun y _ => h y
      have := Finset.card_le_card hsub
      omega
    obtain ⟨y, hy⟩ := hex_y
    have hyA : y ∉ A := fun h => hy (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hyImg : ∀ v' : V', f' v' ≠ y := fun v' h =>
      hy (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v', Finset.mem_univ _, h⟩)))
    have hyF : ¬ F.Adj (f' p') y := fun h =>
      hy (Finset.mem_union_right _ ((F.mem_neighborFinset _ _).mpr h))
    let f : V → Fin n := fun v => if hv : v = x then y else f' ⟨v, hv⟩
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      dsimp only [f] at hab
      by_cases ha : a = x <;> by_cases hb : b = x
      · rw [ha, hb]
      · rw [dif_pos ha, dif_neg hb] at hab
        exact absurd hab.symm (hyImg ⟨b, hb⟩)
      · rw [dif_neg ha, dif_pos hb] at hab
        exact absurd hab (hyImg ⟨a, ha⟩)
      · rw [dif_neg ha, dif_neg hb] at hab
        exact congrArg Subtype.val (hf'_inj hab)
    · dsimp only [f]
      rw [dif_neg hxr.symm]
      exact hf'_r
    · intro v hvr
      dsimp only [f]
      by_cases hvx : v = x
      · rw [dif_pos hvx]; exact hyA
      · rw [dif_neg hvx]
        exact hf'_out ⟨v, hvx⟩ (fun h => hvr (congrArg Subtype.val h))
    · intro a b hab
      dsimp only [f]
      by_cases ha : a = x
      · subst ha
        have hbp : b = p := hp_uniq b hab
        subst hbp
        rw [dif_pos rfl, dif_neg hpx]
        exact fun hF => hyF hF.symm
      · by_cases hb : b = x
        · subst hb
          have hap : a = p := hp_uniq a hab.symm
          subst hap
          rw [dif_neg hpx, dif_pos rfl]
          exact hyF
        · rw [dif_neg ha, dif_neg hb]
          exact hf'_disj ⟨a, ha⟩ ⟨b, hb⟩ hab

private lemma degree_image_le {k n d : ℕ} (T : SimpleGraph (Fin k))
    (hdeg : T.maxDegree ≤ d) {f : Fin k → Fin n} (hf : Function.Injective f)
    (v : Fin n) :
    ((T.map f).degree v) ≤ d := by
  by_cases hv : ∃ x : Fin k, f x = v
  · obtain ⟨x, rfl⟩ := hv
    have hsub : (T.map f).neighborFinset (f x) ⊆
        (T.neighborFinset x).image f := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      obtain ⟨_, a, b, hab, ha, hb⟩ := hw
      have hax : a = x := hf ha
      subst hax
      rw [Finset.mem_image]
      exact ⟨b, (T.mem_neighborFinset a b).mpr hab, hb⟩
    calc ((T.map f).degree (f x))
        = ((T.map f).neighborFinset (f x)).card := rfl
      _ ≤ ((T.neighborFinset x).image f).card := Finset.card_le_card hsub
      _ ≤ (T.neighborFinset x).card := Finset.card_image_le
      _ = T.degree x := rfl
      _ ≤ T.maxDegree := T.degree_le_maxDegree x
      _ ≤ d := hdeg
  · have hemp : (T.map f).neighborFinset v = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      obtain ⟨_, a, _, _, ha, _⟩ := hw
      exact hv ⟨a, ha⟩
    rw [SimpleGraph.degree, hemp, Finset.card_empty]
    exact Nat.zero_le d
private lemma degree_sup_le {n : ℕ} (G H : SimpleGraph (Fin n)) (v : Fin n) :
    (G ⊔ H).degree v ≤ G.degree v + H.degree v := by
  have hunion : (G ⊔ H).neighborFinset v = G.neighborFinset v ∪ H.neighborFinset v := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, SimpleGraph.sup_adj]
  rw [SimpleGraph.degree, SimpleGraph.degree, SimpleGraph.degree, hunion]
  exact Finset.card_union_le _ _

private lemma degree_diff {n : ℕ} {G C : SimpleGraph (Fin n)} (hc : C ≤ G) (v : Fin n) :
    (G \ C).degree v + C.degree v = G.degree v := by
  simp only [← card_neighborFinset_eq_degree, neighborFinset_sdiff]
  exact card_sdiff_add_card_eq_card (fun w hw =>
    (mem_neighborFinset G v w).mpr (hc ((mem_neighborFinset C v w).mp hw)))

theorem solve : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro n d hd hnD G S T hG
  have hnpos : 0 < n := by omega
  let t := n / 44
  let m := (n - 1) / 8
  have ht : 0 < t := by dsimp [t]; omega
  have hnt : n ≤ 45 * t := by dsimp [t]; omega
  have hm8 : 8 * m ≤ n := by dsimp [m]; omega
  change S ⊆ Icc 2 m → _
  induction S using Finset.induction_on with
  | empty =>
    intro _ _
    let f : (k : ℕ) → Fin k → Fin n := fun _ _ => ⟨0, hnpos⟩
    have he : (⨆ k : (∅ : Finset ℕ), (T k).map (f k)) = ⊥ := by
      ext u v
      simp
    refine ⟨f, by simp, by simp, by rw [he]; exact bot_le, ?_⟩
    intro v
    have hh : (⨆ k : (∅ : Finset ℕ), (T k).map (f k)).degree v =
        (⊥ : SimpleGraph (Fin n)).degree v :=
      OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2.degree_congr v he
    have hz : (⊥ : SimpleGraph (Fin n)).degree v = 0 := by
      rw [degree, card_eq_zero]
      ext w
      simp
    rw [hh, hz]
    exact Nat.zero_le _
  | @insert k S hk ih =>
    intro hS hT
    have hs : S ⊆ Icc 2 m := fun l hl => hS (mem_insert_of_mem hl)
    have hts : ∀ l ∈ S, (T l).IsTree ∧ (T l).maxDegree ≤ d :=
      fun l hl => hT l (mem_insert_of_mem hl)
    obtain ⟨f, hfi, hfd, hfG, hload⟩ := ih hs hts
    let C : SimpleGraph (Fin n) := ⨆ l : S, (T l).map (f l)
    let F := (G \ C)ᶜ
    let B := univ.filter fun v : Fin n => t ≤ C.degree v
    have hc : C.edgeFinset.card = ∑ l ∈ S, (l - 1) := packing_edges hfi hfd (fun l hl => (hts l hl).1)
    have hsCard : S.card ≤ m := (card_le_card hs).trans (by rw [Nat.card_Icc]; omega)
    have he : C.edgeFinset.card ≤ m.choose 2 := by
      rw [hc, ← Erdos743.sum_Icc_two_sub_one]
      exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
    have hB : 100 * B.card ≤ 71 * n := by
      have hsum : B.card * t ≤ 2 * C.edgeFinset.card := by
        rw [← C.sum_degrees_eq_twice_card_edges]
        calc
          B.card * t = ∑ _v ∈ B, t := by simp
          _ ≤ ∑ v ∈ B, C.degree v := sum_le_sum fun v hv => (mem_filter.mp hv).2
          _ ≤ ∑ v : Fin n, C.degree v :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      have he' : 2 * C.edgeFinset.card ≤ m * m := by
        rw [Nat.choose_two_right] at he
        have hsmall : 2 * (m * (m - 1) / 2) ≤ m * (m - 1) := by omega
        exact ((Nat.mul_le_mul_left 2 he).trans hsmall).trans
          (Nat.mul_le_mul_left m (Nat.sub_le _ _))
      have hsq := Nat.mul_le_mul hm8 hm8
      have hnt' := Nat.mul_le_mul_left B.card hnt
      have hprod : (64 * B.card) * n ≤ (45 * n) * n := by
        nlinarith only [hsum, he', hsq, hnt']
      have hsmall := Nat.le_of_mul_le_mul_right hprod hnpos
      omega
    have hF (v : Fin n) : F.degree v ≤ n / 7 := by
      have hv : (G \ C).degree v + C.degree v = G.degree v := degree_diff hfG v
      have hvF : F.degree v = n - 1 - (G \ C).degree v := by
        dsimp only [F]
        rw [degree_compl, Fintype.card_fin]
      have hvG := hG v
      have hvC : C.degree v ≤ t + d := hload v
      dsimp only [t] at hvC
      omega
    have hcardB : B.card < (univ : Finset (Fin n)).card := by
      rw [card_univ, Fintype.card_fin]
      omega
    obtain ⟨u₀, _, hu₀⟩ := exists_mem_notMem_of_card_lt_card hcardB
    let A := insert u₀ B
    have hkBounds := mem_Icc.mp (hS (mem_insert_self k S))
    have hk0 : 0 < k := by omega
    have hA : A.card = B.card + 1 := card_insert_of_notMem hu₀
    have hbound : (k - 1) + 1 + n / 7 + A.card ≤ n := by
      have hkm := hkBounds.2
      dsimp [m] at hkm
      omega
    obtain ⟨g, hgi, hgr, hga, hgf⟩ :=
      greedy_embed_rooted_tree (k - 1) (T k) F A (n / 7) ⟨0, hk0⟩ u₀
        (hT k (mem_insert_self k S)).1 (by rw [Fintype.card_fin]; omega)
        (mem_insert_self _ _) (fun v => by
          convert hF v using 1
          exact OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2.degree_congr v rfl) hbound
    have hgB (a : Fin k) : g a ∉ B := by
      by_cases ha : a = ⟨0, hk0⟩
      · rw [ha, hgr]
        exact hu₀
      · exact fun h => hga a ha (mem_insert_of_mem h)
    let D := (T k).map g
    have hD : D ≤ G \ C := by
      intro u v h
      obtain ⟨hne, a, b, hab, rfl, rfl⟩ := h
      have hforb : ¬ (g a ≠ g b ∧ ¬ (G \ C).Adj (g a) (g b)) := hgf a b hab
      exact Classical.byContradiction fun hh => hforb ⟨hne, hh⟩
    have hdGC : Disjoint D.edgeSet C.edgeSet := by
      rw [Set.disjoint_left]
      intro e
      induction e using Sym2.ind with
      | _ u v => exact fun hu hv => (hD hu).2 hv
    let p := Function.update f k g
    have hpk : p k = g := Function.update_self _ _ _
    have hpl (l : ℕ) (hl : l ≠ k) : p l = f l := Function.update_of_ne hl _ _
    have hU : (⨆ l : (insert k S : Finset ℕ), (T l).map (p l)) = C ⊔ D := by
      ext u v
      simp only [iSup_adj, sup_adj, D, C]
      constructor
      · rintro ⟨⟨l, hl⟩, hadj⟩
        by_cases heq : l = k
        · subst l
          exact Or.inr (by simpa only [hpk] using hadj)
        · have hls := (mem_insert.mp hl).resolve_left heq
          exact Or.inl ⟨⟨l, hls⟩, by simpa only [hpl l heq] using hadj⟩
      · rintro (⟨⟨l, hl⟩, hadj⟩ | hadj)
        · have hne : l ≠ k := fun h => hk (h ▸ hl)
          exact ⟨⟨l, mem_insert_of_mem hl⟩, by simpa only [hpl l hne] using hadj⟩
        · exact ⟨⟨k, mem_insert_self _ _⟩, by simpa only [hpk] using hadj⟩
    refine ⟨p, ?_, ?_, by rw [hU]; exact sup_le hfG (hD.trans sdiff_le), ?_⟩
    · intro l hl
      rcases mem_insert.mp hl with rfl | hl
      · rwa [hpk]
      · rw [hpl l (fun h => hk (h ▸ hl))]
        exact hfi l hl
    · intro l hl j hj hlj
      by_cases hlk : l = k
      · subst l
        have hjS := (mem_insert.mp hj).resolve_left hlj.symm
        rw [hpk, hpl j hlj.symm]
        exact hdGC.mono_right (edgeSet_mono (le_iSup (fun l : S => (T l).map (f l)) ⟨j, hjS⟩))
      · have hlS := (mem_insert.mp hl).resolve_left hlk
        by_cases hjk : j = k
        · subst j
          rw [hpl l hlk, hpk]
          exact (hdGC.mono_right (edgeSet_mono (le_iSup (fun l : S => (T l).map (f l)) ⟨l, hlS⟩))).symm
        · have hjS := (mem_insert.mp hj).resolve_left hjk
          rw [hpl l hlk, hpl j hjk]
          exact hfd l hlS j hjS hlj
    · intro v
      have hEq : (⨆ l : (insert k S : Finset ℕ), (T l).map (p l)).degree v =
          (C ⊔ D).degree v :=
        OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2.degree_congr v hU
      rw [hEq]
      have hsup : (C ⊔ D).degree v ≤ C.degree v + D.degree v := by
        convert degree_sup_le C D v using 2
        exact OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2.degree_congr v rfl
      by_cases hv : v ∈ B
      · have hzero : D.degree v = 0 := by
          rw [degree, card_eq_zero, eq_empty_iff_forall_notMem]
          intro w hw
          obtain ⟨_, a, _, _, ha, _⟩ := (mem_neighborFinset D v w).mp hw
          exact hgB a (ha.symm ▸ hv)
        rw [hzero, add_zero] at hsup
        exact hsup.trans (hload v)
      · have hv' : C.degree v < t := lt_of_not_ge fun h => hv (mem_filter.mpr ⟨mem_univ _, h⟩)
        have hDdeg : D.degree v ≤ d := degree_image_le (T k) (hT k (mem_insert_self k S)).2 hgi v
        change _ ≤ t + d
        omega

end OMA.P_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 :=
  OMA.P_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1.solve
