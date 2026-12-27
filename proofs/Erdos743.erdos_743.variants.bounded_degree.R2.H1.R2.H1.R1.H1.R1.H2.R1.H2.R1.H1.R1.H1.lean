import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Greedily pack medium trees with their selected leaf edges in a common star. -/

namespace OMA.P_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1

open Finset SimpleGraph
open scoped Classical

private theorem rooted_greedy {n : ℕ} (G : SimpleGraph (Fin n))
    (B : Finset (Fin n)) (a : Fin n) (ha : a ∉ B)
    (m : ℕ) : ∀ {V : Type} [Fintype V] (T : SimpleGraph V) (r : V),
    T.IsTree → Fintype.card V = m →
    (∀ x, m + B.card ≤ G.degree x) →
    ∃ f : V → Fin n, Function.Injective f ∧ T.map f ≤ G ∧ f r = a ∧
      ∀ v, f v ∉ B := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V _ T r hT hc hG
    by_cases hsmall : m ≤ 1
    · have hs : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (hc.trans_le hsmall)
      refine ⟨fun _ => a, fun x y _ => hs.elim x y, ?_, rfl, fun _ => ha⟩
      intro x y h
      obtain ⟨hne, u, v, _, hu, hv⟩ := h
      exact (hne (hu.symm.trans hv)).elim
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, v, huv, hu, hv⟩ := hT.exists_ne_and_degree_eq_one
    obtain ⟨l, hlr, hl⟩ : ∃ l, l ≠ r ∧ T.degree l = 1 := by
      by_cases h : u = r
      · exact ⟨v, fun hv' => huv (h.trans hv'.symm), hv⟩
      · exact ⟨u, h, hu⟩
    obtain ⟨p, hlp, hp⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
    let W := ({l}ᶜ : Set V)
    have hlW (w : V) : w ∈ W ↔ w ≠ l := Iff.rfl
    have hcW : Fintype.card W = m - 1 := by
      let e : W ≃ ↥(univ.erase l) :=
        ⟨fun v => ⟨v.1, mem_erase.mpr ⟨v.2, mem_univ _⟩⟩,
         fun v => ⟨v.1, (mem_erase.mp v.2).1⟩, fun _ => rfl, fun _ => rfl⟩
      rw [Fintype.card_congr e, Fintype.card_coe, card_erase_of_mem (mem_univ l), card_univ, hc]
    have hTW : (T.induce W).IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hl, hT.isAcyclic.induce W⟩
    let rp : W := ⟨r, (hlW r).2 hlr.symm⟩
    let pp : W := ⟨p, (hlW p).2 hlp.ne.symm⟩
    obtain ⟨g, hgi, hgG, hga, hgB⟩ :=
      ih (m - 1) (by omega) (T.induce W) rp hTW hcW (fun x => by have := hG x; omega)
    let D := B ∪ univ.image g
    have hD : D.card ≤ B.card + (m - 1) := by
      exact (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans_eq (by simp [hcW])) _)
    have hlt : D.card < (G.neighborFinset (g pp)).card := by
      rw [card_neighborFinset_eq_degree]
      have hh := hG (g pp)
      -- The new vertex requires one free neighbor after the smaller tree is placed.
      omega
    obtain ⟨b, hbG, hbD⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hbB : b ∉ B := fun h => hbD (mem_union_left _ h)
    have hbg (w : W) : b ≠ g w :=
      fun h => hbD (mem_union_right _ (mem_image.mpr ⟨w, mem_univ w, h.symm⟩))
    let f (w : V) := if h : w ∈ W then g ⟨w, h⟩ else b
    have fl : f l = b := dif_neg (by simpa [hlW])
    have fg (w : W) : f w = g w := dif_pos w.property
    refine ⟨f, ?_, ?_, fg rp |>.trans hga, ?_⟩
    · intro x y hxy
      by_cases hx : x = l <;> by_cases hy : y = l
      · exact hx.trans hy.symm
      · subst x
        rw [fl, fg (⟨y, (hlW y).2 hy⟩ : W)] at hxy
        exact (hbg ⟨y, (hlW y).2 hy⟩ hxy).elim
      · subst y
        rw [fg (⟨x, (hlW x).2 hx⟩ : W), fl] at hxy
        exact (hbg ⟨x, (hlW x).2 hx⟩ hxy.symm).elim
      · have hh := (fg (⟨x, (hlW x).2 hx⟩ : W)).symm.trans
          (hxy.trans (fg (⟨y, (hlW y).2 hy⟩ : W)))
        exact congrArg Subtype.val (hgi hh)
    · intro x y hxy
      obtain ⟨_, s, t, hst, rfl, rfl⟩ := hxy
      by_cases hs : s = l
      · subst s
        obtain rfl := hp t hst
        rw [fl, fg pp]
        exact ((G.mem_neighborFinset _ _).mp hbG).symm
      · by_cases ht : t = l
        · subst t
          obtain rfl := hp s hst.symm
          rw [fl, fg pp]
          exact (G.mem_neighborFinset _ _).mp hbG
        · let s' : W := ⟨s, (hlW s).2 hs⟩
          let t' : W := ⟨t, (hlW t).2 ht⟩
          rw [fg s', fg t']
          exact hgG ⟨fun he => hst.ne (congrArg Subtype.val (hgi he)), s', t', hst, rfl, rfl⟩
    · intro x
      by_cases hx : x = l
      · simpa [hx, fl] using hbB
      · rw [fg (⟨x, (hlW x).2 hx⟩ : W)]
        exact hgB _

private theorem pinned_leaf {n k : ℕ} (G : SimpleGraph (Fin n))
    (T : SimpleGraph (Fin k)) (hT : T.IsTree) (B : Finset (Fin n))
    (a b : Fin n) (ha : a ∉ B) (hb : b ∈ B) (hab : G.Adj a b)
    (l r : Fin k) (hl : ∀ v, T.Adj l v ↔ v = r)
    (hG : ∀ x, k + B.card ≤ G.degree x) :
    ∃ f : Fin k → Fin n, Function.Injective f ∧ T.map f ≤ G ∧
      f l = b ∧ f r = a ∧ ∀ v, v ≠ l → f v ∉ B := by
  have hlr : l ≠ r := ((hl r).mpr rfl).ne
  let W := ({l}ᶜ : Set (Fin k))
  have hw (v : Fin k) : v ∈ W ↔ v ≠ l := Iff.rfl
  let rw' : W := ⟨r, (hw r).2 hlr.symm⟩
  have hdeg : T.degree l = 1 := by
    apply degree_eq_one_iff_existsUnique_adj.mpr
    exact ⟨r, (hl r).mpr rfl, fun v hv => (hl v).mp hv⟩
  have htree : (T.induce W).IsTree :=
    ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg, hT.isAcyclic.induce W⟩
  have hcW : Fintype.card W = k - 1 := by
    let e : W ≃ ↥(univ.erase l) :=
      ⟨fun v => ⟨v.1, mem_erase.mpr ⟨v.2, mem_univ _⟩⟩,
       fun v => ⟨v.1, (mem_erase.mp v.2).1⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Fintype.card_congr e, Fintype.card_coe, card_erase_of_mem (mem_univ l), card_univ, Fintype.card_fin]
  obtain ⟨g, hgi, hgG, hga, hgB⟩ :=
    rooted_greedy G B a ha (k - 1) (T.induce W) rw' htree hcW (by
      intro x
      have := hG x
      omega)
  let f (v : Fin k) := if h : v ∈ W then g ⟨v, h⟩ else b
  have fl : f l = b := dif_neg (by simp [hw])
  have fg (v : W) : f v = g v := dif_pos v.property
  refine ⟨f, ?_, ?_, fl, (fg rw').trans hga, ?_⟩
  · intro x y hxy
    by_cases hx : x = l <;> by_cases hy : y = l
    · exact hx.trans hy.symm
    · subst x
      rw [fl, fg (⟨y, (hw y).2 hy⟩ : W)] at hxy
      exact (hgB ⟨y, (hw y).2 hy⟩ (hxy ▸ hb)).elim
    · subst y
      rw [fg (⟨x, (hw x).2 hx⟩ : W), fl] at hxy
      exact (hgB ⟨x, (hw x).2 hx⟩ (hxy.symm ▸ hb)).elim
    · exact congrArg Subtype.val (hgi ((fg (⟨x, (hw x).2 hx⟩ : W)).symm.trans
        (hxy.trans (fg (⟨y, (hw y).2 hy⟩ : W)))))
  · intro x y he
    obtain ⟨_, s, t, hst, rfl, rfl⟩ := he
    by_cases hs : s = l
    · subst s
      obtain rfl := (hl t).mp hst
      rw [fl, fg rw', hga]
      exact hab.symm
    · by_cases ht : t = l
      · subst t
        obtain rfl := (hl s).mp hst.symm
        rw [fl, fg rw', hga]
        exact hab
      · let s' : W := ⟨s, (hw s).2 hs⟩
        let t' : W := ⟨t, (hw t).2 ht⟩
        rw [fg s', fg t']
        exact hgG ⟨fun he => hst.ne (congrArg Subtype.val (hgi he)), s', t', hst, rfl, rfl⟩
  · intro x hx
    rw [fg (⟨x, (hw x).2 hx⟩ : W)]
    exact hgB _

open Finset SimpleGraph
open scoped Classical

open OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2 (degree_congr)

private lemma degree_diff {n : ℕ} {G C : SimpleGraph (Fin n)} (hc : C ≤ G) (v : Fin n) :
    (G \ C).degree v + C.degree v = G.degree v := by
  simp only [← card_neighborFinset_eq_degree, neighborFinset_sdiff]
  exact card_sdiff_add_card_eq_card (fun w hw =>
    (mem_neighborFinset G v w).mpr (hc ((mem_neighborFinset C v w).mp hw)))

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
      exact mem_image.mpr ⟨b, (T.mem_neighborFinset a b).mpr hab, hb⟩
    calc ((T.map f).degree (f x))
        = ((T.map f).neighborFinset (f x)).card := rfl
      _ ≤ ((T.neighborFinset x).image f).card := card_le_card hsub
      _ ≤ (T.neighborFinset x).card := card_image_le
      _ = T.degree x := rfl
      _ ≤ T.maxDegree := T.degree_le_maxDegree x
      _ ≤ d := hdeg
  · have hemp : (T.map f).neighborFinset v = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      obtain ⟨_, a, _, _, ha, _⟩ := hw
      exact hv ⟨a, ha⟩
    rw [SimpleGraph.degree, hemp, card_empty]
    exact Nat.zero_le d

private lemma degree_sup_le {n : ℕ} (G H : SimpleGraph (Fin n)) (v : Fin n) :
    (G ⊔ H).degree v ≤ G.degree v + H.degree v := by
  have hunion : (G ⊔ H).neighborFinset v = G.neighborFinset v ∪ H.neighborFinset v := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, SimpleGraph.sup_adj]
  rw [SimpleGraph.degree, SimpleGraph.degree, SimpleGraph.degree, hunion]
  exact card_union_le _ _

private theorem pack_reserved {n d : ℕ} {ι : Type} (order : ι → ℕ)
    (T : ∀ j, SimpleGraph (Fin (order j))) (leaf root : ∀ j, Fin (order j))
    (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (a : Fin n) (b : ι → Fin n)
    (ha : a ∉ A) (hb : ∀ j, b j ∈ A ∧ G.Adj a (b j)) (hbi : Function.Injective b)
    (hG : ∀ v, 889 * n ≤ 1000 * G.degree v) (hA : 1000 * A.card ≤ n)
    (hT : ∀ j, (T j).IsTree ∧ (T j).maxDegree ≤ d)
    (hsize : ∀ j, order j ≤ 7 * n / 8)
    (hleaf : ∀ j v, (T j).Adj (leaf j) v ↔ v = root j)
    (K : Finset ι) (hK : K.card * d ≤ n / 10000) :
    ∃ f : ∀ j, Fin (order j) → Fin n,
      (∀ j ∈ K, Function.Injective (f j)) ∧
      (∀ j ∈ K, f j (leaf j) = b j ∧ f j (root j) = a ∧
        ∀ v, v ≠ leaf j → f j v ∉ A) ∧
      (∀ j ∈ K, ∀ k ∈ K, j ≠ k → Disjoint ((T j).map (f j)).edgeSet ((T k).map (f k)).edgeSet) ∧
      (⨆ j : K, (T j).map (f j)) ≤ G ∧
      ∀ v, (⨆ j : K, (T j).map (f j)).degree v ≤ K.card * d := by
  induction K using Finset.induction_on with
  | empty =>
    let f : ∀ j, Fin (order j) → Fin n := fun _ _ => a
    have he : (⨆ j : (∅ : Finset ι), (T j).map (f j)) = ⊥ := by ext u v; simp
    refine ⟨f, by simp, by simp, by simp, by rw [he]; exact bot_le, ?_⟩
    intro v
    have hn : (⨆ j : (∅ : Finset ι), (T j).map (f j)).neighborFinset v = ∅ := by
      ext w
      simp [he]
    rw [SimpleGraph.degree, hn, card_empty]
    exact Nat.zero_le _
  | @insert j K hj ih =>
    have hcard : (insert j K).card = K.card + 1 := card_insert_of_notMem hj
    have hK' : K.card * d ≤ n / 10000 := by
      rw [hcard, Nat.add_mul, Nat.one_mul] at hK
      omega
    obtain ⟨f, hfi, hfp, hfd, hfG, hfload⟩ := ih hK'
    let C : SimpleGraph (Fin n) := ⨆ k : K, (T k).map (f k)
    have hremain : (G \ C).Adj a (b j) := by
      refine ⟨(hb j).2, ?_⟩
      intro hc
      obtain ⟨k, _, u, v, _, _, hv⟩ := iSup_adj.mp hc
      by_cases hvl : v = leaf k
      · have hbe : b k = b j := ((hfp k k.2).1.symm.trans (congrArg (f k) hvl).symm).trans hv
        exact hj (hbi hbe ▸ k.2)
      · exact (hfp k k.2).2.2 v hvl (hv.symm ▸ (hb j).1)
    have hmin (v : Fin n) : order j + A.card ≤ (G \ C).degree v := by
      have hdeg : (G \ C).degree v + C.degree v = G.degree v := by
        convert degree_diff hfG v using 2 <;> exact degree_congr v rfl
      have hl := (hfload v).trans hK'
      change C.degree v ≤ n / 10000 at hl
      have hgv := hG v
      have hs := hsize j
      omega
    obtain ⟨g, hgi, hgR, hgl, hgr, hgo⟩ :=
      pinned_leaf (G \ C) (T j) (hT j).1 A a (b j) ha (hb j).1 hremain (leaf j) (root j)
        (hleaf j) (fun v => by convert hmin v using 1 <;> exact degree_congr v rfl)
    let D := (T j).map g
    have hdc : Disjoint D.edgeSet C.edgeSet := by
      rw [Set.disjoint_left]
      intro e
      induction e using Sym2.ind with
      | _ u v => exact fun hu hv => (hgR hu).2 hv
    let p := Function.update f j g
    have hpj : p j = g := Function.update_self _ _ _
    have hpk (k : ι) (hk : k ≠ j) : p k = f k := Function.update_of_ne hk _ _
    have hU : (⨆ k : (insert j K : Finset ι), (T k).map (p k)) = C ⊔ D := by
      ext u v
      simp only [iSup_adj, sup_adj, D, C]
      constructor
      · rintro ⟨⟨k, hk⟩, h⟩
        rcases mem_insert.mp hk with rfl | hk'
        · exact Or.inr (by simpa only [hpj] using h)
        · have hne : k ≠ j := fun e => hj (e ▸ hk')
          exact Or.inl ⟨⟨k, hk'⟩, by simpa only [hpk k hne] using h⟩
      · rintro (⟨k, hk⟩ | h)
        · have hne : k.val ≠ j := fun e => hj (e ▸ k.2)
          exact ⟨⟨k, mem_insert_of_mem k.2⟩, by simpa only [hpk _ hne] using hk⟩
        · exact ⟨⟨j, mem_insert_self _ _⟩, by simpa only [hpj] using h⟩
    have hsub (k : ι) (hk : k ∈ K) : ((T k).map (f k)).edgeSet ⊆ C.edgeSet :=
      edgeSet_mono (le_iSup (fun l : K => (T l).map (f l)) ⟨k, hk⟩)
    refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · rwa [hpj]
      · rw [hpk k (fun he => hj (he ▸ hk))]
        exact hfi k hk
    · intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · rw [hpj]
        exact ⟨hgl, hgr, hgo⟩
      · rw [hpk k (fun he => hj (he ▸ hk))]
        exact hfp k hk
    · intro k hk l hl hkl
      rcases mem_insert.mp hk with rfl | hk' <;> rcases mem_insert.mp hl with rfl | hl'
      · exact (hkl rfl).elim
      · rw [hpj, hpk l hkl.symm]
        exact hdc.mono_right (hsub l hl')
      · rw [hpk k hkl, hpj]
        exact hdc.symm.mono_left (hsub k hk')
      · rw [hpk k (fun he => hj (he ▸ hk')), hpk l (fun he => hj (he ▸ hl'))]
        exact hfd k hk' l hl' hkl
    · rw [hU]
      exact sup_le hfG (fun _ _ h => (hgR h).1)
    · intro v
      have h : (C ⊔ D).degree v ≤ C.degree v + D.degree v := by
        convert degree_sup_le C D v using 2 <;> exact degree_congr v rfl
      have he := degree_image_le (T j) (hT j).2 hgi v
      have hl := hfload v
      change C.degree v ≤ K.card * d at hl
      change D.degree v ≤ d at he
      have h' : (C ⊔ D).degree v ≤ (insert j K).card * d := by
        rw [hcard, Nat.add_mul, Nat.one_mul]
        omega
      -- Transport the degree across the equality of packed graphs.
      have hdeg : (⨆ k : (insert j K : Finset ι), (T k).map (p k)).degree v =
          (C ⊔ D).degree v := by
        simp only [← card_neighborFinset_eq_degree]
        congr 1
        ext w
        simp only [mem_neighborFinset, hU]
      exact hdeg.trans_le h'
private theorem select_reserved {n d : ℕ}
    (hd : 3 ≤ d) (hn : (10000 * (d + 1)) ^ 2 ≤ n)
    (G : SimpleGraph (Fin n)) (S : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (hmid : 3 * n / 5 ≤ (S ∩ Icc ((n + 7) / 8) (7 * n / 8)).card)
    (hT : ∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d)
    (hG : ∀ v, 889 * n ≤ 1000 * G.degree v) :
    ∃ (A : Finset (Fin n)) (J : Finset ℕ) (leaf root : (j : J) → Fin j.val)
      (f : (j : J) → Fin j.val → Fin n),
      J ⊆ S ∩ Icc ((n + 7) / 8) (7 * n / 8) ∧
      A.card ^ 2 ≤ n ∧ n ≤ (10 * J.card) ^ 2 ∧ J.card * d ≤ n / 10000 ∧
      (∀ j, Function.Injective (f j)) ∧
      (∀ j : J, (∀ v, (T j).Adj (leaf j) v ↔ v = root j) ∧
        f j (leaf j) ∈ A ∧ f j (root j) ∈ A ∧
        (∀ v, v ≠ leaf j → v ≠ root j → f j v ∉ A)) ∧
      (∀ j k : J, j ≠ k → Disjoint ((T j).map (f j)).edgeSet ((T k).map (f k)).edgeSet) ∧
      (⨆ j : J, (T j).map (f j)) ≤ G ∧
      ∀ v, (⨆ j : J, (T j).map (f j)).degree v ≤ n / 10000 := by
  let s := n.sqrt
  let t := s / 2
  have hs : 10000 * (d + 1) ≤ s := Nat.le_sqrt'.mpr hn
  have hss : s * s ≤ n := Nat.sqrt_le n
  have hts : t ≤ s := Nat.div_le_self _ _
  have htd : 10000 * (t * d) ≤ n := by
    have hsd : 10000 * d ≤ s := by omega
    calc
      10000 * (t * d) = (10000 * d) * t := by ac_rfl
      _ ≤ s * s := Nat.mul_le_mul hsd hts
      _ ≤ n := hss
  have htA : 1000 * t ≤ n := (Nat.mul_le_mul (show 1000 ≤ s by omega) hts).trans hss
  have htn : t * d ≤ n / 10000 := (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [Nat.mul_comm] using htd)
  have hn' : 1000 ≤ n := by omega
  have htband : t ≤ (S ∩ Icc ((n + 7) / 8) (7 * n / 8)).card :=
    (show t ≤ 3 * n / 5 by omega).trans hmid
  obtain ⟨J, hJ, hJt⟩ := exists_subset_card_eq htband
  let a : Fin n := ⟨0, by omega⟩
  have htdeg : t ≤ (G.neighborFinset a).card := by
    rw [card_neighborFinset_eq_degree]
    have := hG a
    omega
  obtain ⟨B, hB, hBt⟩ := exists_subset_card_eq htdeg
  let A := insert a B
  have ha : a ∉ B := fun ha => (G.mem_neighborFinset a a).mp (hB ha) |>.ne rfl
  have hAt : A.card = t + 1 := by rw [card_insert_of_notMem ha, hBt]
  let e : J ≃ B := Fintype.equivOfCardEq (by simp [hJt, hBt])
  let b (j : J) : Fin n := (e j).val
  have hb (j : J) : b j ∈ B ∧ G.Adj a (b j) :=
    ⟨(e j).prop, (G.mem_neighborFinset a _).mp (hB (e j).prop)⟩
  have hbi : Function.Injective b := fun _ _ h => e.injective (Subtype.ext h)
  have hT' (j : J) : (T j).IsTree ∧ (T j).maxDegree ≤ d :=
    hT j (mem_inter.mp (hJ j.2)).1
  have hJmid (j : J) := mem_Icc.mp (mem_inter.mp (hJ j.2)).2
  have hleaf (j : J) : ∃ l r : Fin j.val, ∀ v, (T j).Adj l v ↔ v = r := by
    have : Nontrivial (Fin j.val) := Fin.nontrivial_iff_two_le.mpr (by have := (hJmid j).1; omega)
    obtain ⟨l, hl⟩ := (hT' j).1.exists_vert_degree_one_of_nontrivial
    obtain ⟨r, hr, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
    exact ⟨l, r, fun v => ⟨hu v, fun h => h ▸ hr⟩⟩
  choose leaf root hleaf' using hleaf
  obtain ⟨f, hfi, hfp, hfd, hfG, hfload⟩ :=
    pack_reserved Subtype.val (fun j : J => T j) leaf root G B a b ha hb hbi hG
      (by rw [hBt]; exact htA) hT' (fun j => (hJmid j).2) hleaf' (univ : Finset J)
      (by simpa [hJt] using htn)
  have hj (j : J) : j ∈ (univ : Finset J) := mem_univ _
  have hmap : (⨆ j : (univ : Finset J), (T j.val.val).map (f j.val)) =
      (⨆ j : J, (T j).map (f j)) := by
    ext u v
    simp only [iSup_adj]
    exact ⟨fun ⟨j, hj⟩ => ⟨j.val, hj⟩, fun ⟨j, h⟩ => ⟨⟨j, hj j⟩, h⟩⟩
  refine ⟨A, J, leaf, root, f, hJ, ?_, ?_, by simpa [hJt] using htn,
    fun j => hfi j (hj j), ?_, fun j k => hfd j (hj j) k (hj k), ?_, ?_⟩
  · rw [hAt]
    exact Nat.le_sqrt'.mp (show t + 1 ≤ s by omega)
  · rw [hJt]
    have h := Nat.lt_succ_sqrt' n
    change n < (s + 1) ^ 2 at h
    exact h.le.trans (Nat.pow_le_pow_left (show s + 1 ≤ 10 * t by omega) _)
  · intro j
    obtain ⟨hl, hr, hout⟩ := hfp j (hj j)
    refine ⟨hleaf' j, hl.symm ▸ mem_insert_of_mem (hb j).1, hr.symm ▸ mem_insert_self _ _, ?_⟩
    intro v hv hv'
    exact fun hvA => (mem_insert.mp hvA).elim (fun heq =>
      hv' ((hfi j (hj j)) (heq.trans hr.symm))) (hout v hv)
  · rw [← hmap]
    exact hfG
  · intro v
    have hdeg : (⨆ j : J, (T j).map (f j)).degree v =
        (⨆ j : (univ : Finset J), (T j.val.val).map (f j.val)).degree v := by
      simp only [← card_neighborFinset_eq_degree]
      congr 1
      ext w
      simp only [mem_neighborFinset, hmap]
    rw [hdeg]
    exact (hfload v).trans (by simpa [hJt] using htn)

end OMA.P_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1



theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by

  intro d hd

  exact ⟨(10000 * (d + 1)) ^ 2, fun n hn G S T =>

    OMA.P_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1.select_reserved hd hn G S T⟩
