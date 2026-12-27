import OMAReductions.R_Erdos626_erdos_626_variants_h_even_conjecture_R2_H2_R1

/-! A Moore bound by counting short paths in a minimal non-colorable set. -/
open SimpleGraph Finset

private lemma coreSet {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hk : 0 < k)
    (h : (k : ℕ∞) < G.chromaticNumber) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ ∀ x ∈ S,
      k ≤ (S.filter fun y => G.Adj y x).card := by
  classical
  let good := fun S : Finset (Fin n) => ∃ f : Fin n → Fin k,
    ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → f a ≠ f b
  have bad : ¬ good univ := by
    rintro ⟨f, hf⟩
    exact h.not_ge (Colorable.chromaticNumber_le (G := G) (n := k)
      ⟨Coloring.mk f fun {a b} hab => hf a (mem_univ _) b (mem_univ _) hab⟩)
  obtain ⟨S, hs, hmin⟩ := (univ.filter fun s => ¬ good s).exists_min_image
    Finset.card ⟨univ, mem_filter.mpr ⟨mem_univ _, bad⟩⟩
  have hn := (mem_filter.mp hs).2
  refine ⟨S, ?_, ?_⟩
  · by_contra he
    rw [not_nonempty_iff_eq_empty.mp he] at hn
    exact hn ⟨fun _ => ⟨0, hk⟩, by simp⟩
  intro x hx
  have prev : good (S.erase x) := by
    by_contra hb
    exact (card_erase_lt_of_mem hx).not_ge
      (hmin _ (mem_filter.mpr ⟨mem_univ _, hb⟩))
  obtain ⟨f, hf⟩ := prev
  by_contra! small
  let T := S.filter fun y => G.Adj y x
  obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card
    (show (T.image f).card < (univ : Finset (Fin k)).card by
      rw [card_univ, Fintype.card_fin]
      exact card_image_le.trans_lt small)
  have diff : ∀ y ∈ S, G.Adj y x → f y ≠ i :=
    fun y hy hyx e => hi (mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, hyx⟩, e⟩)
  apply hn
  refine ⟨fun y => if y = x then i else f y, ?_⟩
  intro a ha b hb hab
  dsimp only
  split_ifs with ea eb eb
  · exact (hab.ne (ea.trans eb.symm)).elim
  · subst a
    exact (diff b hb hab.symm).symm
  · subst b
    exact diff a ha hab
  · exact hf a (mem_erase.mpr ⟨ea, ha⟩) b (mem_erase.mpr ⟨eb, hb⟩) hab

private lemma growth {n r d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hg : ((r + r : ℕ) : ℕ∞) < G.egirth)
    (S : Finset (Fin n)) (hs : S.Nonempty)
    (hd : ∀ x ∈ S, d + r ≤ (S.filter fun y => G.Adj y x).card) :
    d ^ r ≤ n := by
  classical
  obtain ⟨z, hz⟩ := hs
  let L := fun i : ℕ => S.filter fun x =>
    ∃ p : G.Walk x z, p.IsPath ∧ p.length = i
  have bound : ∀ i ≤ r, d ^ i ≤ (L i).card := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [pow_zero]
      exact card_pos.mpr ⟨z, mem_filter.mpr ⟨hz, .intro .nil (by simp)⟩⟩
    | succ i ih =>
      intro hi
      let E := fun x => S.filter fun y => ∃ p : G.Walk x z,
        p.IsPath ∧ p.length = i ∧ G.Adj y x ∧ y ∉ p.support
      have big : ∀ x ∈ L i, d ≤ (E x).card := by
        intro x hx
        obtain ⟨xs, p, hp, hl⟩ := mem_filter.mp hx
        let T := S.filter fun y => G.Adj y x
        have ht : d + r ≤ T.card := hd x xs
        have hlen := p.support.toFinset_card_le
        rw [Walk.length_support, hl] at hlen
        refine le_trans (show d ≤ T.card - p.support.toFinset.card by omega)
          ((le_card_sdiff _ _).trans (card_le_card ?_))
        intro y hy
        obtain ⟨hyt, hny⟩ := mem_sdiff.mp hy
        obtain ⟨ys, hyx⟩ := mem_filter.mp hyt
        exact mem_filter.mpr ⟨ys, p, hp, hl, hyx, by simpa using hny⟩
      have dis : (↑(L i) : Set (Fin n)).PairwiseDisjoint E := by
        intro x _ w _ hne
        apply Finset.disjoint_left.mpr
        intro y hy hy'
        obtain ⟨_, p, hp, hl, a, ha⟩ := mem_filter.mp hy
        obtain ⟨_, q, hq, hm, b, hb⟩ := mem_filter.mp hy'
        have ne : Walk.cons a p ≠ Walk.cons b q := by
          intro e
          apply hne
          simpa using congrArg (fun t : G.Walk y z => t.getVert 1) e
        obtain ⟨_, _, _, c, hc, hcl⟩ :=
          (hp.cons ha).exists_isCycle_length_le_add_of_ne (hq.cons hb) ne
        rw [Walk.length_cons, Walk.length_cons, hl, hm] at hcl
        exact hg.not_ge ((egirth_le_length hc).trans
          (Nat.cast_le.mpr (by omega)))
      have sub : (L i).biUnion E ⊆ L (i + 1) := by
        intro y hy
        obtain ⟨x, _, he⟩ := mem_biUnion.mp hy
        obtain ⟨ys, p, hp, hl, a, ha⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨ys, Walk.cons a p, hp.cons ha, by simp [hl]⟩
      refine le_trans ?_ (card_le_card sub)
      rw [card_biUnion dis, pow_succ]
      refine (Nat.mul_le_mul_right d (ih (by omega))).trans ?_
      simpa using (sum_le_sum big : (∑ _x ∈ L i, d) ≤ ∑ x ∈ L i, (E x).card)
  exact (bound r le_rfl).trans (by simpa using (card_le_univ (L r)))

theorem OMA.solution :
    OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R2_H2_R1.H3 := by
  classical
  rintro m ⟨r, rfl⟩ hm
  refine ⟨(r + 2) ^ (r + r), ?_⟩
  intro n c G hg hc
  have cn : c ≤ n := by
    have h := G.chromaticNumber_le_card
    rw [hc, Fintype.card_fin] at h
    exact_mod_cast h
  by_cases hn : n = 0
  · have hc0 : c = 0 := by omega
    rw [hc0, zero_pow (show r + r ≠ 0 by omega)]
    exact Nat.zero_le _
  by_cases small : c ≤ r + 2
  · exact (Nat.pow_le_pow_left small _).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have lt : ((c - 1 : ℕ) : ℕ∞) < G.chromaticNumber := by
    rw [hc, Nat.cast_lt]
    omega
  obtain ⟨S, hs, hd⟩ := coreSet G (by omega) lt
  let d := c - 1 - r
  have bd : d ^ r ≤ n := growth G hg S hs fun x hx =>
    le_trans (by unfold d; omega) (hd x hx)
  have cd : c ≤ (r + 2) * d := by
    have dp : 1 ≤ d := by unfold d; omega
    have eq : c = d + r + 1 := by unfold d; omega
    nlinarith
  refine (Nat.pow_le_pow_left cd _).trans ?_
  rw [mul_pow, pow_add d, sq n]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul bd bd)
