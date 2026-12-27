import OMAReductions.R_Erdos85_erdos_85_R1_H2_R1_H1_R1

/-!
# The four-vertex deletion in Erdős 85

We prove the assigned implication for every n. For d ≥ 4 we adapt
@lastguru-net's switch from the sibling step R1.H2.R2.H1, using the
supporting lemmas from R1.H2.R2.

For d < 4 the hypotheses force d = 3. Counting two-step walks gives
M ≥ 14, and a four-regular example on 15 vertices gives M ≤ 15 by
minimality. Explicit graphs settle the remaining orders 10 and 11.H1. We use its regular triangular case
directly, with the supporting lemmas from R1.H2.R2.

The switch deletes the center, a matched pair in its neighborhood and
one endpoint of another pair. The surviving partner needs one new edge.
Adding this edge and removing the middle edges of all new four-cycles
costs at most one edge at each of the previously untouched vertices.

Source: https://www.erdosproblems.com/85
-/

-- Step Erdos85.erdos_85.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos85.erdos_85.R1.H2.R1.H1.R1
-- Credit: @winsid96

namespace FourCut85

open SimpleGraph Finset
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cd0b53b8081d2b08ac6dc3d3bf7e01c52b9261ca/reductions/Erdos85.erdos_85.R1.H2.R2.lean
-- Credit: @lastguru-net.
-- The common-neighbor lemma is from @desenyon.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ec680b8668bded56413ca6a33474d7518c5a700d/reductions/Erdos85.erdos_85.R1.lean
lemma sw_unique_common {V : Type*} (G : SimpleGraph V) (hG : ¬ cycleGraph 4 ⊑ G)
    {v x a b : V} (hvx : v ≠ x) (hva : G.Adj v a) (hxa : G.Adj x a)
    (hvb : G.Adj v b) (hxb : G.Adj x b) : a = b := by
  by_contra hab
  let p : Fin 4 → V := ![v, a, x, b]
  have hpair : ∀ i j : Fin 4, p i = p j → i = j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [p, hvx, hvx.symm, hab, Ne.symm hab,
      hva.ne, hva.ne.symm, hxa.ne, hxa.ne.symm, hvb.ne, hvb.ne.symm, hxb.ne, hxb.ne.symm]
  apply hG
  refine ⟨⟨⟨p, ?_⟩, fun {i j} => hpair i j⟩⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact hva | exact hva.symm | exact hxa | exact hxa.symm
    | exact hvb | exact hvb.symm | exact hxb | exact hxb.symm
    | exact False.elim ((by decide : ¬ _) hij)

lemma dropped {M : ℕ} (G : SimpleGraph (Fin M)) (D : Finset (Fin M)) (w : (↑(univ \ D : Finset (Fin M)) : Set (Fin M))) :
    (G.induce (↑(univ \ D : Finset (Fin M)) : Set (Fin M))).degree w +
      (G.neighborFinset w.val ∩ D).card = G.degree w.val := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree G w.val,
    ← card_sdiff_add_card_inter (G.neighborFinset w.val) D]
  congr 1
  apply Finset.card_bij (fun z _ => z.val)
  · intro z hz
    exact mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ((mem_neighborFinset _ w z).mp hz),
      (mem_sdiff.mp z.property).2⟩
  · intro z hz u hu he
    exact Subtype.ext he
  · intro u hu
    obtain ⟨h, hd⟩ := mem_sdiff.mp hu
    exact ⟨⟨u, mem_sdiff.mpr ⟨mem_univ _, hd⟩⟩,
      (mem_neighborFinset _ _ _).mpr ((G.mem_neighborFinset _ _).mp h), rfl⟩

lemma realize {V : Type} [Fintype V] {n d : ℕ} (hc : Fintype.card V = n) (hn : 0 < n)
    (H : SimpleGraph V) (hf : ¬ cycleGraph 4 ⊑ H) (hd : ∀ w, d ≤ H.degree w) :
    ∃ G : SimpleGraph (Fin n), ¬ cycleGraph 4 ⊑ G ∧ d ≤ G.minDegree := by
  let e := (Fintype.equivFinOfCardEq hc).symm
  let G := H.comap e
  let f : G ≃g H := SimpleGraph.Iso.comap e H
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨G, fun h => hf (h.trans ⟨f.toCopy⟩), G.le_minDegree_of_forall_le_degree d ?_⟩
  intro x
  exact (hd (f x)).trans_eq (f.degree_eq x)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cd0b53b8081d2b08ac6dc3d3bf7e01c52b9261ca/proofs/Erdos85.erdos_85.R1.H2.R2.H1.lean
-- Credit: @lastguru-net.
/-- For disjoint neighborhoods of nonadjacent y and t, insert the edge yt
and remove all edges between the neighborhoods. These deletions form a matching.
Any four-cycle through yt would require one of the removed edges. -/
lemma edge_switch {V : Type} [Fintype V] (J : SimpleGraph V)
    (hf : ¬ cycleGraph 4 ⊑ J)
    (y t : V) (hne : y ≠ t) (hn : ¬ J.Adj y t)
    (hdis : ∀ z, J.Adj y z → J.Adj t z → False) :
    ∃ H : SimpleGraph V, ¬ cycleGraph 4 ⊑ H ∧ J.degree y + 1 ≤ H.degree y ∧
      (∀ w, J.degree w ≤ H.degree w + 1) ∧
      (∀ w, (∀ z, J.Adj w z → J.Adj y w → J.Adj t z → False) →
            (∀ z, J.Adj w z → J.Adj t w → J.Adj y z → False) →
            J.degree w ≤ H.degree w) := by
  classical
  let H : SimpleGraph V :=
    { Adj := fun a b => (J.Adj a b ∧ ¬(J.Adj y a ∧ J.Adj t b) ∧ ¬(J.Adj t a ∧ J.Adj y b))
          ∨ (a = y ∧ b = t) ∨ (a = t ∧ b = y)
      symm := by
        constructor
        rintro a b (⟨h, p, q⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact .inl ⟨h.symm, fun h => q h.symm, fun h => p h.symm⟩
        · exact .inr (.inr ⟨rfl, rfl⟩)
        · exact .inr (.inl ⟨rfl, rfl⟩)
      loopless := by
        constructor
        rintro a (⟨h, -, -⟩ | ⟨p, q⟩ | ⟨p, q⟩)
        · exact J.irrefl h
        · exact hne (p.symm.trans q)
        · exact hne (q.symm.trans p) }
  let : DecidableRel H.Adj := fun a b => Classical.propDecidable (H.Adj a b)
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · have no_path {z w : V} (hz : z ≠ t) (hw : w ≠ y)
        (hyz : H.Adj y z) (hzw : H.Adj z w) (htw : H.Adj t w) : False := by
      have hyz' : J.Adj y z := by
        rcases hyz with ⟨h, -, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · exact (hz h).elim
        · exact (hne h).elim
      have htw' : J.Adj t w := by
        rcases htw with ⟨h, -, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
        · exact h
        · exact (hne h.symm).elim
        · exact (hw h).elim
      rcases hzw with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact h ⟨hyz', htw'⟩
      · exact hyz'.ne h.symm
      · exact hz h
    have old {a b c d : V} (hab : H.Adj a b) (hbc : H.Adj b c)
        (hcd : H.Adj c d) (hda : H.Adj d a) (hac : a ≠ c) (hbd : b ≠ d) :
        J.Adj a b := by
      rcases hab with ⟨h, -, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact (no_path hbd.symm hac.symm hda.symm hcd.symm hbc).elim
      · exact (no_path hac.symm hbd.symm hbc hcd hda.symm).elim
    rintro ⟨p⟩
    have a := p.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 1)
    have b := p.toHom.map_adj (by decide : (cycleGraph 4).Adj 1 2)
    have c := p.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 3)
    have d := p.toHom.map_adj (by decide : (cycleGraph 4).Adj 3 0)
    have u := p.injective.ne (by decide : (0 : Fin 4) ≠ 2)
    have v := p.injective.ne (by decide : (1 : Fin 4) ≠ 3)
    exact v (sw_unique_common J hf u (old a b c d u v) (old b c d a v u.symm).symm
      (old d a b c v.symm u).symm (old c d a b u.symm v.symm))
  · have ht : t ∉ J.neighborFinset y := fun h => hn ((J.mem_neighborFinset _ _).mp h)
    have hsub : insert t (J.neighborFinset y) ⊆ H.neighborFinset y := by
      intro z hz
      apply (H.mem_neighborFinset _ _).mpr
      rcases mem_insert.mp hz with rfl | hz
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact .inl ⟨(J.mem_neighborFinset _ _).mp hz, fun h => J.irrefl h.1,
          fun h => hn h.1.symm⟩
    simpa only [card_insert_of_notMem ht, card_neighborFinset_eq_degree] using
      card_le_card hsub
  · intro w
    have lost {z : V} (hz : z ∈ J.neighborFinset w \ H.neighborFinset w) :
        J.Adj w z ∧ ((J.Adj y w ∧ J.Adj t z) ∨ (J.Adj t w ∧ J.Adj y z)) := by
      obtain ⟨h, h'⟩ := mem_sdiff.mp hz
      have hw := (J.mem_neighborFinset _ _).mp h
      refine ⟨hw, ?_⟩
      by_contra! hbad
      exact h' ((H.mem_neighborFinset _ _).mpr (.inl
        ⟨hw, fun h => hbad.1 h.1 h.2, fun h => hbad.2 h.1 h.2⟩))
    have hmatch : (J.neighborFinset w \ H.neighborFinset w).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro a ha b hb
      obtain ⟨h, ⟨p, q⟩ | ⟨p, q⟩⟩ := lost ha
      · obtain ⟨h', ⟨p', q'⟩ | ⟨p', q'⟩⟩ := lost hb
        · exact sw_unique_common J hf (show w ≠ t by rintro rfl; exact hn p) h q h' q'
        · exact (hdis w p p').elim
      · obtain ⟨h', ⟨p', q'⟩ | ⟨p', q'⟩⟩ := lost hb
        · exact (hdis w p' p).elim
        · exact sw_unique_common J hf (show w ≠ y by rintro rfl; exact hn p.symm) h q h' q'
    have hcard := card_sdiff_add_card_inter (J.neighborFinset w) (H.neighborFinset w)
    have hle : (J.neighborFinset w ∩ H.neighborFinset w).card ≤ (H.neighborFinset w).card :=
      card_le_card inter_subset_right
    rw [← J.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
    omega
  · intro w hp hq
    rw [← J.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
    apply card_le_card
    intro z hz
    have h := (J.mem_neighborFinset _ _).mp hz
    exact (H.mem_neighborFinset _ _).mpr (.inl
      ⟨h, fun p => hp z h p.1 p.2, fun q => hq z h q.1 q.2⟩)


-- Credit: @desenyon for even_selection.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ec680b8668bded56413ca6a33474d7518c5a700d/reductions/Erdos85.erdos_85.R1.lean
lemma even_selection {V : Type*} (G : SimpleGraph V)
    (T : Finset V) (matching : ∀ x ∈ T, ∀ a ∈ T, ∀ b ∈ T,
      G.Adj x a → G.Adj x b → a = b)
    (r : ℕ) (hsize : 2 * r ≤ T.card) :
    ∃ S ⊆ T, S.card = 2 * r ∧ ∀ x ∈ T, x ∉ S → ∀ y ∈ S, ¬ G.Adj x y := by
  classical
  induction r generalizing T with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨a, ha, b, hb, hab, hclosed⟩ :
        ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧
          ∀ x ∈ T, x ≠ a → x ≠ b → ¬ G.Adj x a ∧ ¬ G.Adj x b := by
      by_cases hedge : ∃ a ∈ T, ∃ b ∈ T, G.Adj a b
      · obtain ⟨a, ha, b, hb, e⟩ := hedge
        exact ⟨a, ha, b, hb, e.ne, fun x hx hxa hxb =>
          ⟨fun h => hxb (matching a ha x hx b hb h.symm e),
           fun h => hxa (matching b hb x hx a ha h.symm e.symm)⟩⟩
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
        exact ⟨a, ha, b, hb, hab, fun x hx _ _ =>
          ⟨fun h => hedge ⟨x,hx,a,ha,h⟩, fun h => hedge ⟨x,hx,b,hb,h⟩⟩⟩
    let U := (T.erase a).erase b
    have hb' : b ∈ T.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
    have hcard : U.card + 2 = T.card := by
      dsimp [U]
      rw [card_erase_of_mem hb', card_erase_of_mem ha]
      omega
    have hUT : U ⊆ T := (erase_subset ..).trans (erase_subset ..)
    obtain ⟨S, hS, hc, hs⟩ := ih U
      (fun x hx a ha b hb => matching x (hUT hx) a (hUT ha) b (hUT hb)) (by omega)
    have haS : a ∉ S := by intro h; simpa [U] using hS h
    have hbS : b ∉ S := by intro h; simpa [U] using hS h
    refine ⟨insert a (insert b S), ?_, ?_, ?_⟩
    · exact insert_subset ha (insert_subset hb (hS.trans hUT))
    · simp [hab, haS, hbS, hc, Nat.mul_succ]
    · intro x hx hxout y hy
      simp only [mem_insert, not_or] at hxout
      obtain ⟨hxa, hxb, hxs⟩ := hxout
      have hxU : x ∈ U := by simp [U, hxa, hxb, hx]
      rcases mem_insert.mp hy with rfl | hy
      · exact (hclosed x hx hxa hxb).1
      rcases mem_insert.mp hy with rfl | hy
      · exact (hclosed x hx hxa hxb).2
      · exact hs x hxU hxs y hy

/-- Delete v, x and a union of matched pairs away from y. Keep a second
neighbor t of v. Only y can lose both v and a neighbor of v. -/
lemma choose_cut {M n d : ℕ} (G : SimpleGraph (Fin M))
    (hf : ¬ cycleGraph 4 ⊑ G) (reg : G.IsRegularOfDegree (d + 1))
    (tri : ∀ v a, G.Adj v a → ∃ x, G.Adj v x ∧ G.Adj x a)
    (hlt : n < M) (hnear : M ≤ n + d) (he : Even (M - n)) :
    ∃ (v y t : Fin M) (D : Finset (Fin M)), D.card = M - n ∧ v ∈ D ∧
      (∀ a ∈ D, a = v ∨ G.Adj v a) ∧
      G.Adj v y ∧ G.Adj v t ∧ y ≠ t ∧ y ∉ D ∧ t ∉ D ∧ ¬ G.Adj y t ∧
      (∀ w, G.Adj v w → w ∉ D → w ≠ y → ∀ a ∈ D, G.Adj w a → a = v) := by
  let v : Fin M := ⟨0, by omega⟩
  let N := G.neighborFinset v
  have memN (z) : z ∈ N ↔ G.Adj v z := G.mem_neighborFinset _ _
  have sizeN : N.card = d + 1 := (G.card_neighborFinset_eq_degree v).trans (reg v)
  have link (w a b) (hw : w ∈ N) (ha : a ∈ N) (hb : b ∈ N)
      (hwa : G.Adj w a) (hwb : G.Adj w b) : a = b :=
    sw_unique_common G hf ((memN w).mp hw).ne ((memN a).mp ha) hwa ((memN b).mp hb) hwb
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < N.card by omega)
  obtain ⟨y, hvy, hyx⟩ := tri v x ((memN x).mp hx)
  have hy : y ∈ N := (memN y).mpr hvy
  let T := (N.erase x).erase y
  have hy' : y ∈ N.erase x := mem_erase.mpr ⟨hyx.ne, hy⟩
  have sizeT : T.card + 2 = N.card := by
    unfold T
    rw [card_erase_of_mem hy', card_erase_of_mem hx]
    omega
  have sub : T ⊆ N := (erase_subset ..).trans (erase_subset ..)
  obtain ⟨k, hk⟩ := he
  obtain ⟨S, hST, hsize, hcut⟩ := even_selection G T
    (fun w hw a ha b hb => link w a b (sub hw) (sub ha) (sub hb)) (k - 1) (by omega)
  have hxS : x ∉ S := fun h => ne_of_mem_erase (mem_of_mem_erase (hST h)) rfl
  have hyS : y ∉ S := fun h => ne_of_mem_erase (hST h) rfl
  have hvN : v ∉ N := fun h => G.irrefl ((memN _).mp h)
  have hvS : v ∉ S := fun h => hvN (sub (hST h))
  have hvx := (memN x).mp hx
  have hroom : 0 < (T \ S).card := by rw [card_sdiff_of_subset hST]; omega
  obtain ⟨t, ht⟩ := card_pos.mp hroom
  obtain ⟨htT, htS⟩ := mem_sdiff.mp ht
  have hty := ne_of_mem_erase htT
  have htx := ne_of_mem_erase (mem_of_mem_erase htT)
  have hvt := (memN t).mp (sub htT)
  refine ⟨v, y, t, insert v (insert x S), ?_, mem_insert_self .., ?_,
    hvy, hvt, hty.symm, ?_, ?_, ?_, ?_⟩
  · simp [hvx.ne, hvS, hxS, hsize]
    omega
  · intro a ha
    rcases mem_insert.mp ha with h | h
    · exact .inl h
    rcases mem_insert.mp h with rfl | h
    · exact .inr hvx
    exact .inr ((memN a).mp (sub (hST h)))
  · simp [hvy.ne.symm, hyx.ne, hyS]
  · simp [hvt.ne.symm, htx, htS]
  · exact fun h => htx (link y t x hy (sub htT) hx h hyx)
  · intro w hvw hw hwy a ha hwa
    have hwN := (memN w).mpr hvw
    have hwx : w ≠ x := fun e => hw (mem_insert_of_mem (mem_insert.mpr (.inl e)))
    have hwS : w ∉ S := fun h => hw (mem_insert_of_mem (mem_insert_of_mem h))
    have hwT : w ∈ T := mem_erase.mpr ⟨hwy, mem_erase.mpr ⟨hwx, hwN⟩⟩
    rcases mem_insert.mp ha with h | h
    · exact h
    rcases mem_insert.mp h with rfl | h
    · exact (hwy (link _ w y hx hwN hy hwa.symm hyx.symm)).elim
    exact (hcut w hwT hwS a h hwa).elim

/-- Count two-step walks from v, omitting the return to v.
Their endpoints are distinct and the distant vertex w is absent. -/
lemma distant_lower {M r : ℕ} (G : SimpleGraph (Fin M)) (hf : ¬ cycleGraph 4 ⊑ G)
    (reg : G.IsRegularOfDegree r) (v w : Fin M) (hne : v ≠ w)
    (far : ¬ ∃ x, G.Adj v x ∧ G.Adj x w) : r*(r-1)+2 ≤ M := by
  let N := G.neighborFinset v
  let S (x : Fin M) := (G.neighborFinset x).erase v
  have edge {x} (hx : x ∈ N) : G.Adj v x := (G.mem_neighborFinset _ _).mp hx
  have step {x y} (h : y ∈ S x) : G.Adj x y :=
    (G.mem_neighborFinset _ _).mp (mem_erase.mp h).2
  have dis : (N : Set (Fin M)).PairwiseDisjoint S := by
    intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro y hy hz
    exact (mem_erase.mp hy).1
      (sw_unique_common G hf ne (step hy) (step hz) (edge ha).symm (edge hb).symm)
  have count : (N.biUnion S).card = r*(r-1) := by
    rw [card_biUnion dis]
    have hN : N.card = r := (G.card_neighborFinset_eq_degree _).trans (reg v)
    calc
      _ = ∑ _x ∈ N, (r-1) := by
        apply sum_congr rfl
        intro x hx
        unfold S
        rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr (edge hx).symm),
          card_neighborFinset_eq_degree,reg x]
      _ = _ := by simp [hN]
  have sub : N.biUnion S ⊆ (univ.erase v).erase w := by
    intro y hy
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp hy
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨(mem_erase.mp h).1,mem_univ _⟩⟩
    rintro rfl
    exact far ⟨x,edge hx,step h⟩
  have h := card_le_card sub
  have pos : 2 ≤ M := by
    have t := card_le_card (subset_univ ({v,w} : Finset (Fin M)))
    simpa [hne] using t
  rw [count,card_erase_of_mem (mem_erase.mpr ⟨hne.symm, mem_univ _⟩),
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at h
  omega

/-- A certificate by neighbor rows. The common-neighbor test checks
each pair of rows, with no search over embeddings. -/
lemma rows {n d : ℕ} (hn : 0 < n) (s : Fin n → Finset (Fin n))
    (ir : ∀ i, i ∉ s i) (sym : ∀ i j, j ∈ s i → i ∈ s j)
    (size : ∀ i, d ≤ (s i).card)
    (codeg : ∀ i j, i ≠ j → (s i ∩ s j).card ≤ 1) : d < Erdos85.f n := by
  let G : SimpleGraph (Fin n) :=
    { Adj := fun i j => j ∈ s i
      symm := ⟨sym⟩
      loopless := ⟨ir⟩ }
  let : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _
  have eq (i : Fin n) : G.neighborFinset i = s i := by
    ext j
    exact G.mem_neighborFinset i j
  apply OMA.R_Erdos85_erdos_85_R1.lt_threshold_iff.mpr
  refine ⟨G,?_,?_⟩
  · rintro ⟨p⟩
    have edge (i j : Fin 4) (h : (cycleGraph 4).Adj i j) :
        p.toHom j ∈ s (p.toHom i) := p.toHom.map_adj h
    have u := p.injective.ne (by decide : (0:Fin 4) ≠ 2)
    have v := p.injective.ne (by decide : (1:Fin 4) ≠ 3)
    exact v (card_le_one.mp (codeg _ _ u) _
      (mem_inter.mpr ⟨edge 0 1 (by decide),edge 2 1 (by decide)⟩) _
      (mem_inter.mpr ⟨edge 0 3 (by decide),edge 2 3 (by decide)⟩))
  · have : NeZero n := ⟨hn.ne'⟩
    apply G.le_minDegree_of_forall_le_degree
    intro i
    rw [← card_neighborFinset_eq_degree,eq]
    exact size i

lemma witness10 : 3 < Erdos85.f 10 := by
  apply rows (by decide) ![{7,8,9},
    {5,6,9},
    {4,6,8},
    {4,5,7},
    {2,3,9},
    {1,3,8},
    {1,2,7},
    {0,3,6},
    {0,2,5},
    {0,1,4}]
  all_goals decide

lemma witness11 : 3 < Erdos85.f 11 := by
  apply rows (by decide) ![{1,3,7},
    {0,2,3,6},
    {1,6,8},
    {0,1,5},
    {7,8,9},
    {3,9,10},
    {1,2,10},
    {0,4,10},
    {2,4,9},
    {4,5,8},
    {5,6,7}]
  all_goals decide

lemma witness15 : 4 < Erdos85.f 15 := by
  apply rows (by decide) ![{1,2,11,14},
    {0,2,8,13},
    {0,1,5,12},
    {4,5,10,13},
    {3,5,7,14},
    {2,3,4,12},
    {7,8,9,12},
    {4,6,8,14},
    {1,6,7,13},
    {6,10,11,12},
    {3,9,11,13},
    {0,9,10,14},
    {2,5,6,9},
    {1,3,8,10},
    {0,4,7,11}]
  all_goals decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cd0b53b8081d2b08ac6dc3d3bf7e01c52b9261ca/proofs/Erdos85.erdos_85.R1.H2.R2.H1.lean
-- Credit: @lastguru-net for the switch and the degree estimates below.
/-- Apply the switch directly to a regular triangular witness. -/
theorem cut {n M d : ℕ} (G : SimpleGraph (Fin M)) (hf : ¬ cycleGraph 4 ⊑ G)
    (reg : G.IsRegularOfDegree (d+1))
    (tri : ∀ v a, G.Adj v a → ∃ x, G.Adj v x ∧ G.Adj x a)
    (hn : 0 < n) (hlt : n < M) (hnear : M ≤ n+d) (he : Even (M-n)) :
    d < Erdos85.f n := by
  obtain ⟨v, y, t, D, hc, hv, hD, hvy, hvt, hyt, hy, ht, hnon, hcut⟩ :=
    choose_cut G hf reg tri hlt hnear he
  let R := univ \ D
  let U := (↑R : Set (Fin M))
  have cardU : Fintype.card U = n := by
    change Fintype.card (↥R) = n
    rw [Fintype.card_coe, show R = univ \ D from rfl, card_sdiff_of_subset (subset_univ D),
      card_univ, Fintype.card_fin, hc]
    omega
  have kept (w : U) : w.val ∉ D := (mem_sdiff.mp w.property).2
  have notV (w : U) : w.val ≠ v := fun h => kept w (h.symm ▸ hv)
  let Y : U := ⟨y, mem_sdiff.mpr ⟨mem_univ _, hy⟩⟩
  let T : U := ⟨t, mem_sdiff.mpr ⟨mem_univ _, ht⟩⟩
  let J := G.induce U
  have hfree : ¬ cycleGraph 4 ⊑ J := by
    let emb : J ↪g G := SimpleGraph.Embedding.comap (.subtype (· ∈ U)) G
    exact fun h => hf (h.trans ⟨emb.toCopy⟩)
  have dis (z : U) (e : J.Adj Y z) (f : J.Adj T z) : False :=
    notV z (sw_unique_common G hf hyt e f hvy.symm hvt.symm)
  obtain ⟨H, Hfree, Hgain, Hloss, Hsame⟩ :=
    edge_switch J hfree Y T (fun h => hyt (congrArg Subtype.val h)) hnon dis
  -- In the induced graph the only possible two-edge loss occurs at y.
  have balance (w : U) :
      J.degree w + (G.neighborFinset w.val ∩ D).card = d + 1 :=
    (dropped G D w).trans (reg w.val)
  have atMostOne (w : U) :
      ((G.neighborFinset w.val ∩ D).erase v).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨hav, ha'⟩ := mem_erase.mp ha
    obtain ⟨hbv, hb'⟩ := mem_erase.mp hb
    obtain ⟨hwa, haD⟩ := mem_inter.mp ha'
    obtain ⟨hwb, hbD⟩ := mem_inter.mp hb'
    exact sw_unique_common G hf (notV w)
      ((G.mem_neighborFinset _ _).mp hwa) ((hD a haD).resolve_left hav)
      ((G.mem_neighborFinset _ _).mp hwb) ((hD b hbD).resolve_left hbv)
  have base (w : U) (hw : w ≠ Y) : d ≤ J.degree w := by
    have le : (G.neighborFinset w.val ∩ D).card ≤ 1 := by
      by_cases hwv : G.Adj v w.val
      · have only (a) (ha : a ∈ G.neighborFinset w.val ∩ D) : a = v :=
          hcut w.val hwv (kept w) (fun e => hw (Subtype.ext e)) a
            (mem_inter.mp ha).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp ha).1)
        exact card_le_one.mpr (fun a ha b hb => (only a ha).trans (only b hb).symm)
      · have hv' : v ∉ G.neighborFinset w.val ∩ D := fun h =>
          hwv ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1).symm
        simpa only [erase_eq_of_notMem hv'] using atMostOne w
    have := balance w
    omega
  -- A vertex on an edge removed by the switch had lost nothing in the cut.
  have full (w z : U) (p q : Fin M) (hvp : G.Adj v p) (hvq : G.Adj v q)
      (hp : p ∉ D) (hpq : ¬ G.Adj p q)
      (hwz : J.Adj w z) (hpw : G.Adj p w.val) (hqz : G.Adj q z.val) :
      d + 1 ≤ J.degree w := by
    have hwq : w.val ≠ q := fun h => hpq (h ▸ hpw)
    have hwv : ¬ G.Adj w.val v := fun h =>
      notV z (sw_unique_common G hf hwq hwz hqz h hvq.symm)
    have empty : G.neighborFinset w.val ∩ D = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨ha', haD⟩ := mem_inter.mp ha
      have hwa := (G.mem_neighborFinset _ _).mp ha'
      rcases hD a haD with rfl | hva
      · exact hwv hwa
      · have e := sw_unique_common G hf (notV w) hwa hva hpw.symm hvp
        exact hp (e ▸ haD)
    have h := balance w
    rw [empty, card_empty, Nat.add_zero] at h
    exact h.ge
  apply OMA.R_Erdos85_erdos_85_R1.lt_threshold_iff.mpr
  refine realize cardU hn H Hfree ?_
  intro w
  by_cases hw : w = Y
  · subst w
    have hv' : v ∈ G.neighborFinset Y.val ∩ D :=
      mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hvy.symm, hv⟩
    have h := atMostOne Y
    rw [card_erase_of_mem hv'] at h
    apply le_trans _ Hgain
    change d ≤ J.degree Y + 1
    have := balance Y
    omega
  by_cases h : d + 1 ≤ J.degree w
  · exact Nat.le_of_succ_le_succ (h.trans (Hloss w))
  exact (base w hw).trans (Hsame w
    (fun z hz e f => h (full w z y t hvy hvt hy hnon hz e f))
    (fun z hz e f => h (full w z t y hvt hvy ht (fun h' => hnon h'.symm) hz e f)))

end FourCut85

theorem OMA.solution : OMA.R_Erdos85_erdos_85_R1_H2_R1_H1_R1.H1 := by
  refine ⟨0,?_⟩
  intro n _ d M eqM earlier hlt near he odd high first structureOf
  obtain ⟨G,hf,hg⟩ := OMA.R_Erdos85_erdos_85_R1.lt_threshold_iff.mp high
  obtain ⟨reg,tri,_,u,v,hne,_,far,_⟩ := structureOf G hf hg
  obtain ⟨j,hj,_⟩ := earlier
  by_cases hd : 4 ≤ d
  · exact FourCut85.cut G hf reg tri (by omega) hlt (by omega) he
  obtain ⟨k,hk⟩ := odd
  have e : d = 3 := by omega
  subst e
  have low := FourCut85.distant_lower G hf reg u v hne far
  have hi : M ≤ 15 := by
    by_contra! bad
    exact FourCut85.witness15.not_ge (first 15 bad)
  rcases (show n = 10 ∨ n = 11 by omega) with rfl | rfl
  · exact FourCut85.witness10
  · exact FourCut85.witness11
