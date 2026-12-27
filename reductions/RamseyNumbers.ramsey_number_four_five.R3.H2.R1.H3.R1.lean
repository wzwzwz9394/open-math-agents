import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1
import Mathlib.Data.Fin.Embedding

-- Credit: @MonMothma1ABY
-- Source: https://users.cecs.anu.edu.au/~bdm/papers/r45.pdf
-- Source: https://arxiv.org/abs/2404.01761

/-!
# The degree twelve gluing problem for R(4,5)

McKay and Radziszowski, Table 1 and Section 3, give the class count and
the gluing method. See also Gauthier and Brown, Sections 3–5. We transpose
the incidence matrix, so a column records the neighbors in the triangle-free
side A of one vertex of B. We normalize both labelings independently.

H1 asks for coverage by twelve explicit representatives. Bit zero in a mask
describes edge (0,1), followed by the other pairs i < j in lexicographic order.
To regenerate the list start at the empty graph and add one vertex at a time.
Its neighbors must be independent, number at most four and meet every existing
independent four-set. Minimize the sequence of bits read from low to high over
all relabelings and discard duplicate strings after each step. The positive
order counts through twelve are 1, 2, 3, 7, 13, 32, 71, 179, 290, 313, 105, 12.
Only the stated coverage is assumed. Uniqueness is immaterial.

H2 to H4 are finite exclusion tests for four masks each. In every test
the columns are sorted by their binary codes, allowing repeats. A private
rectangle forces each retained row to have a nonneighbor outside the column.
A second bound uses the triangle-free neighborhood of the column vertex.
The final five conditions are local tests on one column, pairs and triples.
This implication leaves all four certificate problems open.
-/

open RamseyNumbers SimpleGraph Finset

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H3_R1

namespace Incidence

/-- Reading the rectangles by columns gives constraints on single columns and
on pairs or triples of columns indexed by cliques in either color. -/
lemma columns (A B : SimpleGraph (Fin 12)) (D C : Fin 12 → Finset (Fin 12))
    (hc : ∀ i j, i ∈ C j ↔ j ∈ D i)
    (hit : ∀ (S T : Finset (Fin 12)),
      Aᶜ.IsClique ↑S → Bᶜ.IsClique ↑T → 5 ≤ S.card + T.card →
      ∃ i ∈ S, ∃ j ∈ T, j ∈ D i)
    (no : ¬ ∃ (S T : Finset (Fin 12)),
      A.IsClique ↑S ∧ B.IsClique ↑T ∧ 4 ≤ S.card + T.card ∧ ∀ i ∈ S, T ⊆ D i) :
    (∀ j S, Aᶜ.IsNClique 4 S → ∃ i ∈ S, i ∈ C j) ∧
    (∀ y z, Bᶜ.Adj y z → ∀ S, Aᶜ.IsNClique 3 S → ∃ i ∈ S, i ∈ C y ∪ C z) ∧
    (∀ y z, B.Adj y z → A.IsIndepSet ↑(C y ∩ C z)) ∧
    (∀ T, Bᶜ.IsNClique 3 T → A.IsClique ↑(univ \ T.biUnion C)) ∧
    (∀ T, B.IsNClique 3 T → ∀ i, ∃ j ∈ T, i ∉ C j) := by
  have pair (G : SimpleGraph (Fin 12)) {x y} (e : G.Adj x y) :
      G.IsClique (↑({x, y} : Finset (Fin 12))) := by
    rw [coe_insert, coe_singleton, isClique_pair]
    exact fun _ => e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j S hs
    obtain ⟨i, hi, k, hk, he⟩ := hit S {j} hs.isClique (by simp) (by simp [hs.card_eq])
    obtain rfl := mem_singleton.mp hk
    exact ⟨i, hi, (hc i _).mpr he⟩
  · intro y z e S hs
    obtain ⟨i, hi, j, hj, he⟩ := hit S {y, z} hs.isClique (pair _ e)
      (by simp [hs.card_eq, e.ne])
    refine ⟨i, hi, mem_union.mpr ?_⟩
    have h := (hc i j).mpr he
    rcases mem_insert.mp hj with rfl | hj
    · exact Or.inl h
    · obtain rfl := mem_singleton.mp hj
      exact Or.inr h
  · intro y z e i hi k hk hne a
    apply no
    refine ⟨{i, k}, {y, z}, pair _ a, pair _ e, by simp [hne, e.ne], ?_⟩
    intro u hu j hj
    have row : u ∈ C y ∩ C z := by
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact hi
      · exact hk
    apply (hc u j).mp
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact (mem_inter.mp row).1
    · exact (mem_inter.mp row).2
  · intro T ht i hi k hk hne
    by_contra h
    have e : Aᶜ.Adj i k := ⟨hne, h⟩
    obtain ⟨u, hu, j, hj, he⟩ := hit {i, k} T (pair _ e) ht.isClique
      (by simp [hne, ht.card_eq])
    have member : u ∈ T.biUnion C := mem_biUnion.mpr ⟨j, hj, (hc u j).mpr he⟩
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact (mem_sdiff.mp hi).2 member
    · exact (mem_sdiff.mp hk).2 member
  · intro T ht i
    by_contra! h
    apply no
    refine ⟨{i}, T, by simp, ht.isClique, by simp [ht.card_eq], ?_⟩
    intro u hu j hj
    obtain rfl := mem_singleton.mp hu
    exact (hc _ j).mp (h j hj)

end Incidence

namespace Incidence

/-- A private rectangle has at least two rows. Its other rows are omitted
by this column and are nonneighbors of the retained row. Ramsey's bound on
nine vertices then rules out both small columns and singleton omissions. -/
lemma bounds (r : IsGraphRamsey 9 3 4)
    (A B : SimpleGraph (Fin 12)) (D C : Fin 12 → Finset (Fin 12))
    (hc : ∀ i j, i ∈ C j ↔ j ∈ D i)
    (ha : A.CliqueFree 3) (ha' : Aᶜ.CliqueFree 5) (hb' : Bᶜ.CliqueFree 4)
    (critical : ∀ i, ∀ j ∈ D i, ∃ (S T : Finset (Fin 12)),
      Aᶜ.IsClique ↑S ∧ Bᶜ.IsClique ↑T ∧ 5 ≤ S.card + T.card ∧ i ∈ S ∧ j ∈ T ∧
      ∀ u ∈ S, ∀ v ∈ T, v ∈ D u → u = i ∧ v = j)
    (hit : ∀ j S, Aᶜ.IsNClique 4 S → ∃ i ∈ S, i ∈ C j) :
    ∀ j, 4 ≤ (C j).card ∧ (C j).card ≤ 10 ∧
      ∀ i ∈ C j, ∃ u, u ∉ C j ∧ Aᶜ.Adj i u := by
  have four (X : Finset (Fin 12)) (hx : 9 ≤ X.card) :
      ∃ S ⊆ X, Aᶜ.IsNClique 4 S := by
    obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
      (α := Fin 9) (s := X) (by simpa using hx)
    let H := A.comap f
    let e : H ↪g A := SimpleGraph.Embedding.comap f A
    let ec : Hᶜ ↪g Aᶜ := SimpleGraph.Embedding.complEquiv e
    by_contra absent
    apply r H
    refine ⟨CliqueFree.comap e.isContained ha, ?_⟩
    intro T ht
    apply absent
    refine ⟨T.map f, ?_, ?_, (card_map _).trans ht.card_eq⟩
    · intro x h
      obtain ⟨i, _, rfl⟩ := mem_map.mp h
      exact hf ⟨i, rfl⟩
    · intro x hx' y hy hxy
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx'
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact ec.map_adj_iff.mpr (ht.isClique hi hj (fun h => hxy (congrArg f h)))
  intro j
  have outside (i) (hi : i ∈ C j) : ∃ u, u ∉ C j ∧ Aᶜ.Adj i u := by
    obtain ⟨S, T, hs, ht, sz, hsi, htj, unique⟩ := critical i j ((hc i j).mp hi)
    have small : T.card < 4 := by
      by_contra! h
      exact hb'.mono h T ⟨ht, rfl⟩
    have pos : 0 < (S.erase i).card := by rw [card_erase_of_mem hsi]; omega
    obtain ⟨u, hu⟩ := card_pos.mp pos
    obtain ⟨hne, hu'⟩ := mem_erase.mp hu
    exact ⟨u, fun h => hne (unique u hu' j htj ((hc u j).mp h)).1, hs hsi hu' hne.symm⟩
  have size : (univ \ C j).card = 12 - (C j).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  refine ⟨?_, ?_, outside⟩
  · by_contra! h
    obtain ⟨S, sub, hs⟩ := four (univ \ C j) (by omega)
    obtain ⟨i, hi, hmem⟩ := hit j S hs
    exact (mem_sdiff.mp (sub hi)).2 hmem
  · by_contra! h
    obtain ⟨S, sub, hs⟩ := four (C j) (by omega)
    have one : (univ \ C j).card ≤ 1 := by omega
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < S.card by rw [hs.card_eq]; decide)
    obtain ⟨u, hu, _⟩ := outside i (sub hi)
    apply ha' _ (hs.insert (a := u) ?_)
    intro w hw
    obtain ⟨v, hv, edge⟩ := outside w (sub hw)
    have eq : v = u := card_le_one.mp one v (mem_sdiff.mpr ⟨mem_univ _, hv⟩)
      u (mem_sdiff.mpr ⟨mem_univ _, hu⟩)
    exact eq ▸ edge.symm

end Incidence

namespace Incidence

/-- The neighbors of a vertex on the second side form a triangle-free
graph with no independent five-set, so there are at most thirteen. -/
lemma column_degree (r : IsGraphRamsey 14 3 5)
    (A B : SimpleGraph (Fin 12)) [DecidableRel B.Adj] (D C : Fin 12 → Finset (Fin 12))
    (hc : ∀ i j, i ∈ C j ↔ j ∈ D i)
    (hit : ∀ (S T : Finset (Fin 12)),
      Aᶜ.IsClique ↑S → Bᶜ.IsClique ↑T → 5 ≤ S.card + T.card →
      ∃ i ∈ S, ∃ j ∈ T, j ∈ D i)
    (no : ¬ ∃ (S T : Finset (Fin 12)),
      A.IsClique ↑S ∧ B.IsClique ↑T ∧ 4 ≤ S.card + T.card ∧ ∀ i ∈ S, T ⊆ D i) :
    ∀ j, B.degree j + (C j).card ≤ 13 := by
  let edge : (Fin 12 ⊕ Fin 12) → (Fin 12 ⊕ Fin 12) → Prop
    | .inl i, .inl k => A.Adj i k
    | .inr j, .inr l => B.Adj j l
    | .inl i, .inr j => j ∈ D i
    | .inr j, .inl i => j ∈ D i
  let G : SimpleGraph (Fin 12 ⊕ Fin 12) :=
    { Adj := edge
      symm := ⟨by
        rintro (i | j) (k | l) h
        · exact (show A.Adj i k from h).symm
        · exact h
        · exact h
        · exact (show B.Adj j l from h).symm⟩
      loopless := ⟨by
        rintro (i | j) h
        · exact (show A.Adj i i from h).ne rfl
        · exact (show B.Adj j j from h).ne rfl⟩ }
  have h4 : G.CliqueFree 4 := by
    intro U hU
    apply no
    refine ⟨U.toLeft, U.toRight, ?_, ?_, ?_, ?_⟩
    · intro i hi k hk ne
      exact hU.isClique (mem_toLeft.mp hi) (mem_toLeft.mp hk) (fun eq => ne (Sum.inl.inj eq))
    · intro j hj l hl ne
      exact hU.isClique (mem_toRight.mp hj) (mem_toRight.mp hl) (fun eq => ne (Sum.inr.inj eq))
    · rw [card_toLeft_add_card_toRight, hU.card_eq]
    · intro i hi j hj
      exact hU.isClique (mem_toLeft.mp hi) (mem_toRight.mp hj) (by simp)
  have h5 : Gᶜ.CliqueFree 5 := by
    intro U hU
    have left : Aᶜ.IsClique ↑U.toLeft := by
      intro i hi k hk ne
      exact ⟨ne, (hU.isClique (mem_toLeft.mp hi) (mem_toLeft.mp hk)
        (fun eq => ne (Sum.inl.inj eq))).2⟩
    have right : Bᶜ.IsClique ↑U.toRight := by
      intro j hj l hl ne
      exact ⟨ne, (hU.isClique (mem_toRight.mp hj) (mem_toRight.mp hl)
        (fun eq => ne (Sum.inr.inj eq))).2⟩
    obtain ⟨i, hi, j, hj, adj⟩ := hit _ _ left right
      (by rw [card_toLeft_add_card_toRight, hU.card_eq])
    exact (hU.isClique (mem_toLeft.mp hi) (mem_toRight.mp hj) (by simp)).2 adj
  intro j
  by_contra! h
  let W := (C j).disjSum (B.neighborFinset j)
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin 14) (s := W) (by
      rw [Fintype.card_fin, show W = _ from rfl, card_disjSum, card_neighborFinset_eq_degree]
      omega)
  have neighbors (i : Fin 14) : G.Adj (.inr j) (f i) := by
    have hw : f i ∈ W := hf ⟨i,rfl⟩
    generalize f i = x at hw ⊢
    cases x with
    | inl u => exact (hc u j).mp (inl_mem_disjSum.mp hw)
    | inr v => exact (B.mem_neighborFinset _ _).mp (inr_mem_disjSum.mp hw)
  let H := G.comap f
  let e : H ↪g G := SimpleGraph.Embedding.comap f G
  apply r H
  refine ⟨?_, CliqueFree.comap (SimpleGraph.Embedding.complEquiv e).isContained h5⟩
  intro T hT
  have hmap : G.IsNClique 3 (T.map f) := by
    refine ⟨?_, (card_map _).trans hT.card_eq⟩
    intro x hx y hy ne
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
    exact hT.isClique hu hv (fun eq => ne (congrArg f eq))
  apply h4 _ (hmap.insert (a := .inr j) ?_)
  intro y hy
  obtain ⟨i, _, rfl⟩ := mem_map.mp hy
  exact neighbors i

end Incidence

/-- Transport a clique, allowing either adjacency relation. -/
lemma send {A B : SimpleGraph (Fin 12)} (e : Equiv.Perm (Fin 12))
    (h : ∀ x y, A.Adj x y → B.Adj (e x) (e y))
    {S : Finset (Fin 12)} (s : A.IsClique ↑S) :
    B.IsClique ↑(S.map e.toEmbedding) := by
  intro x hx y hy ne
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
  exact h a b (s ha hb (fun eq => ne (congrArg e eq)))

lemma forward (A : SimpleGraph (Fin 12)) (e : Equiv.Perm (Fin 12))
    {S : Finset (Fin 12)} (s : (A.comap e)ᶜ.IsClique ↑S) :
    Aᶜ.IsClique ↑(S.map e.toEmbedding) :=
  send (A := (A.comap e)ᶜ) (B := Aᶜ) e (fun _ _ h => ⟨e.injective.ne h.1, h.2⟩) s

lemma backward (A : SimpleGraph (Fin 12)) (e : Equiv.Perm (Fin 12))
    {S : Finset (Fin 12)} (s : Aᶜ.IsClique ↑S) :
    (A.comap e)ᶜ.IsClique ↑(S.map e.symm.toEmbedding) := by
  refine send (A := Aᶜ) (B := (A.comap e)ᶜ) e.symm (fun x y h => ⟨e.symm.injective.ne h.1, ?_⟩) s
  change ¬ A.Adj (e (e.symm x)) (e (e.symm y))
  simpa only [Equiv.apply_symm_apply] using h.2

/-- Simultaneously renumber the two graphs. Private rectangles survive the
permutations, since both maps preserve sizes and reflect incidence. -/
lemma reorder (A B : SimpleGraph (Fin 12)) (D : Fin 12 → Finset (Fin 12))
    (miss : ∀ i, ∃ T, Bᶜ.IsNClique 3 T ∧ Disjoint T (D i))
    (hit : ∀ (S T : Finset (Fin 12)),
      Aᶜ.IsClique ↑S → Bᶜ.IsClique ↑T → 5 ≤ S.card + T.card →
      ∃ i ∈ S, ∃ j ∈ T, j ∈ D i)
    (crit : ∀ i, ∀ j ∈ D i, ∃ (S T : Finset (Fin 12)),
      Aᶜ.IsClique ↑S ∧ Bᶜ.IsClique ↑T ∧ 5 ≤ S.card + T.card ∧ i ∈ S ∧ j ∈ T ∧
      ∀ u ∈ S, ∀ v ∈ T, v ∈ D u → u = i ∧ v = j)
    (no : ¬ ∃ (S T : Finset (Fin 12)),
      A.IsClique ↑S ∧ B.IsClique ↑T ∧ 4 ≤ S.card + T.card ∧ ∀ i ∈ S, T ⊆ D i)
    (e f : Equiv.Perm (Fin 12)) (P : Fin 12 → Finset (Fin 12))
    (hp : ∀ i j, j ∈ P i ↔ f j ∈ D (e i)) :
    let X := A.comap e
    let Y := B.comap f
    (∀ i, ∃ T, Yᶜ.IsNClique 3 T ∧ Disjoint T (P i)) ∧
    (∀ (S T : Finset (Fin 12)),
      Xᶜ.IsClique ↑S → Yᶜ.IsClique ↑T → 5 ≤ S.card + T.card →
      ∃ i ∈ S, ∃ j ∈ T, j ∈ P i) ∧
    (∀ i, ∀ j ∈ P i, ∃ (S T : Finset (Fin 12)),
      Xᶜ.IsClique ↑S ∧ Yᶜ.IsClique ↑T ∧ 5 ≤ S.card + T.card ∧ i ∈ S ∧ j ∈ T ∧
      ∀ u ∈ S, ∀ v ∈ T, v ∈ P u → u = i ∧ v = j) ∧
    ¬ ∃ (S T : Finset (Fin 12)),
      X.IsClique ↑S ∧ Y.IsClique ↑T ∧ 4 ≤ S.card + T.card ∧ ∀ i ∈ S, T ⊆ P i := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨T, ht, hd⟩ := miss (e i)
    refine ⟨T.map f.symm.toEmbedding, ⟨backward B f ht.isClique,
      (card_map _).trans ht.card_eq⟩, disjoint_left.mpr ?_⟩
    exact fun _ hj h => disjoint_left.mp hd (mem_map_equiv.mp hj) ((hp _ _).mp h)
  · intro S T hs ht h
    obtain ⟨a, ha, b, hb, hab⟩ := hit _ _ (forward A e hs) (forward B f ht)
      (by simpa only [card_map] using h)
    obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hb
    exact ⟨i, hi, j, hj, (hp i j).mpr hab⟩
  · intro i j hij
    obtain ⟨S, T, hs, ht, h, hi, hj, he⟩ := crit _ _ ((hp i j).mp hij)
    refine ⟨_, _, backward A e hs, backward B f ht, by simpa only [card_map] using h,
      mem_map_equiv.mpr hi, mem_map_equiv.mpr hj, ?_⟩
    intro u hu v hv huv
    obtain ⟨a, b⟩ := he _ (mem_map_equiv.mp hu) _ (mem_map_equiv.mp hv) ((hp u v).mp huv)
    exact ⟨e.injective a, f.injective b⟩
  · rintro ⟨S, T, hs, ht, h, he⟩
    apply no
    refine ⟨_, _, send e (fun _ _ a => a) hs, send f (fun _ _ a => a) ht,
      by simpa only [card_map] using h, ?_⟩
    intro u hu v hv
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hu
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hv
    exact (hp i j).mp (he i hi hj)

def H1 : Prop :=
  ∀ A : SimpleGraph (Fin 12), A.CliqueFree 3 → Aᶜ.CliqueFree 5 →
  ∃ (m : ℕ) (e : Equiv.Perm (Fin 12)),
    m ∈ [81824119529244544, 83749136873883520, 441793965366380288, 1300011169760347904] ++
        [1317453959662339840, 1318007976083785472, 1318025568269829888, 2317534552048994048] ++
        [2747636974580074240, 2783665771599038208, 3470315318630614784, 3606549207358572288] ∧
    ∀ i j, i < j → (A.Adj (e i) (e j) ↔
      m.testBit (i.val * (23 - i.val) / 2 + (j.val - i.val - 1)) = true)

def H2 : Prop :=
  ∀ m ∈ ([81824119529244544, 83749136873883520, 441793965366380288, 1300011169760347904] : List ℕ),
  ∀ (A B : SimpleGraph (Fin 12)) [DecidableRel B.Adj] (C : Fin 12 → Finset (Fin 12)),
    (∀ i j, i < j → (A.Adj i j ↔
      m.testBit (i.val * (23 - i.val) / 2 + (j.val - i.val - 1)) = true)) →
    B.CliqueFree 4 → Bᶜ.CliqueFree 4 →
    Monotone (fun j => ∑ i ∈ C j, (2 : ℕ) ^ i.val) →
    (∀ j, 4 ≤ (C j).card ∧ (C j).card ≤ 10 ∧
      ∀ i ∈ C j, ∃ u, u ∉ C j ∧ Aᶜ.Adj i u) →
    (∀ j, B.degree j + (C j).card ≤ 13) →
    (∀ i, ∃ T, Bᶜ.IsNClique 3 T ∧ ∀ j ∈ T, i ∉ C j) →
    (∀ j S, Aᶜ.IsNClique 4 S → ∃ i ∈ S, i ∈ C j) →
    (∀ y z, Bᶜ.Adj y z → ∀ S, Aᶜ.IsNClique 3 S → ∃ i ∈ S, i ∈ C y ∪ C z) →
    (∀ y z, B.Adj y z → A.IsIndepSet ↑(C y ∩ C z)) →
    (∀ T, Bᶜ.IsNClique 3 T → A.IsClique ↑(univ \ T.biUnion C)) →
    (∀ T, B.IsNClique 3 T → ∀ i, ∃ j ∈ T, i ∉ C j) → False

def H3 : Prop :=
  ∀ m ∈ ([1317453959662339840, 1318007976083785472, 1318025568269829888, 2317534552048994048] : List ℕ),
  ∀ (A B : SimpleGraph (Fin 12)) [DecidableRel B.Adj] (C : Fin 12 → Finset (Fin 12)),
    (∀ i j, i < j → (A.Adj i j ↔
      m.testBit (i.val * (23 - i.val) / 2 + (j.val - i.val - 1)) = true)) →
    B.CliqueFree 4 → Bᶜ.CliqueFree 4 →
    Monotone (fun j => ∑ i ∈ C j, (2 : ℕ) ^ i.val) →
    (∀ j, 4 ≤ (C j).card ∧ (C j).card ≤ 10 ∧
      ∀ i ∈ C j, ∃ u, u ∉ C j ∧ Aᶜ.Adj i u) →
    (∀ j, B.degree j + (C j).card ≤ 13) →
    (∀ i, ∃ T, Bᶜ.IsNClique 3 T ∧ ∀ j ∈ T, i ∉ C j) →
    (∀ j S, Aᶜ.IsNClique 4 S → ∃ i ∈ S, i ∈ C j) →
    (∀ y z, Bᶜ.Adj y z → ∀ S, Aᶜ.IsNClique 3 S → ∃ i ∈ S, i ∈ C y ∪ C z) →
    (∀ y z, B.Adj y z → A.IsIndepSet ↑(C y ∩ C z)) →
    (∀ T, Bᶜ.IsNClique 3 T → A.IsClique ↑(univ \ T.biUnion C)) →
    (∀ T, B.IsNClique 3 T → ∀ i, ∃ j ∈ T, i ∉ C j) → False

def H4 : Prop :=
  ∀ m ∈ ([2747636974580074240, 2783665771599038208, 3470315318630614784, 3606549207358572288] : List ℕ),
  ∀ (A B : SimpleGraph (Fin 12)) [DecidableRel B.Adj] (C : Fin 12 → Finset (Fin 12)),
    (∀ i j, i < j → (A.Adj i j ↔
      m.testBit (i.val * (23 - i.val) / 2 + (j.val - i.val - 1)) = true)) →
    B.CliqueFree 4 → Bᶜ.CliqueFree 4 →
    Monotone (fun j => ∑ i ∈ C j, (2 : ℕ) ^ i.val) →
    (∀ j, 4 ≤ (C j).card ∧ (C j).card ≤ 10 ∧
      ∀ i ∈ C j, ∃ u, u ∉ C j ∧ Aᶜ.Adj i u) →
    (∀ j, B.degree j + (C j).card ≤ 13) →
    (∀ i, ∃ T, Bᶜ.IsNClique 3 T ∧ ∀ j ∈ T, i ∉ C j) →
    (∀ j S, Aᶜ.IsNClique 4 S → ∃ i ∈ S, i ∈ C j) →
    (∀ y z, Bᶜ.Adj y z → ∀ S, Aᶜ.IsNClique 3 S → ∃ i ∈ S, i ∈ C y ∪ C z) →
    (∀ y z, B.Adj y z → A.IsIndepSet ↑(C y ∩ C z)) →
    (∀ T, Bᶜ.IsNClique 3 T → A.IsClique ↑(univ \ T.biUnion C)) →
    (∀ T, B.IsNClique 3 T → ∀ i, ∃ j ∈ T, i ∉ C j) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1.H3 := by
  classical
  intro catalogue test₁ test₂ test₃
  unfold OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1.H3
  intro A B D ha ha' hb hb' miss hit crit
  by_contra no
  obtain ⟨m, e, hm, pattern⟩ := catalogue A ha ha'
  let cols (j : Fin 12) := univ.filter (fun i => j ∈ D (e i))
  let key (j : Fin 12) := ∑ i ∈ cols j, (2 : ℕ) ^ i.val
  let f := Tuple.sort key
  let X := A.comap e
  let Y := B.comap f
  let C (j : Fin 12) := cols (f j)
  let P (i : Fin 12) := univ.filter (fun j => f j ∈ D (e i))
  have hp (i j) : j ∈ P i ↔ f j ∈ D (e i) := by simp [P]
  have hc (i j) : i ∈ C j ↔ j ∈ P i := by simp [C, cols, P]
  have hs : Monotone (fun j => ∑ i ∈ C j, (2 : ℕ) ^ i.val) := Tuple.monotone_sort key
  have ax : X ↪g A := SimpleGraph.Embedding.comap e.toEmbedding A
  have ey : Y ↪g B := SimpleGraph.Embedding.comap f.toEmbedding B
  have hx := CliqueFree.comap ax.isContained ha
  have hx' := CliqueFree.comap (SimpleGraph.Embedding.complEquiv ax).isContained ha'
  have hy := CliqueFree.comap ey.isContained hb
  have hy' := CliqueFree.comap (SimpleGraph.Embedding.complEquiv ey).isContained hb'
  obtain ⟨missing, meets, privateEdge, forbidden⟩ :=
    reorder A B D miss hit crit no e f P hp
  obtain ⟨one, two, edge, three, triangle⟩ :=
    Incidence.columns X Y P C hc meets forbidden
  have sizes := Incidence.bounds OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1.nine_works
    X Y P C hc hx hx' hy' privateEdge one
  have degreeSum := Incidence.column_degree OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1.fourteen_works
    X Y P C hc meets forbidden
  have zero (i) : ∃ T, Yᶜ.IsNClique 3 T ∧ ∀ j ∈ T, i ∉ C j := by
    obtain ⟨T, hT, dis⟩ := missing i
    exact ⟨T, hT, fun j hj h => disjoint_left.mp dis hj ((hc i j).mp h)⟩
  simp only [List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · exact test₁ m hm X Y C pattern hy hy' hs sizes degreeSum zero one two edge three triangle
  · exact test₂ m hm X Y C pattern hy hy' hs sizes degreeSum zero one two edge three triangle
  · exact test₃ m hm X Y C pattern hy hy' hs sizes degreeSum zero one two edge three triangle

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H3_R1
