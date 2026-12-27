import OMAReductions.R_arxiv_2504_12095_R1_H2_R2

-- Credit: @ArneDeutsch
/-!
# Improve the cut bound before separating the girth cases

The sum over a shore counts each crossing edge once. The hypothesis on
three or more vertices per shore also yields the needed bound at pairs.
The first step rules out sparse cuts starting with independent borders
of size five. In girth at least ten, a large region of local girth
sixteen suffices. This separates the matching construction from the
argument that locates the region. No bound on the order of the graph is used here.

For the context see https://arxiv.org/abs/2408.08128, Section 1.
Matching arguments in the parent build on the parity proof by @bigdegenenergy.
-/

namespace FourCut
open SimpleGraph OMA.S_arxiv_2504_12095 Classical
variable {n : ℕ} {S U V : Finset (Fin n)} {G D : SimpleGraph (Fin n)}

lemma internal (G : SimpleGraph (Fin n)) (S T : Finset (Fin n)) :
    (∑ x ∈ S, (G.neighborSet x ∩ (T : Set (Fin n))).ncard) =
      ∑ x ∈ S, ∑ y ∈ T, if G.Adj x y then 1 else 0 := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.card_filter, ← Set.ncard_coe_finset]
  congr 1
  ext y
  simp [and_comm]

lemma swap (G : SimpleGraph (Fin n)) (S T : Finset (Fin n)) :
    (∑ x ∈ S, (G.neighborSet x ∩ (T : Set (Fin n))).ncard) =
      ∑ y ∈ T, (G.neighborSet y ∩ (S : Set (Fin n))).ncard := by
  rw [internal, internal, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    if_congr (G.adj_comm y x) rfl rfl

lemma flip_cut (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    (∑ x ∈ Sᶜ, (G.neighborSet x \ (↑(Sᶜ) : Set (Fin n))).ncard) =
      ∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard := by
  have h := swap G Sᶜ S
  rw [Finset.coe_compl] at *
  simp only [Set.sdiff_eq, compl_compl]
  exact h

lemma parts (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) :
    (G.neighborSet x \ (S : Set (Fin n))).ncard +
    (G.neighborSet x ∩ (S : Set (Fin n))).ncard = (G.neighborSet x).ncard := by
  rw [← Set.ncard_union_eq Set.disjoint_sdiff_inter, Set.sdiff_union_inter]

lemma partition_count (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (S U V : Finset (Fin n))
    (sub : ∀ x ∈ U, ∀ y, G.Adj x y → (y ∈ S ↔ y ∈ V)) :
    (∑ x ∈ U, (G.neighborSet x \ (S : Set (Fin n))).ncard) +
    (∑ x ∈ U, (G.neighborSet x ∩ (V : Set (Fin n))).ncard) = U.card * 3 := by
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _x ∈ U, 3 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have eq : G.neighborSet x ∩ (V : Set (Fin n)) =
          G.neighborSet x ∩ (S : Set (Fin n)) := by
        ext y
        exact and_congr_right fun e => (sub x hx y e).symm
      rw [eq]
      exact (parts G S x).trans (reg x)
    _ = _ := by simp

/-- A repeated endpoint would expose a smaller cut by removing it. -/
lemma unique_out (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (big : ∀ T : Finset (Fin n), 2 ≤ T.card → T.card + 2 ≤ n →
      4 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard)
    (sz : 3 ≤ S.card) (st : S.card + 3 ≤ n)
    (hc : (∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) = 4)
    {x : Fin n} (hx : x ∈ S) : (G.neighborSet x \ (S : Set (Fin n))).ncard ≤ 1 := by
  let T := S.erase x
  have ds : T.card + 1 = S.card := Finset.card_erase_add_one hx
  have low := big T (by omega) (by omega)
  have expand (A : Finset (Fin n)) :
      (∑ y ∈ S, (G.neighborSet y ∩ (A : Set (Fin n))).ncard) =
      (∑ y ∈ T, (G.neighborSet y ∩ (A : Set (Fin n))).ncard) +
        (G.neighborSet x ∩ (A : Set (Fin n))).ncard :=
    (Finset.sum_erase_add S _ hx).symm
  have ex : G.neighborSet x ∩ (T : Set (Fin n)) = G.neighborSet x ∩ (S : Set (Fin n)) := by
    ext y
    simp only [Set.mem_inter_iff, Finset.mem_coe, T, Finset.mem_erase, mem_neighborSet]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,h.1.ne.symm,h.2⟩⟩
  have h := partition_count reg S S S (fun _ _ _ _ => Iff.rfl)
  rw [expand S, swap G T S, expand T, ex] at h
  have := partition_count reg T T T (fun _ _ _ _ => Iff.rfl)
  have p := parts G S x
  rw [reg] at p
  omega

/-- Each color accounts for two of the four crossing edges. -/
lemma balanced (c : G.Coloring (Fin 2)) (i : Fin 2)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (hc : (∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) = 4) :
    (∑ x ∈ S.filter (fun z => c z = i), (G.neighborSet x \ (S : Set (Fin n))).ncard) = 2 := by
  let A := S.filter fun z => c z = i
  let B := S.filter fun z => ¬ c z = i
  have ha := partition_count reg S A B (by
    intro x hx y e
    have eq : c x = i := (Finset.mem_filter.mp hx).2
    have ne : c y ≠ i := fun hy => c.valid e (eq.trans hy.symm)
    simp [B,ne])
  have hb := partition_count reg S B A (by
    intro x hx y e
    have ne : c x ≠ i := (Finset.mem_filter.mp hx).2
    have eq : c y = i := by
      have := c.valid e
      omega
    simp [A,eq])
  rw [swap] at hb
  have tot := (Finset.sum_filter_add_sum_filter_not S (fun z => c z = i)
    (fun x => (G.neighborSet x \ (S : Set (Fin n))).ncard)).trans hc
  unfold A B at ha hb
  omega

/-- The cut bound gives two spare neighbors. Count the edges of U ∪ V
when U is monochromatic and V contains all its neighbors in the other
color class. All 3|U| edges from U are internal. -/
lemma gain (c : G.Coloring (Fin 2)) (i : Fin 2)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (big : ∀ T : Finset (Fin n), 2 ≤ T.card → T.card + 2 ≤ n →
      4 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard)
    (one : ∀ x ∈ U, c x = i) (other : ∀ y ∈ V, c y ≠ i)
    (all : ∀ x ∈ U, ∀ y, G.Adj x y → y ∈ V)
    (non : U.Nonempty) (sm : (U ∪ V).card + 2 ≤ n) : U.card + 2 ≤ V.card := by
  have dj := Finset.disjoint_left.mpr
    (show ∀ ⦃x⦄, x ∈ U → x ∈ V → False from fun x h k => other x k (one x h))
  have a := partition_count reg (U ∪ V) U V (by
    intro x hx y e
    exact iff_of_true (Finset.mem_union_right _ (all x hx y e)) (all x hx y e))
  have b := partition_count reg (U ∪ V) V U (by
    intro x hx y e
    have ne : y ∉ V := by
      intro hy
      have := other x hx
      have := other y hy
      have := c.valid e
      omega
    simp [ne])
  rw [swap] at b
  have z : (∑ x ∈ U, (G.neighborSet x \ (↑(U ∪ V) : Set (Fin n))).ncard) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have h : G.neighborSet x ⊆ (↑(U ∪ V) : Set (Fin n)) :=
      fun y e => Finset.mem_union_right _ (all x hx y e)
    rw [Set.sdiff_eq_empty.mpr h, Set.ncard_empty]
  have low : 2 ≤ (U ∪ V).card := by
    obtain ⟨x,hx⟩ := non
    have bound := Set.ncard_le_ncard
      (show G.neighborSet x ⊆ (↑(U ∪ V) : Set (Fin n)) from
        fun y e => Finset.mem_union_right _ (all x hx y e))
    rw [reg,Set.ncard_coe_finset] at bound
    omega
  have bound := big (U ∪ V) low sm
  rw [Finset.sum_union dj] at bound
  omega

/-- After reserving all cut edges, the vertices away from the boundary
still satisfy Hall's inequality on each shore and in each color. -/
lemma interior (c : G.Coloring (Fin 2)) (i : Fin 2)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (big : ∀ T : Finset (Fin n), 2 ≤ T.card → T.card + 2 ≤ n →
      4 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard)
    (st : S.card + 3 ≤ n)
    (hc : (∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) = 4)
    (one : ∀ x ∈ U, c x = i) (sub : U ⊆ S)
    (free : ∀ x ∈ U, ∀ y, G.Adj x y → y ∈ S)
    (keep : ∀ x ∈ U, ∀ y, G.Adj x y → (∀ z, G.Adj y z → z ∈ S) → y ∈ V) :
    U.card ≤ V.card := by
  by_cases hn : U.Nonempty
  case neg => simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  let N := S.filter fun y => ∃ x ∈ U, G.Adj x y
  have ns : N ⊆ S := Finset.filter_subset _ _
  have other : ∀ y ∈ N, c y ≠ i := by
    intro y hy
    obtain ⟨x,hx,e⟩ := (Finset.mem_filter.mp hy).2
    exact fun eq => c.valid e ((one x hx).trans eq.symm)
  have size := Finset.card_le_card (Finset.union_subset sub ns)
  have grow := gain c i reg big one other
    (fun x hx y e => Finset.mem_filter.mpr ⟨free x hx y e,x,hx,e⟩) hn (by omega)
  obtain ⟨j,hj⟩ := exists_ne i
  have js : N \ V ⊆ S.filter (fun y => c y = j) := by
    intro y hy
    have h := (Finset.mem_sdiff.mp hy).1
    have := other y h
    exact Finset.mem_filter.mpr ⟨ns h,by omega⟩
  have lost : (N \ V).card ≤ 2 := by
    calc
      _ = ∑ _y ∈ N \ V, (1 : ℕ) := by simp
      _ ≤ ∑ y ∈ N \ V, (G.neighborSet y \ (S : Set (Fin n))).ncard := by
        refine Finset.sum_le_sum fun y hy => ?_
        obtain ⟨h,hv⟩ := Finset.mem_sdiff.mp hy
        obtain ⟨x,hx,e⟩ := (Finset.mem_filter.mp h).2
        have no : ¬ ∀ z, G.Adj y z → z ∈ S := fun hz => hv (keep x hx y e hz)
        push Not at no
        obtain ⟨z,g,hz⟩ := no
        exact Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem ⟨g,hz⟩)
      _ ≤ ∑ y ∈ S.filter (fun y => c y = j), (G.neighborSet y \ (S : Set (Fin n))).ncard :=
        Finset.sum_le_sum_of_subset_of_nonneg js (fun _ _ _ => Nat.zero_le _)
      _ = 2 := balanced c j reg hc
  have le : N ⊆ V ∪ (N \ V) := by
    intro y hy
    by_cases h : y ∈ V
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hy,h⟩)
  have := (Finset.card_le_card le).trans (Finset.card_union_le _ _)
  omega

/-- Split Hall's inequality when a vertex class maps into a prescribed
class and its complement maps into the complementary class. -/
lemma split_count (D : SimpleGraph (Fin n)) (p q : Fin n → Prop)
    (adj : ∀ x ∈ U, ∀ y, D.Adj x y → y ∈ V)
    (sep : ∀ x ∈ U, ∀ y, D.Adj x y → (p x ↔ q y))
    (yes : ∀ X Y : Finset (Fin n), (∀ x ∈ X, x ∈ U ∧ p x) →
      (∀ x ∈ X, ∀ y, D.Adj x y → y ∈ Y) → X.card ≤ Y.card)
    (no : ∀ X Y : Finset (Fin n), (∀ x ∈ X, x ∈ U ∧ ¬ p x) →
      (∀ x ∈ X, ∀ y, D.Adj x y → y ∈ Y) → X.card ≤ Y.card) :
    U.card ≤ V.card := by
  rw [← Finset.card_filter_add_card_filter_not (s := U) p,
    ← Finset.card_filter_add_card_filter_not (s := V) q]
  apply Nat.add_le_add
  · apply yes _ _ (fun _ hx => Finset.mem_filter.mp hx)
    intro x hx y e
    obtain ⟨hu,hp⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨adj x hu y e,(sep x hu y e).mp hp⟩
  · apply no _ _ (fun _ hx => Finset.mem_filter.mp hx)
    intro x hx y e
    obtain ⟨hu,hp⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨adj x hu y e,mt (sep x hu y e).mpr hp⟩

lemma hall_shore (c : G.Coloring (Fin 2))
    (count : ∀ (i : Fin 2) (X Y : Finset (Fin n)),
      (∀ x ∈ X, c x = i) → X ⊆ S → (∀ x ∈ X, ∀ y, G.Adj x y → y ∈ S) →
      (∀ x ∈ X, ∀ y, G.Adj x y → (∀ z, G.Adj y z → z ∈ S) → y ∈ Y) →
      X.card ≤ Y.card)
    (sub : D ≤ G) (inside : U ⊆ S)
    (free : ∀ x ∈ U, ∀ y, G.Adj x y → y ∈ S)
    (keep : ∀ x ∈ U, ∀ y, G.Adj x y → (∀ z, G.Adj y z → z ∈ S) → D.Adj x y)
    (adj : ∀ x ∈ U, ∀ y, D.Adj x y → y ∈ V) :
    U.card ≤ V.card := by
  have work (i : Fin 2) (X Y : Finset (Fin n)) (xs : X ⊆ U)
      (one : ∀ x ∈ X, c x = i) (edges : ∀ x ∈ X, ∀ y, D.Adj x y → y ∈ Y) :
      X.card ≤ Y.card :=
    count i X Y one (xs.trans inside)
      (fun x hx => free x (xs hx))
      (fun x hx y e f => edges x hx y (keep x (xs hx) y e f))
  refine split_count D (fun x => c x = 0) (fun y => c y ≠ 0) adj ?_ ?_ ?_
  · intro x _ y e
    have := c.valid (sub e)
    omega
  · intro X Y hx
    exact work 0 X Y (fun _ h => (hx _ h).1) (fun _ h => (hx _ h).2)
  · intro X Y hx
    exact work 1 X Y (fun _ h => (hx _ h).1) (fun x h => by have := (hx x h).2; omega)

lemma independent (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (big : ∀ T : Finset (Fin n), 2 ≤ T.card → T.card + 2 ≤ n →
      4 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard)
    (sz : 3 ≤ S.card) (st : S.card + 3 ≤ n)
    (hc : (∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) = 4)
    {x y z} (e : G.Adj x y) (f : G.Adj x z)
    (ey : ¬ (x ∈ S ↔ y ∈ S)) (ez : ¬ (x ∈ S ↔ z ∈ S)) : y = z := by
  by_cases hx : x ∈ S
  · have u := unique_out reg big sz st hc hx
    exact (Set.ncard_le_one (Set.toFinite _)).mp u y ⟨e,fun hy => ey (iff_of_true hx hy)⟩
      z ⟨f,fun hz => ez (iff_of_true hx hz)⟩
  · have sc : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
    have u := unique_out reg big (S := Sᶜ) (by omega) (by omega)
      ((flip_cut G S).trans hc) (Finset.mem_compl.mpr hx)
    exact (Set.ncard_le_one (Set.toFinite _)).mp u y
      ⟨e,fun hy => ey (iff_of_false hx (Finset.mem_compl.mp hy))⟩ z
      ⟨f,fun hz => ez (iff_of_false hx (Finset.mem_compl.mp hz))⟩

/-- Keep all crossing edges and only those internal edges whose endpoints
have no crossing edge. Hall's theorem on this graph forces the cut. -/
lemma extend_cut (bip : G.IsBipartite)
    (c : G.Coloring (Fin 2))
    (indep : ∀ {x y z}, G.Adj x y → G.Adj x z →
      ¬ (x ∈ S ↔ y ∈ S) → ¬ (x ∈ S ↔ z ∈ S) → y = z)
    (count : ∀ (S' : Finset (Fin n)), S' = S ∨ S' = Sᶜ → ∀ (i : Fin 2) (X Y : Finset (Fin n)),
      (∀ x ∈ X, c x = i) → X ⊆ S' → (∀ x ∈ X, ∀ y, G.Adj x y → y ∈ S') →
      (∀ x ∈ X, ∀ y, G.Adj x y → (∀ z, G.Adj y z → z ∈ S') → y ∈ Y) →
      X.card ≤ Y.card) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧
      ∀ x y, G.Adj x y → ¬ (x ∈ S ↔ y ∈ S) → M.Adj x y := by
  obtain ⟨s,t,b⟩ := bip.exists_isBipartiteWith
  let free := fun x => ∀ y, G.Adj x y → (x ∈ S ↔ y ∈ S)
  let D : SimpleGraph (Fin n) :=
    { Adj := fun x y => G.Adj x y ∧ ((x ∈ S ↔ y ∈ S) → free x ∧ free y)
      symm := ⟨fun _ _ h => ⟨h.1.symm,fun eq => (h.2 eq.symm).symm⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have le : D ≤ G := fun _ _ h => h.1
  have db : D.IsBipartiteWith s t := ⟨b.disjoint,fun _ _ e => b.mem_of_adj (le e)⟩
  have sep (x y) (e : D.Adj x y) : free x ↔ free y :=
    ⟨fun h => (e.2 (h y e.1)).2,fun h => (e.2 (h x e.1.symm).symm).1⟩
  have diff {x y} (e : G.Adj x y) (h : ¬ (x ∈ S ↔ y ∈ S)) : D.Adj x y :=
    ⟨e,fun ee => (h ee).elim⟩
  have hall (U V : Finset (Fin n)) (adj : ∀ x ∈ U, ∀ y, D.Adj x y → y ∈ V) :
      U.card ≤ V.card := by
    refine split_count D free free adj (fun x _ => sep x) ?_ ?_
    · intro X Y hX edges
      refine split_count D (· ∈ S) (· ∈ S) edges (fun x hx y e => (hX x hx).2 y e.1) ?_ ?_
      · intro A B ha edge
        have fr (x) (hx : x ∈ A) := (hX x (ha x hx).1).2
        refine hall_shore c (count S (.inl rfl)) le (fun x hx => (ha x hx).2)
          (fun x hx y e => (fr x hx y e).mp (ha x hx).2) ?_ edge
        intro x hx y e f
        exact ⟨e,fun eq => ⟨fr x hx,fun z g => iff_of_true (eq.mp (ha x hx).2) (f z g)⟩⟩
      · intro A B ha edge
        have fr (x) (hx : x ∈ A) := (hX x (ha x hx).1).2
        refine hall_shore c (count Sᶜ (.inr rfl)) le
          (fun x hx => Finset.mem_compl.mpr (ha x hx).2)
          (fun x hx y e => Finset.mem_compl.mpr (mt (fr x hx y e).mpr (ha x hx).2)) ?_ edge
        intro x hx y e f
        exact ⟨e,fun eq => ⟨fr x hx,fun z g =>
          iff_of_false (mt eq.mpr (ha x hx).2) (Finset.mem_compl.mp (f z g))⟩⟩
    · intro X Y hX edges
      have ex (x : X) : ∃ y, G.Adj x.val y ∧ ¬ (x.val ∈ S ↔ y ∈ S) := by
        have no : ¬ free x.val := (hX x.val x.property).2
        unfold free at no
        exact not_forall.mp no |>.imp fun _ h => Classical.not_imp.mp h
      choose f hf using ex
      let g : X → Y := fun x => ⟨f x,edges _ x.property _ (diff (hf x).1 (hf x).2)⟩
      apply Finset.card_le_card_of_injective (f := g)
      intro x y he
      have eq : f x = f y := congrArg Subtype.val he
      have hy := hf y
      rw [← eq] at hy
      exact Subtype.ext (indep (hf x).1.symm hy.1.symm
        (fun h => (hf x).2 h.symm) (fun h => hy.2 h.symm))
  obtain ⟨M,hm⟩ := exists_isPerfectMatching_of_forall_ncard_le db (by
    intro W
    have card (Z : Set (Fin n)) : Z.ncard = Z.toFinset.card := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    rw [card W, card (⋃ x ∈ W, D.neighborSet x)]
    refine hall _ _ ?_
    intro x hx y e
    have mem (Z : Set (Fin n)) (hy : y ∈ Z) : y ∈ Z.toFinset := Set.mem_toFinset.mpr hy
    apply mem
    exact Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨Set.mem_toFinset.mp hx,e⟩⟩)
  let P := G.toSubgraph M.spanningCoe (show M.spanningCoe ≤ G from fun _ _ e => le (M.adj_sub e))
  refine ⟨P, (Subgraph.IsPerfectMatching.toSubgraph_iff _).mpr hm, ?_⟩
  intro x y e h
  obtain ⟨z,f,_⟩ := Subgraph.isPerfectMatching_iff.mp hm x
  have g : D.Adj x z := M.adj_sub f
  have ne : ¬ (x ∈ S ↔ z ∈ S) := fun eq => h ((g.2 eq).1 y e)
  have := indep g.1 e ne h
  subst z
  exact f

/-- Reserving all crossing edges in a matching disconnects its complement. -/
lemma no_extension (reg : ∀ x, (G.neighborSet x).ncard = 3) (tf : TwoFactorHamiltonian G)
    (sz : 3 ≤ S.card) (st : S.card + 3 ≤ n)
    (extn : ∃ M : G.Subgraph, M.IsPerfectMatching ∧
      ∀ x y, G.Adj x y → ¬ (x ∈ S ↔ y ∈ S) → M.Adj x y) : False := by
  obtain ⟨M,hm,all⟩ := extn
  let F : SimpleGraph (Fin n) :=
    { Adj := fun x y => G.Adj x y ∧ ¬ M.Adj x y
      symm := ⟨fun _ _ g => ⟨g.1.symm,fun k => g.2 k.symm⟩⟩
      loopless := ⟨fun _ g => g.1.ne rfl⟩ }
  have d : ∀ x, (F.neighborSet x).ncard = 2 := (delete_matching_regular M hm reg).2.1
  have rd : F.IsRegularOfDegree 2 := by
    intro x
    rw [← OMA.R_arxiv_2504_12095_R1.ncard_neighborSet_eq_degree]
    exact d x
  have conn : F.Connected := tf.2 F (fun _ _ g => g.1) (by convert rd)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < Sᶜ.card by
    rw [Finset.card_compl, Fintype.card_fin]; omega)
  have low := (TourCuts.two_crossings rd conn S a b ha (Finset.mem_compl.mp hb)).1
  have zero : (∑ x ∈ S, (F.neighborSet x \ (S : Set (Fin n))).ncard) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have sub : F.neighborSet x ⊆ (S : Set (Fin n)) := by
      intro y e
      by_contra hy
      exact e.2 (all x y e.1 (fun eq => hy (eq.mp hx)))
    rw [Set.sdiff_eq_empty.mpr sub, Set.ncard_empty]
  omega

/-- The complement of a perfect matching containing the entire cut
would be a 2-factor unable to cross the cut. -/
lemma strong_cut (bip : G.IsBipartite)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (tf : TwoFactorHamiltonian G)
    (big : ∀ T : Finset (Fin n), 2 ≤ T.card → T.card + 2 ≤ n →
      4 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard)
    (S : Finset (Fin n)) (sz : 3 ≤ S.card) (st : S.card + 3 ≤ n) :
    5 ≤ ∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard := by
  by_contra! h
  have lower := big S (by omega) (by omega)
  have hc : (∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) = 4 := by omega
  obtain ⟨c⟩ := bip
  apply no_extension reg tf sz st
  refine extend_cut ⟨c⟩ c (independent reg big sz st hc) ?_
  rintro T (rfl | rfl) i X Y
  · exact interior c i reg big st hc
  · have sc : Sᶜ.card = n - S.card := by rw [Finset.card_compl,Fintype.card_fin]
    exact interior c i reg big (by omega) ((flip_cut G S).trans hc)
end FourCut

namespace OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1
open SimpleGraph OMA.S_arxiv_2504_12095 Classical

/-- Strengthen the cut inequality by excluding independent five-edge cuts. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsBipartite →
    (∀ v, (G.neighborSet v).ncard = 3) → TwoFactorHamiltonian G →
    (∀ S : Finset (Fin n), 2 ≤ S.card → S.card + 2 ≤ n →
      4 ≤ ∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) →
    ∀ S : Finset (Fin n), 4 ≤ S.card → S.card + 4 ≤ n →
      6 ≤ ∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard

/-- Exclude girth eight under the strengthened cut bound. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 30 ≤ n → n % 4 = 2 →
    G.IsBipartite → (∀ v, (G.neighborSet v).ncard = 3) → TwoFactorHamiltonian G →
    (∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1) →
    (∀ S : Finset (Fin n), 3 ≤ S.card → S.card + 3 ≤ n →
      5 ≤ ∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) →
    (∀ S : Finset (Fin n), 4 ≤ S.card → S.card + 4 ≤ n →
      6 ≤ ∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) →
    (¬ ∃ f : Fin 6 ↪ Fin n, ∀ i, G.Adj (f i) (f (i + 1))) →
    (∃ f : Fin 8 ↪ Fin n, ∀ i, G.Adj (f i) (f (i + 1))) → False

/-- Find a region of local girth at least sixteen. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 30 ≤ n → n % 4 = 2 →
    G.IsBipartite → (∀ v, (G.neighborSet v).ncard = 3) → TwoFactorHamiltonian G →
    (∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1) →
    (∀ S : Finset (Fin n), 3 ≤ S.card → S.card + 3 ≤ n →
      5 ≤ ∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) →
    (∀ S : Finset (Fin n), 4 ≤ S.card → S.card + 4 ≤ n →
      6 ≤ ∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) →
    (¬ ∃ f : Fin 6 ↪ Fin n, ∀ i, G.Adj (f i) (f (i + 1))) →
    (¬ ∃ f : Fin 8 ↪ Fin n, ∀ i, G.Adj (f i) (f (i + 1))) →
    ∃ W : Finset (Fin n), 165 ≤ W.card ∧
      (∑ x ∈ W, ((Finset.univ.filter (G.Adj x)) \ W).card) ≤ 42 ∧
      ∀ m ≤ 14, ¬ (3 ≤ m ∧ ∃ f : Fin m ↪ Fin n, (∀ i, f i ∈ W) ∧ ∀ i j,
    (i.val + 1 = j.val ∨ i.val + 1 = m ∧ j.val = 0) → G.Adj (f i) (f j))

/-- Transfer the local girth condition to the original graph. -/
def H4 : Prop :=
  ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)), G.Coloring (Fin 2) →
    (∀ x, (G.neighborSet x).ncard = 3) →
    ∀ W : Finset (Fin n), 165 ≤ W.card →
    (∑ x ∈ W, ((Finset.univ.filter (G.Adj x)) \ W).card) ≤ 42 →
    (∀ m ≤ 14, ¬ (3 ≤ m ∧ ∃ f : Fin m ↪ Fin n, (∀ i, f i ∈ W) ∧ ∀ i j,
    (i.val + 1 = j.val ∨ i.val + 1 = m ∧ j.val = 0) → G.Adj (f i) (f j))) →
    ∃ F : SimpleGraph (Fin n), F ≤ G ∧ (∀ x, (F.neighborSet x).ncard = 2) ∧ ¬ F.Connected

open FourCut Classical in
lemma four_cut {n : ℕ} {G : SimpleGraph (Fin n)} (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (big : ∀ T : Finset (Fin n), 3 ≤ T.card → T.card + 3 ≤ n →
      5 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard) :
    ∀ S : Finset (Fin n), 2 ≤ S.card → S.card + 2 ≤ n →
      4 ≤ ∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard := by
  have two (T : Finset (Fin n)) (size : T.card = 2) :
      4 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard := by
    calc
      4 = ∑ _x ∈ T, (2 : ℕ) := by simp [size]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro x hx
        have sub : G.neighborSet x ∩ (T : Set (Fin n)) ⊆ (↑(T.erase x) : Set (Fin n)) :=
          fun _ h => Finset.mem_erase.mpr ⟨(show G.Adj _ _ from h.1).ne.symm,h.2⟩
        have d := Set.ncard_le_ncard sub
        rw [Set.ncard_coe_finset,Finset.card_erase_of_mem hx] at d
        have := parts G T x
        rw [reg] at this
        omega
  intro T a b
  by_cases h : T.card = 2
  · exact two T h
  by_cases k : T.card + 2 = n
  · rw [← flip_cut G T]
    exact two _ (by rw [Finset.card_compl,Fintype.card_fin]; omega)
  exact le_trans (by decide : 4 ≤ 5) (big T (by omega) (by omega))

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2504_12095_R1_H2_R2.H2 := by
  classical
  intro improve octagon locate transfer n G lo mod bip reg tf sq five
  have four := four_cut reg five
  have six := improve n G bip reg tf four
  by_contra no
  by_cases eight : ∃ f : Fin 8 ↪ Fin n, ∀ i, G.Adj (f i) (f (i + 1))
  · exact octagon n G lo mod bip reg tf sq five six no eight
  obtain ⟨W,start,cost,free⟩ := locate n G lo mod bip reg tf sq five six no eight
  have : NeZero n := ⟨by omega⟩
  obtain ⟨col⟩ := bip
  obtain ⟨F,sub,d,disc⟩ := transfer n G col reg W start cost free
  apply disc
  apply tf.2 F sub
  intro x
  rw [← OMA.R_arxiv_2504_12095_R1.ncard_neighborSet_eq_degree]
  exact d x

end OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1
