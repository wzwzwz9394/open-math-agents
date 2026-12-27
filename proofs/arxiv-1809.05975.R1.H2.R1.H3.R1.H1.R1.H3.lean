import OMAReductions.R_arxiv_1809_05975_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_1809_05975_R1_H2_R1_H3_R1_H1_R1_H3

open SimpleGraph OMA.S_arxiv_1809_05975

private def BranchModel {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ B : W → Set V,
    (∀ w, (B w).Nonempty ∧ (G.induce (B w)).Connected) ∧
    (∀ u v, u ≠ v → Disjoint (B u) (B v)) ∧
    (∀ u v, H.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y)

private def SmallerMinorsColorable {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
    Fintype.card W < Fintype.card V → BranchModel G H → H.Colorable 5

private def NoCliqueSeparator {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ (A B : Set V), A ∪ B = Set.univ → (A \ B).Nonempty → (B \ A).Nonempty →
    G.IsClique (A ∩ B) → (∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b) → False

private theorem connected_singleton {V : Type} (G : SimpleGraph V) (v : V) :
    (G.induce ({v} : Set V)).Connected := by
  refine (G.induce _).connected_iff_exists_forall_reachable.mpr ⟨⟨v, rfl⟩, ?_⟩
  intro u
  obtain ⟨u, hu⟩ := u
  obtain rfl : u = v := hu
  exact .refl _

private theorem induced_model {V : Type} (G : SimpleGraph V) (S : Set V) :
    BranchModel G (G.induce S) := by
  refine ⟨fun w => {w.val}, fun w => ⟨⟨w.val, rfl⟩, connected_singleton G w.val⟩, ?_, ?_⟩
  · intro u v huv
    exact Set.disjoint_singleton.mpr (fun e => huv (Subtype.ext e))
  · intro u v huv
    exact ⟨u, rfl, v, rfl, huv⟩

private theorem color_induce {V : Type} [Fintype V] {G : SimpleGraph V}
    (small : SmallerMinorsColorable G) {S : Set V} {x : V} (hx : x ∉ S) :
    (G.induce S).Colorable 5 := by
  classical
  have hcard := Fintype.card_lt_of_injective_of_notMem (b := x)
    (Subtype.val : S → V) Subtype.val_injective (by rintro ⟨⟨u, hu⟩, rfl⟩; exact hx hu)
  exact small S (G.induce S) hcard (induced_model G S)


private theorem color_union_of_perm {V : Type} {G : SimpleGraph V} {A B : Set V}
    (hcover : A ∪ B = Set.univ)
    (hcross : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b)
    (ca : (G.induce A).Coloring (Fin 5)) (cb : (G.induce B).Coloring (Fin 5))
    (p : Equiv.Perm (Fin 5))
    (hp : ∀ x : (A ∩ B : Set V), p (cb ⟨x, x.2.2⟩) = ca ⟨x, x.2.1⟩) :
    G.Colorable 5 := by
  classical
  have cover (x : V) : x ∈ A ∨ x ∈ B := show x ∈ A ∪ B by rw [hcover]; trivial
  let c : V → Fin 5 := fun x =>
    if hx : x ∈ A then ca ⟨x, hx⟩ else p (cb ⟨x, (cover x).resolve_left hx⟩)
  have agreeA (x : V) (hx : x ∈ A) : c x = ca ⟨x, hx⟩ := dif_pos hx
  have agreeB (x : V) (hx : x ∈ B) : c x = p (cb ⟨x, hx⟩) := by
    by_cases h : x ∈ A
    · exact (agreeA x h).trans (hp ⟨x, h, hx⟩).symm
    · exact dif_neg h
  refine ⟨Coloring.mk c ?_⟩
  intro x y hxy he
  by_cases hx : x ∈ A
  · by_cases hy : y ∈ A
    · exact ca.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) hxy ((agreeA x hx).symm.trans (he.trans (agreeA y hy)))
    · have hyB := (cover y).resolve_left hy
      have hxB : x ∈ B := by
        by_contra h
        exact hcross x ⟨hx, h⟩ y ⟨hyB, hy⟩ hxy
      exact cb.valid (v := ⟨x, hxB⟩) (w := ⟨y, hyB⟩) hxy (p.injective ((agreeB x hxB).symm.trans (he.trans (agreeB y hyB))))
  · have hxB := (cover x).resolve_left hx
    have hyB : y ∈ B := by
      by_contra h
      exact hcross y ⟨(cover y).resolve_right h, h⟩ x ⟨hxB, hx⟩ hxy.symm
    exact cb.valid (v := ⟨x, hxB⟩) (w := ⟨y, hyB⟩) hxy (p.injective ((agreeB x hxB).symm.trans (he.trans (agreeB y hyB))))

private theorem color_union {V : Type} [Fintype V] {G : SimpleGraph V} {A B : Set V}
    (hcover : A ∪ B = Set.univ) (hclique : G.IsClique (A ∩ B))
    (hcross : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b)
    (ca : (G.induce A).Coloring (Fin 5)) (cb : (G.induce B).Coloring (Fin 5)) :
    G.Colorable 5 := by
  classical
  let fa : (A ∩ B : Set V) → Fin 5 := fun x => ca ⟨x, x.2.1⟩
  let fb : (A ∩ B : Set V) → Fin 5 := fun x => cb ⟨x, x.2.2⟩
  have ha : Function.Injective fa := fun x y e => by
    by_contra h
    exact ca.valid (v := ⟨x, x.2.1⟩) (w := ⟨y, y.2.1⟩)
      (hclique x.2 y.2 (fun he => h (Subtype.ext he))) e
  have hb : Function.Injective fb := fun x y e => by
    by_contra h
    exact cb.valid (v := ⟨x, x.2.2⟩) (w := ⟨y, y.2.2⟩)
      (hclique x.2 y.2 (fun he => h (Subtype.ext he))) e
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair fb fa hb ha
  exact color_union_of_perm hcover hcross ca cb p hp

private theorem no_clique_separator {V : Type} [Fintype V] {G : SimpleGraph V}
    (bad : ¬ G.Colorable 5) (small : SmallerMinorsColorable G) : NoCliqueSeparator G := by
  intro A B cover hA hB hc hx
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  obtain ⟨ca⟩ := color_induce small hb.2
  obtain ⟨cb⟩ := color_induce small ha.2
  exact bad (color_union cover hc hx ca cb)

private def NoTwoVertexSeparator {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ (A B : Set V), A ∪ B = Set.univ → (A \ B).Nonempty → (B \ A).Nonempty →
    (A ∩ B).ncard ≤ 2 → (∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b) → False

private theorem component_inside {V : Type} (G : SimpleGraph V) {U : Set V}
    (hu : U.Nonempty) :
    ∃ C ⊆ U, C.Nonempty ∧ (G.induce C).Connected ∧
      ∀ x ∈ C, ∀ y ∈ U, G.Adj x y → y ∈ C := by
  obtain ⟨u, hu⟩ := hu
  let K := (G.induce U).connectedComponentMk ⟨u, hu⟩
  let C := Subtype.val '' K.supp
  have huK : (⟨u, hu⟩ : U) ∈ K.supp := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
  refine ⟨C, ?_, ⟨u, ⟨⟨u, hu⟩, huK, rfl⟩⟩, ?_, ?_⟩
  · rintro x ⟨x', _, rfl⟩
    exact x'.2
  · let f : K.toSimpleGraph →g G.induce C :=
      ⟨fun x => ⟨x.val.val, ⟨x.val, x.2, rfl⟩⟩, fun h => h⟩
    refine (G.induce C).connected_iff_exists_forall_reachable.mpr ⟨f ⟨⟨u, hu⟩, huK⟩, ?_⟩
    rintro ⟨x, ⟨x', hx', rfl⟩⟩
    exact (K.connected_toSimpleGraph ⟨⟨u, hu⟩, huK⟩ ⟨x', hx'⟩).map f
  · rintro x ⟨x', hx', rfl⟩ y hy hxy
    exact ⟨⟨y, hy⟩, K.mem_supp_of_adj_mem_supp hx' (show (G.induce U).Adj x' ⟨y, hy⟩ from hxy), rfl⟩

private theorem touches_separator {V : Type} {G : SimpleGraph V} {A B C : Set V} {a b : V}
    (no : NoCliqueSeparator G) (cover : A ∪ B = Set.univ)
    (hB : (B \ A).Nonempty) (hs : A ∩ B = {a, b})
    (hcross : ∀ x ∈ A \ B, ∀ y ∈ B \ A, ¬ G.Adj x y)
    (hsub : C ⊆ A \ B) (hne : C.Nonempty)
    (hclose : ∀ x ∈ C, ∀ y ∈ A \ B, G.Adj x y → y ∈ C) :
    ∃ x ∈ C, G.Adj a x := by
  by_contra! ha
  have hbB : b ∈ B := (show b ∈ A ∩ B by rw [hs]; simp).2
  have hbC : b ∉ C := fun hb => (hsub hb).2 hbB
  have hcup : insert b C ∪ Cᶜ = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_compl_iff, Set.mem_univ, iff_true]
    tauto
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy⟩ := hB
  have hleft : (insert b C \ Cᶜ).Nonempty := ⟨x, by simp [hx]⟩
  have hyb : y ≠ b := fun e => hy.2 (e ▸ (show b ∈ A ∩ B by rw [hs]; simp).1)
  have hyC : y ∉ C := fun h => hy.2 (hsub h).1
  have hright : (Cᶜ \ insert b C).Nonempty := ⟨y, by simp [hyC, hyb]⟩
  have hcl : G.IsClique (insert b C ∩ Cᶜ) := by
    have he : insert b C ∩ Cᶜ = {b} := by
      ext x
      constructor
      · rintro ⟨(h | h), hn⟩
        · exact h
        · exact (hn h).elim
      · intro h
        have e : x = b := h
        subst x
        exact ⟨Or.inl rfl, hbC⟩
    rw [he]
    exact G.isClique_singleton b
  apply no _ _ hcup hleft hright hcl
  intro u hu w hw huw
  have huC : u ∈ C := Classical.not_not.mp hu.2
  have hwC : w ∉ C := hw.1
  have hwb : w ≠ b := fun h => hw.2 (Or.inl h)
  have hwcover : w ∈ A ∨ w ∈ B := show w ∈ A ∪ B by rw [cover]; trivial
  by_cases hwA : w ∈ A
  · by_cases hwB : w ∈ B
    · have he : w ∈ ({a, b} : Set V) := hs ▸ And.intro hwA hwB
      rcases (show w = a ∨ w = b by simpa using he) with rfl | h
      · exact ha u huC huw.symm
      · exact hwb h
    · exact hwC (hclose u huC w ⟨hwA, hwB⟩ huw)
  · exact hcross u (hsub huC) w ⟨hwcover.resolve_left hwA, hwA⟩ huw

private theorem add_to_connected {V : Type} {G : SimpleGraph V} {C : Set V} {a x : V}
    (hc : (G.induce C).Connected) (hx : x ∈ C) (hax : G.Adj a x) :
    (G.induce (insert a C)).Connected := by
  let f : (G.induce C) →g (G.induce (insert a C)) :=
    ⟨fun u => ⟨u, Or.inr u.2⟩, fun h => h⟩
  refine (G.induce _).connected_iff_exists_forall_reachable.mpr ⟨⟨a, Or.inl rfl⟩, ?_⟩
  rintro ⟨u, hu⟩
  rcases (show u = a ∨ u ∈ C from hu) with rfl | huC
  · exact .refl _
  · have first : (G.induce (insert a C)).Adj ⟨a, Or.inl rfl⟩ (f ⟨x, hx⟩) := hax
    exact first.reachable.trans ((hc ⟨x, hx⟩ ⟨u, huC⟩).map f)

private theorem model_with_added_edge {V : Type} {G : SimpleGraph V} {A C : Set V}
    {a b : V} (_hab : a ≠ b) (hda : Disjoint C A) (hc : (G.induce C).Connected)
    (ha : ∃ x ∈ C, G.Adj a x) (hb : ∃ y ∈ C, G.Adj b y) :
    BranchModel G ((G ⊔ SimpleGraph.edge a b).induce A) := by
  classical
  let M : A → Set V := fun w => if w.val = a then insert a C else {w.val}
  have self (w : A) : w.val ∈ M w := by
    by_cases h : w.val = a <;> simp [M, h]
  have outside (w : A) {x : V} (hx : x ∈ M w) : x = w.val ∨ x ∈ C := by
    by_cases h : w.val = a
    · simpa [M, h] using hx
    · exact Or.inl (by simpa [M, h] using hx)
  have eq_a (w : A) {x : V} (hx : x ∈ C) (hm : x ∈ M w) : w.val = a := by
    by_contra hw
    have h : x = w.val := by simpa [M, hw] using hm
    exact Set.disjoint_left.mp hda hx (h.symm ▸ w.2)
  obtain ⟨x, hx, hax⟩ := ha
  obtain ⟨y, hy, hby⟩ := hb
  refine ⟨M, ?_, ?_, ?_⟩
  · intro w
    refine ⟨⟨w, self w⟩, ?_⟩
    by_cases h : w.val = a
    · rw [show M w = insert a C from if_pos h]
      exact add_to_connected hc hx hax
    · rw [show M w = {w.val} from if_neg h]
      exact connected_singleton G w.val
  · intro u w huw
    apply Set.disjoint_left.mpr
    intro z hzu hzw
    apply huw
    apply Subtype.ext
    by_cases hz : z ∈ C
    · exact (eq_a u hz hzu).trans (eq_a w hz hzw).symm
    · exact ((outside u hzu).resolve_right hz).symm.trans ((outside w hzw).resolve_right hz)
  · intro u w huw
    rcases (SimpleGraph.sup_adj G (SimpleGraph.edge a b) u.val w.val).mp huw with hg | he
    · exact ⟨u, self u, w, self w, hg⟩
    · obtain ⟨h | h, _⟩ := (SimpleGraph.edge_adj ..).mp he
      · exact ⟨y, by simp [M, h.1, hy], w, self w, h.2.symm ▸ hby.symm⟩
      · exact ⟨u, self u, y, by simp [M, h.2, hy], h.1.symm ▸ hby⟩

private theorem color_augmented_side {V : Type} [Fintype V] {G : SimpleGraph V}
    {A B : Set V} {a b : V} (hab : a ≠ b) (no : NoCliqueSeparator G)
    (small : SmallerMinorsColorable G) (cover : A ∪ B = Set.univ)
    (hA : (A \ B).Nonempty) (hB : (B \ A).Nonempty) (hs : A ∩ B = {a, b})
    (hc : ∀ x ∈ A \ B, ∀ y ∈ B \ A, ¬ G.Adj x y) :
    ((G ⊔ SimpleGraph.edge a b).induce A).Colorable 5 := by
  classical
  obtain ⟨C, hsub, hC, hconn, hclosed⟩ := component_inside G hB
  have hdisj : Disjoint C A := Set.disjoint_left.mpr (fun _ hx hy => (hsub hx).2 hy)
  have hcover' : B ∪ A = Set.univ := (Set.union_comm _ _).trans cover
  have hcross' : ∀ x ∈ B \ A, ∀ y ∈ A \ B, ¬ G.Adj x y :=
    fun x hx y hy h => hc y hy x hx h.symm
  have hs' : B ∩ A = {a, b} := (Set.inter_comm _ _).trans hs
  have hsa : ∃ x ∈ C, G.Adj a x := touches_separator no hcover' hA hs' hcross' hsub hC hclosed
  have hsb : ∃ x ∈ C, G.Adj b x :=
    touches_separator no hcover' hA (hs'.trans (Set.pair_comm a b)) hcross' hsub hC hclosed
  obtain ⟨x, hx⟩ := hB
  have hcard := Fintype.card_lt_of_injective_of_notMem (b := x)
    (Subtype.val : A → V) Subtype.val_injective (by rintro ⟨⟨u, hu⟩, rfl⟩; exact hx.2 hu)
  exact small A _ hcard (model_with_added_edge hab hdisj hconn hsa hsb)

private theorem no_small_separator {V : Type} [Fintype V] {G : SimpleGraph V}
    (bad : ¬ G.Colorable 5) (small : SmallerMinorsColorable G) : NoTwoVertexSeparator G := by
  classical
  have hno := no_clique_separator bad small
  intro A B cover hA hB hcard hcross
  by_cases hle : (A ∩ B).ncard ≤ 1
  · exact hno A B cover hA hB (IsClique.of_subsingleton (Set.ncard_le_one_iff_subsingleton.mp hle)) hcross
  have heq : (A ∩ B).ncard = 2 := by omega
  obtain ⟨a, b, hab, hs⟩ := Set.ncard_eq_two.mp heq
  obtain ⟨ca⟩ := color_augmented_side hab hno small cover hA hB hs hcross
  obtain ⟨cb⟩ := color_augmented_side hab hno small ((Set.union_comm _ _).trans cover) hB hA
    ((Set.inter_comm _ _).trans hs) (fun x hx y hy h => hcross y hy x hx h.symm)
  let H := G ⊔ SimpleGraph.edge a b
  have hclique : H.IsClique (A ∩ B) := by
    rw [hs, H.isClique_pair]
    intro h
    exact (SimpleGraph.sup_adj ..).mpr (Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, h⟩))
  have hcross' : ∀ x ∈ A \ B, ∀ y ∈ B \ A, ¬ H.Adj x y := by
    intro x hx y hy h
    rcases (SimpleGraph.sup_adj ..).mp h with h | h
    · exact hcross x hx y hy h
    · have hxa : x ≠ a := fun e => hx.2 (e ▸ (show a ∈ A ∩ B by rw [hs]; simp).2)
      have hxb : x ≠ b := fun e => hx.2 (e ▸ (show b ∈ A ∩ B by rw [hs]; simp).2)
      exact ((SimpleGraph.edge_adj ..).mp h).1.elim (fun e => hxa e.1) (fun e => hxb e.1)
  exact bad (Colorable.mono_left (show G ≤ H from le_sup_left) (color_union cover hclique hcross' ca cb))

private theorem touches_small_separator {V : Type} [Finite V] {G : SimpleGraph V}
    {A B C : Set V} {a : V} (no : NoTwoVertexSeparator G)
    (cover : A ∪ B = Set.univ) (ha : a ∈ A ∩ B) (hcard : (A ∩ B).ncard ≤ 3)
    (cross : ∀ x ∈ A \ B, ∀ y ∈ B \ A, ¬ G.Adj x y)
    (hsub : C ⊆ A \ B) (hne : C.Nonempty)
    (hclose : ∀ x ∈ C, ∀ y ∈ A \ B, G.Adj x y → y ∈ C) : ∃ x ∈ C, G.Adj a x := by
  by_contra! miss
  let T := (A ∩ B) \ ({a} : Set V)
  have ht : T ⊆ B := fun _ h => h.1.2
  have hdis (x : V) (hx : x ∈ T) : x ∉ C := fun h => (hsub h).2 (ht hx)
  have hcover : (C ∪ T) ∪ Cᶜ = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
    tauto
  obtain ⟨x, hx⟩ := hne
  have hleft : ((C ∪ T) \ Cᶜ).Nonempty := ⟨x, Or.inl hx, by simpa using hx⟩
  have hright : (Cᶜ \ (C ∪ T)).Nonempty :=
    ⟨a, fun h => (hsub h).2 ha.2, fun h => h.elim (fun h => (hsub h).2 ha.2) (fun h => h.2 rfl)⟩
  have hinter : (C ∪ T) ∩ Cᶜ = T := by
    ext y
    constructor
    · rintro ⟨(hy | hy), hn⟩
      · exact (hn hy).elim
      · exact hy
    · exact fun hy => ⟨Or.inr hy, hdis y hy⟩
  have hT : ((C ∪ T) ∩ Cᶜ).ncard ≤ 2 := by
    rw [hinter]
    have e : T.ncard + 1 = (A ∩ B).ncard := Set.ncard_sdiff_singleton_add_one ha
    omega
  apply no _ _ hcover hleft hright hT
  intro u hu w hw huw
  have huC : u ∈ C := Classical.not_not.mp hu.2
  have hwC : w ∉ C := hw.1
  have hwT : w ∉ T := fun h => hw.2 (Or.inr h)
  have hwcover : w ∈ A ∨ w ∈ B := show w ∈ A ∪ B by rw [cover]; trivial
  by_cases hwA : w ∈ A
  · by_cases hwB : w ∈ B
    · by_cases e : w = a
      · exact miss u huC (e ▸ huw.symm)
      · exact hwT ⟨⟨hwA, hwB⟩, e⟩
    · exact hwC (hclose u huC w ⟨hwA, hwB⟩ huw)
  · exact cross u (hsub huC) w ⟨hwcover.resolve_left hwA, hwA⟩ huw

-- Contract the outside component and two nonadjacent separator vertices into one part.
-- The remaining separator vertex must receive a different color.
private theorem color_side_matching {V : Type} [Fintype V] {G : SimpleGraph V} {A C : Set V}
    {a b c : V} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hnab : ¬ G.Adj a b)
    (hdis : Disjoint C A) (hconn : (G.induce C).Connected)
    (touch_a : ∃ x ∈ C, G.Adj a x) (touch_b : ∃ x ∈ C, G.Adj b x)
    (touch_c : ∃ x ∈ C, G.Adj c x) (small : SmallerMinorsColorable G) :
    ∃ col : (G.induce A).Coloring (Fin 5), col ⟨a, ha⟩ = col ⟨b, hb⟩ ∧ col ⟨a, ha⟩ ≠ col ⟨c, hc⟩ := by
  classical
  let S : Set V := {x ∈ A | x ≠ b}
  let aS : S := ⟨a, ha, hab⟩
  let cS : S := ⟨c, hc, hcb⟩
  let q : A → S := fun x =>
    if h : x.val = b then aS else ⟨x.val, x.2, h⟩
  let H := ((G.induce A).map q) ⊔ SimpleGraph.edge aS cS
  let M : S → Set V := fun w => if w.val = a then insert a (insert b C) else {w.val}
  have qval (x : A) : (q x).val = if x.val = b then a else x.val := by
    by_cases h : x.val = b <;> simp [q, aS, h]
  obtain ⟨u, hu, hau⟩ := touch_a
  obtain ⟨v, hv, hbv⟩ := touch_b
  obtain ⟨w, hw, hcw⟩ := touch_c
  have root (x : S) : x.val ∈ M x := by
    by_cases h : x.val = a <;> simp [M, h]
  have mem_q (x : A) : x.val ∈ M (q x) := by
    by_cases h : x.val = b
    · simp [M, q, h, aS]
    · have e : (q x).val = x.val := by rw [qval, if_neg h]
      rw [← e]
      exact root (q x)
  have overlap (x : S) {z : V} (hz : z ∈ M x) : z = x.val ∨ z = b ∨ z ∈ C := by
    by_cases h : x.val = a
    · simpa [M, h] using hz
    · exact Or.inl (by simpa [M, h] using hz)
  have unique (x : S) {z : V} (hz : z = b ∨ z ∈ C) (hm : z ∈ M x) : x.val = a := by
    by_contra h
    have e : z = x.val := by simpa [M, h] using hm
    rcases hz with rfl | hz
    · exact x.2.2 e.symm
    · exact Set.disjoint_left.mp hdis hz (e.symm ▸ x.2.1)
  have hcaS : aS ≠ cS := fun e => hca (congrArg Subtype.val e).symm
  have hmodel : BranchModel G H := by
    refine ⟨M, ?_, ?_, ?_⟩
    · intro x
      refine ⟨⟨x.val, root x⟩, ?_⟩
      by_cases h : x.val = a
      · rw [show M x = insert a (insert b C) from if_pos h]
        exact add_to_connected (add_to_connected hconn hv hbv) (Or.inr hu) hau
      · rw [show M x = {x.val} from if_neg h]
        exact connected_singleton G x.val
    · intro x y h
      apply Set.disjoint_left.mpr
      intro z hx hy
      apply h
      apply Subtype.ext
      by_cases hz : z = b ∨ z ∈ C
      · exact (unique x hz hx).trans (unique y hz hy).symm
      · exact ((overlap x hx).resolve_right hz).symm.trans ((overlap y hy).resolve_right hz)
    · intro x y h
      rcases (SimpleGraph.sup_adj ..).mp h with hm | he
      · obtain ⟨_, u, v, huv, rfl, rfl⟩ := ((G.induce A).map_adj' q x y).mp hm
        exact ⟨u.val, mem_q u, v.val, mem_q v, huv⟩
      · obtain ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩ := (SimpleGraph.edge_adj ..).mp he
        · exact ⟨w, by simp [M, aS, hw], c, root cS, hcw.symm⟩
        · exact ⟨c, root cS, w, by simp [M, aS, hw], hcw⟩
  have hcard := Fintype.card_lt_of_injective_of_notMem (b := b)
    (Subtype.val : S → V) Subtype.val_injective (by rintro ⟨x, hx⟩; exact x.2.2 hx)
  obtain ⟨col⟩ := small S H hcard hmodel
  have keep {x y : A} (hxy : (G.induce A).Adj x y) : q x ≠ q y := by
    intro he
    have e := congrArg Subtype.val he
    rw [qval, qval] at e
    change G.Adj x.val y.val at hxy
    by_cases hx : x.val = b <;> by_cases hy : y.val = b
    · exact hxy.ne (hx.trans hy.symm)
    · have hy' : y.val = a := by simpa [hx, hy] using e.symm
      rw [hx, hy'] at hxy
      exact hnab hxy.symm
    · have hx' : x.val = a := by simpa [hx, hy] using e
      rw [hx', hy] at hxy
      exact hnab hxy
    · exact hxy.ne (by simpa [hx, hy] using e)
  refine ⟨Coloring.mk (fun x => col (q x)) ?_, ?_, ?_⟩
  · intro x y h
    exact col.valid (v := q x) (w := q y)
      ((SimpleGraph.sup_adj ..).mpr (Or.inl (SimpleGraph.map_adj_apply' h (keep h))))
  · change col (q ⟨a, ha⟩) = col (q ⟨b, hb⟩)
    rw [show q ⟨a, ha⟩ = aS from dif_neg hab, show q ⟨b, hb⟩ = aS from dif_pos rfl]
  · change col (q ⟨a, ha⟩) ≠ col (q ⟨c, hc⟩)
    rw [show q ⟨a, ha⟩ = aS from dif_neg hab, show q ⟨c, hc⟩ = cS from dif_neg hcb]
    exact col.valid (v := aS) (w := cS) ((SimpleGraph.sup_adj ..).mpr
      (Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, hcaS⟩)))

private theorem align_colors {W : Type} [Finite W] (f g : W → Fin 5)
    (h : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ p : Equiv.Perm (Fin 5), ∀ x, p (g x) = f x := by
  classical
  let rep (a : Set.range f) : W := Classical.choose a.2
  have hr (a : Set.range f) : f (rep a) = a.val := Classical.choose_spec a.2
  have hrep : Function.Injective (g ∘ rep) := by
    intro x y eq
    apply Subtype.ext
    exact (hr x).symm.trans (((h (rep x) (rep y)).mpr eq).trans (hr y))
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair (g ∘ rep) Subtype.val hrep Subtype.val_injective
  refine ⟨p, fun x => ?_⟩
  let a : Set.range f := ⟨f x, ⟨x, rfl⟩⟩
  have he : g (rep a) = g x := (h (rep a) x).mp (hr a)
  have eq := hp a
  change p (g (rep a)) = f x at eq
  rwa [he] at eq

private theorem matching_pattern {V : Type} {G : SimpleGraph V} {A B : Set V} {a b c : V}
    (hs : A ∩ B = {a, b, c})
    (fa : (G.induce A).Coloring (Fin 5)) (fb : (G.induce B).Coloring (Fin 5))
    (haa : a ∈ A) (hba : b ∈ A) (hca : c ∈ A)
    (hab : a ∈ B) (hbb : b ∈ B) (hcb : c ∈ B)
    (a_eq : fa ⟨a, haa⟩ = fa ⟨b, hba⟩) (a_ne : fa ⟨a, haa⟩ ≠ fa ⟨c, hca⟩)
    (b_eq : fb ⟨a, hab⟩ = fb ⟨b, hbb⟩) (b_ne : fb ⟨a, hab⟩ ≠ fb ⟨c, hcb⟩) :
    ∀ (x y : (A ∩ B : Set V)), fa ⟨x, x.2.1⟩ = fa ⟨y, y.2.1⟩ ↔
      fb ⟨x, x.2.2⟩ = fb ⟨y, y.2.2⟩ := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  have hx' : x ∈ ({a, b, c} : Set V) := hs ▸ hx
  have hy' : y ∈ ({a, b, c} : Set V) := hs ▸ hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx' hy'
  rcases hx' with hx' | hx' | hx' <;> rcases hy' with hy' | hy' | hy' <;> subst x <;> subst y
  all_goals simp [← a_eq, ← b_eq, a_ne, b_ne, Ne.symm a_ne, Ne.symm b_ne]

private theorem no_three_separator {V : Type} [Fintype V] {G : SimpleGraph V}
    (bad : ¬ G.Colorable 5) (small : SmallerMinorsColorable G)
    (A B : Set V) (cover : A ∪ B = Set.univ)
    (hA : (A \ B).Nonempty) (hB : (B \ A).Nonempty)
    (hcard : (A ∩ B).ncard ≤ 3)
    (cross : ∀ x ∈ A \ B, ∀ y ∈ B \ A, ¬ G.Adj x y) : False := by
  classical
  have hno := no_small_separator bad small
  have hcl := no_clique_separator bad small
  by_cases hle : (A ∩ B).ncard ≤ 2
  · exact hno A B cover hA hB hle cross
  have heq : (A ∩ B).ncard = 3 := by omega
  by_cases clique : G.IsClique (A ∩ B)
  · exact hcl A B cover hA hB clique cross
  obtain ⟨a, b, hab, hnab⟩ := (G.not_isClique_iff).mp clique
  have two : ({a.val, b.val} : Set V).ncard = 2 :=
    Set.ncard_eq_two.mpr ⟨a, b, fun h => hab (Subtype.ext h), rfl⟩
  have hmissing : ((A ∩ B) \ ({a.val, b.val} : Set V)).Nonempty := by
    by_contra missing
    have hsub : A ∩ B ⊆ ({a.val, b.val} : Set V) := by
      intro x hx
      by_contra h
      exact missing ⟨x, hx, h⟩
    have hle' := Set.ncard_le_ncard hsub
    omega
  obtain ⟨c, hc, hcp⟩ := hmissing
  have hca : c ≠ a.val := fun h => hcp (Or.inl h)
  have hcb : c ≠ b.val := fun h => hcp (Or.inr h)
  have hs : A ∩ B = {a.val, b.val, c} := by
    symm
    have hsub : ({a.val, b.val, c} : Set V) ⊆ A ∩ B := by
      intro x hx
      rcases (show x = a.val ∨ x = b.val ∨ x = c by simpa using hx) with rfl | rfl | rfl
      · exact a.2
      · exact b.2
      · exact hc
    apply Set.eq_of_subset_of_ncard_le hsub
    have hthree : ({a.val, b.val, c} : Set V).ncard = 3 :=
      Set.ncard_eq_three.mpr ⟨a.val, b.val, c, fun h => hab (Subtype.ext h),
        hca.symm, hcb.symm, rfl⟩
    rw [heq, hthree]
  have cover' := (Set.union_comm _ _).trans cover
  have cross' : ∀ x ∈ B \ A, ∀ y ∈ A \ B, ¬ G.Adj x y :=
    fun x hx y hy h => cross y hy x hx h.symm
  have card' : (B ∩ A).ncard ≤ 3 := by rwa [Set.inter_comm]
  obtain ⟨C, hCsub, hCne, hCconn, hCclosed⟩ := component_inside G hA
  obtain ⟨D, hDsub, hDne, hDconn, hDclosed⟩ := component_inside G hB
  have touchC (x : V) (hx : x ∈ A ∩ B) : ∃ y ∈ C, G.Adj x y :=
    touches_small_separator hno cover hx hcard cross hCsub hCne hCclosed
  have touchD (x : V) (hx : x ∈ A ∩ B) : ∃ y ∈ D, G.Adj x y :=
    touches_small_separator hno cover' ⟨hx.2, hx.1⟩ card' cross' hDsub hDne hDclosed
  have disCA : Disjoint C B := Set.disjoint_left.mpr (fun _ hx => (hCsub hx).2)
  have disDB : Disjoint D A := Set.disjoint_left.mpr (fun _ hx => (hDsub hx).2)
  have nab : a.val ≠ b.val := fun h => hab (Subtype.ext h)
  obtain ⟨ca, ca_eq, ca_ne⟩ := color_side_matching a.2.1 b.2.1 hc.1 nab hca hcb hnab
    disDB hDconn (touchD a a.2) (touchD b b.2) (touchD c hc) small
  obtain ⟨cb, cb_eq, cb_ne⟩ := color_side_matching a.2.2 b.2.2 hc.2 nab hca hcb hnab
    disCA hCconn (touchC a a.2) (touchC b b.2) (touchC c hc) small
  obtain ⟨p, hp⟩ := align_colors (fun x : (A ∩ B : Set V) => ca ⟨x, x.2.1⟩)
    (fun x => cb ⟨x, x.2.2⟩)
    (matching_pattern hs ca cb a.2.1 b.2.1 hc.1 a.2.2 b.2.2 hc.2 ca_eq ca_ne cb_eq cb_ne)
  exact bad (color_union_of_perm cover cross ca cb p hp)

end OMA.P_arxiv_1809_05975_R1_H2_R1_H3_R1_H1_R1_H3

open OMA.P_arxiv_1809_05975_R1_H2_R1_H3_R1_H1_R1_H3 in
theorem OMA.solution : OMA.R_arxiv_1809_05975_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro V _ G hbad small
  exact ⟨no_clique_separator hbad small, no_three_separator hbad small⟩
