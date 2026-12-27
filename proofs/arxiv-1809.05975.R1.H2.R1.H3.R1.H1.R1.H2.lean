import OMAReductions.R_arxiv_1809_05975_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_1809_05975_R1_H2_R1_H3_R1_H1_R1_H2

open SimpleGraph OMA.S_arxiv_1809_05975

private def BranchModel {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ B : W → Set V,
    (∀ w, (B w).Nonempty ∧ (G.induce (B w)).Connected) ∧
    (∀ u v, u ≠ v → Disjoint (B u) (B v)) ∧
    (∀ u v, H.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y)

private def SmallerMinorsColorable {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
    Fintype.card W < Fintype.card V → BranchModel G H → H.Colorable 5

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


private theorem contract_star_model {V W : Type} (G : SimpleGraph V) (f : V → W)
    (rep : W → V) (hrep : ∀ w, f (rep w) = w)
    (hstar : ∀ x, x = rep (f x) ∨ G.Adj (rep (f x)) x) :
    BranchModel G (G.map f) := by
  let B : W → Set V := fun w => {x | f x = w}
  refine ⟨B, ?_, ?_, ?_⟩
  · intro w
    refine ⟨⟨rep w, hrep w⟩, ?_⟩
    refine (G.induce (B w)).connected_iff_exists_forall_reachable.mpr ⟨⟨rep w, hrep w⟩, ?_⟩
    rintro ⟨x, hx⟩
    change f x = w at hx
    rcases hx ▸ hstar x with he | ha
    · have e : (⟨rep w, hrep w⟩ : B w) = ⟨x, hx⟩ := Subtype.ext he.symm
      exact e ▸ SimpleGraph.Reachable.refl _
    · exact (show (G.induce (B w)).Adj ⟨rep w, hrep w⟩ ⟨x, hx⟩ from ha).reachable
  · intro u v h
    exact Set.disjoint_left.mpr (fun _ hu hv => h (hu.symm.trans hv))
  · intro u v huv
    obtain ⟨_, x, y, hxy, hx, hy⟩ := (G.map_adj' f u v).mp huv
    exact ⟨x, hx, y, hy, hxy⟩

-- Contract the center and the stable set so all vertices of the set receive one color.
private theorem merge_stable_neighbors {V : Type} [Fintype V] {G : SimpleGraph V}
    (small : SmallerMinorsColorable G) {v : V} {A : Set V} (hA : A.Nonempty)
    (hn : A ⊆ G.neighborSet v) (hind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) :
    ∃ c : (G.induce {x | x ≠ v}).Coloring (Fin 5),
      ∀ (x y : {z : V | z ≠ v}), x.val ∈ A → y.val ∈ A → c x = c y := by
  classical
  let S : Set V := Aᶜ
  have hv : v ∈ S := fun h => G.irrefl (hn h)
  let f : V → S := fun x => if hx : x ∈ A then ⟨v, hv⟩ else ⟨x, hx⟩
  have hf (x : V) : (f x).val = if x ∈ A then v else x := by
    by_cases hx : x ∈ A <;> simp [f, hx]
  have hrep (w : S) : f w.val = w := by
    apply Subtype.ext
    rw [hf, if_neg w.2]
  have hstar (x : V) : x = (f x).val ∨ G.Adj (f x).val x := by
    rw [hf]
    by_cases hx : x ∈ A
    · exact Or.inr (by rw [if_pos hx]; exact hn hx)
    · exact Or.inl (by rw [if_neg hx])
  obtain ⟨a, ha⟩ := hA
  have hcard := Fintype.card_lt_of_injective_of_notMem (b := a)
    (Subtype.val : S → V) Subtype.val_injective (by rintro ⟨⟨x, hx⟩, rfl⟩; exact hx ha)
  obtain ⟨c⟩ := small S (G.map f) hcard (contract_star_model G f Subtype.val hrep hstar)
  refine ⟨Coloring.mk (fun x => c (f x.val)) ?_, ?_⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    apply c.valid
    apply SimpleGraph.map_adj_apply' (show G.Adj x y from hxy)
    intro h
    have e := congrArg Subtype.val h
    rw [hf, hf] at e
    change x ≠ v at hx
    change y ≠ v at hy
    change G.Adj x y at hxy
    by_cases ex : x ∈ A <;> by_cases ey : y ∈ A
    · exact hind x ex y ey hxy
    · exact hy (by simpa only [if_pos ex, if_neg ey] using e.symm)
    · exact hx (by simpa only [if_neg ex, if_pos ey] using e)
    · exact hxy.ne (by simpa only [if_neg ex, if_neg ey] using e)
  · intro x y hx hy
    change c (f x.val) = c (f y.val)
    rw [show f x.val = ⟨v, hv⟩ from dif_pos hx, show f y.val = ⟨v, hv⟩ from dif_pos hy]

private theorem complete_minor_of_clique {V : Type} (G : SimpleGraph V) {t : ℕ}
    (e : Fin t → V) (hadj : ∀ i j, i ≠ j → G.Adj (e i) (e j)) :
    HasCompleteMinor G t := by
  refine ⟨fun i => {e i}, fun i => ⟨⟨e i, rfl⟩, connected_singleton G (e i)⟩, ?_, ?_⟩
  · intro i j hij
    exact Set.disjoint_singleton.mpr (hadj i j hij).ne
  · intro i j hij
    exact ⟨e i, rfl, e j, rfl, hadj i j hij⟩

private theorem degree_five_clique {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} (hcard : 5 ≤ G.degree v)
    (hc : G.IsClique (G.neighborSet v)) : HasCompleteMinor G 6 := by
  have h : Fintype.card (Fin 5) ≤ Fintype.card (G.neighborSet v) := by
    simpa only [Fintype.card_fin, G.card_neighborSet_eq_degree] using hcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  let f : Fin 6 → V := Fin.cases v (fun i => (e i).val)
  apply complete_minor_of_clique G f
  intro i j hij
  revert hij
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact fun h => (h rfl).elim
  · exact fun _ => (e j).2
  · exact fun _ => (show G.Adj v (e i).val from (e i).2).symm
  · intro h
    exact hc (e i).2 (e j).2 (fun he => h (congrArg Fin.succ (e.injective (Subtype.ext he))))

private def neighborColor {V : Type} {G : SimpleGraph V} {v : V}
    (c : (G.induce {x | x ≠ v}).Coloring (Fin 5)) (x : G.neighborSet v) : Fin 5 :=
  c ⟨x, (show G.Adj v x from x.2).ne.symm⟩

private theorem extend_at_vertex {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V}
    (c : (G.induce {x | x ≠ v}).Coloring (Fin 5))
    (h : (Finset.univ.image (neighborColor c)).card < 5) : G.Colorable 5 := by
  classical
  let used := Finset.univ.image (neighborColor c)
  obtain ⟨k, hk⟩ : ∃ k : Fin 5, k ∉ used := by
    by_contra! all
    have hle : (Finset.univ : Finset (Fin 5)).card ≤ used.card :=
      Finset.card_le_card (fun x _ => all x)
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    exact (Nat.not_le_of_lt h) hle
  let d : V → Fin 5 := fun x => if hx : x = v then k else c ⟨x, hx⟩
  have free (x : V) (hx : G.Adj v x) : k ≠ c ⟨x, hx.ne.symm⟩ := by
    intro e
    apply hk
    exact Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, e.symm⟩
  refine ⟨Coloring.mk d ?_⟩
  intro x y hxy
  by_cases hx : x = v
  · subst x
    simpa only [d, dif_pos rfl, dif_neg hxy.ne.symm] using free y hxy
  · by_cases hy : y = v
    · subst y
      simpa only [d, dif_neg hx, dif_pos rfl] using (free x hxy.symm).symm
    · simpa only [d, dif_neg hx, dif_neg hy] using c.valid
        (show (G.induce {x | x ≠ v}).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)

private theorem stable_neighbor_bound {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (bad : ¬ G.Colorable 5) (small : SmallerMinorsColorable G)
    (v : V) (A : Finset (G.neighborSet v)) (hA : A.Nonempty)
    (hind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x.val y.val) :
    A.card + 4 ≤ G.degree v := by
  classical
  by_contra! hdeg
  obtain ⟨a, ha⟩ := hA
  let T : Set V := Subtype.val '' (A : Set (G.neighborSet v))
  have hn : T ⊆ G.neighborSet v := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have ht : T.Nonempty := ⟨a.val, ⟨a, ha, rfl⟩⟩
  obtain ⟨c, hc⟩ := merge_stable_neighbors small ht hn
    (by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact hind x hx y hy)
  let outside := (Finset.univ : Finset (G.neighborSet v)) \ A
  have hs : A ⊆ (Finset.univ : Finset (G.neighborSet v)) := Finset.subset_univ A
  have hc_out : outside.card = G.degree v - A.card := by
    rw [Finset.card_sdiff_of_subset hs, Finset.card_univ, G.card_neighborSet_eq_degree]
  have hbound : (Finset.univ.image (neighborColor c)).card < 5 := by
    have hsub : Finset.univ.image (neighborColor c) ⊆
        insert (neighborColor c a) (outside.image (neighborColor c)) := by
      intro k hk
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hk
      by_cases hx : x ∈ A
      · have he : neighborColor c x = neighborColor c a :=
          hc _ _ ⟨x, hx, rfl⟩ ⟨a, ha, rfl⟩
        exact Finset.mem_insert.mpr (Or.inl he)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
          ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩))
    have h₁ := Finset.card_le_card hsub
    have h₂ := Finset.card_insert_le (s := outside.image (neighborColor c)) (a := neighborColor c a)
    have h₃ : (outside.image (neighborColor c)).card ≤ outside.card := Finset.card_image_le
    omega
  exact bad (extend_at_vertex c hbound)

private theorem minimum_degree_six {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (free : ¬ HasCompleteMinor G 6)
    (bad : ¬ G.Colorable 5) (small : SmallerMinorsColorable G) : ∀ v, 6 ≤ G.degree v := by
  classical
  intro v
  by_contra! hdeg
  have hsize : (Finset.univ : Finset (G.neighborSet v)).card = G.degree v := by
    rw [Finset.card_univ, G.card_neighborSet_eq_degree]
  by_cases hlt : G.degree v < 5
  · obtain ⟨c⟩ := color_induce small (S := {x | x ≠ v}) (x := v) (fun h => h rfl)
    exact bad (extend_at_vertex c ((Finset.card_image_le.trans_eq hsize).trans_lt hlt))
  · have hnc : ¬ G.IsClique (G.neighborSet v) := fun hc =>
      free (degree_five_clique (Nat.le_of_not_gt hlt) hc)
    obtain ⟨a, b, hab, hnab⟩ := (G.not_isClique_iff).mp hnc
    have hind : ∀ x ∈ ({a, b} : Finset (G.neighborSet v)), ∀ y ∈ ({a, b} :
        Finset (G.neighborSet v)), ¬ G.Adj x.val y.val := by
      intro x hx y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> subst x <;> subst y
      · exact G.irrefl
      · exact hnab
      · exact fun h => hnab h.symm
      · exact G.irrefl
    have got := stable_neighbor_bound bad small v {a, b} ⟨a, by simp⟩ hind
    have htwo : ({a, b} : Finset (G.neighborSet v)).card = 2 := Finset.card_pair hab
    omega

end OMA.P_arxiv_1809_05975_R1_H2_R1_H3_R1_H1_R1_H2

open OMA.P_arxiv_1809_05975_R1_H2_R1_H3_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_arxiv_1809_05975_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro V _ G _ hfree hbad small
  exact ⟨minimum_degree_six hfree hbad small, stable_neighbor_bound hbad small⟩
