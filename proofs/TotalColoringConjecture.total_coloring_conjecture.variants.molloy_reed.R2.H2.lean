import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2
import Mathlib

/-!
# A vertex colouring with reject degree at most 770

Given any proper edge colouring of a finite d-regular graph with d+1 colours,
use the same colours on the vertices. Minimize the maximum number of neighbours
whose colours equal the labels of their edges to a vertex. At a vertex with at
least 768 such neighbours, form three disjoint blocks of local changes. A finite
local lemma chooses a change in each block, with all changes compatible. At
most two new hits arrive at any vertex. The last step counts unordered edges,
including at most one edge rejected at the vertex itself.

This is the prescribed-edge-colouring step in the Molloy–Reed reduction.
The two-vertex recolouring and simultaneous improvement idea is due to
the author of PR 293799 for the partial-colouring subproblem. Here we prove
the bounds independently with blocks of size 128d, and account for the
undirected edges. The finite local lemma is adapted from PR 242692.
-/

-- Step TotalColoringConjecture.total_coloring_conjecture.variants.molloy_reed.R2.H2
-- Credit: @mattdax
-- Recolouring strategy from the partial-colouring submission
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/293799

open Finset SimpleGraph
open scoped Classical
namespace RejectBound

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
abbrev Choice (V : Type) (d : ℕ) := V × Fin (d+1)

noncomputable def loadSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (l : V → V → Fin (d+1)) (f : V → Fin (d+1)) (u : V) : Finset V :=
  (G.neighborFinset u).filter fun x => f x = l u x

def LabelUnique (G : SimpleGraph V) (l : V → V → Fin (d+1)) : Prop :=
  ∀ u w x, G.Adj u x → G.Adj w x → l u x = l w x → u = w

def BadPair (G : SimpleGraph V) (l : V → V → Fin (d+1)) (a b : Choice V d) : Prop :=
  a.1 = b.1 ∨ (G.Adj a.1 b.1 ∧ a.2 = b.2) ∨
    (∃ u, G.Adj u a.1 ∧ a.2 = l u a.1 ∧ G.Adj u b.1 ∧ b.2 = l u b.1)

def Clash (G : SimpleGraph V) (l : V → V → Fin (d+1))
    (T : Choice V d → Finset (Choice V d)) (p q : Choice V d) : Prop :=
  ∃ a ∈ T p, ∃ b ∈ T q, BadPair G l a b

structure PatchOK (G : SimpleGraph V) (f : V → Fin (d+1)) (p : Choice V d)
    (S : Finset (Choice V d)) : Prop where
  main : p ∈ S
  change : p.2 ≠ f p.1
  size : S.card ≤ 2
  single : ∀ a ∈ S, ∀ b ∈ S, a.1 = b.1 → a.2 = b.2
  proper : ∀ a ∈ S, ∀ b ∈ S, G.Adj a.1 b.1 → a.2 ≠ b.2
  safe : ∀ a ∈ S, ∀ y, G.Adj a.1 y → f y = a.2 → ∃ b ∈ S, b.1 = y

structure Scheme (G : SimpleGraph V) (f : V → Fin (d+1)) (D : Finset (Choice V d))
    (T : Choice V d → Finset (Choice V d)) : Prop where
  ok : ∀ p ∈ D, PatchOK G f p (T p)
  rich : ∀ x, d ≤ 2 * (D.filter fun p => p.1 = x).card
  sites : ∀ y, (D.filter fun p => ∃ a ∈ T p, a.1 = y).card ≤ 2*d
  pairs : ∀ a, (D.filter fun p => a ∈ T p).card ≤ 3

def OptionsOK (G : SimpleGraph V) (f : V → Fin (d+1))
    (g : V → V → Fin (d+1)) : Prop :=
  ∀ y, (∀ x, G.Adj y x → g y x ≠ f y) ∧
    (∀ x z, G.Adj y x → G.Adj y z → z ≠ x → g y x ≠ f z) ∧
    ∀ a, ((univ : Finset V).filter fun x => G.Adj y x ∧ g y x = a).card ≤ 2

-- Among the d colors other than c, each color seen at least twice accounts for
-- at most twice its excess over one. The missing colors pay for these excesses.
omit [Fintype V] [DecidableEq V] in
private lemma option_counts (s : Finset V) (hs : s.card = d)
    (f : V → Fin (d+1)) (c : Fin (d+1)) :
    let C := (univ : Finset (Fin (d+1))).filter fun a ↦ a ≠ c
    let n := fun a ↦ (s.filter fun z ↦ f z = a).card
    d ≤ 2 * (C.filter fun a ↦ n a ≤ 1).card ∧
      (s.filter fun z ↦ f z ∈ C.filter fun a ↦ 1 < n a).card ≤
        (C.filter fun a ↦ n a = 0).card * 2 := by
  intro C n
  have hC : C.card = d := by
    simp only [C, filter_ne', card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  have hn : ∑ a ∈ C, n a ≤ d := by
    unfold n
    rw [sum_card_fiberwise_eq_card_filter]
    exact (card_filter_le _ _).trans hs.le
  constructor
  · have h : (∑ _a ∈ C, (2 : ℕ)) ≤
        ∑ a ∈ C, (n a + 2 * (if n a ≤ 1 then 1 else 0)) := by
      refine sum_le_sum fun a _ ↦ ?_
      split <;> omega
    rw [sum_add_distrib, ← mul_sum, ← Finset.card_filter, sum_const, smul_eq_mul, hC] at h
    omega
  · have h : (∑ a ∈ C, ((if 1 < n a then n a else 0) + 2)) ≤
        ∑ a ∈ C, (2 * n a + 2 * (if n a = 0 then 1 else 0)) := by
      refine sum_le_sum fun a _ ↦ ?_
      split_ifs <;> omega
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← Finset.card_filter,
      ← sum_filter, sum_const, smul_eq_mul, hC] at h
    rw [← sum_card_fiberwise_eq_card_filter]
    change (∑ a ∈ C.filter (fun a ↦ 1 < n a), n a) ≤ _
    omega

omit [DecidableEq V] in
lemma many_colors (G : SimpleGraph V) [DecidableRel G.Adj] (hr : G.IsRegularOfDegree d)
    (f : V → Fin (d+1)) (x : V) :
    d ≤ 2 * ((univ : Finset (Fin (d+1))).filter fun a ↦ a ≠ f x ∧
      ((G.neighborFinset x).filter fun y ↦ f y = a).card ≤ 1).card := by
  simpa only [filter_filter] using
    (option_counts (G.neighborFinset x) (hr.degree_eq x) f (f x)).1

-- At a vertex y, give every neighbor with a repeated color a distinct slot
-- (an unused color and one bit). The singleton colors need no new slots.
private lemma get_options_at (G : SimpleGraph V) [DecidableRel G.Adj]
    (hr : G.IsRegularOfDegree d) (f : V → Fin (d+1))
    (hf : ∀ x y, G.Adj x y → f x ≠ f y) (y : V) :
    ∃ g : V → Fin (d+1), (∀ x, G.Adj y x → g x ≠ f y) ∧
      (∀ x z, G.Adj y x → G.Adj y z → z ≠ x → g x ≠ f z) ∧
      ∀ a, ((univ : Finset V).filter fun x ↦ G.Adj y x ∧ g x = a).card ≤ 2 := by
  let s := G.neighborFinset y
  let C := (univ : Finset (Fin (d+1))).filter fun a ↦ a ≠ f y
  let n := fun a ↦ (s.filter fun z ↦ f z = a).card
  let U := C.filter fun a ↦ n a = 0
  let B := s.filter fun z ↦ f z ∈ C.filter fun a ↦ 1 < n a
  have hB : B.card ≤ U.card * 2 := (option_counts s (hr.degree_eq y) f (f y)).2
  have hb : Fintype.card B ≤ Fintype.card (U × Bool) := by
    simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] using hB
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hb
  let g := fun x ↦ if h : x ∈ B then (e ⟨x, h⟩).1.val else f x
  let bit := fun x ↦ if h : x ∈ B then (e ⟨x, h⟩).2 else false
  have free : ∀ x ∈ B, g x ∈ U := by
    intro x hx
    simp only [g, dif_pos hx]
    exact (e ⟨x, hx⟩).1.property
  have safe : ∀ x z, G.Adj y x → G.Adj y z → z ≠ x → g x ≠ f z := by
    intro x z hx hz hzx he
    by_cases hxB : x ∈ B
    · have hzero : n (g x) = 0 := (mem_filter.mp (free x hxB)).2
      have hpos : 0 < n (g x) :=
        card_pos.mpr ⟨z, mem_filter.mpr ⟨(G.mem_neighborFinset y z).mpr hz, he.symm⟩⟩
      exact (ne_of_gt hpos) hzero
    · have hfx : f x = f z := by simpa only [g, dif_neg hxB] using he
      have hxs : x ∈ s := (G.mem_neighborFinset y x).mpr hx
      have hn : 1 < n (f x) := one_lt_card.mpr
        ⟨z, mem_filter.mpr ⟨(G.mem_neighborFinset y z).mpr hz, hfx.symm⟩,
         x, mem_filter.mpr ⟨hxs, rfl⟩, hzx⟩
      have hC : f x ∈ C := mem_filter.mpr ⟨mem_univ _, hf x y hx.symm⟩
      exact hxB (mem_filter.mpr ⟨hxs, mem_filter.mpr ⟨hC, hn⟩⟩)
  refine ⟨g, ?_, safe, ?_⟩
  · intro x hx
    by_cases hxB : x ∈ B
    · exact (mem_filter.mp (mem_filter.mp (free x hxB)).1).2
    · simpa only [g, dif_neg hxB] using hf x y hx.symm
  · intro a
    rw [← Fintype.card_bool, ← card_univ]
    apply card_le_card_of_injOn bit (fun _ _ ↦ mem_univ _)
    intro x hx z hz hbit
    obtain ⟨hxy, hxa⟩ := (mem_filter.mp hx).2
    obtain ⟨hzy, hza⟩ := (mem_filter.mp hz).2
    have hg : g x = g z := hxa.trans hza.symm
    by_contra hxz
    have hxB : x ∈ B := by
      by_contra h
      exact safe z x hzy hxy hxz (by simpa only [g, dif_neg h] using hg.symm)
    have hzB : z ∈ B := by
      by_contra h
      exact safe x z hxy hzy (Ne.symm hxz) (by simpa only [g, dif_neg h] using hg)
    have h : (⟨x, hxB⟩ : B) = ⟨z, hzB⟩ := by
      apply e.injective
      refine Prod.ext (Subtype.ext ?_) ?_
      · simpa only [g, dif_pos hxB, dif_pos hzB] using hg
      · simpa only [bit, dif_pos hxB, dif_pos hzB] using hbit
    exact hxz (congrArg Subtype.val h)

lemma get_options (G : SimpleGraph V) [DecidableRel G.Adj] (hr : G.IsRegularOfDegree d)
    (f : V → Fin (d+1)) (hf : ∀ x y, G.Adj x y → f x ≠ f y) :
    ∃ g, OptionsOK G f g := by
  choose g hg using get_options_at G hr f hf
  refine ⟨g, fun y ↦ ⟨(hg y).1, (hg y).2.1, fun a ↦ ?_⟩⟩
  -- OptionsOK uses classical decidability for adjacency.
  have transfer (p : V → Prop) (i j : DecidablePred p) :
      (@Finset.filter V p i univ).card = (@Finset.filter V p j univ).card := by
    rw [Subsingleton.elim i j]
  refine le_trans ?_ ((hg y).2.2 a)
  exact (transfer _ _ _).le

/-- For each usable colour at x, recolour x and its unique neighbour of
that colour, if present. For a given helper y, the main colour must be
f y, so the main vertex determines the entire choice. -/
lemma get_scheme (G : SimpleGraph V) [DecidableRel G.Adj]
    (hr : G.IsRegularOfDegree d) (f : V → Fin (d+1))
    (hf : ∀ x y, G.Adj x y → f x ≠ f y) (g : V → V → Fin (d+1))
    (hg : OptionsOK G f g)
    (many : ∀ x : V, d ≤ 2 * ((univ : Finset (Fin (d+1))).filter fun a =>
      a ≠ f x ∧ ((G.neighborFinset x).filter fun y => f y = a).card ≤ 1).card) :
    ∃ D T, Scheme G f D T := by
  let N (p : Choice V d) := (G.neighborFinset p.1).filter fun y => f y = p.2
  let D := (univ : Finset (Choice V d)).filter fun p => p.2 ≠ f p.1 ∧ (N p).card ≤ 1
  let T (p : Choice V d) := insert p ((N p).image fun y => (y, g y p.1))
  have memN (p : Choice V d) (y : V) :
      y ∈ N p ↔ G.Adj p.1 y ∧ f y = p.2 := by
    simp only [N, mem_filter, mem_neighborFinset]
  have memT (p a : Choice V d) :
      a ∈ T p ↔ p = a ∨ ∃ y ∈ N p, (y, g y p.1) = a := by
    simp only [T, mem_insert, mem_image, eq_comm (a := p)]
  have main (p : Choice V d) : p ∈ T p := (memT p p).mpr (Or.inl rfl)
  refine ⟨D, T, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hc, hN⟩ := (mem_filter.mp hp).2
    refine ⟨main p, hc, ?_, ?_, ?_, ?_⟩
    · exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans hN) 1)
    · intro a ha b hb h
      rcases (memT p a).mp ha with rfl | ⟨y, hy, rfl⟩ <;>
        rcases (memT p b).mp hb with rfl | ⟨z, hz, rfl⟩
      · rfl
      · exact (((memN p z).mp hz).1.ne h).elim
      · exact (((memN p y).mp hy).1.ne h.symm).elim
      · exact congrArg (fun w => g w p.1) h
    · intro a ha b hb h
      rcases (memT p a).mp ha with rfl | ⟨y, hy, rfl⟩ <;>
        rcases (memT p b).mp hb with rfl | ⟨z, hz, rfl⟩
      · exact (h.ne rfl).elim
      · have hz' := (memN p z).mp hz
        exact fun heq => (hg z).1 p.1 hz'.1.symm (heq.symm.trans hz'.2.symm)
      · have hy' := (memN p y).mp hy
        exact fun heq => (hg y).1 p.1 hy'.1.symm (heq.trans hy'.2.symm)
      · exact (hf y z h (((memN p y).mp hy).2.trans ((memN p z).mp hz).2.symm)).elim
    · intro a ha z hz heq
      rcases (memT p a).mp ha with rfl | ⟨y, hy, rfl⟩
      · exact ⟨(z, g z p.1), (memT p _).mpr
          (Or.inr ⟨z, (memN p z).mpr ⟨hz, heq⟩, rfl⟩), rfl⟩
      · refine ⟨p, main p, ?_⟩
        exact Eq.symm (by
          by_contra h
          exact (hg y).2.1 p.1 z ((memN p y).mp hy).1.symm hz h heq.symm)
  · intro x
    refine (many x).trans (Nat.mul_le_mul_left 2 ?_)
    apply card_le_card_of_injOn (fun a => (x, a))
    · intro a ha
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩, rfl⟩
    · intro a _ b _ h
      exact congrArg Prod.snd h
  · intro y
    let A := ((univ : Finset (Fin (d+1))).erase (f y)).image fun c => (y, c)
    let B := (G.neighborFinset y).image fun x => (x, f y)
    have sub : (D.filter fun p => ∃ a ∈ T p, a.1 = y) ⊆ A ∪ B := by
      intro p hp
      obtain ⟨hpD, a, ha, h⟩ := mem_filter.mp hp
      rcases (memT p a).mp ha with rfl | ⟨z, hz, rfl⟩
      · subst y
        exact mem_union_left _ (mem_image.mpr
          ⟨p.2, mem_erase.mpr ⟨(mem_filter.mp hpD).2.1, mem_univ _⟩, rfl⟩)
      · change z = y at h
        subst z
        obtain ⟨hy, heq⟩ := (memN p y).mp hz
        exact mem_union_right _ (mem_image.mpr
          ⟨p.1, (G.mem_neighborFinset y p.1).mpr hy.symm, Prod.ext rfl heq⟩)
    refine ((card_le_card sub).trans (card_union_le _ _)).trans ?_
    refine (Nat.add_le_add card_image_le card_image_le).trans ?_
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      card_neighborFinset_eq_degree, hr.degree_eq]
    omega
  · intro a
    obtain ⟨X, cardX, memX⟩ : ∃ X : Finset V, X.card ≤ 2 ∧
        ∀ x, x ∈ X ↔ G.Adj a.1 x ∧ g a.1 x = a.2 := by
      refine ⟨_, (hg a.1).2.2 a.2, ?_⟩
      intro x
      simp only [mem_filter, mem_univ, true_and]
    let B := X.image fun x => (x, f a.1)
    have sub : (D.filter fun p => a ∈ T p) ⊆ insert a B := by
      intro p hp
      rcases (memT p a).mp (mem_filter.mp hp).2 with h | ⟨y, hy, h⟩
      · exact mem_insert.mpr (Or.inl h)
      · obtain ⟨hxy, heq⟩ := (memN p y).mp hy
        refine mem_insert.mpr (Or.inr (mem_image.mpr ⟨p.1, ?_, ?_⟩))
        · rw [memX, ← h]
          exact ⟨hxy.symm, rfl⟩
        · rw [← h]
          exact Prod.ext rfl heq
    have hB : B.card ≤ 2 := (show B.card ≤ X.card from card_image_le).trans cardX
    exact ((card_le_card sub).trans (card_insert_le _ _)).trans (Nat.add_le_add_right hB 1)

omit [Fintype V] [DecidableEq V] in
/-- A conflicting pair of assignments also witnesses the reverse clash. -/
lemma clash_symm (G : SimpleGraph V) (l : V → V → Fin (d+1))
    (T : Choice V d → Finset (Choice V d)) (p q : Choice V d) :
    Clash G l T p q → Clash G l T q p := by
  rintro ⟨a, ha, b, hb, h⟩
  refine ⟨b, hb, a, ha, ?_⟩
  rcases h with h | ⟨hadj, heq⟩ | ⟨u, hu, hx, hv, hy⟩
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl ⟨hadj.symm, heq.symm⟩)
  · exact Or.inr (Or.inr ⟨u, hv, hy, hu, hx⟩)

/-- Each of the at most two assignments in a patch rules out at most eight
times the degree in patches, counting site, adjacency and label conflicts. -/
lemma clash_bound (G : SimpleGraph V) [DecidableRel G.Adj] (hr : G.IsRegularOfDegree d)
    (l : V → V → Fin (d+1)) (hl : LabelUnique G l) (f : V → Fin (d+1))
    (D : Finset (Choice V d)) (T : Choice V d → Finset (Choice V d))
    (hs : Scheme G f D T) (p : Choice V d) (hp : p ∈ D) :
    (D.filter (Clash G l T p)).card ≤ 16*d := by
  -- Prescribing one color at each neighbor accounts for at most three patches per edge.
  let around (x : V) (c : V → Fin (d+1)) :=
    (G.neighborFinset x).biUnion fun y ↦ D.filter fun q ↦ (y, c y) ∈ T q
  have hcard (x : V) (c : V → Fin (d+1)) : (around x c).card ≤ 3*d := by
    calc
      _ ≤ (G.neighborFinset x).card * 3 :=
        card_biUnion_le_card_mul _ _ _ fun y _ ↦ hs.pairs (y, c y)
      _ = 3*d := by rw [card_neighborFinset_eq_degree, hr x, Nat.mul_comm]
  let blocked (a : Choice V d) := D.filter fun q ↦ ∃ b ∈ T q, BadPair G l a b
  have one (a : Choice V d) : (blocked a).card ≤ 8*d := by
    -- When there is no label hit, any vertex can serve as the unused center.
    obtain ⟨u, hu⟩ : ∃ u, ∀ w, G.Adj w a.1 → a.2 = l w a.1 → w = u := by
      by_cases hit : ∃ u, G.Adj u a.1 ∧ a.2 = l u a.1
      · obtain ⟨u, hadj, heq⟩ := hit
        exact ⟨u, fun w hw h ↦ hl w u a.1 hw hadj (h.symm.trans heq)⟩
      · exact ⟨a.1, fun w hw h ↦ (hit ⟨w, hw, h⟩).elim⟩
    let sites := D.filter fun q ↦ ∃ b ∈ T q, b.1 = a.1
    have cover : blocked a ⊆ sites ∪ around a.1 (fun _ ↦ a.2) ∪ around u (l u) := by
      intro q hq
      obtain ⟨hd, b, hb, hbad⟩ := mem_filter.mp hq
      rcases hbad with h | ⟨hadj, heq⟩ | ⟨w, hw, hx, hy, hz⟩
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hd, b, hb, h.symm⟩))
      · refine mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
          ⟨b.1, (G.mem_neighborFinset _ _).mpr hadj, mem_filter.mpr ⟨hd, ?_⟩⟩))
        simpa only [heq] using hb
      · have hwu := hu w hw hx
        subst w
        refine mem_union_right _ (mem_biUnion.mpr
          ⟨b.1, (G.mem_neighborFinset _ _).mpr hy, mem_filter.mpr ⟨hd, ?_⟩⟩)
        simpa only [← hz] using hb
    calc
      _ ≤ (sites ∪ around a.1 (fun _ ↦ a.2) ∪ around u (l u)).card := card_le_card cover
      _ ≤ (sites.card + (around a.1 (fun _ ↦ a.2)).card) + (around u (l u)).card :=
        (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      _ ≤ (2*d + 3*d) + 3*d :=
        Nat.add_le_add (Nat.add_le_add (hs.sites a.1) (hcard _ _)) (hcard _ _)
      _ = 8*d := by omega
  calc
    _ ≤ ((T p).biUnion blocked).card := by
      apply card_le_card
      intro q hq
      obtain ⟨hd, a, ha, h⟩ := mem_filter.mp hq
      exact mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨hd, h⟩⟩
    _ ≤ (T p).card * (8*d) := card_biUnion_le_card_mul _ _ _ fun a _ ↦ one a
    _ ≤ 2 * (8*d) := Nat.mul_le_mul_right _ (hs.ok p hp).size
    _ = 16*d := by omega

/-- Split the choices above each heavily loaded vertex into three disjoint blocks.
Label uniqueness ensures that different vertices use disjoint choices as well. -/
lemma make_blocks (G : SimpleGraph V) [DecidableRel G.Adj] (l : V → V → Fin (d+1))
    (hl : LabelUnique G l) (f : V → Fin (d+1)) (D : Finset (Choice V d))
    (rich : ∀ x, d ≤ 2 * (D.filter fun p => p.1 = x).card) :
    ∃ P : ({u : V // 768 ≤ (loadSet G l f u).card} × Fin 3) → Finset (Choice V d),
      (∀ i, P i ⊆ D) ∧ (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      (∀ i, 128*d ≤ (P i).card) ∧ ∀ i, ∀ p ∈ P i, p.1 ∈ loadSet G l f i.1.val := by
  let U := {u : V // 768 ≤ (loadSet G l f u).card}
  let pool (u : U) := D.filter fun p ↦ p.1 ∈ loadSet G l f u.val
  have hcard (u : U) : Fintype.card (Fin 3 × Fin (128*d)) ≤ (pool u).card := by
    have hsum : 768*d ≤ 2 * (pool u).card := by
      unfold pool
      rw [← sum_card_fiberwise_eq_card_filter D (loadSet G l f u.val) Prod.fst, mul_sum]
      calc
        768*d ≤ (loadSet G l f u.val).card * d := Nat.mul_le_mul_right d u.property
        _ = ∑ _ ∈ loadSet G l f u.val, d := by simp
        _ ≤ _ := sum_le_sum fun x _ ↦ rich x
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega
  choose e he using fun u : U ↦ Function.Embedding.exists_of_card_le_finset (hcard u)
  let pick (i : U × Fin 3) (k : Fin (128*d)) := e i.1 (i.2, k)
  have ok (i : U × Fin 3) (k : Fin (128*d)) :
      pick i k ∈ D ∧ (pick i k).1 ∈ loadSet G l f i.1.val := by
    have h : pick i k ∈ pool i.1 := he i.1 ⟨(i.2, k), rfl⟩
    exact mem_filter.mp h
  have unique {i j : U × Fin 3} {a b : Fin (128*d)} (h : pick i a = pick j b) :
      i = j ∧ a = b := by
    obtain ⟨u, m⟩ := i
    obtain ⟨v, n⟩ := j
    have hu := (ok (u, m) a).2
    have hv := (ok (v, n) b).2
    rw [← h] at hv
    obtain ⟨hux, hfu⟩ := mem_filter.mp hu
    obtain ⟨hvx, hfv⟩ := mem_filter.mp hv
    have huv : u = v := Subtype.ext <| hl _ _ _ (G.mem_neighborFinset _ _ |>.mp hux)
      (G.mem_neighborFinset _ _ |>.mp hvx) (hfu.symm.trans hfv)
    subst v
    have heq : (m, a) = (n, b) := (e u).injective h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨rfl, rfl⟩
  refine ⟨fun i ↦ univ.image (pick i), ?_, ?_, ?_, ?_⟩
  · intro i p hp
    obtain ⟨k, _, rfl⟩ := mem_image.mp hp
    exact (ok i k).1
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨a, _, rfl⟩ := mem_image.mp hp
    obtain ⟨b, _, h⟩ := mem_image.mp hq
    exact hij (unique h.symm).1
  · intro i
    have hinj : Function.Injective (pick i) := fun _ _ h ↦ (unique h).2
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  · intro i p hp
    obtain ⟨k, _, rfl⟩ := mem_image.mp hp
    exact (ok i k).2


-- Credit: @pankajarm, merged PR 242692, Molloy–Reed R2.H2.R3.H2, lines 7–392.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/242692 (via LTS Wiki)
-- Reuse the finite local lemma in AbstractLLL through exists_good_of_deg.
namespace MolloyReedClusterLLL

section AbstractLLL

variable {U ι : Type*} [Fintype U] [DecidableEq U] [Fintype ι] [DecidableEq ι]
variable {m : ℕ} (v1 v2 : ι → U) (c1 c2 : ι → Fin m)

private def ev (i : ι) (f : U → Fin m) : Prop :=
  f (v1 i) = c1 i ∧ f (v2 i) = c2 i

private instance (i : ι) (f : U → Fin m) : Decidable (ev v1 v2 c1 c2 i f) :=
  inferInstanceAs (Decidable (_ ∧ _))

private def touches (u : U) (i : ι) : Prop :=
  v1 i = u ∨ v2 i = u

private instance (u : U) (i : ι) : Decidable (touches v1 v2 u i) :=
  inferInstanceAs (Decidable (_ ∨ _))

private def nbhd (u : U) : Finset ι :=
  Finset.univ.filter (touches v1 v2 u)

private def goodSet (S : Finset ι) : Finset (U → Fin m) :=
  Finset.univ.filter fun f => ∀ i ∈ S, ¬ ev v1 v2 c1 c2 i f

private def badAtSet (S : Finset ι) (i : ι) : Finset (U → Fin m) :=
  Finset.univ.filter fun f => ev v1 v2 c1 c2 i f ∧ ∀ j ∈ S, ¬ ev v1 v2 c1 c2 j f

private lemma card_ev_and_good (i : ι) (hne : v1 i ≠ v2 i) (S₀ : Finset ι)
    (hdisj : ∀ j ∈ S₀, ¬ touches v1 v2 (v1 i) j ∧ ¬ touches v1 v2 (v2 i) j) :
    m ^ 2 * (badAtSet v1 v2 c1 c2 S₀ i).card = (goodSet v1 v2 c1 c2 S₀).card := by
  have hcard_prod : (badAtSet v1 v2 c1 c2 S₀ i ×ˢ (Finset.univ : Finset (Fin m × Fin m))).card =
      (goodSet v1 v2 c1 c2 S₀).card := by
    refine Finset.card_bij
      (fun (p : (U → Fin m) × (Fin m × Fin m)) _ =>
        Function.update (Function.update p.1 (v1 i) p.2.1) (v2 i) p.2.2)
      ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, badAtSet, Finset.mem_filter, Finset.mem_univ, true_and,
        and_true] at hp
      simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j hj
      have hd := hdisj j hj
      simp only [touches, not_or] at hd
      have h1 : Function.update (Function.update p.1 (v1 i) p.2.1) (v2 i) p.2.2 (v1 j) = p.1 (v1 j) := by
        rw [Function.update_of_ne hd.2.1, Function.update_of_ne hd.1.1]
      have h2 : Function.update (Function.update p.1 (v1 i) p.2.1) (v2 i) p.2.2 (v2 j) = p.1 (v2 j) := by
        rw [Function.update_of_ne hd.2.2, Function.update_of_ne hd.1.2]
      rw [ev, h1, h2]
      exact hp.2 j hj
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_product, badAtSet, Finset.mem_filter, Finset.mem_univ, true_and,
        and_true] at hp₁ hp₂
      have ha : p₁.2.1 = p₂.2.1 := by
        have h := congr_fun heq (v1 i)
        simpa [Function.update_of_ne hne] using h
      have hb : p₁.2.2 = p₂.2.2 := by
        have h := congr_fun heq (v2 i)
        simpa using h
      have hf : p₁.1 = p₂.1 := by
        funext x
        by_cases hx2 : x = v2 i
        · subst hx2; exact hp₁.1.2.trans hp₂.1.2.symm
        · by_cases hx1 : x = v1 i
          · subst hx1; exact hp₁.1.1.trans hp₂.1.1.symm
          · have h := congr_fun heq x
            simpa [Function.update_of_ne hx2, Function.update_of_ne hx1] using h
      exact Prod.ext hf (Prod.ext ha hb)
    · intro g hg
      simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨(Function.update (Function.update g (v1 i) (c1 i)) (v2 i) (c2 i), (g (v1 i), g (v2 i))),
        ?_, ?_⟩
      · simp only [Finset.mem_product, badAtSet, Finset.mem_filter, Finset.mem_univ, true_and,
          and_true]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · simp [Function.update_of_ne hne]
        · simp
        · intro j hj
          have hd := hdisj j hj
          simp only [touches, not_or] at hd
          have h1 : Function.update (Function.update g (v1 i) (c1 i)) (v2 i) (c2 i) (v1 j) = g (v1 j) := by
            rw [Function.update_of_ne hd.2.1, Function.update_of_ne hd.1.1]
          have h2 : Function.update (Function.update g (v1 i) (c1 i)) (v2 i) (c2 i) (v2 j) = g (v2 j) := by
            rw [Function.update_of_ne hd.2.2, Function.update_of_ne hd.1.2]
          rw [ev, h1, h2]
          exact hg j hj
      · funext x
        by_cases hx2 : x = v2 i
        · subst hx2; simp
        · by_cases hx1 : x = v1 i
          · subst hx1; simp [Function.update_of_ne hne]
          · simp [Function.update_of_ne hx2, Function.update_of_ne hx1]
  rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcard_prod
  linarith [show m ^ 2 * (badAtSet v1 v2 c1 c2 S₀ i).card = (badAtSet v1 v2 c1 c2 S₀ i).card * (m * m) by ring]

private lemma goodSet_union_bound (S C : Finset ι) :
    (goodSet v1 v2 c1 c2 S).card ≤
      (goodSet v1 v2 c1 c2 (S ∪ C)).card + ∑ i ∈ C, (badAtSet v1 v2 c1 c2 S i).card := by
  have hsub : goodSet v1 v2 c1 c2 S ⊆
      goodSet v1 v2 c1 c2 (S ∪ C) ∪ C.biUnion (fun i => badAtSet v1 v2 c1 c2 S i) := by
    intro f hf
    simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    by_cases hC : ∀ i ∈ C, ¬ ev v1 v2 c1 c2 i f
    · refine Finset.mem_union_left _ ?_
      simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      intro j hj
      rcases hj with hj | hj
      · exact hf j hj
      · exact hC j hj
    · push Not at hC
      rcases hC with ⟨i, hi, hev⟩
      refine Finset.mem_union_right _ ?_
      refine Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩
      simp only [badAtSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hev, hf⟩
  calc (goodSet v1 v2 c1 c2 S).card
      ≤ (goodSet v1 v2 c1 c2 (S ∪ C) ∪ C.biUnion (fun i => badAtSet v1 v2 c1 c2 S i)).card :=
        Finset.card_le_card hsub
    _ ≤ (goodSet v1 v2 c1 c2 (S ∪ C)).card +
          (C.biUnion (fun i => badAtSet v1 v2 c1 c2 S i)).card := Finset.card_union_le _ _
    _ ≤ (goodSet v1 v2 c1 c2 (S ∪ C)).card + ∑ i ∈ C, (badAtSet v1 v2 c1 c2 S i).card :=
        Nat.add_le_add_left Finset.card_biUnion_le _

private lemma badAtSet_mono {S₀ S : Finset ι} (hsub : S₀ ⊆ S) (i : ι) :
    (badAtSet v1 v2 c1 c2 S i).card ≤ (badAtSet v1 v2 c1 c2 S₀ i).card := by
  refine Finset.card_le_card fun f hf => ?_
  simp only [badAtSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
  exact ⟨hf.1, fun j hj => hf.2 j (hsub hj)⟩

set_option maxHeartbeats 800000 in
private lemma cluster_lll_step (hm : 0 < m) (hne : ∀ i : ι, v1 i ≠ v2 i)
    (hdeg : ∀ u : U, 4 * (nbhd v1 v2 u).card ≤ m ^ 2) :
    let β : ℝ := 2 / (m : ℝ) ^ 2
    ∀ n : ℕ, ∀ S : Finset ι, S.card = n → ∀ (u : U) (C : Finset ι),
      C ⊆ nbhd v1 v2 u → Disjoint S C →
      (1 - ((S ∩ nbhd v1 v2 u).card : ℝ) * β - (C.card : ℝ) * β) *
        ((goodSet v1 v2 c1 c2 S).card : ℝ) ≤
      (1 - ((S ∩ nbhd v1 v2 u).card : ℝ) * β) *
        ((goodSet v1 v2 c1 c2 (S ∪ C)).card : ℝ) := by
  intro β n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hScard u C hCsub hSdisj
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_pos hm_pos
    have hβ_pos : 0 < β := by dsimp [β]; positivity
    have hβ_nbhd : ∀ z : U, ((nbhd v1 v2 z).card : ℝ) * β ≤ 1 / 2 := by
      intro z
      have hz : (4 : ℝ) * ((nbhd v1 v2 z).card : ℝ) ≤ (m : ℝ) ^ 2 := by
        exact_mod_cast hdeg z
      dsimp [β]
      rw [mul_div_assoc', div_le_div_iff₀ hm2_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    set x : ℝ := ((S ∩ nbhd v1 v2 u).card : ℝ) * β
    set y : ℝ := (C.card : ℝ) * β
    have hx_le : x ≤ 1 / 2 := by
      have h1 : (S ∩ nbhd v1 v2 u).card ≤ (nbhd v1 v2 u).card :=
        Finset.card_le_card Finset.inter_subset_right
      calc x = ((S ∩ nbhd v1 v2 u).card : ℝ) * β := rfl
        _ ≤ ((nbhd v1 v2 u).card : ℝ) * β := by
            gcongr
        _ ≤ 1 / 2 := hβ_nbhd u
    have h1x_pos : 0 < 1 - x := by linarith
    have hub_nat := goodSet_union_bound v1 v2 c1 c2 S C
    have hub : ((goodSet v1 v2 c1 c2 S).card : ℝ) -
        ((goodSet v1 v2 c1 c2 (S ∪ C)).card : ℝ) ≤
        ∑ i ∈ C, ((badAtSet v1 v2 c1 c2 S i).card : ℝ) := by
      have hcast : ((goodSet v1 v2 c1 c2 S).card : ℝ) ≤
          ((goodSet v1 v2 c1 c2 (S ∪ C)).card : ℝ) +
          ∑ i ∈ C, ((badAtSet v1 v2 c1 c2 S i).card : ℝ) := by
        exact_mod_cast hub_nat
      linarith
    have hterm : ∀ i ∈ C,
        (1 - x) * ((badAtSet v1 v2 c1 c2 S i).card : ℝ) ≤
          β * ((goodSet v1 v2 c1 c2 S).card : ℝ) := by
      intro i hi
      have hiu : touches v1 v2 u i := (Finset.mem_filter.mp (hCsub hi)).2
      let w : U := if v1 i = u then v2 i else v1 i
      have htouch_eq : ∀ j : ι,
          (touches v1 v2 (v1 i) j ∨ touches v1 v2 (v2 i) j) ↔
          (touches v1 v2 u j ∨ touches v1 v2 w j) := by
        intro j
        dsimp [w]
        split_ifs with hv1
        · rw [hv1]
        · have hv2 : v2 i = u := hiu.resolve_left hv1
          rw [hv2, or_comm]
      let S₁ : Finset ι := S ∩ nbhd v1 v2 u
      let S₂ : Finset ι := (S ∩ nbhd v1 v2 w) \ S₁
      let S₀ : Finset ι := S \ (nbhd v1 v2 u ∪ nbhd v1 v2 w)
      have hS₀_sub : S₀ ⊆ S := Finset.sdiff_subset
      have hS₀_disj_i : ∀ j ∈ S₀, ¬ touches v1 v2 (v1 i) j ∧ ¬ touches v1 v2 (v2 i) j := by
        intro j hj
        have hj' := Finset.mem_sdiff.mp hj
        have hnot : ¬ (touches v1 v2 u j ∨ touches v1 v2 w j) := by
          intro h
          apply hj'.2
          simp only [nbhd, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact h
        have hnot' : ¬ (touches v1 v2 (v1 i) j ∨ touches v1 v2 (v2 i) j) :=
          fun h => hnot ((htouch_eq j).mp h)
        exact not_or.mp hnot'
      have hbad_le : (m : ℝ) ^ 2 * ((badAtSet v1 v2 c1 c2 S i).card : ℝ) ≤
          ((goodSet v1 v2 c1 c2 S₀).card : ℝ) := by
        have h1 := badAtSet_mono v1 v2 c1 c2 hS₀_sub i
        have h2 := card_ev_and_good v1 v2 c1 c2 i (hne i) S₀ hS₀_disj_i
        have h3 : m ^ 2 * (badAtSet v1 v2 c1 c2 S i).card ≤ (goodSet v1 v2 c1 c2 S₀).card := by
          rw [← h2]
          exact Nat.mul_le_mul_left _ h1
        exact_mod_cast h3
      have hstep1 : (1 - x) * ((goodSet v1 v2 c1 c2 S₀).card : ℝ) ≤
          ((goodSet v1 v2 c1 c2 (S₀ ∪ S₁)).card : ℝ) := by
        by_cases hS₁ : S₁ = ∅
        · have hx0 : x = 0 := by
            change ((S₁.card : ℝ) * β) = 0
            simp [hS₁]
          rw [hS₁, Finset.union_empty, hx0]
          linarith
        · have hS₁_ne : S₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS₁
          have hdisj01 : Disjoint S₀ S₁ := by
            rw [Finset.disjoint_left]
            intro j hj0 hj1
            exact (Finset.mem_sdiff.mp hj0).2 (Finset.mem_union_left _ (Finset.mem_inter.mp hj1).2)
          have hS₀_lt : S₀.card < n := by
            rw [← hScard]
            have hsub01 : S₀ ∪ S₁ ⊆ S := Finset.union_subset hS₀_sub Finset.inter_subset_left
            have hcard01 : S₀.card + S₁.card ≤ S.card := by
              rw [← Finset.card_union_of_disjoint hdisj01]
              exact Finset.card_le_card hsub01
            have hpos : 0 < S₁.card := Finset.card_pos.mpr hS₁_ne
            omega
          have h0inter : S₀ ∩ nbhd v1 v2 u = ∅ := by
            ext j
            simp only [S₀, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union,
              Finset.notMem_empty, iff_false, not_and, not_or]
            intro hj hnu
            exact hj.2.1 hnu
          have hih := ih S₀.card hS₀_lt S₀ rfl u S₁ Finset.inter_subset_right hdisj01
          rw [h0inter, Finset.card_empty, Nat.cast_zero, zero_mul] at hih
          simpa [x, S₁] using hih
      have hS012_eq : (S₀ ∪ S₁) ∪ S₂ = S := by
        ext j
        simp only [S₀, S₁, S₂, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        tauto
      have hstep2 : ((goodSet v1 v2 c1 c2 (S₀ ∪ S₁)).card : ℝ) ≤
          2 * ((goodSet v1 v2 c1 c2 S).card : ℝ) := by
        by_cases hS₂ : S₂ = ∅
        · rw [hS₂, Finset.union_empty] at hS012_eq
          rw [hS012_eq]
          have hnn : (0 : ℝ) ≤ ((goodSet v1 v2 c1 c2 S).card : ℝ) := Nat.cast_nonneg _
          linarith
        · have hS₂_ne : S₂.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS₂
          have hdisj012 : Disjoint (S₀ ∪ S₁) S₂ := by
            rw [Finset.disjoint_left]
            intro j hj01 hj2
            have hj2' := Finset.mem_sdiff.mp hj2
            rcases Finset.mem_union.mp hj01 with hj0 | hj1
            · exact (Finset.mem_sdiff.mp hj0).2 (Finset.mem_union_right _ (Finset.mem_inter.mp hj2'.1).2)
            · exact hj2'.2 hj1
          have hS01_lt : (S₀ ∪ S₁).card < n := by
            rw [← hScard, ← hS012_eq, Finset.card_union_of_disjoint hdisj012]
            have hpos : 0 < S₂.card := Finset.card_pos.mpr hS₂_ne
            omega
          have hS₂_sub : S₂ ⊆ nbhd v1 v2 w :=
            Finset.sdiff_subset.trans Finset.inter_subset_right
          have hih := ih (S₀ ∪ S₁).card hS01_lt (S₀ ∪ S₁) rfl w S₂ hS₂_sub hdisj012
          rw [hS012_eq] at hih
          set x' : ℝ := (((S₀ ∪ S₁) ∩ nbhd v1 v2 w).card : ℝ) * β
          set y' : ℝ := (S₂.card : ℝ) * β
          have hxy_le : x' + y' ≤ 1 / 2 := by
            have hdj : Disjoint ((S₀ ∪ S₁) ∩ nbhd v1 v2 w) S₂ :=
              hdisj012.mono_left Finset.inter_subset_left
            have hsubw : ((S₀ ∪ S₁) ∩ nbhd v1 v2 w) ∪ S₂ ⊆ nbhd v1 v2 w :=
              Finset.union_subset Finset.inter_subset_right hS₂_sub
            have hcardw : ((S₀ ∪ S₁) ∩ nbhd v1 v2 w).card + S₂.card ≤ (nbhd v1 v2 w).card := by
              rw [← Finset.card_union_of_disjoint hdj]
              exact Finset.card_le_card hsubw
            have hcastw : (((S₀ ∪ S₁) ∩ nbhd v1 v2 w).card : ℝ) + (S₂.card : ℝ) ≤
                ((nbhd v1 v2 w).card : ℝ) := by exact_mod_cast hcardw
            calc x' + y' = ((((S₀ ∪ S₁) ∩ nbhd v1 v2 w).card : ℝ) + (S₂.card : ℝ)) * β := by
                  dsimp [x', y']; ring
              _ ≤ ((nbhd v1 v2 w).card : ℝ) * β := mul_le_mul_of_nonneg_right hcastw hβ_pos.le
              _ ≤ 1 / 2 := hβ_nbhd w
          have hx'_nn : 0 ≤ x' := mul_nonneg (Nat.cast_nonneg _) hβ_pos.le
          set Q01 : ℝ := ((goodSet v1 v2 c1 c2 (S₀ ∪ S₁)).card : ℝ)
          set QS : ℝ := ((goodSet v1 v2 c1 c2 S).card : ℝ)
          have hQ01_nn : 0 ≤ Q01 := Nat.cast_nonneg _
          have hQS_nn : 0 ≤ QS := Nat.cast_nonneg _
          have h1 : (1 / 2 : ℝ) * Q01 ≤ (1 - x' - y') * Q01 :=
            mul_le_mul_of_nonneg_right (by linarith) hQ01_nn
          have h2 : (1 - x') * QS ≤ 1 * QS :=
            mul_le_mul_of_nonneg_right (by linarith) hQS_nn
          have h3 : (1 / 2 : ℝ) * Q01 ≤ 1 * QS := h1.trans (hih.trans h2)
          linarith
      have hcomb : (1 - x) * ((goodSet v1 v2 c1 c2 S₀).card : ℝ) ≤
          2 * ((goodSet v1 v2 c1 c2 S).card : ℝ) := hstep1.trans hstep2
      have hmul : (1 - x) * ((m : ℝ) ^ 2 * ((badAtSet v1 v2 c1 c2 S i).card : ℝ)) ≤
          2 * ((goodSet v1 v2 c1 c2 S).card : ℝ) := by
        calc (1 - x) * ((m : ℝ) ^ 2 * ((badAtSet v1 v2 c1 c2 S i).card : ℝ))
            ≤ (1 - x) * ((goodSet v1 v2 c1 c2 S₀).card : ℝ) :=
              mul_le_mul_of_nonneg_left hbad_le h1x_pos.le
          _ ≤ 2 * ((goodSet v1 v2 c1 c2 S).card : ℝ) := hcomb
      have hdiv : (1 - x) * ((badAtSet v1 v2 c1 c2 S i).card : ℝ) ≤
          (2 / (m : ℝ) ^ 2) * ((goodSet v1 v2 c1 c2 S).card : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm2_pos]
        have hmul' : (1 - x) * ((badAtSet v1 v2 c1 c2 S i).card : ℝ) * (m : ℝ) ^ 2 =
            (1 - x) * ((m : ℝ) ^ 2 * ((badAtSet v1 v2 c1 c2 S i).card : ℝ)) := by ring
        rw [hmul']
        exact hmul
      exact hdiv
    have hsum : (1 - x) * (∑ i ∈ C, ((badAtSet v1 v2 c1 c2 S i).card : ℝ)) ≤
        y * ((goodSet v1 v2 c1 c2 S).card : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ i ∈ C, (1 - x) * ((badAtSet v1 v2 c1 c2 S i).card : ℝ)
          ≤ ∑ _i ∈ C, β * ((goodSet v1 v2 c1 c2 S).card : ℝ) := Finset.sum_le_sum hterm
        _ = (C.card : ℝ) * (β * ((goodSet v1 v2 c1 c2 S).card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = y * ((goodSet v1 v2 c1 c2 S).card : ℝ) := by dsimp [y]; ring
    have hdiff : (1 - x) * (((goodSet v1 v2 c1 c2 S).card : ℝ) -
        ((goodSet v1 v2 c1 c2 (S ∪ C)).card : ℝ)) ≤
        y * ((goodSet v1 v2 c1 c2 S).card : ℝ) :=
      (mul_le_mul_of_nonneg_left hub h1x_pos.le).trans hsum
    linarith

private lemma exists_good_of_deg (hm : 0 < m) (hne : ∀ i : ι, v1 i ≠ v2 i)
    (hdeg : ∀ u : U, 4 * (nbhd v1 v2 u).card ≤ m ^ 2) :
    ∃ f : U → Fin m, ∀ i : ι, ¬ (f (v1 i) = c1 i ∧ f (v2 i) = c2 i) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_pos hm_pos
  have hpos : ∀ S : Finset ι, 0 < (goodSet v1 v2 c1 c2 S).card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have hEq : goodSet v1 v2 c1 c2 ∅ = Finset.univ := by
        ext f; simp [goodSet]
      rw [hEq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      exact pow_pos hm _
    | @insert a S ha ih =>
      have hdisj : Disjoint S {a} := Finset.disjoint_singleton_right.mpr ha
      have hsub : ({a} : Finset ι) ⊆ nbhd v1 v2 (v1 a) := by
        intro j hj
        rw [Finset.mem_singleton.mp hj]
        simp [nbhd, touches]
      have hstep := cluster_lll_step v1 v2 c1 c2 hm hne hdeg S.card S rfl (v1 a) {a} hsub hdisj
      have hcard_le : (S ∩ nbhd v1 v2 (v1 a)).card + ({a} : Finset ι).card ≤
          (nbhd v1 v2 (v1 a)).card := by
        have hdj : Disjoint (S ∩ nbhd v1 v2 (v1 a)) {a} :=
          hdisj.mono_left Finset.inter_subset_left
        rw [← Finset.card_union_of_disjoint hdj]
        exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right hsub)
      have hdeg_real : (4 : ℝ) * ((nbhd v1 v2 (v1 a)).card : ℝ) ≤ (m : ℝ) ^ 2 := by
        exact_mod_cast hdeg (v1 a)
      have hsum_le : ((S ∩ nbhd v1 v2 (v1 a)).card : ℝ) * (2 / (m : ℝ) ^ 2) +
          (({a} : Finset ι).card : ℝ) * (2 / (m : ℝ) ^ 2) ≤ 1 / 2 := by
        have hc : ((S ∩ nbhd v1 v2 (v1 a)).card : ℝ) + (({a} : Finset ι).card : ℝ) ≤
            ((nbhd v1 v2 (v1 a)).card : ℝ) := by exact_mod_cast hcard_le
        have hβ_nn : 0 ≤ (2 : ℝ) / (m : ℝ) ^ 2 := by positivity
        calc ((S ∩ nbhd v1 v2 (v1 a)).card : ℝ) * (2 / (m : ℝ) ^ 2) +
              (({a} : Finset ι).card : ℝ) * (2 / (m : ℝ) ^ 2)
            = (((S ∩ nbhd v1 v2 (v1 a)).card : ℝ) + (({a} : Finset ι).card : ℝ)) *
                (2 / (m : ℝ) ^ 2) := by ring
          _ ≤ ((nbhd v1 v2 (v1 a)).card : ℝ) * (2 / (m : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hc hβ_nn
          _ ≤ 1 / 2 := by
              rw [mul_div_assoc', div_le_div_iff₀ hm2_pos (by norm_num : (0 : ℝ) < 2)]
              linarith
      have hQS_pos : (0 : ℝ) < ((goodSet v1 v2 c1 c2 S).card : ℝ) := by exact_mod_cast ih
      have hcoeff_pos : 0 < 1 - ((S ∩ nbhd v1 v2 (v1 a)).card : ℝ) * (2 / (m : ℝ) ^ 2) -
          (({a} : Finset ι).card : ℝ) * (2 / (m : ℝ) ^ 2) := by linarith
      have hlhs_pos : 0 < (1 - ((S ∩ nbhd v1 v2 (v1 a)).card : ℝ) * (2 / (m : ℝ) ^ 2) -
          (({a} : Finset ι).card : ℝ) * (2 / (m : ℝ) ^ 2)) *
          ((goodSet v1 v2 c1 c2 S).card : ℝ) := mul_pos hcoeff_pos hQS_pos
      have hrhs_pos : 0 < (1 - ((S ∩ nbhd v1 v2 (v1 a)).card : ℝ) * (2 / (m : ℝ) ^ 2)) *
          ((goodSet v1 v2 c1 c2 (S ∪ {a})).card : ℝ) := lt_of_lt_of_le hlhs_pos hstep
      have h1x_pos : 0 < 1 - ((S ∩ nbhd v1 v2 (v1 a)).card : ℝ) * (2 / (m : ℝ) ^ 2) := by
        have hnn : 0 ≤ (({a} : Finset ι).card : ℝ) * (2 / (m : ℝ) ^ 2) := by positivity
        linarith
      have hQins_pos : (0 : ℝ) < ((goodSet v1 v2 c1 c2 (S ∪ {a})).card : ℝ) :=
        pos_of_mul_pos_right hrhs_pos h1x_pos.le
      rw [Finset.union_singleton] at hQins_pos
      exact_mod_cast hQins_pos
  obtain ⟨f, hf⟩ := Finset.card_pos.mp (hpos Finset.univ)
  simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf
  exact ⟨f, fun i => hf i trivial⟩

end AbstractLLL

-- For one orientation, count the forbidden events at i by their first slot.
-- With that slot fixed, the patch at the other end determines the whole event.
private lemma countEnd {I A E : Type} [DecidableEq I] [DecidableEq A]
    [Fintype E] {m r : ℕ} (D : Finset A)
    (e : I × Fin m → A) (he : Function.Injective e) (hd : ∀ x, e x ∈ D)
    (R : A → A → Prop) (hR : ∀ a ∈ D, (D.filter (R a)).card ≤ r)
    (x y : E → I × Fin m)
    (inj : ∀ b c, x b = x c → y b = y c → b = c)
    (bad : ∀ b, R (e (x b)) (e (y b))) (i : I) :
    (univ.filter fun b => (x b).1 = i).card ≤ m * r := by
  let S := univ.filter fun b => (x b).1 = i
  have hcard : ∑ k : Fin m, (S.filter fun b => (x b).2 = k).card = S.card := by
    simpa using sum_card_fiberwise_eq_card_filter S univ (fun b => (x b).2)
  change S.card ≤ _
  rw [← hcard]
  calc
    _ ≤ ∑ _k : Fin m, r := by
      refine sum_le_sum fun k _ => ?_
      have fix : ∀ b ∈ S.filter (fun b => (x b).2 = k), x b = (i, k) := by
        intro b hb
        exact Prod.ext (mem_filter.mp (mem_filter.mp hb).1).2 (mem_filter.mp hb).2
      refine le_trans ?_ (hR (e (i, k)) (hd _))
      refine card_le_card_of_injOn (fun b => e (y b)) ?_ ?_
      · intro b hb
        refine mem_filter.mpr ⟨hd _, ?_⟩
        rw [← fix b hb]
        exact bad b
      · intro b hb c hc h
        exact inj b c ((fix b hb).trans (fix c hc).symm) (he h)
    _ = m * r := by simp

end MolloyReedClusterLLL

open MolloyReedClusterLLL in
lemma select_patches {I A : Type} [Fintype I] [DecidableEq I] [DecidableEq A]
    (hd : 0 < d) (D : Finset A) (P : I → Finset A) (sub : ∀ i, P i ⊆ D)
    (disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hP : ∀ i, 128*d ≤ (P i).card) (R : A → A → Prop)
    (hs : ∀ a b, R a b → R b a) (hR : ∀ a ∈ D, (D.filter (R a)).card ≤ 16*d) :
    ∃ z : I → A, (∀ i, z i ∈ P i) ∧ ∀ i j, i ≠ j → ¬ R (z i) (z j) := by
  let m := 128*d
  have emb : ∀ i, Nonempty (Fin m ↪ ↥(P i)) := fun i =>
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, Fintype.card_coe]
      exact hP i)
  let f (i : I) := Classical.choice (emb i)
  let e (p : I × Fin m) : A := f p.1 p.2
  have ep (p) : e p ∈ P p.1 := (f p.1 p.2).property
  have ed (p) : e p ∈ D := sub _ (ep p)
  have he : Function.Injective e := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    by_cases hij : i = j
    · subst j
      exact Prod.ext rfl ((f i).injective (Subtype.ext h))
    · exact (Finset.disjoint_left.mp (disj i j hij) (ep (i, a))
        (h.symm ▸ ep (j, b))).elim
  -- The two orientations let us work with ordered pairs of slots throughout.
  let E := {p : (I × Fin m) × (I × Fin m) //
    p.1.1 ≠ p.2.1 ∧ R (e p.1) (e p.2)}
  let x (b : E) := b.val.1
  let y (b : E) := b.val.2
  let u (b : E) := (x b).1
  let v (b : E) := (y b).1
  have hdeg (i : I) : 4 * (nbhd u v i).card ≤ m ^ 2 := by
    let S := univ.filter fun b => u b = i
    let T := univ.filter fun b => v b = i
    have hS : S.card ≤ m * (16*d) :=
      countEnd D e he ed R hR x y (fun _ _ hx hy => Subtype.ext (Prod.ext hx hy))
        (fun b => b.property.2) i
    have hT : T.card ≤ m * (16*d) :=
      countEnd D e he ed R hR y x (fun _ _ hy hx => Subtype.ext (Prod.ext hx hy))
        (fun b => hs _ _ b.property.2) i
    have hsub : nbhd u v i ⊆ S ∪ T := by
      intro b hb
      rcases (mem_filter.mp hb).2 with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    calc
      _ ≤ 4 * (m * (16*d) + m * (16*d)) :=
        Nat.mul_le_mul_left _ ((card_le_card hsub).trans
          ((card_union_le S T).trans (Nat.add_le_add hS hT)))
      _ = m ^ 2 := by dsimp [m]; ring
  obtain ⟨g, hg⟩ := exists_good_of_deg u v (fun b => (x b).2) (fun b => (y b).2)
    (by dsimp [m]; positivity) (fun b => b.property.1) hdeg
  refine ⟨fun i => e (i, g i), fun i => ep (i, g i), ?_⟩
  intro i j hij h
  exact hg ⟨((i, g i), (j, g j)), hij, h⟩ ⟨rfl, rfl⟩

lemma execute_patches {I : Type} [Fintype I] (G : SimpleGraph V) [DecidableRel G.Adj]
    (l : V → V → Fin (d+1)) (f : V → Fin (d+1))
    (hf : ∀ x y, G.Adj x y → f x ≠ f y)
    (T : Choice V d → Finset (Choice V d)) (z : I → Choice V d)
    (ok : ∀ i, PatchOK G f (z i) (T (z i)))
    (sep : ∀ i j, i ≠ j → ¬ Clash G l T (z i) (z j)) :
    ∃ c : V → Fin (d+1), (∀ x y, G.Adj x y → c x ≠ c y) ∧
      (∀ i, c (z i).1 ≠ f (z i).1) ∧
      (∀ u, (loadSet G l c u \ loadSet G l f u).card ≤ 2) := by
  -- At any vertex, all the selected patches that prescribe a color agree.
  have assign : ∀ x, ∃ a : Fin (d+1),
      (∀ i b, (x,b) ∈ T (z i) → a = b) ∧
      (a = f x ∨ ∃ i, (x,a) ∈ T (z i)) := by
    intro x
    by_cases h : ∃ i b, (x,b) ∈ T (z i)
    · obtain ⟨i, a, ha⟩ := h
      refine ⟨a, ?_, Or.inr ⟨i, ha⟩⟩
      intro j b hb
      by_cases hij : i = j
      · subst j
        exact (ok i).single (x,a) ha (x,b) hb rfl
      · exact (sep i j hij ⟨(x,a), ha, (x,b), hb, Or.inl rfl⟩).elim
    · exact ⟨f x, fun i b hb => (h ⟨i, b, hb⟩).elim, Or.inl rfl⟩
  choose c hc using assign
  -- An unchanged neighbor with the newly prescribed color would itself have
  -- to belong to the patch. Thus an edge conflict gives two prescriptions.
  have from_patch : ∀ x y, G.Adj x y → (∃ i, (x,c x) ∈ T (z i)) → c x ≠ c y := by
    intro x y hxy hx he
    obtain ⟨i, hi⟩ := hx
    have hy : ∃ j, (y,c y) ∈ T (z j) := by
      rcases (hc y).2 with h | h
      · obtain ⟨⟨v, b⟩, hb, hv⟩ := (ok i).safe (x,c x) hi y hxy (h.symm.trans he.symm)
        change v = y at hv
        subst v
        refine ⟨i, ?_⟩
        rw [(hc y).1 i b hb]
        exact hb
      · exact h
    obtain ⟨j, hj⟩ := hy
    by_cases hij : i = j
    · subst j
      exact (ok i).proper (x,c x) hi (y,c y) hj hxy he
    · exact sep i j hij ⟨(x,c x), hi, (y,c y), hj, Or.inr (Or.inl ⟨hxy, he⟩)⟩
  refine ⟨c, ?_, ?_, ?_⟩
  · intro x y hxy
    rcases (hc x).2 with hx | hx
    · rcases (hc y).2 with hy | hy
      · rw [hx, hy]
        exact hf x y hxy
      · exact (from_patch y x hxy.symm hy).symm
    · exact from_patch x y hxy hx
  · intro i
    rw [(hc (z i).1).1 i (z i).2 (ok i).main]
    exact (ok i).change
  · intro u
    let S := loadSet G l c u \ loadSet G l f u
    change S.card ≤ 2
    have hit : ∀ x ∈ S, G.Adj u x ∧ c x = l u x ∧ (∃ i, (x,c x) ∈ T (z i)) := by
      intro x hx
      obtain ⟨hcx, hfx⟩ := mem_sdiff.mp hx
      obtain ⟨hux, he⟩ := mem_filter.mp hcx
      refine ⟨(G.mem_neighborFinset u x).mp hux, he, ?_⟩
      rcases (hc x).2 with h | h
      · exact (hfx (mem_filter.mpr ⟨hux, h.symm.trans he⟩)).elim
      · exact h
    -- Two new hits at u from distinct patches would constitute a clash.
    by_cases hS : S.Nonempty
    · obtain ⟨x, hx⟩ := hS
      obtain ⟨hux, hex, i, hi⟩ := hit x hx
      have sub : S ⊆ (T (z i)).image Prod.fst := by
        intro y hy
        obtain ⟨huy, hey, j, hj⟩ := hit y hy
        by_cases hij : i = j
        · subst j
          exact mem_image.mpr ⟨(y,c y), hj, rfl⟩
        · exact (sep i j hij ⟨(x,c x), hi, (y,c y), hj,
            Or.inr (Or.inr ⟨u, hux, hex, huy, hey⟩)⟩).elim
      exact (card_le_card sub).trans (card_image_le.trans (ok i).size)
    · simp [not_nonempty_iff_eq_empty.mp hS]

lemma decrease (G : SimpleGraph V) [DecidableRel G.Adj]
    (l : V → V → Fin (d+1)) (f : V → Fin (d+1))
    (hf : ∀ x y, G.Adj x y → f x ≠ f y)
    (T : Choice V d → Finset (Choice V d)) (z : ({u : V // 768 ≤ (loadSet G l f u).card} × Fin 3) → Choice V d)
    (ok : ∀ i, PatchOK G f (z i) (T (z i)))
    (sep : ∀ i j, i ≠ j → ¬ Clash G l T (z i) (z j))
    (hits : ∀ i, (z i).1 ∈ loadSet G l f i.1.val)
    {M : ℕ} (big : 769 < M) (hm : ∀ u, (loadSet G l f u).card ≤ M) :
    ∃ c : V → Fin (d+1), (∀ x y, G.Adj x y → c x ≠ c y) ∧
      ∀ u, (loadSet G l c u).card ≤ M - 1 := by
  obtain ⟨c, hc, changed, added⟩ := execute_patches G l f hf T z ok sep
  refine ⟨c, hc, fun u => ?_⟩
  have hnew := added u
  have hbase := hm u
  by_cases hu : 768 ≤ (loadSet G l f u).card
  · let a := fun k : Fin 3 => ((⟨u,hu⟩ : {v : V // 768 ≤ (loadSet G l f v).card}), k)
    have inj : Function.Injective (fun k => (z (a k)).1) := by
      intro k j eq
      by_contra h
      exact sep (a k) (a j) (fun e => h (congrArg Prod.snd e))
        ⟨_,(ok _).main,_,(ok _).main, Or.inl eq⟩
    have removed : 3 ≤ (loadSet G l f u \ loadSet G l c u).card := by
      have hs : (univ.image fun k => (z (a k)).1) ⊆ (loadSet G l f u \ loadSet G l c u) := by
        intro x hx
        obtain ⟨k, -, rfl⟩ := mem_image.mp hx
        have h := hits (a k)
        refine mem_sdiff.mpr ⟨h, fun h' => changed (a k) ?_⟩
        exact (mem_filter.mp h').2.trans (mem_filter.mp h).2.symm
      simpa only [card_image_of_injective _ inj, card_univ, Fintype.card_fin] using card_le_card hs
    have x := card_sdiff_add_card_inter (loadSet G l f u) (loadSet G l c u)
    have y := card_sdiff_add_card_inter (loadSet G l c u) (loadSet G l f u)
    rw [inter_comm] at x
    omega
  · have := card_le_card_sdiff_add_card (s := loadSet G l c u) (t := loadSet G l f u)
    omega

/-- Extend an edge coloring by zero on nonedges. -/
noncomputable def edgeLabel (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : G.edgeSet → Fin (d+1)) (u x : V) : Fin (d+1) :=
  if h : G.Adj u x then e ⟨s(u,x), G.mem_edgeSet.mpr h⟩ else 0

omit [Fintype V] [DecidableEq V] in
private lemma edgeLabel_of_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : G.edgeSet → Fin (d+1)) {u x : V} (h : G.Adj u x) :
    edgeLabel G e u x = e ⟨s(u,x), G.mem_edgeSet.mpr h⟩ := by
  exact dif_pos h

omit [Fintype V] [DecidableEq V] in
/-- Proper edge colors label the neighbors of every vertex injectively. -/
lemma unique_of_edge (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d+1))
    (he : ∀ a b : G.edgeSet, a ≠ b →
      (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) → e a ≠ e b) :
    LabelUnique G (edgeLabel G e) := by
  intro u w x hu hw h
  rw [edgeLabel_of_adj G e hu, edgeLabel_of_adj G e hw] at h
  by_contra hne
  refine he _ _ ?_ ⟨x, Sym2.mem_mk_right u x, Sym2.mem_mk_right w x⟩ h
  intro heq
  have eq : s(u,x) = s(w,x) := congrArg Subtype.val heq
  rcases Sym2.eq_iff.mp eq with h | h
  · exact hne h.1
  · exact hu.ne h.1

/-- A clash at the given vertex adds at most one edge to the load from other endpoints. -/
lemma count_incident (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d+1))
    (he : ∀ a b : G.edgeSet, a ≠ b →
      (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) → e a ≠ e b)
    (c : V → Fin (d+1)) (u : V) :
    {a : Sym2 V | u ∈ a ∧ ∃ ha : a ∈ G.edgeSet, ∃ v ∈ a, c v = e ⟨a,ha⟩}.ncard ≤
      (loadSet G (edgeLabel G e) c u).card + 1 := by
  let localHits : Set (Sym2 V) := {a | u ∈ a ∧ ∃ ha : a ∈ G.edgeSet, c u = e ⟨a,ha⟩}
  have small : localHits.ncard ≤ 1 := by
    apply Set.ncard_le_one_iff_subsingleton.mpr
    rintro a ⟨hua, ha, hca⟩ b ⟨hub, hb, hcb⟩
    by_contra hne
    exact he ⟨a, ha⟩ ⟨b, hb⟩ (fun h ↦ hne (congrArg Subtype.val h))
      ⟨u, hua, hub⟩ (hca.symm.trans hcb)
  let remote := (loadSet G (edgeLabel G e) c u).image fun x ↦ s(u,x)
  have bound : (remote : Set (Sym2 V)).ncard ≤ (loadSet G (edgeLabel G e) c u).card := by
    rw [Set.ncard_coe_finset]
    exact card_image_le
  refine (Set.ncard_le_ncard ?_).trans
    ((Set.ncard_union_le (remote : Set (Sym2 V)) localHits).trans (Nat.add_le_add bound small))
  rintro a ⟨hua, ha, v, hv, hc⟩
  obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp hua
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact Or.inr ⟨Sym2.mem_mk_left _ _, ha, hc⟩
  · have hadj := G.mem_edgeSet.mp ha
    left
    apply mem_image.mpr
    refine ⟨_, mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, ?_⟩, rfl⟩
    exact hc.trans (edgeLabel_of_adj G e hadj).symm

/-- Choose a proper vertex colouring with the least possible maximum incoming load.
If it exceeds 769, simultaneous repairs make the maximum strictly smaller. -/
lemma bounded_load (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : 0 < d) (hr : G.IsRegularOfDegree d)
    (l : V → V → Fin (d+1)) (hl : LabelUnique G l) :
    ∃ c : V → Fin (d+1), (∀ x y, G.Adj x y → c x ≠ c y) ∧
      ∀ u, (loadSet G l c u).card ≤ 769 := by
  classical
  let feasible := fun M : ℕ =>
    ∃ f : V → Fin (d+1), (∀ x y, G.Adj x y → f x ≠ f y) ∧
      ∀ u, (loadSet G l f u).card ≤ M
  have start : ∃ M, feasible M := by
    have hdeg := MolloyReedTransfer.maxDegree_le_of_regular hr
    obtain ⟨c,hc⟩ := MolloyReedTransfer.exists_vertex_coloring_of_maxDegree_lt G
      (Nat.lt_succ_of_le hdeg)
    exact ⟨Fintype.card V, c, hc, fun _ => card_le_univ _⟩
  let M := Nat.find start
  obtain ⟨f, hf, hm⟩ : feasible M := Nat.find_spec start
  by_cases hM : M ≤ 769
  · exact ⟨f, hf, fun u => (hm u).trans hM⟩
  obtain ⟨g, hg⟩ := get_options G hr f hf
  obtain ⟨D, T, hs⟩ := get_scheme G hr f hf g hg (many_colors G hr f)
  obtain ⟨P, sub, disj, enough, atHit⟩ := make_blocks G l hl f D hs.rich
  obtain ⟨z, hz, sep⟩ := select_patches hd D P sub disj enough (Clash G l T)
    (clash_symm G l T) (clash_bound G hr l hl f D T hs)
  have next : feasible (M-1) :=
    decrease G l f hf T z (fun i => hs.ok _ (sub i (hz i))) sep
      (fun i => atHit i _ (hz i)) (Nat.lt_of_not_ge hM) hm
  have bad : M ≤ M-1 := Nat.find_min' start next
  omega

end RejectBound

open RejectBound

theorem OMA.solution : OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2.H2 := by
  refine ⟨1, 770, ?_⟩
  intro V _ _ G _ d hd hr e he
  obtain ⟨c, hc, hit⟩ := bounded_load G hd hr (edgeLabel G e) (unique_of_edge G e he)
  exact ⟨c, hc, fun u => (count_incident G e he c u).trans (Nat.add_le_add_right (hit u) 1)⟩
