import OMAStatements.S_erdos_738
import Mathlib

-- Reduction erdos-738.R3 of Erdős Problem 738 (Gyárfás): a triangle-free graph of infinite chromatic number
-- contains every finite tree as an induced subgraph.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The steps H1 to H4 are, word for word, those of GyarfasSumnerConjecture.gyarfas_sumner_conjecture.R2. Together they
-- bound the chromatic number of finite graphs without an induced T and without a k-clique. Here k = 3, and the
-- de Bruijn-Erdős compactness theorem carries the bound over to infinite graphs.
--
-- Source and credit. The four steps cut the complete Lean 4 proof in
--   https://github.com/RaphaelSteiner21/gyarfas-sumner
--   commit 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104, path GSProof/ (root GSProof/Result.lean)
-- along its own main theorems. Authors, as that repository's formalization.yaml names them:
-- Jedrzej Hodor, Freddie Illingworth, Piotr Micek, Raphael Steiner. The proof and its ideas are theirs.
-- Licence: Apache License 2.0, http://www.apache.org/licenses/LICENSE-2.0
-- The lemmas sameHead, stepAdj, adjStep and universal below are adapted from GSProof/GS.lean there; the
-- statements H1 to H4 restate its results in plain Mathlib terms, so that each one needs only a part of the code.
-- Deducing the problem for infinite graphs from the finite theorem by compactness follows
--   https://github.com/dumbjack/erdos-738-lean
--   commit c01d2030ce6c7541d08bf26ab0b5e8411e1a5fff (Apache License 2.0),
-- with Mathlib's nonempty_hom_of_forall_finite_subgraph_hom in place of its own compactness proof.
--
-- Notation inside the steps, for a tree T, a clique threshold k and β : ℕ → ℕ:
--   C G    G has no induced T, no k-clique, and is locally sparse: for every vertex set S the vertices outside S
--          with between 1 and t neighbours in S induce a β(t)-colourable graph.
--   R d h  the full (d+2)-ary tree of height h; a vertex is its list of labels, the root is [].
--   P h    vertex property: a graph in C of large chromatic number, with short lists on its vertices whose
--          colour classes have bounded chromatic number, has an induced R d h whose leaves have lists
--          disjoint from all the others.
--   Q h    cover property: X is a vertex set of large chromatic number, p(b,1), …, p(b,r) are the positions of
--          the block b outside X, ρ is a submeasure on blocks, and N x (the blocks that x sees) has large ρ for
--          every x in X. Then G has an induced R d h on X and one slice p(·,i) of the positions, whose leaves
--          are in X and each see many blocks that no other vertex of the tree in X sees.
--          In H2 and H4, Q z h assumes a marking J of the blocks as well if z holds.
--
-- Sketch: H1 leaves the locally sparse graphs. H3 gives P h from Q below h, H4 gives Q h for marked systems from
-- P up to h and Q below h, H2 removes the marking. So P h holds for all h by induction, and P at height |T| with
-- the lists {x} gives an induced full tree, which contains T.

namespace OMA.R_erdos_738_R3

open SimpleGraph Set

/-- It is enough to colour locally sparse graphs (first part), and `T`-free graphs in which adjacent vertices
have intersecting short lists with bounded colour classes have bounded chromatic number (second part).
Source: `GS.ordinary18` and `GS.listBound`. -/
def H1 : Prop :=
 ∀ {W : Type} [Finite W] (T : SimpleGraph W) (k : ℕ), T.IsTree →
 ((∀ β : ℕ → ℕ, ∃ n, ∀ {V : Type} [Finite V] (G : SimpleGraph V), ¬T ⊴ G → G.CliqueFree k →
  (∀ S t,
  (G.induce {x | x ∉ S ∧ (S ∩ G.neighborSet x).ncard ∈ Icc 1 t}).Colorable (β t)) →
  G.Colorable n) →
 ∃ n, ∀ {V : Type} [Finite V] (G : SimpleGraph V), ¬T ⊴ G → G.CliqueFree k → G.Colorable n) ∧
 (∀ r b, ∃ n, ∀ {V A : Type} [Finite V] (G : SimpleGraph V) (L : V → Finset A), ¬T ⊴ G →
  (∀ x, (L x).card ≤ r) → (∀ a, (G.induce {x | a ∈ L x}).Colorable b) →
  (∀ x y, G.Adj x y → ¬Disjoint (L x) (L y)) → G.Colorable n)

/-- `T`-free bipartite graphs with a submeasure have short lists that intersect along every edge (first part),
and the cover property for marked block systems implies the cover property (second part).
Source: `GS.theorem9` and `GS.Records.markedSequence`. -/
def H2 : Prop :=
 ∀ {W : Type} [Finite W] (T : SimpleGraph W) (k : ℕ) (β : ℕ → ℕ), T.IsTree →
 let c {V : Type} (G : SimpleGraph V) n Y := (G.induce Y).Colorable n
 let M {V : Type} (m : Set V → ℕ) := m ∅ = 0 ∧ Monotone m ∧ ∀ U W, m (U ∪ W) ≤ m U + m W
 (∀ a, ∃ b, ∀ {V : Type} [Finite V] (G : SimpleGraph V) (s : G.Coloring Bool) m,
  ¬T ⊴ G → M m → (∀ x, m (G.neighborSet x) ≤ a) →
  ∃ L : V → Finset ℕ, (∀ x, (L x).card ≤ b) ∧
  (∀ z, ∃ i, m {x | s x = i ∧ z ∈ L x} ≤ b) ∧ ∀ x y, G.Adj x y → ¬Disjoint (L x) (L y)) ∧
 let C {V : Type} (G : SimpleGraph V) := ¬T ⊴ G ∧ G.CliqueFree k ∧
  ∀ S t, c G (β t) {x | x ∉ S ∧ (S ∩ G.neighborSet x).ncard ∈ Icc 1 t}
 let R d h := fromRel fun x y : {l : List (Fin (d + 2)) // l.length ≤ h} ↦ x.1.tail = y.1
 let Q (z : Prop) h := ∀ d r s (w : ℕ → ℕ), ∃ n, ∀ {V B : Type} [Finite V] (G : SimpleGraph V)
  (X : Set V) (p : B × Fin r ↪ V) (ρ : Set B → ℕ),
  let e i x := {b | G.Adj x (p (b, i))}
  let N x := ⋃ i, e i x
  C G → (∀ j, p j ∉ X) → (∀ i b, e i (p (b, i)) = ∅) → M ρ →
  (∀ U, ρ U ≤ U.ncard ∧ ∀ t < ρ U, ∃ D ⊆ U, D.ncard ≤ w t ∧ t < ρ D) →
  (∀ x ∈ X, c G s {y ∈ X | ¬Disjoint (N x) (N y)}) →
  (∀ U i, c G s {x ∈ X | ¬Disjoint U (N x) ∧ Disjoint U (e i x)}) →
  ¬c G n X → (∀ x ∈ X, n < ρ (N x)) →
  (z → ∃ J : B → Finset ℕ, let κ E Y := c G s {x ∈ Y | s < ρ (E ∩ N x)}
   (∀ b, (J b).card ∈ Icc 1 s) ∧ (∀ q, κ {b | q ∈ J b} X) ∧
   ∀ i E, ∀ S ⊆ X, G.IsIndepSet S →
    (∀ x ∈ S, ∃ D ⊆ E ∩ e i x, D.ncard = s ∧ D.PairwiseDisjoint J) →
    κ (⋃ x ∈ S, e i x) {y ∈ X | (∀ x ∈ S, ¬G.Adj x y) ∧ Disjoint E (e i y)}) →
  ∃ i, ∃ f : R d h ↪g G, (∀ u, f u ∈ X ∨ ∃ b, f u = p (b, i)) ∧ ∀ u, u.1.length = h →
   f u ∈ X ∧ s < ρ {b ∈ N (f u) | ∀ v ≠ u, f v ∈ X → b ∉ N (f v)}
 ∀ h, Q (1 < h) h → Q False h

/-- The vertex step: the cover property below height `h` gives the vertex property at height `h`.
Source: `GS.vertexZero` for height 0; `GS.Layer.vertexStep` with `GS.Layer.fromClaim7`, `GS.Layer.claim7` and
`GS.lemma6` above it. -/
def H3 : Prop :=
 ∀ {W : Type} [Finite W] (T : SimpleGraph W) (k : ℕ) (β : ℕ → ℕ), T.IsTree →
 (∀ r b, ∃ n, ∀ {V A : Type} [Finite V] (G : SimpleGraph V) (L : V → Finset A), ¬T ⊴ G →
  (∀ x, (L x).card ≤ r) → (∀ a, (G.induce {x | a ∈ L x}).Colorable b) →
  (∀ x y, G.Adj x y → ¬Disjoint (L x) (L y)) → G.Colorable n) →
 let c {V : Type} (G : SimpleGraph V) n Y := (G.induce Y).Colorable n
 let M {V : Type} (m : Set V → ℕ) := m ∅ = 0 ∧ Monotone m ∧ ∀ U W, m (U ∪ W) ≤ m U + m W
 let C {V : Type} (G : SimpleGraph V) := ¬T ⊴ G ∧ G.CliqueFree k ∧
  ∀ S t, c G (β t) {x | x ∉ S ∧ (S ∩ G.neighborSet x).ncard ∈ Icc 1 t}
 let R d h := fromRel fun x y : {l : List (Fin (d + 2)) // l.length ≤ h} ↦ x.1.tail = y.1
 let P h := ∀ d b, ∃ n, ∀ {V A : Type} [Finite V] (G : SimpleGraph V) (L : V → Finset A),
  C G → ¬G.Colorable n → (∀ x, (L x).card ≤ b) → (∀ a, c G b {x | a ∈ L x}) →
  ∃ f : R d h ↪g G, ∀ x y, x.1.length = h → x ≠ y → Disjoint (L (f x)) (L (f y))
 let Q h := ∀ d r s (w : ℕ → ℕ), ∃ n, ∀ {V B : Type} [Finite V] (G : SimpleGraph V)
  (X : Set V) (p : B × Fin r ↪ V) (ρ : Set B → ℕ),
  let e i x := {b | G.Adj x (p (b, i))}
  let N x := ⋃ i, e i x
  C G → (∀ j, p j ∉ X) → (∀ i b, e i (p (b, i)) = ∅) → M ρ →
  (∀ U, ρ U ≤ U.ncard ∧ ∀ t < ρ U, ∃ D ⊆ U, D.ncard ≤ w t ∧ t < ρ D) →
  (∀ x ∈ X, c G s {y ∈ X | ¬Disjoint (N x) (N y)}) →
  (∀ U i, c G s {x ∈ X | ¬Disjoint U (N x) ∧ Disjoint U (e i x)}) →
  ¬c G n X → (∀ x ∈ X, n < ρ (N x)) →
  ∃ i, ∃ f : R d h ↪g G, (∀ u, f u ∈ X ∨ ∃ b, f u = p (b, i)) ∧ ∀ u, u.1.length = h →
   f u ∈ X ∧ s < ρ {b ∈ N (f u) | ∀ v ≠ u, f v ∈ X → b ∉ N (f v)}
 ∀ h, (∀ j < h, Q j) → P h

/-- The cover step for marked block systems.
Source: `GS.coverZero` for height 0; `GS.coverSequence` with `GS.Positions.lemma10`, `GS.Records.starProduction`,
`GS.afterInitial` and `GS.commonStarPool` for height 1; `GS.Records.stopMarked` above it. -/
def H4 : Prop :=
 ∀ {W : Type} [Finite W] (T : SimpleGraph W) (k : ℕ) (β : ℕ → ℕ), T.IsTree →
 let c {V : Type} (G : SimpleGraph V) n Y := (G.induce Y).Colorable n
 let M {V : Type} (m : Set V → ℕ) := m ∅ = 0 ∧ Monotone m ∧ ∀ U W, m (U ∪ W) ≤ m U + m W
 (∀ a, ∃ b, ∀ {V : Type} [Finite V] (G : SimpleGraph V) (s : G.Coloring Bool) m,
  ¬T ⊴ G → M m → (∀ x, m (G.neighborSet x) ≤ a) →
  ∃ L : V → Finset ℕ, (∀ x, (L x).card ≤ b) ∧
  (∀ z, ∃ i, m {x | s x = i ∧ z ∈ L x} ≤ b) ∧ ∀ x y, G.Adj x y → ¬Disjoint (L x) (L y)) →
 let C {V : Type} (G : SimpleGraph V) := ¬T ⊴ G ∧ G.CliqueFree k ∧
  ∀ S t, c G (β t) {x | x ∉ S ∧ (S ∩ G.neighborSet x).ncard ∈ Icc 1 t}
 let R d h := fromRel fun x y : {l : List (Fin (d + 2)) // l.length ≤ h} ↦ x.1.tail = y.1
 ∀ h, (∀ j ≤ h, ∀ d b, ∃ n, ∀ {V A : Type} [Finite V] (G : SimpleGraph V) (L : V → Finset A),
  C G → ¬G.Colorable n → (∀ x, (L x).card ≤ b) → (∀ a, c G b {x | a ∈ L x}) →
  ∃ f : R d j ↪g G, ∀ x y, x.1.length = j → x ≠ y → Disjoint (L (f x)) (L (f y))) →
 let Q (z : Prop) h := ∀ d r s (w : ℕ → ℕ), ∃ n, ∀ {V B : Type} [Finite V] (G : SimpleGraph V)
  (X : Set V) (p : B × Fin r ↪ V) (ρ : Set B → ℕ),
  let e i x := {b | G.Adj x (p (b, i))}
  let N x := ⋃ i, e i x
  C G → (∀ j, p j ∉ X) → (∀ i b, e i (p (b, i)) = ∅) → M ρ →
  (∀ U, ρ U ≤ U.ncard ∧ ∀ t < ρ U, ∃ D ⊆ U, D.ncard ≤ w t ∧ t < ρ D) →
  (∀ x ∈ X, c G s {y ∈ X | ¬Disjoint (N x) (N y)}) →
  (∀ U i, c G s {x ∈ X | ¬Disjoint U (N x) ∧ Disjoint U (e i x)}) →
  ¬c G n X → (∀ x ∈ X, n < ρ (N x)) →
  (z → ∃ J : B → Finset ℕ, let κ E Y := c G s {x ∈ Y | s < ρ (E ∩ N x)}
   (∀ b, (J b).card ∈ Icc 1 s) ∧ (∀ q, κ {b | q ∈ J b} X) ∧
   ∀ i E, ∀ S ⊆ X, G.IsIndepSet S →
    (∀ x ∈ S, ∃ D ⊆ E ∩ e i x, D.ncard = s ∧ D.PairwiseDisjoint J) →
    κ (⋃ x ∈ S, e i x) {y ∈ X | (∀ x ∈ S, ¬G.Adj x y) ∧ Disjoint E (e i y)}) →
  ∃ i, ∃ f : R d h ↪g G, (∀ u, f u ∈ X ∨ ∃ b, f u = p (b, i)) ∧ ∀ u, u.1.length = h →
   f u ∈ X ∧ s < ρ {b ∈ N (f u) | ∀ v ≠ u, f v ∈ X → b ∉ N (f v)}
 (∀ j < h, Q False j) → Q (1 < h) h

/-- Two walks to the same vertex with the same support start at the same vertex. -/
theorem sameHead {W : Type} {T : SimpleGraph W} {r x y : W} (p : T.Walk x r) (q : T.Walk y r)
    (e : p.support = q.support) : x = y := by
  cases p <;> cases q <;> simp at e <;> simp_all

theorem stepAdj {W : Type} {T : SimpleGraph W} {r x y : W} (p : T.Walk x r) (q : T.Walk y r)
    (a : W) (e : p.support = a :: q.support) : T.Adj x y := by
  cases p with
  | nil => simp at e
  | cons h t =>
    have he := sameHead t q (List.cons.inj e).2
    exact he ▸ h

theorem adjStep {W : Type} {T : SimpleGraph W} {r x y : W} (ht : T.IsTree) (p : T.Walk x r)
    (q : T.Walk y r) (hp : p.IsPath) (hq : q.IsPath) (h : T.Adj x y) :
    p.support = x :: q.support ∨ q.support = y :: p.support := by
  by_cases hy : y ∈ p.support
  · left
    have he := ht.isAcyclic.eq_snd_of_adj_start hp h hy
    cases p with
    | nil => exact (h.ne (by simpa using he.symm)).elim
    | @cons _ z _ hx t =>
      have hz : y = z := by simpa using he
      subst z
      have et := (ht.existsUnique_path _ _).unique ((Walk.cons_isPath_iff _ _).mp hp).1 hq
      rw [Walk.support_cons, et]
  · right
    have eq := (ht.existsUnique_path _ _).unique hq (hp.cons (h := h.symm) hy)
    rw [eq, Walk.support_cons]

/-- A finite tree embeds in the full `(d+2)`-ary tree of height `|W|`: send a vertex to the
labels on its path to a fixed root. -/
theorem universal {W : Type} [Fintype W] {T : SimpleGraph W} (ht : T.IsTree) {d : ℕ}
    (f : W ↪ Fin (d + 2)) :
    T ⊴ fromRel fun x y : {l : List (Fin (d + 2)) // l.length ≤ Fintype.card W} ↦
      x.1.tail = y.1 := by
  classical
  obtain ⟨r⟩ := ht.connected.nonempty
  choose p hp using fun x => ht.connected.exists_isPath x r
  let g : W → {l : List (Fin (d + 2)) // l.length ≤ Fintype.card W} := fun x =>
    ⟨(p x).support.map f, by
      rw [List.length_map]
      exact (hp x).support_nodup.length_le_card⟩
  have inj : Function.Injective g := fun x y e =>
    sameHead _ _ (List.map_injective_iff.mpr f.injective (congrArg Subtype.val e))
  have reflect : ∀ x y, (g x).1.tail = (g y).1 → T.Adj x y := by
    intro u v e
    obtain ⟨b, l, el⟩ := List.exists_cons_of_ne_nil (p u).support_ne_nil
    have e' : ((p u).support.map f).tail = (p v).support.map f := e
    rw [el, List.map_cons, List.tail_cons] at e'
    exact stepAdj _ _ b (by rw [el, List.map_injective_iff.mpr f.injective e'])
  refine ⟨⟨⟨g, inj⟩, ?_⟩⟩
  intro x y
  change (fromRel _).Adj (g x) (g y) ↔ T.Adj x y
  rw [fromRel_adj]
  constructor
  · rintro ⟨_, e | e⟩
    · exact reflect x y e
    · exact (reflect y x e).symm
  · intro h
    refine ⟨fun e => h.ne (inj e), ?_⟩
    rcases adjStep ht _ _ (hp x) (hp y) h with e | e
    · left
      change ((p x).support.map f).tail = (p y).support.map f
      rw [e, List.map_cons, List.tail_cons]
    · right
      change ((p y).support.map f).tail = (p x).support.map f
      rw [e, List.map_cons, List.tail_cons]

/-- The induction on the height. `P` is the vertex property, `Q` the cover property, `Qf` the
cover property with a vacuous marking hypothesis, `Qm` the cover property for marked systems. -/
theorem climb {P Q Qf Qm : ℕ → Prop} (weak : ∀ h, Qf h → Q h) (vertex : ∀ h, (∀ j < h, Q j) → P h)
    (cover : ∀ h, (∀ j ≤ h, P j) → (∀ j < h, Qf j) → Qm h) (marked : ∀ h, Qm h → Qf h) (h : ℕ) :
    P h := by
  have all : ∀ h, Qf h := fun h => by
    induction h using Nat.strong_induction_on with
    | _ h ih =>
      exact marked h (cover h (fun j hj => vertex j fun i hi => weak i (ih i (by omega))) ih)
  exact vertex h fun j _ => weak j (all j)

/-- The steps bound the chromatic number of finite graphs without an induced `T` and without a `k`-clique. -/
theorem finiteBound (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) {W : Type} [Fintype W] (T : SimpleGraph W)
    (ht : T.IsTree) (k : ℕ) : ∃ n, ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      ¬T ⊴ G → G.CliqueFree k → G.Colorable n := by
  obtain ⟨sparse, lists⟩ := h1 T k ht
  refine sparse fun β => ?_
  obtain ⟨bip, marked⟩ := h2 T k β ht
  obtain ⟨n, hn⟩ := climb (fun h q d r s w => by
    obtain ⟨n, hn⟩ := q d r s w
    exact ⟨n, fun G X p ρ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ =>
      hn G X p ρ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ False.elim⟩)
    (h3 T k β ht lists) (h4 T k β ht bip) marked (Fintype.card W) (Fintype.card W) 1
  refine ⟨n, fun {V} _ G free clique sp => by_contra fun big => ?_⟩
  obtain ⟨e, _⟩ := hn G (fun x => ({x} : Finset V)) ⟨free, clique, sp⟩ big (by simp) (fun a => by
    refine ⟨Coloring.mk (fun _ => 0) ?_⟩
    rintro ⟨x, hx⟩ ⟨y, hy⟩ adj
    have hx : a = x := Finset.mem_singleton.mp hx
    have hy : a = y := Finset.mem_singleton.mp hy
    exact absurd (hx.symm.trans hy) (G.ne_of_adj adj))
  exact free ((universal ht ((Fintype.equivFin W).toEmbedding.trans
    (Fin.castLEEmb (by omega)))).trans ⟨e⟩)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_erdos_738.main := by
  intro h1 h2 h3 h4 V G top free W _ T ht
  by_contra no
  obtain ⟨n, hn⟩ := finiteBound h1 h2 h3 h4 T ht 3
  have col : G.Colorable n := by
    refine nonempty_hom_of_forall_finite_subgraph_hom fun G' fin => ?_
    have : Finite G'.verts := fin
    have c : (G.induce G'.verts).Colorable n :=
      hn _ (fun h => no (h.trans ⟨Embedding.induce _⟩)) (free.comap ⟨(Embedding.induce _).toCopy⟩)
    exact c.some.comp ⟨id, fun h => G'.adj_sub h⟩
  exact chromaticNumber_ne_top_iff_exists.mpr ⟨n, col⟩ top

end OMA.R_erdos_738_R3
