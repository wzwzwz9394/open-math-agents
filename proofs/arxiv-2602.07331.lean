import OMAStatements.S_arxiv_2602_07331

/-!
# 环共形 brace 的分类

结构引理至 `Law.square` 来自 @asieke 的 Lean 证明，沿用其原始引用。
https://github.com/lefttosolve2/open-math-agents/pull/261682
Apache-2.0 · https://www.apache.org/licenses/LICENSE-2.0

本版改写了从局部四边形性质到分类的论证。沿路归纳得到不相邻的顶点
有相同的邻域，再用完美匹配的对合给出两侧的显式等价。

## Cycle-conformal braces (original argument through the square lemma)

Assign opposite signs to the bipartition classes. Every component left
by a cycle has sum zero. Replace a subarc between consecutive attachments
of such a component by a path through it. The unused part of the component
is still balanced. Fix a vertex x outside the cycle and shrink its component
this way until every replacement must use x. Counting signs on the two arms
of a replacement and applying the two-unit Hall bound leaves just an edge.

For an isolated edge xy the remaining neighbors of x and y alternate
on the cycle. Swapping a neighbor of x for y and shrinking again lets us
isolate any incident edge. This also proves regularity. A stronger version
of the shrinking argument preserves information about a chord of the cycle.
It forces edges between terminals separated on both sides by neighbors of x.
When the degree is at least four, reversing an interval using two such edges
forces all remaining edges of the complete bipartite graph.

In degree three the isolating cycle gives a subdivision of K₃,₃ with five
unsubdivided edges. For each of the four remaining intervals we show that
two disjoint routes would give a forbidden cycle. Shortening the final arm
of a three-way junction produces a separating vertex. Using two such
separators together, the Hall bound excludes links between interiors
of different intervals. Applying the bound once more leaves no interiors.

References for the switching and cubic arguments
* Watkins and Mesner, https://doi.org/10.4153/CJM-1967-121-2
* Gorsky and Kuske, https://arxiv.org/abs/2602.07331
-/

open SimpleGraph OMA.S_arxiv_2602_07331

namespace BraceProof

section Arc

variable {V : Type} {G : SimpleGraph V} {u v w : V} {l m r : List V}

def Arc (G : SimpleGraph V) (u : V) (l : List V) (v : V) : Prop :=
  List.IsChain G.Adj (u :: (l ++ [v]))

@[simp] lemma arc_nil : Arc G u [] v ↔ G.Adj u v := by
  simp [Arc, List.isChain_cons_cons]

lemma arc_cons : Arc G u (v :: l) w ↔ G.Adj u v ∧ Arc G v l w := by
  simp [Arc, List.isChain_cons_cons]

lemma arc_cut : Arc G u (l ++ v :: m) w ↔ Arc G u l v ∧ Arc G v m w := by
  induction l generalizing u with
  | nil => simp [arc_cons]
  | cons a l ih => rw [List.cons_append, arc_cons, ih, arc_cons, and_assoc]

lemma Arc.rev (h : Arc G u l v) : Arc G v l.reverse u := by
  unfold Arc at *
  have hh : List.IsChain G.Adj (u :: (l ++ [v])).reverse := by
    rw [List.isChain_reverse]
    exact h.imp fun a b e => e.symm
  simpa using hh

lemma Arc.walk (h : Arc G u l v) :
    ∃ p : G.Walk u v, p.support = u :: (l ++ [v]) ∧ p.length = l.length + 1 := by
  induction l generalizing u with
  | nil => exact ⟨(arc_nil.mp h).toWalk, rfl, rfl⟩
  | cons a l ih =>
    obtain ⟨ha,h⟩ := arc_cons.mp h
    obtain ⟨p,hp,he⟩ := ih h
    exact ⟨.cons ha p, by simp [hp], by simp [he]⟩

def RoundTrip (G : SimpleGraph V) : List V → Prop
  | [] => False
  | a :: t => Arc G a t a

structure Tour (G : SimpleGraph V) (l : List V) : Prop where
  simple : l.Nodup
  chain : RoundTrip G l
  size : 3 ≤ l.length

lemma Tour.arc (h : Tour G (u :: l)) : Arc G u l u := h.chain

lemma Tour.walk (h : Tour G l) :
    ∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ ∀ z, z ∈ p.support ↔ z ∈ l := by
  cases l with
  | nil => exact False.elim h.chain
  | cons x t =>
    obtain ⟨p, hp, hn⟩ := h.arc.walk
    refine ⟨x, p, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [Walk.isPath_def, Walk.support_tail_of_not_nil _ (by intro he; cases he; simp at hn), hp, List.tail_cons]
      rw [List.nodup_append_comm]; exact h.simple
    · simpa [hn] using h.size
    · intro z
      simp [hp]; tauto

lemma Tour.turn (h : Tour G (l ++ m)) : Tour G (m ++ l) := by
  cases l with
  | nil => simpa using h
  | cons a l =>
    cases m with
    | nil => simpa using h
    | cons b m =>
      have ha := arc_cut.mp h.arc
      exact ⟨List.nodup_append_comm.mp h.simple, arc_cut.mpr ha.symm,
        by have hs := h.size; simp only [List.length_append] at *; omega⟩

lemma Tour.rev (h : Tour G (u :: l)) : Tour G (u :: l.reverse) :=
  ⟨by simpa using h.simple, h.arc.rev, by simpa using h.size⟩

lemma Tour.focus (h : Tour G l) (hu : u ∈ l) :
    ∃ t, Tour G (u :: t) ∧ ∀ z, z ∈ u :: t ↔ z ∈ l := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hu
  exact ⟨b ++ a, h.turn, fun z => by simp; tauto⟩

lemma Tour.parts (h : Tour G (u :: (l ++ v :: m))) :
    Arc G u l v ∧ Arc G v m u := arc_cut.mp h.arc

lemma Tour.change (h : Tour G (u :: (l ++ v :: m)))
    (a : Arc G u r v) (nr : r.Nodup)
    (free : ∀ z ∈ r, z ∉ u :: (l ++ v :: m)) (hr : r ≠ [] ∨ m ≠ []) :
    Tour G (u :: (r ++ v :: m)) := by
  refine ⟨?_, arc_cut.mpr ⟨a,h.parts.2⟩, ?_⟩
  · have hn := h.simple
    simp only [List.nodup_cons, List.nodup_append, List.mem_append,
      List.mem_cons, not_or] at hn free ⊢
    grind
  · simp only [List.length_cons,List.length_append]
    have : 0 < r.length ∨ 0 < m.length := by simpa only [List.length_pos_iff] using hr
    omega

lemma firstHit {P : V → Prop} (h : ∃ a ∈ l, P a) :
    ∃ a b c, l = b ++ a :: c ∧ P a ∧ ∀ x ∈ b, ¬P x := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : P x
    · exact ⟨x,[],xs,rfl,hx,by simp⟩
    obtain ⟨a,b,c,rfl,ha,hb⟩ := ih (by simpa [hx] using h)
    exact ⟨a,x :: b,c,rfl,ha, by simp [hx]; exact hb⟩

lemma arc_trim {S : V → Prop} (h : Arc G u l v) (hl : ∀ z ∈ l, S z) :
    ∃ r, Arc G u r v ∧ r.Nodup ∧ ∀ z ∈ r, S z := by
  induction l using WellFounded.induction (measure List.length).wf with
  | h l ih =>
    by_cases hn : l.Nodup
    · exact ⟨l,h,hn,hl⟩
    obtain ⟨a,s,t,p,he⟩ : ∃ (a : V) (s t p : List V), l = s ++ a :: (t ++ a :: p) := by
      clear h ih hl
      induction l with
      | nil => simp at hn
      | cons a l ih =>
        by_cases ha : a ∈ l
        · obtain ⟨t,p,rfl⟩ := List.mem_iff_append.mp ha
          exact ⟨a,[],t,p,rfl⟩
        obtain ⟨b,s,t,p,rfl⟩ := ih (by simpa [ha] using hn)
        exact ⟨b,a :: s,t,p,rfl⟩
    subst l
    exact ih (s ++ a :: p) (by change (s ++ a :: p).length < _; simp)
      (arc_cut.mpr ⟨(arc_cut.mp h).1,(arc_cut.mp (arc_cut.mp h).2).2⟩)
      (by simp_all only [List.mem_append, List.mem_cons]; grind)

end Arc

section Route

variable {V : Type} {G : SimpleGraph V}
  {u v w x : V} {l m r : List V} {S T U : Finset V}

def Via (G : SimpleGraph V) (S : Finset V) (x y : V) : Prop :=
  x ∈ S ∧ y ∈ S ∧ (x = y ∨ ∃ l, Arc G x l y ∧ ∀ z ∈ l, z ∈ S)

lemma Via.one (hx : x ∈ S) : Via G S x x := ⟨hx,hx,.inl rfl⟩

lemma Via.edge (hu : u ∈ S) (hv : v ∈ S) (e : G.Adj u v) :
    Via G S u v := ⟨hu,hv,.inr ⟨[],arc_nil.mpr e, by simp⟩⟩

lemma Via.symm (h : Via G S u v) : Via G S v u := by
  rcases h with ⟨hu,hv,rfl|⟨l,h,hl⟩⟩
  · exact .one hu
  · exact ⟨hv,hu,.inr ⟨_,h.rev,by simpa⟩⟩

lemma Via.trans (h : Via G S u v) (k : Via G S v w) : Via G S u w := by
  rcases h with ⟨hu,hv,rfl|⟨l,h,hl⟩⟩
  · exact k
  rcases k with ⟨_,hw,rfl|⟨r,k,hr⟩⟩
  · exact ⟨hu,hv,.inr ⟨_,h,hl⟩⟩
  exact ⟨hu,hw,.inr ⟨_,arc_cut.mpr ⟨h,k⟩, by simp; grind⟩⟩

lemma Via.mono (h : Via G S u v) (s : S ⊆ T) : Via G T u v := by
  rcases h with ⟨hu,hv,rfl|⟨l,h,hl⟩⟩
  · exact .one (s hu)
  · exact ⟨s hu,s hv,.inr ⟨_,h,fun z hz => s (hl z hz)⟩⟩

structure Zone (G : SimpleGraph V) (S T : Finset V) : Prop where
  sub : T ⊆ S
  step : ∀ ⦃x y⦄, x ∈ T → G.Adj x y → y ∈ S → y ∈ T

structure Piece (G : SimpleGraph V) (S T : Finset V) : Prop extends Zone G S T where
  link : ∀ ⦃x y⦄, x ∈ T → y ∈ T → Via G T x y

lemma Zone.follow (h : Zone G S T) (hu : u ∈ T) (a : Arc G u l v)
    (hl : ∀ z ∈ l, z ∈ S) : ∀ z ∈ l, z ∈ T := by
  induction l generalizing u with
  | nil => simp
  | cons b l ih =>
    obtain ⟨e,a⟩ := arc_cons.mp a
    have hb := h.step hu e (hl b (by simp))
    simp only [List.forall_mem_cons]
    exact ⟨hb,ih hb a (fun z hz => hl z (by simp [hz]))⟩

lemma Zone.path (h : Zone G S T) (hu : u ∈ T) (a : Via G S u v) : v ∈ T := by
  rcases a with ⟨_,hv,rfl|⟨l,a,hl⟩⟩
  · exact hu
  induction l generalizing u with
  | nil => exact h.step hu (arc_nil.mp a) hv
  | cons b l ih =>
    obtain ⟨e,a⟩ := arc_cons.mp a
    exact ih (h.step hu e (hl b (by simp))) (hl b (by simp)) a (fun z hz => hl z (by simp [hz]))

lemma Zone.restrict (h : Zone G S T) (hu : u ∈ T) (a : Via G S u v) : Via G T u v := by
  refine ⟨hu,h.path hu a,?_⟩
  rcases a.2.2 with e|⟨l,b,hl⟩
  · exact .inl e
  · exact .inr ⟨_,b,h.follow hu b hl⟩

lemma Zone.piece (h : Zone G S T) (p : Piece G S U) (hx : x ∈ T) (hxu : x ∈ U) :
    U ⊆ T := fun _ hu => h.path hx ((p.link hxu hu).mono p.sub)

lemma Zone.strip [DecidableEq V] (h : Zone G S T) (U : Finset V) : Zone G (S \ U) (T \ U) :=
  ⟨Finset.sdiff_subset_sdiff h.sub (Finset.Subset.refl U), by
    intro a b ha e hb
    simp only [Finset.mem_sdiff] at *
    exact ⟨h.step ha.1 e hb.1, hb.2⟩⟩

lemma Zone.trans (h : Zone G S T) (k : Zone G T U) : Zone G S U :=
  ⟨k.sub.trans h.sub, fun _ _ hu e hv => k.step hu e (h.step (k.sub hu) e hv)⟩

noncomputable def blob (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V := by
  classical
  exact S.filter (Via G S x)

@[simp] lemma mem_blob : v ∈ blob G S x ↔ Via G S x v := by
  classical
  simp [blob, and_iff_right_of_imp (fun h : Via G S x v => h.2.1)]

lemma self_blob (hx : x ∈ S) : x ∈ blob G S x := mem_blob.mpr (.one hx)

lemma blob_piece (G : SimpleGraph V) (S : Finset V) (x : V) :
    Piece G S (blob G S x) := by
  have h : Zone G S (blob G S x) :=
    ⟨fun _ hv => (mem_blob.mp hv).2.1, fun _ _ hv e hw => mem_blob.mpr <|
      (mem_blob.mp hv).trans (.edge (mem_blob.mp hv).2.1 hw e)⟩
  exact ⟨h, fun _ _ hu hv => h.restrict hu ((mem_blob.mp hu).symm.trans (mem_blob.mp hv))⟩

def Touch (G : SimpleGraph V) (H : Finset V) (x : V) : Prop :=
  ∃ y ∈ H, G.Adj x y

lemma Piece.ear (h : Piece G S T) (a : Touch G T u) (b : Touch G T v) :
    ∃ l : List V, Arc G u l v ∧ l.Nodup ∧ l ≠ [] ∧ ∀ z ∈ l, z ∈ T := by
  obtain ⟨x,hx,ex⟩ := a
  obtain ⟨y,hy,ey⟩ := b
  rcases (h.link hx hy).2.2 with rfl | ⟨l,ar,hl⟩
  · exact ⟨[x],by simp [arc_cons,ex,ey.symm],by simp,by simp,by simpa⟩
  obtain ⟨m,am,hm,mem⟩ := arc_trim ar hl
  have good : ∃ l, Arc G x l v ∧ l.Nodup ∧ ∀ z ∈ l, z ∈ T := by
    apply arc_trim (l:=m ++ [y])
    · exact arc_cut.mpr ⟨am,arc_nil.mpr ey.symm⟩
    · simp; grind
  obtain ⟨r,ar,nr,mr⟩ := good
  by_cases xr : x ∈ r
  · obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp xr
    exact ⟨x :: q, arc_cons.mpr ⟨ex,(arc_cut.mp ar).2⟩, (List.nodup_append.mp nr).2.1,
      by simp, fun z hz => mr z (List.mem_append_right _ hz)⟩
  · exact ⟨x :: r,arc_cons.mpr ⟨ex,ar⟩, List.nodup_cons.mpr ⟨xr,nr⟩,by simp,
      List.forall_mem_cons.mpr ⟨hx,mr⟩⟩

variable [Fintype V] [DecidableEq V]
def out (l : List V) : Finset V := Finset.univ \ l.toFinset

@[simp] lemma mem_out : v ∈ out l ↔ v ∉ l := by simp [out]

lemma shrink_zone (h : Zone G (out (u :: (l ++ v :: m))) T)
    (gap : ∀ z ∈ l, ¬Touch G T z) (r : List V) :
    Zone G (out (u :: (r ++ v :: m))) (T \ r.toFinset) := by
  constructor
  · intro z hz
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hz
    have := h.sub a
    simp only [mem_out, List.mem_cons, List.mem_append,List.mem_toFinset] at *
    tauto
  · intro a b ha e hb
    have at' := (Finset.mem_sdiff.mp ha).1
    have he : b ∉ l := fun hl => gap b hl ⟨a,at',e.symm⟩
    simp only [Finset.mem_sdiff, mem_out,List.mem_cons,List.mem_append,
      List.mem_toFinset] at hb ⊢
    exact ⟨h.step at' e (mem_out.mpr (by simp only [List.mem_cons,List.mem_append];tauto)),
      by tauto⟩

end Route

section Law

-- Two-unit Hall surplus, adapted from the merged reduction of these conjectures.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/315a8a722e32a3ce26fddc027bc3aefde5acbaad/reductions/arxiv-2602.07331.R1.lean (via LTS Wiki)
noncomputable def neighbors {V : Type} [Fintype V] (G : SimpleGraph V)
      (X : Finset V) : Finset V := by
    classical
    exact Finset.univ.filter fun y => ∃ x ∈ X, G.Adj x y

lemma mem_neighbors {V : Type} [Fintype V] {G : SimpleGraph V}
      {X : Finset V} {y : V} : y ∈ neighbors G X ↔ ∃ x ∈ X, G.Adj x y := by
    classical
    simp [neighbors]

lemma disjoint_boundary {V : Type} {G : SimpleGraph V} (S : Set V) (v₀ : V)
      (hc : ∀ z : V, (G.induce {w | w ≠ z}).Connected)
      (hin : ∀ z : V, ∃ x ∈ S, x ≠ z) (hout : ∀ z : V, ∃ y ∉ S, y ≠ z) :
      ∃ u ∈ S, ∃ v ∉ S, ∃ a ∈ S, ∃ b ∉ S,
        u ≠ a ∧ v ≠ b ∧ G.Adj u v ∧ G.Adj a b := by
    have cross (z : V) : ∃ u ∈ S, ∃ v ∉ S, G.Adj u v ∧ u ≠ z ∧ v ≠ z := by
      obtain ⟨x,hx,hxz⟩ := hin z
      obtain ⟨y,hy,hyz⟩ := hout z
      obtain ⟨p⟩ := (hc z).preconnected (⟨x,hxz⟩ : {w : V // w ≠ z}) ⟨y,hyz⟩
      obtain ⟨d,_,hf,ht⟩ := p.exists_boundary_dart (Subtype.val ⁻¹' S) hx hy
      exact ⟨d.fst.val,hf,d.snd.val,ht,d.adj,d.fst.property,d.snd.property⟩
    obtain ⟨u,hu,v,hv,huv,_,_⟩ := cross v₀
    obtain ⟨a,ha,b,hb,hab,hau,_⟩ := cross u
    by_cases hvb : v = b
    · subst b
      obtain ⟨r,hr,s,hs,hrs,_,hsv⟩ := cross v
      by_cases hur : u = r
      · subst r
        exact ⟨a,ha,v,hv,u,hu,s,hs,hau,hsv.symm,hab,hrs⟩
      · exact ⟨u,hu,v,hv,r,hr,s,hs,hur,hsv.symm,huv,hrs⟩
    · exact ⟨u,hu,v,hv,a,ha,b,hb,hau.symm,hvb,huv,hab⟩

lemma extend_two {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsBrace G)
      {u v a b : Fin n} (h : G.Adj u v) (k : G.Adj a b)
      (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b) :
      ∃ P : G.Subgraph, P.IsPerfectMatching ∧ P.Adj u v ∧ P.Adj a b := by
    classical
    let M := G.subgraphOfAdj h
    let N := G.subgraphOfAdj k
    have hdis : Disjoint M.verts N.verts := by
      simp only [M,N,subgraphOfAdj_verts,Set.disjoint_left,Set.mem_insert_iff,
        Set.mem_singleton_iff]
      grind
    have hm := (Subgraph.IsMatching.subgraphOfAdj h).sup
        (Subgraph.IsMatching.subgraphOfAdj k)
        (hdis.mono M.support_subset_verts N.support_subset_verts)
    have hcard : (M ⊔ N).edgeSet.ncard ≤ 2 := by
      simpa [M,N,Subgraph.edgeSet_sup] using
        (Set.ncard_insert_le s(a,b) ({s(u,v)} : Set (Sym2 (Fin n))))
    obtain ⟨P,hP,hsub⟩ := hG.2.2.2.2 (M ⊔ N) hm hcard
    exact ⟨P,hP,hsub.2 (Or.inl (subgraphOfAdj_adj_self h)),
      hsub.2 (Or.inr (subgraphOfAdj_adj_self k))⟩

lemma surplus_of_matching {V : Type} [Fintype V] {G : SimpleGraph V}
      {P : G.Subgraph} (hP : P.IsPerfectMatching) (X : Finset V)
      {a b r s : V} (ha : a ∉ X) (hb : b ∉ X) (hne : a ≠ b)
      (har : P.Adj a r) (hbs : P.Adj b s)
      (hr : r ∈ neighbors G X) (hs : s ∈ neighbors G X) :
      X.card + 2 ≤ (neighbors G X).card := by
    classical
    let f (v : V) := Classical.choose ((Subgraph.isPerfectMatching_iff.mp hP v).exists)
    have hf (v : V) : P.Adj v (f v) :=
      Classical.choose_spec ((Subgraph.isPerfectMatching_iff.mp hP v).exists)
    have finj : Function.Injective f := by
      intro u v huv
      exact hP.1.eq_of_adj_right (huv ▸ hf u) (hf v)
    have hmaps : Set.MapsTo f (↑(insert a (insert b X)) : Set V) (↑(neighbors G X)) := by
      intro z hz
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hz
      rcases hz with rfl | rfl | hX
      · exact hP.1.eq_of_adj_left (hf _) har ▸ hr
      · exact hP.1.eq_of_adj_left (hf _) hbs ▸ hs
      · exact mem_neighbors.mpr ⟨z,hX,P.adj_sub (hf z)⟩
    have hc := Finset.card_le_card_of_injOn f hmaps finj.injOn
    simp [Finset.card_insert_of_notMem,hne,ha,hb] at hc
    omega

lemma brace_hall_surplus {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsBrace G)
      {A B : Finset (Fin n)} (hAB : G.IsBipartiteWith A B)
      {X : Finset (Fin n)} (hX : X.Nonempty) (hXA : X ⊆ A)
      (hsize : X.card + 2 ≤ A.card) : X.card + 2 ≤ (neighbors G X).card := by
    classical
    obtain ⟨x,hx⟩ := hX
    have hn : 4 ≤ n := hG.1
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨y,hxy⟩ := hG.2.2.1.preconnected.exists_adj_of_nontrivial x
    let T := neighbors G X
    let U := (↑(X ∪ T) : Set (Fin n))
    have hTy {z} (hz : z ∈ T) : z ∈ B := by
      obtain ⟨q,hq,hqz⟩ := mem_neighbors.mp hz
      exact hAB.mem_of_mem_adj (hXA hq) hqz
    have hy : y ∈ T := mem_neighbors.mpr ⟨x,hx,hxy⟩
    have hU {z} : z ∈ U ↔ z ∈ X ∨ z ∈ T := Finset.mem_union
    have hin (z : Fin n) : ∃ v ∈ U, v ≠ z := by
      by_cases hxz : x = z
      · exact ⟨y,hU.mpr (.inr hy),hxz ▸ hxy.ne.symm⟩
      · exact ⟨x,hU.mpr (.inl hx),hxz⟩
    have hout (z : Fin n) : ∃ v ∉ U, v ≠ z := by
      have hc := Finset.card_sdiff_add_card_eq_card hXA
      obtain ⟨v,hv,hvz⟩ := Finset.exists_mem_ne (s:= A \ X) (by omega) z
      obtain ⟨hvA,hvX⟩ := Finset.mem_sdiff.mp hv
      exact ⟨v, fun h => (hU.mp h).elim hvX (fun ht => Set.disjoint_left.mp hAB.disjoint hvA (hTy ht)), hvz⟩
    obtain ⟨u,hu,v,hv,a,ha,b,hb,hua,hvb,huv,hab⟩ :=
      disjoint_boundary U x hG.2.2.2.1 hin hout
    have hit {i j} (hi : i ∈ U) (hj : j ∉ U) (hij : G.Adj i j) : i ∈ T := by
      rcases hU.mp hi with h | h
      · exact (hj (hU.mpr (.inr (mem_neighbors.mpr ⟨i,h,hij⟩)))).elim
      · exact h
    obtain ⟨P,hP,huv',hab'⟩ := extend_two hG huv hab hua (fun he => hb (he ▸ hu))
      (fun he => hv (he ▸ ha)) hvb
    exact surplus_of_matching hP X (fun h => hv (hU.mpr (.inl h)))
      (fun h => hb (hU.mpr (.inl h))) hvb huv'.symm hab'.symm
      (hit hu hv huv) (hit ha hb hab)

variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → ℤ}
  {u v w x : Fin n} {l m : List (Fin n)} {S T : Finset (Fin n)}

structure Law (G : SimpleGraph (Fin n)) (c : Fin n → ℤ) : Prop where
  brace : IsBrace G
  conf : IsCycleConformal G
  sign : ∀ x, c x = 1 ∨ c x = -1
  flip : ∀ ⦃x y⦄, G.Adj x y → c x + c y = 0

lemma law_exists (b : IsBrace G) (k : IsCycleConformal G) : ∃ c, Law G c := by
  obtain ⟨f⟩ := b.2.1
  refine ⟨fun v => if f v = 0 then 1 else -1,b,k,fun _ => by split <;> simp, ?_⟩
  intro x y h
  have he : f x ≠ f y := f.valid h
  split <;> split <;> omega

def shore (c : Fin n → ℤ) (s : ℤ) (T : Finset (Fin n)) :=
  T.filter (fun z => c z = s)

@[simp] lemma mem_shore {s : ℤ} : v ∈ shore c s T ↔ v ∈ T ∧ c v = s :=
  Finset.mem_filter

lemma Law.bip (L : Law G c) (x : Fin n) :
    G.IsBipartiteWith (shore c (c x) Finset.univ) (shore c (-c x) Finset.univ) := by
  constructor
  · apply Set.disjoint_left.mpr
    intro z a b
    have := (mem_shore.mp a).2
    have := (mem_shore.mp b).2
    have := L.sign x
    omega
  · intro u v h
    have := L.flip h
    have := L.sign x
    have := L.sign u
    simp
    omega

lemma Law.count (L : Law G c) (x : Fin n) (T : Finset (Fin n)) :
    (∑ z ∈ T, c z) * c x =
    (shore c (c x) T).card - ((shore c (-c x) T).card : ℤ) := by
  rw [Finset.sum_mul]
  have e (s : ℤ) : ((shore c s T).card : ℤ) = ∑ z ∈ T, if c z = s then (1:ℤ) else 0 := by
    simp [shore]
  rw [e,e,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rcases L.sign z with a|a <;> rcases L.sign x with b|b <;> norm_num [a,b]

lemma Law.even (L : Law G c) (p : G.Walk u v) :
    (Even p.length ∧ c u = c v) ∨ (Odd p.length ∧ c u + c v = 0) := by
  induction p with
  | nil => simp
  | cons e _ ih =>
    rw [Walk.length_cons]
    have := L.flip e
    rcases ih with ⟨a,b⟩|⟨a,b⟩
    · exact .inr ⟨a.add_odd odd_one, by omega⟩
    · exact .inl ⟨a.add_one, by omega⟩

lemma Law.zero (L : Law G c) (h : Tour G l) (ht : Zone G (out l) T) :
    ∑ z ∈ T, c z = 0 := by
  obtain ⟨x,p,hp,hm⟩ := h.walk
  have ev : Even p.length := (L.even p).elim And.left (fun a => by have := L.sign x; omega)
  obtain ⟨M,hM⟩ := L.conf.2 x p hp ev
  let D := {z | z ∉ p.support}
  let f (z : D) := (Subgraph.isPerfectMatching_iff.mp hM z).exists.choose
  have hf (z : D) : M.Adj z (f z) :=
    (Subgraph.isPerfectMatching_iff.mp hM z).exists.choose_spec
  let lift (z : Fin n) (hz : z ∈ T) : D :=
    ⟨z,fun he => (mem_out.mp (ht.sub hz)) ((hm z).mp he)⟩
  have adj (z : Fin n) (hz : z ∈ T) : G.Adj z (f (lift z hz)) :=
    M.adj_sub (hf (lift z hz))
  refine Finset.sum_involution (fun z hz => (f (lift z hz)).val)
    (fun z hz => L.flip (adj z hz)) (fun z hz _ => (adj z hz).ne.symm) ?_ ?_
  · intro z hz
    exact ht.step hz (adj z hz)
      (mem_out.mpr fun e => (f (lift z hz)).property ((hm _).mpr e))
  · intro z hz
    exact congrArg Subtype.val (hM.1.eq_of_adj_left (hf (f (lift z hz))) (hf (lift z hz)).symm)

lemma Law.arc_sum (L : Law G c) (a : Arc G u l v) :
    2 * (l.map c).sum + c u + c v = 0 := by
  induction l generalizing u with
  | nil => simpa using L.flip (arc_nil.mp a)
  | cons w t ih =>
    obtain ⟨e,b⟩ := arc_cons.mp a
    simp only [List.map_cons,List.sum_cons]
    have := L.flip e
    have := ih b
    omega

lemma Law.notCovered (L : Law G c) (h : Tour G l) (hx : x ∉ l) :
    ∃ y, G.Adj x y ∧ y ∉ l := by
  by_contra! bad
  have e := L.zero h (T:={x}) (by
    constructor
    · simp [hx]
    · intro u v hu hv hw
      rw [Finset.mem_singleton.mp hu] at hv
      exact ((mem_out.mp hw) (bad v hv)).elim)
  simp at e
  have := L.sign x
  omega

end Law

section Thin

variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → ℤ}
  {u v w x : Fin n} {l m : List (Fin n)} {S T : Finset (Fin n)}

lemma Law.sumZero (L : Law G c) : ∑ z, c z = 0 := by
  obtain ⟨M,hM⟩ := L.conf.1
  let f (z : Fin n) := (Subgraph.isPerfectMatching_iff.mp hM z).exists.choose
  have hf (z : Fin n) : M.Adj z (f z) :=
    (Subgraph.isPerfectMatching_iff.mp hM z).exists.choose_spec
  exact Finset.sum_involution (fun z _ => f z)
    (fun z _ => L.flip (M.adj_sub (hf z)))
    (fun z _ _ => (M.adj_sub (hf z)).ne.symm)
    (fun z _ => Finset.mem_univ _)
    (fun z _ => hM.1.eq_of_adj_left (hf (f z)) (hf z).symm)

lemma Law.partition (L : Law G c) (x : Fin n) (T : Finset (Fin n)) :
    (shore c (c x) T).card + (shore c (-c x) T).card = T.card := by
  have e : shore c (-c x) T = T.filter (fun z => ¬c z = c x) := by
    ext z
    simp
    have := L.sign z
    have := L.sign x
    omega
  rw [e]
  exact Finset.card_filter_add_card_filter_not _

lemma Law.equal (L : Law G c) (x : Fin n) :
    (shore c (c x) Finset.univ).card * 2 = n := by
  have h := L.count x Finset.univ
  rw [L.sumZero] at h
  have k := L.partition x Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at k
  omega

lemma Law.tourLarge (L : Law G c) (h : Tour G l) (x : Fin n) :
    2 ≤ (shore c (c x) l.toFinset).card := by
  have hs : ∑ z ∈ l.toFinset, c z = 0 := by
    rw [List.sum_toFinset c h.simple]
    cases l with
    | nil => simp
    | cons a t =>
      simp only [List.map_cons,List.sum_cons]
      have := L.arc_sum h.arc
      omega
  have hh := L.count x l.toFinset
  rw [hs] at hh
  have hp := L.partition x l.toFinset
  rw [List.toFinset_card_of_nodup h.simple] at hp
  have := h.size
  omega

lemma Law.room (L : Law G c) (h : Tour G l) (ht : T ⊆ out l) (x : Fin n) :
    (shore c (c x) T).card + 2 ≤ (shore c (c x) Finset.univ).card := by
  have sub : shore c (c x) T ∪ shore c (c x) l.toFinset ⊆ shore c (c x) Finset.univ := by
    intro z hz
    simp at hz ⊢
    tauto
  have hd : Disjoint (shore c (c x) T) (shore c (c x) l.toFinset) := by
    apply Finset.disjoint_left.mpr
    intro z a b
    exact mem_out.mp (ht (mem_shore.mp a).1) (List.mem_toFinset.mp (mem_shore.mp b).1)
  have hi := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint hd] at hi
  exact (Nat.add_le_add_left (L.tourLarge h x) _).trans hi

lemma Law.hall (L : Law G c) (x : Fin n) (hx : x ∈ T)
    (small : (shore c (c x) T).card + 2 ≤ (shore c (c x) Finset.univ).card) :
    (shore c (c x) T).card + 2 ≤ (neighbors G (shore c (c x) T)).card := by
  refine brace_hall_surplus L.brace (L.bip x)
    ⟨x,mem_shore.mpr ⟨hx,rfl⟩⟩ ?_ small
  exact fun z hz => mem_shore.mpr ⟨Finset.mem_univ _, (mem_shore.mp hz).2⟩

lemma Law.impossible (L : Law G c) (x : Fin n) (hx : x ∈ T)
    (small : (shore c (c x) T).card + 2 ≤ (shore c (c x) Finset.univ).card)
    (s : Finset (Fin n)) (ex : ∀ z ∈ T, c z = c x → ∀ t, G.Adj z t → t ∈ T ∨ t ∈ s)
    (diff : (∑ z ∈ T, c z) * c x + 1 ≥ (s.card : ℤ)) : False := by
  have h := L.hall x hx small
  have sub : neighbors G (shore c (c x) T) ⊆ shore c (-c x) T ∪ s := by
    intro t ht
    obtain ⟨z,hz,e⟩ := mem_neighbors.mp ht
    obtain ⟨hz,hc⟩ := mem_shore.mp hz
    rcases ex z hz hc t e with h|h
    · exact Finset.mem_union_left _ (mem_shore.mpr ⟨h,by have := L.flip e; omega⟩)
    · exact Finset.mem_union_right _ h
  have hi := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [L.count] at diff
  omega

lemma Law.balanced (L : Law G c) (h : Tour G l) (ht : T ⊆ out l)
    (z : Fin n) (hz : z ∈ T) (hs : ∑ a ∈ T, c a = 0)
    (ex : ∀ a ∈ T, c a = c z → ∀ t, G.Adj a t → t ∈ T ∨ t = x) : False :=
  L.impossible z hz (L.room h ht z) {x} (by simpa using ex) (by simp [hs])

lemma Law.surplus (L : Law G c) (h : Tour G l) (ht : T ⊆ out l)
    (z : Fin n) (hz : z ∈ T) (hs : ∑ a ∈ T, c a = -c z)
    (ex : ∀ a ∈ T, c a = c z → ∀ t, G.Adj a t → t ∈ T) : False := by
  apply L.impossible z hz (L.room h ht z) ∅ (by simpa using ex)
  rw [hs]
  rcases L.sign z with b|b <;> norm_num [b]

lemma Law.minThree (L : Law G c) (hn : 6 ≤ n) (x : Fin n) :
    3 ≤ (G.neighborSet x).ncard := by
  classical
  have one : shore c (c x) {x} = {x} := by ext z; simp; grind
  have sm : (shore c (c x) {x}).card + 2 ≤ (shore c (c x) Finset.univ).card := by
    have := L.equal x
    rw [one,Finset.card_singleton]; omega
  have a := L.hall x (by simp : x ∈ ({x} : Finset (Fin n))) sm
  have e : (↑(neighbors G (shore c (c x) {x})) : Set (Fin n)) = G.neighborSet x := by
    ext z
    simp [mem_neighbors,shore]
  rw [← e,Set.ncard_coe_finset]
  simpa [one] using a

end Thin

section Ear

variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → ℤ}
  {u v w x : Fin n} {l m r C : List (Fin n)} {S T K : Finset (Fin n)}

lemma Tour.rot (h : Tour G C) (e : List.IsRotated C l) : Tour G l := by
  obtain ⟨k,hk,rfl⟩ := List.isRotated_iff_mod.mp e
  rw [List.rotate_eq_drop_append_take hk]
  exact Tour.turn (by simpa using h)

lemma out_rot (e : List.IsRotated C l) : out C = out l := by
  ext z
  simp only [mem_out,e.mem_iff]

structure Gap (G : SimpleGraph (Fin n)) (C : List (Fin n)) (T : Finset (Fin n))
    (u : Fin n) (l : List (Fin n)) (v : Fin n) (m : List (Fin n)) : Prop where
  rot : List.IsRotated C (u :: (l ++ v :: m))
  left : Touch G T u
  right : Touch G T v
  empty : ∀ z ∈ l, ¬Touch G T z

structure Ear (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (u : Fin n)
    (r : List (Fin n)) (v : Fin n) : Prop where
  path : Arc G u r v
  simple : r.Nodup
  ne : r ≠ []
  sub : ∀ z ∈ r, z ∈ T

lemma Ear.mono (h : Ear G K u r v) (sub : K ⊆ T) : Ear G T u r v :=
  ⟨h.path,h.simple,h.ne,fun z hz => sub (h.sub z hz)⟩

lemma Piece.bridge (h : Piece G S T) (a : Touch G T u) (b : Touch G T v) :
    ∃ r, Ear G T u r v := by
  obtain ⟨r,e,f,g,i⟩ := h.ear a b
  exact ⟨r,e,f,g,i⟩

lemma Gap.replace (g : Gap G C T u l v m) (h : Tour G C) (ht : Zone G (out C) T)
    (a : Ear G T u r v) :
    Tour G (u :: (r ++ v :: m)) ∧
      Zone G (out (u :: (r ++ v :: m))) (T \ r.toFinset) := by
  rw [out_rot g.rot] at ht
  exact ⟨(h.rot g.rot).change a.path a.simple
    (fun z hz => mem_out.mp <| ht.sub <| a.sub z hz) (.inl a.ne),
    shrink_zone ht g.empty r⟩

lemma Law.alternate (L : Law G c) (h : Tour G C) (ht : Piece G (out C) T)
    (g : Gap G C T u l v m) : c u + c v = 0 := by
  obtain ⟨r,a⟩ := ht.bridge g.left g.right
  obtain ⟨h',ht'⟩ := g.replace h ht.toZone a
  have sub : r.toFinset ⊆ T := fun z hz => a.sub z (List.mem_toFinset.mp hz)
  have eq := Finset.sum_sdiff sub (f:=c)
  rw [L.zero h' ht',L.zero h ht.toZone,List.sum_toFinset c a.simple] at eq
  have := L.arc_sum a.path
  omega

lemma Law.next (L : Law G c) (h : Tour G C) (ht : Piece G (out C) T)
    (hu : u ∈ C) (a : Touch G T u) : ∃ l v m, Gap G C T u l v m := by
  obtain ⟨z,hz,_⟩ := a
  have hn : 1 < T.card := by
    have ne := Finset.card_pos.mpr ⟨z,hz⟩
    by_contra! hh
    have e : T.card = 1 := by omega
    obtain ⟨w,he⟩ := Finset.card_eq_one.mp e
    have q := L.zero h ht.toZone
    rw [he, Finset.sum_singleton] at q
    have := L.sign w
    omega
  have hout (x : Fin n) : ∃ y ∉ (↑T : Set (Fin n)), y ≠ x := by
    have big := h.size
    obtain ⟨y,hy,yx⟩ := Finset.exists_mem_ne (s:=C.toFinset)
      (by rw [List.toFinset_card_of_nodup h.simple]; omega) x
    exact ⟨y,fun h => mem_out.mp (ht.sub h) (List.mem_toFinset.mp hy),yx⟩
  obtain ⟨a,ha,b,hb,d,hd,e,he,_,be,ab,de⟩ := disjoint_boundary T u
    L.brace.2.2.2.1 (fun x => Finset.exists_mem_ne hn x) hout
  have t : ∃ t ∈ C, t ≠ u ∧ Touch G T t := by
    by_cases bu : b = u
    · exact ⟨e,by by_contra h; exact he (ht.step hd de (mem_out.mpr h)),
        bu ▸ be.symm, d,hd,de.symm⟩
    · exact ⟨b,by by_contra h; exact hb (ht.step ha ab (mem_out.mpr h)),
        bu,a,ha,ab.symm⟩
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp hu
  have hr : List.IsRotated (p ++ u :: q) (u :: (q ++ p)) := List.isRotated_append
  obtain ⟨v,l,m,eq,a',b'⟩ := firstHit (P:=Touch G T) (l:=q++p) (by
    obtain ⟨t,ht,tu,tt⟩ := t
    exact ⟨t,by simp at ht ⊢; tauto,tt⟩)
  rw [eq] at hr
  exact ⟨l,v,m,hr,⟨z,hz,by assumption⟩,a',b'⟩

def Locked (G : SimpleGraph (Fin n)) (C : List (Fin n)) (T : Finset (Fin n))
    (x : Fin n) : Prop :=
  ∀ ⦃u l v m r⦄, Gap G C T u l v m → Ear G T u r v → x ∈ r

lemma Law.arm (L : Law G c) (h : Tour G C) (ht : Piece G (out C) T)
    (_hx : x ∈ T) (lock : Locked G C T x) (hk : Piece G (T \ {x}) K)
    (a : Touch G K u) (hu : u ∈ C) (ax : Touch G K x) :
    2 * (∑ z ∈ K, c z) + c u + c x = 0 := by
  have ks := hk.sub.trans Finset.sdiff_subset
  obtain ⟨l,v,m,g⟩ := L.next h ht hu (by
    obtain ⟨z,hz,e⟩ := a; exact ⟨z,ks hz,e⟩)
  have notv : ¬Touch G K v := by
    intro b
    obtain ⟨r,p⟩ := hk.bridge a b
    exact (Finset.mem_sdiff.mp <| hk.sub <| p.sub x (lock g (p.mono ks))).2
      (Finset.mem_singleton_self _)
  obtain ⟨r,p⟩ := ht.bridge g.left g.right
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp (lock g p)
  have nox : x ∉ t := (List.nodup_cons.mp (List.nodup_append.mp p.simple).2.1).1
  have tb : ∀ z ∈ t, z ∈ T \ {x} := by
    intro z hz
    exact Finset.mem_sdiff.mpr ⟨p.sub z (by simp [hz]),by simp; grind⟩
  have tk : ∀ z ∈ t, z ∉ K := by
    intro z hz zk
    obtain ⟨f,d,rfl⟩ := List.mem_iff_append.mp hz
    have ar := (arc_cut.mp (arc_cut.mp p.path).2).2
    have fd := hk.toZone.follow zk ar (fun z hz => tb z (by simp [hz]))
    cases d using List.reverseRecOn with
    | nil => exact notv ⟨z,zk,(arc_nil.mp ar).symm⟩
    | append_singleton d w =>
      exact notv ⟨w,fd w (by simp),(arc_nil.mp (arc_cut.mp ar).2).symm⟩
  obtain ⟨q,b⟩ := hk.bridge a ax
  have xk : x ∉ K := fun h => (Finset.mem_sdiff.mp (hk.sub h)).2 (by simp)
  have e : Ear G T u (q ++ x :: t) v := by
    refine ⟨arc_cut.mpr ⟨b.path,(arc_cut.mp p.path).2⟩, List.nodup_append.mpr
      ⟨b.simple,(List.nodup_append.mp p.simple).2.1,?_⟩, by simp, ?_⟩
    · intro z hz w hw eq
      subst w
      have := b.sub z hz
      simp at hw
      grind
    · intro z hz
      rcases List.mem_append.mp hz with e|e
      · exact ks (b.sub z e)
      · exact p.sub z (List.mem_append_right _ e)
  obtain ⟨new,jn⟩ := g.replace h ht.toZone e
  have rel : Zone G (T \ (q ++ x :: t).toFinset) (K \ q.toFinset) := by
    constructor
    · intro z hz
      obtain ⟨zk,zq⟩ := Finset.mem_sdiff.mp hz
      exact Finset.mem_sdiff.mpr ⟨ks zk, by simp at zq ⊢; grind⟩
    · intro z w hz adj hw
      simp only [Finset.mem_sdiff,List.mem_toFinset,List.mem_append,
        List.mem_cons,not_or] at hz hw
      exact Finset.mem_sdiff.mpr ⟨hk.step hz.1 adj
        (Finset.mem_sdiff.mpr ⟨hw.1,by simpa using hw.2.2.1⟩),by simpa using hw.2.1⟩
  have eq := Finset.sum_sdiff (show q.toFinset ⊆ K from fun z hz =>
    b.sub z (List.mem_toFinset.mp hz)) (f:=c)
  rw [L.zero new (jn.trans rel),List.sum_toFinset c b.simple, zero_add] at eq
  rw [←eq]
  exact L.arc_sum b.path

end Ear

section Lock

variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → ℤ}
  {u v w x z : Fin n} {l m r C : List (Fin n)} {S T K : Finset (Fin n)}

lemma Law.noCorner (L : Law G c) (h : Tour G C) (ht : Piece G (out C) T)
    (hx : x ∈ T) (lock : Locked G C T x) (hz : z ∈ T) (e : G.Adj x z)
    (hw : w ∈ T) (j : G.Adj z w) : w = x := by
  by_contra ne
  have cz := L.flip e
  have cw := L.flip j
  let K := blob G (T \ {x}) z
  have hk : Piece G (T \ {x}) K := blob_piece _ _ _
  have zk : z ∈ K := self_blob (by simp [hz,e.ne.symm])
  have wk : w ∈ K := hk.step zk j (by simp [hw,ne])
  have sub := (hk.sub.trans Finset.sdiff_subset).trans ht.sub
  have key (a : Fin n) (ha : a ∈ K) (b : Fin n) (ab : G.Adj a b)
      (hb : b ∉ K) (bx : b ≠ x) :
      2 * (∑ y ∈ K, c y) + c b + c x = 0 := by
    have bc : b ∈ C := by
      by_contra h'
      have bt := ht.step ((Finset.mem_sdiff.mp (hk.sub ha)).1) ab (mem_out.mpr h')
      exact hb (hk.step ha ab (by simp [bt,bx]))
    exact L.arm h ht hx lock hk ⟨a,ha,ab.symm⟩ bc ⟨z,zk,e⟩
  have sx := L.sign x
  have nz : ∑ y ∈ K, c y ≠ 0 := by
    intro a
    apply L.balanced (x:=x) h sub z zk a
    intro i hi ic b ib
    by_contra! k
    have := key i hi b ib k.1 k.2
    have := L.flip ib
    omega
  have eq : ∑ y ∈ K, c y = -c w := by
    have hi (a : Fin n) : ∃ b ∈ (↑K : Set (Fin n)), b ≠ a := by
      by_cases za : z = a
      · exact ⟨w,wk,za ▸ j.ne.symm⟩
      · exact ⟨z,zk,za⟩
    have ho (a : Fin n) : ∃ b ∉ (↑K : Set (Fin n)), b ≠ a := by
      have := h.size
      obtain ⟨b,hb,ba⟩ := Finset.exists_mem_ne (s:=C.toFinset)
        (by rw [List.toFinset_card_of_nodup h.simple]; omega) a
      exact ⟨b,fun h => mem_out.mp (sub h) (List.mem_toFinset.mp hb),ba⟩
    obtain ⟨a,ha,b,hb,d,hd,f,hf,_,bf,ab,df⟩ :=
      disjoint_boundary K x L.brace.2.2.2.1 hi ho
    by_cases bx : b = x
    · have := key d hd f df hf (bx ▸ bf.symm)
      have := L.sign f
      omega
    · have := key a ha b ab hb bx
      have := L.sign b
      omega
  apply L.surplus h sub w wk eq
  intro i hi ic b ib
  by_contra hb
  have := L.flip ib
  have := key i hi b ib hb (by intro ex; subst b; omega)
  omega

lemma Law.lockedPair (L : Law G c) (h : Tour G C) (ht : Piece G (out C) T)
    (hx : x ∈ T) (lock : Locked G C T x) :
    ∃ z, G.Adj x z ∧ T = {x,z} := by
  obtain ⟨z,e,nz⟩ := L.notCovered h (mem_out.mp (ht.sub hx))
  have hz := ht.step hx e (mem_out.mpr nz)
  have one (w : Fin n) (hw : w ∈ T) (ew : G.Adj x w) : w = z := by
    classical
    by_contra ne
    have all (a : Fin n) (ha : a ∈ T) : a = x ∨ G.Adj x a := by
      let U := T.filter (fun i => i = x ∨ G.Adj x i)
      have zone : Zone G (out C) U := by
        refine ⟨(Finset.filter_subset _ _).trans ht.sub, ?_⟩
        intro i t hi et nt
        obtain ⟨hit,hi⟩ := Finset.mem_filter.mp hi
        have tt := ht.step hit et nt
        refine Finset.mem_filter.mpr ⟨tt,?_⟩
        rcases hi with rfl|e
        · exact .inr et
        · exact .inl (L.noCorner h ht hx lock hit e tt et)
      have hxu : x ∈ U := Finset.mem_filter.mpr ⟨hx,.inl rfl⟩
      exact (Finset.mem_filter.mp (zone.piece ht hxu hx ha)).2
    have eq : shore c (c x) T = {x} := by
      ext a
      simp
      constructor
      · rintro ⟨ha,hc⟩
        rcases all a ha with r|e
        · exact r
        have := L.flip e
        have := L.sign x
        omega
      · rintro rfl
        exact ⟨hx,rfl⟩
    have sub : ({z,w} : Finset (Fin n)) ⊆ shore c (-c x) T := by
      have := L.flip e
      have := L.flip ew
      simp [Finset.insert_subset_iff,hz,hw]; omega
    have b := Finset.card_le_card sub
    have a := L.count x T
    rw [eq,Finset.card_singleton,L.zero h ht.toZone] at a
    rw [Finset.card_pair (Ne.symm ne)] at b
    omega
  have zp : Zone G (out C) {x,z} := by
    constructor
    · simp [Finset.insert_subset_iff,ht.sub hx,ht.sub hz]
    intro i t hi et t'
    simp at hi ⊢
    rcases hi with rfl | rfl
    · exact .inr (one t (ht.step hx et t') et)
    · exact .inl (L.noCorner h ht hx lock hz e (ht.step hz et t') et)
  exact ⟨z,e,Finset.Subset.antisymm (zp.piece ht (by simp) (hx))
    (by simp [Finset.insert_subset_iff,hx,hz])⟩

end Lock

section Start

variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → ℤ}
  {u v w x z y : Fin n} {l m r C : List (Fin n)} {S T K : Finset (Fin n)}

lemma Law.twoAway (L : Law G c) (hn : 6 ≤ n) (u v w : Fin n) :
    ∃ z, G.Adj u z ∧ z ≠ v ∧ z ≠ w := by
  by_contra! h
  have sub : G.neighborSet u ⊆ {v,w} := by
    intro z hz
    by_cases eq : z = v
    · exact Or.inl eq
    · exact Or.inr (h z hz eq)
  have hi := (Set.ncard_le_ncard sub).trans (Set.ncard_insert_le v {w})
  rw [Set.ncard_singleton] at hi
  have := L.minThree hn u
  omega

lemma Law.start (L : Law G c) (hn : 6 ≤ n) (x : Fin n) :
    ∃ C, Tour G C ∧ x ∉ C := by
  have go (k : ℕ) (u : Fin n) (t : List (Fin n)) (p : List.IsChain G.Adj (u::t))
      (a : (u::t).Nodup) (b : x ∉ u::t) (bound : n ≤ t.length + k) :
      ∃ C, Tour G C ∧ x ∉ C := by
    induction k generalizing u t with
    | zero =>
      have hi := Finset.card_le_univ (u::t).toFinset
      rw [List.toFinset_card_of_nodup a,Fintype.card_fin,List.length_cons] at hi
      omega
    | succ k ih =>
      have step (v : Fin n) (e : G.Adj v u) (vx : v ≠ x) (vt : v ∉ t) :
          ∃ C, Tour G C ∧ x ∉ C :=
        ih v (u::t) (List.isChain_cons_cons.mpr ⟨e,p⟩)
          (List.nodup_cons.mpr ⟨by simp [e.ne,vt],a⟩) (by simp only [List.mem_cons,not_or] at *;grind)
          (by simp; omega)
      cases t with
      | nil =>
        obtain ⟨v,e,vx,_⟩ := L.twoAway hn u x x
        exact step v e.symm vx (by simp)
      | cons w t =>
        obtain ⟨v,e,vx,vw⟩ := L.twoAway hn u x w
        by_cases hv : v ∈ t
        · obtain ⟨s,q,rfl⟩ := List.mem_iff_append.mp hv
          have nd : (v :: u :: w :: s).Nodup := by
            have j : ((u :: w :: s) ++ [v]).Nodup :=
              (List.nodup_append.mp (show (((u::w::s)++[v])++q).Nodup by simpa using a)).1
            exact List.nodup_append_comm.mp j
          have ca : Arc G u (w :: s) v :=
            (List.isChain_append.mp
              (show List.IsChain G.Adj (((u::w::s)++[v])++q) from by simpa using p)).1
          refine ⟨_,⟨nd, arc_cons.mpr ⟨e.symm,ca⟩,by simp⟩,?_⟩
          simp at b ⊢
          tauto
        · exact step v e.symm vx (by simp [hv,vw])
  obtain ⟨u,e,_,_⟩ := L.twoAway hn x x x
  exact go n u [] (by simp) (by simp) (by simp [e.ne]) (by simp)

structure IsoEdge (G : SimpleGraph (Fin n)) (C : List (Fin n)) (x y : Fin n) : Prop where
  tour : Tour G C
  edge : G.Adj x y
  free : x ∉ C
  other : y ∉ C
  onX : ∀ ⦃z⦄, G.Adj x z → z ≠ y → z ∈ C
  onY : ∀ ⦃z⦄, G.Adj y z → z ≠ x → z ∈ C

lemma IsoEdge.symm (h : IsoEdge G C x y) : IsoEdge G C y x :=
  ⟨h.tour,h.edge.symm,h.other,h.free,h.onY,h.onX⟩

lemma IsoEdge.rot (h : IsoEdge G C x y) (e : List.IsRotated C l) :
    IsoEdge G l x y :=
  ⟨h.tour.rot e,h.edge,mt e.mem_iff.mpr h.free,mt e.mem_iff.mpr h.other,
   fun _ a b => e.mem_iff.mp (h.onX a b), fun _ a b => e.mem_iff.mp (h.onY a b)⟩

lemma IsoEdge.zone (h : IsoEdge G C x y) : Piece G (out C) {x,y} := by
  constructor
  · constructor
    · simp [Finset.insert_subset_iff,h.free,h.other]
    · intro u v hu e nv
      simp at hu nv ⊢
      rcases hu with rfl|rfl
      · exact .inr (Classical.byContradiction fun n => nv (h.onX e n))
      · exact .inl (Classical.byContradiction fun n => nv (h.onY e n))
  · intro u v hu hv
    simp at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact .one (by simp)
    · exact .edge (by simp) (by simp) h.edge
    · exact .edge (by simp) (by simp) h.edge.symm
    · exact .one (by simp)

lemma Law.locked (L : Law G c) (h : Tour G C) (ht : Piece G (out C) T)
    (hx : x ∈ T) (lock : Locked G C T x) :
    ∃ y, IsoEdge G C x y := by
  obtain ⟨y,e,rfl⟩ := L.lockedPair h ht hx lock
  have hy : y ∈ ({x,y} : Finset _) := by simp
  refine ⟨y,h,e,mem_out.mp (ht.sub hx),mem_out.mp (ht.sub hy),?_,?_⟩
  · intro z a b
    by_contra hz
    have t := ht.step hx a (mem_out.mpr hz)
    simp [a.ne.symm,b] at t
  · intro z a b
    by_contra hz
    have t := ht.step hy a (mem_out.mpr hz)
    simp [a.ne.symm,b] at t

lemma new_piece (g : Gap G C T u l v m) (h : Tour G C) (ht : Piece G (out C) T)
    (hx : x ∈ T) (a : Ear G T u r v) (ax : x ∉ r) :
    ∃ U, Piece G (out (u :: (r ++ v :: m))) U ∧ x ∈ U ∧ U ⊆ T \ r.toFinset ∧
      U.card < T.card := by
  obtain ⟨_,zone⟩ := g.replace h ht.toZone a
  have xin : x ∈ T \ r.toFinset := by simp [hx,ax]
  have q := blob_piece G (out (u :: (r ++ v :: m))) x
  have xb := self_blob (G:=G) (zone.sub xin)
  have sub := zone.piece q xin xb
  refine ⟨_,q,xb,sub,Finset.card_lt_card ⟨sub.trans Finset.sdiff_subset,?_⟩⟩
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil r a.ne
  intro e
  exact (Finset.mem_sdiff.mp (sub (e (a.sub z hz)))).2 (List.mem_toFinset.mpr hz)

lemma Law.isolate (L : Law G c) (h : Tour G C) (ht : Piece G (out C) T)
    (hx : x ∈ T) : ∃ y D, IsoEdge G D x y := by
  induction T using WellFounded.induction (measure Finset.card).wf generalizing C with
  | h T ih =>
    by_cases a : Locked G C T x
    · obtain ⟨y,b⟩ := L.locked h ht hx a
      exact ⟨y,C,b⟩
    unfold Locked at a
    push Not at a
    obtain ⟨u,l,v,m,r,g,p,ax⟩ := a
    obtain ⟨U,q,xu,_,lt⟩ := new_piece g h ht hx p ax
    exact ih U lt (g.replace h ht.toZone p).1 q xu

lemma Law.first (L : Law G c) (hn : 6 ≤ n) (x : Fin n) : ∃ y D, IsoEdge G D x y := by
  obtain ⟨C,h,nx⟩ := L.start hn x
  exact L.isolate h (blob_piece _ _ _) (self_blob (mem_out.mpr nx))

end Start

section Marks

variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → ℤ}
  {u v w x z y e b : Fin n} {l m r C A B : List (Fin n)} {S T K : Finset (Fin n)}

def Hit (G : SimpleGraph (Fin n)) (x : Fin n) (l : List (Fin n)) :=
  ∃ v ∈ l, G.Adj x v

@[simp] lemma hit_app : Hit G x (l ++ m) ↔ Hit G x l ∨ Hit G x m := by
  simp only [Hit,List.mem_append]; grind

@[simp] lemma hit_cons : Hit G x (v :: l) ↔ G.Adj x v ∨ Hit G x l := by
  simp only [Hit,List.mem_cons]; grind

@[simp] lemma hit_rev : Hit G x l.reverse ↔ Hit G x l := by simp [Hit]

@[simp] lemma hit_nil : ¬Hit G x [] := by simp [Hit]

lemma Tour.roll (h : Tour G (u :: (l ++ v :: m))) : Tour G (v :: (m ++ u :: l)) := by
  exact Tour.turn (l:=u :: l) (m:=v :: m) h

lemma IsoEdge.roll (h : IsoEdge G (u :: (l ++ v :: m)) x b) :
    IsoEdge G (v :: (m ++ u :: l)) x b :=
  h.rot (List.isRotated_append (l:=u :: l) (l':=v :: m))

lemma IsoEdge.rev (h : IsoEdge G (u :: (l ++ v :: m)) x b) :
    IsoEdge G (u :: (m.reverse ++ v :: l.reverse)) x b := by
  have a := h.tour.rev
  simp only [List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append] at a
  refine ⟨a,h.edge,?_,?_,?_,?_⟩
  all_goals
    have f := h.free
    have o := h.other
    have d := @h.onX
    have e := @h.onY
    simp only [List.mem_cons,List.mem_reverse,List.mem_append] at *
    grind

lemma Law.between (L : Law G c) (h : IsoEdge G (u :: (l ++ v :: m)) x b)
    (a : G.Adj x u) (d : G.Adj x v) : Hit G b l := by
  have nc := h.tour.change (r:=[x]) (by simp [arc_cons,a.symm,d]) (by simp)
    (by simpa using h.free) (by simp)
  have o := h.other
  have ne := h.edge.ne
  obtain ⟨z,e,nz⟩ := L.notCovered nc (by simp at o ⊢; grind : b ∉ u :: ([x] ++ v :: m))
  have hz := h.onY e (by simp at nz; grind)
  exact ⟨z,by simp at hz nz; tauto,e⟩

def Before (G : SimpleGraph (Fin n)) (x b : Fin n) (A : List (Fin n)) :=
  ∃ l u m, A = l ++ u :: m ∧ G.Adj b u ∧ ¬Hit G x l

lemma Law.before (L : Law G c) (h : IsoEdge G (y :: (A ++ e :: B)) x b)
    (hy : G.Adj x y) (he : G.Adj x e ∨ Hit G x A) : Before G x b A := by
  by_cases hi : Hit G x A
  · obtain ⟨v,l,m,rfl,hv,hl⟩ := firstHit hi
    have k : IsoEdge G (y :: (l ++ v :: (m ++ e :: B))) x b := by simpa using h
    obtain ⟨u,hu,bu⟩ := L.between k hy hv
    obtain ⟨f,g,rfl⟩ := List.mem_iff_append.mp hu
    exact ⟨f,u,g ++ v :: m,by simp,bu,fun ⟨t,ht,et⟩ => hl t (by simp [ht]) et⟩
  obtain ⟨u,hu,bu⟩ := L.between h hy (he.resolve_right hi)
  obtain ⟨f,g,rfl⟩ := List.mem_iff_append.mp hu
  exact ⟨f,u,g,rfl,bu,fun a => hi (hit_app.mpr (.inl a))⟩

def Far (G : SimpleGraph (Fin n)) (x e : Fin n) (A B : List (Fin n)) : Prop :=
  G.Adj x e ∨ (Hit G x A ∧ Hit G x B)

lemma Law.pickSide (L : Law G c) (h : IsoEdge G (y :: (A ++ e :: B)) x b)
    (hy : G.Adj x y) (far : Far G x e A B) (eb : ¬G.Adj b e) :
    Before G x b B ∨ Before G x b A.reverse := by
  rcases far with ex|⟨ha,hb⟩
  · exact Or.inl (L.before h.roll ex (.inl hy))
  obtain ⟨s,l,m,he,ax,fs⟩ := firstHit (show ∃ z ∈ A.reverse, G.Adj x z from hit_rev.mpr ha)
  have ae : A = m.reverse ++ s :: l.reverse := by
    simpa using congrArg List.reverse he
  clear he
  subst A
  obtain ⟨t,p,q,rfl,tx,ft⟩ := firstHit hb
  have h' : IsoEdge G (s :: ((l.reverse ++ e :: p) ++ t :: (q ++ y :: m.reverse))) x b := by
    have r : IsoEdge G (y :: (m.reverse ++ s :: (l.reverse ++ e :: (p ++ t :: q)))) x b :=
      by simpa using h
    simpa using r.roll
  obtain ⟨z,hz,adj⟩ := L.between h' ax tx
  simp only [List.mem_append,List.mem_cons,List.mem_reverse] at hz
  rcases hz with a|rfl|a
  · obtain ⟨i,j,rfl⟩ := List.mem_iff_append.mp a
    right
    exact ⟨i,z,j ++ s :: m,by simp,adj,fun ⟨w,hw,ew⟩ => fs w (by simp [hw]) ew⟩
  · exact (eb adj).elim
  · obtain ⟨i,j,rfl⟩ := List.mem_iff_append.mp a
    left
    exact ⟨i,z,j ++ t :: q,by simp,adj,fun ⟨w,hw,ew⟩ => ft w (by simp [hw]) ew⟩

end Marks

section Wire

variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → ℤ}
  {u v w x z y e b : Fin n} {l m r C A B q : List (Fin n)} {S T K : Finset (Fin n)}

structure Wire (G : SimpleGraph (Fin n)) (C : List (Fin n)) (T : Finset (Fin n))
    (u : Fin n) (q : List (Fin n)) (v : Fin n) : Prop where
  path : Arc G u q v
  simple : q.Nodup
  off : ∀ z ∈ q, z ∉ C
  away : ∀ z ∈ q, z ∉ T

lemma Wire.source (a : Wire G C T u q v) (s : K ⊆ T) :
    Wire G C K u q v := ⟨a.path,a.simple,a.off,fun z hz hk => a.away z hz (s hk)⟩

lemma Wire.move (a : Wire G C T u q v) (h : ∀ z, z ∈ A ↔ z ∈ C) :
    Wire G A T u q v := ⟨a.path,a.simple,fun z hz => mt (h z).mp (a.off z hz),a.away⟩

lemma packed (a : Wire G C T y q e) (h : Tour G C) (ht : Zone G (out C) T)
    (hb : b ∈ T) : (b :: (q ++ C)).Nodup := by
  rw [List.nodup_cons,List.mem_append,List.nodup_append]
  exact ⟨not_or.mpr ⟨fun t => a.away b t hb,mem_out.mp (ht.sub hb)⟩,
    a.simple,h.simple,fun z hz w hw zw => a.off z hz (zw ▸ hw)⟩

lemma Law.cross (L : Law G c) (h : IsoEdge G (y :: (A ++ e :: B)) x b)
    (a : Wire G (y :: (A ++ e :: B)) {x,b} y q e)
    (f : Before G x b A) (g : Before G x b B) : False := by
  obtain ⟨p,t,r,rfl,bt,hp⟩ := f
  obtain ⟨s,u,w,rfl,bu,hs⟩ := g
  obtain ⟨a1,a2⟩ := h.tour.parts
  have p1 := (arc_cut.mp a1).2.rev
  have p2 := (arc_cut.mp a2).2
  have n := packed a h.tour h.zone.toZone (b:=b) (by simp)
  have simp' : (y :: (q ++ e :: (r.reverse ++ t :: b :: u :: w))).Nodup := by
    apply List.nodup_iff_count_le_one.mpr
    intro i
    have hi := List.nodup_iff_count_le_one.mp n i
    simp only [List.count_cons,List.count_append,List.count_reverse] at *
    omega
  have new : Tour G (y :: (q ++ e :: (r.reverse ++ t :: b :: u :: w))) := by
    refine ⟨simp',arc_cut.mpr ⟨a.path,arc_cut.mpr ⟨p1,?_⟩⟩, by simp; omega⟩
    exact arc_cons.mpr ⟨bt.symm,arc_cons.mpr ⟨bu,p2⟩⟩
  have free := h.free
  have no : x ∉ q := fun hx => a.away x hx (by simp)
  obtain ⟨z,xz,nz⟩ := L.notCovered new (x:=x) (by
    have ne := h.edge.ne
    simp only [List.mem_cons,List.mem_append,List.mem_reverse] at free ⊢
    tauto)
  have old := h.onX xz (by simp at nz; tauto)
  have xp : z ∉ p := fun e => hp ⟨z,e,xz⟩
  have xs : z ∉ s := fun e => hs ⟨z,e,xz⟩
  simp only [List.mem_cons,List.mem_append,List.mem_reverse] at old nz
  tauto

lemma Law.force_base (L : Law G c) (h : IsoEdge G (y :: (A ++ e :: B)) x b)
    (hy : G.Adj x y) (far : Far G x e A B)
    (a : Wire G (y :: (A ++ e :: B)) {x,b} y q e) : G.Adj b e := by
  by_contra eb
  rcases L.pickSide h hy far eb with g|g
  · exact L.cross h a (L.before h hy (by unfold Far at far; tauto)) g
  · have a' : Wire G (y :: (B.reverse ++ e :: A.reverse)) {x,b} y q e :=
      a.move (by intro z; simp; tauto)
    apply L.cross h.rev a' (L.before h.rev hy ?_) g
    rw [hit_rev]
    unfold Far at far
    tauto

end Wire

section Root

variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → ℤ}
  {u v w x z y e b : Fin n} {l m r C A B P Q q : List (Fin n)} {S T K : Finset (Fin n)}

lemma rot_unique (hn : (x :: l).Nodup) (e : List.IsRotated (x :: l) (x :: m)) : l = m := by
  obtain ⟨k,hk,he⟩ := List.isRotated_iff_mod.mp e
  rw [List.rotate_eq_drop_append_take hk] at he
  cases k with
  | zero => simpa using he
  | succ k =>
    simp only [List.drop_succ_cons,List.take_succ_cons] at he
    cases hh : l.drop k with
    | nil =>
      rw [hh,List.nil_append] at he
      have h := List.take_append_drop k l
      rw [hh,List.append_nil] at h
      rw [h,List.cons.injEq] at he
      exact he.2
    | cons a t =>
      rw [hh,List.cons_append,List.cons.injEq] at he
      have : x ∈ l.drop k := by simp [hh,he.1]
      exact False.elim ((List.nodup_cons.mp hn).1 (List.mem_of_mem_drop this))

lemma split_unique (hn : (A ++ x :: B).Nodup) (e : A ++ x :: B = P ++ x :: Q) :
    A = P ∧ B = Q := by
  induction A generalizing P with
  | nil =>
    cases P with
    | nil => simpa using e
    | cons a P =>
      simp only [List.nil_append,List.cons_append,List.cons.injEq] at e
      have : x ∈ B := by simp [e.2]
      exact False.elim ((List.nodup_cons.mp hn).1 this)
  | cons a A ih =>
    cases P with
    | nil =>
      simp only [List.nil_append,List.cons_append,List.cons.injEq] at e
      exact False.elim ((List.nodup_cons.mp hn).1 (by simp [e.1]))
    | cons d P =>
      simp only [List.cons_append,List.cons.injEq] at e
      obtain ⟨rfl,rfl⟩ := ih (List.nodup_cons.mp hn).2 e.2
      simp [e.1]

lemma Gap.root (g : Gap G (y :: C) T u l v m) (h : Tour G (y :: C))
    (hy : Touch G T y) :
    ∃ P Q, C = P ++ l ++ Q ∧
      (∀ r, List.IsRotated (u :: (r ++ v :: m)) (y :: (P ++ r ++ Q))) ∧
      (P ≠ [] → Q ≠ [] → ∃ p t, P = p ++ [u] ∧ Q = v :: t ∧ m = t ++ y :: p) := by
  have : y ∈ u :: (l ++ v :: m) := g.rot.mem_iff.mp (by simp)
  simp only [List.mem_cons,List.mem_append] at this
  rcases this with rfl|a|rfl|a
  · exact ⟨[],v :: m,rot_unique h.simple g.rot,fun _ => .refl _,by simp⟩
  · exact False.elim (g.empty _ a hy)
  · have a (r : List (Fin n)) : List.IsRotated (u :: (r ++ y :: m))
        (y :: ((m ++ [u]) ++ r ++ [])) := by
      simpa using (List.isRotated_append (l:=u :: r) (l':=y :: m))
    exact ⟨m ++ [u],[],rot_unique h.simple (g.rot.trans (a l)),a,by simp⟩
  · obtain ⟨p,t,rfl⟩ := List.mem_iff_append.mp a
    have a (r : List (Fin n)) : List.IsRotated (u :: (r ++ v :: (p ++ y :: t)))
        (y :: ((t ++ [u]) ++ r ++ v :: p)) := by
      simpa using (List.isRotated_append (l:=u :: (r ++ v :: p)) (l':=y :: t))
    exact ⟨t ++ [u],v :: p,rot_unique h.simple (g.rot.trans (a l)),a,fun _ _ => ⟨t,p,rfl,rfl,rfl⟩⟩

structure Leaf (G : SimpleGraph (Fin n)) (C : List (Fin n)) (T : Finset (Fin n))
    (x b : Fin n) : Prop where
  tour : Tour G C
  part : Piece G (out C) T
  mem : x ∈ T
  adj : G.Adj x b
  loose : b ∉ C
  only : ∀ ⦃z⦄, G.Adj x z → z ≠ b → z ∈ C

lemma Leaf.free (h : Leaf G C T x b) : x ∉ C := mem_out.mp (h.part.sub h.mem)

lemma Leaf.rot (h : Leaf G C T x b) (a : List.IsRotated C A) : Leaf G A T x b :=
  ⟨h.tour.rot a, out_rot a ▸ h.part,h.mem,h.adj,mt a.mem_iff.mpr h.loose,
    fun _ e ne => a.mem_iff.mp (h.only e ne)⟩

lemma Leaf.finish (h : Leaf G C T x b) (L : Law G c) (a : Locked G C T x) :
    IsoEdge G C x b := by
  obtain ⟨z,i⟩ := L.locked h.tour h.part h.mem a
  have : b = z := by by_contra n; exact h.loose (i.onX h.adj n)
  exact this.symm ▸ i

lemma Leaf.shrink (h : Leaf G C T x b) (L : Law G c) (g : Gap G C T u l v m)
    (p : Ear G T u r v) (ax : x ∉ r) :
    ∃ U, U ⊆ T ∧ U.card < T.card ∧ Leaf G (u :: (r ++ v :: m)) U x b := by
  obtain ⟨U,q,xu,s,lt⟩ := new_piece g h.tour h.part h.mem p ax
  have nt := (g.replace h.tour h.part.toZone p).1
  have only : ∀ ⦃z⦄, G.Adj x z → z ≠ b → z ∈ u :: (r ++ v :: m) := by
    intro z ez nz
    have old := g.rot.mem_iff.mp (h.only ez nz)
    have nl : z ∉ l := fun hz => g.empty _ hz ⟨x,h.mem,ez.symm⟩
    simp only [List.mem_cons,List.mem_append] at old ⊢
    tauto
  obtain ⟨z,xz,nz⟩ := L.notCovered nt (mem_out.mp <| q.sub xu)
  have : z = b := by by_contra ne; exact nz (only xz ne)
  exact ⟨U,s.trans Finset.sdiff_subset,lt,nt,q,xu,h.adj,this ▸ nz,only⟩

lemma Leaf.isolate (h : Leaf G C T x b) (L : Law G c) : ∃ D, IsoEdge G D x b := by
  induction T using WellFounded.induction (measure Finset.card).wf generalizing C with
  | h T ih =>
    by_cases a : Locked G C T x
    · exact ⟨_,h.finish L a⟩
    unfold Locked at a
    push Not at a
    obtain ⟨u,l,v,m,r,g,p,ax⟩ := a
    obtain ⟨U,_,lt,h'⟩ := h.shrink L g p ax
    exact ih U lt h'

end Root

section Link

variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → ℤ}
  {u v w x z y e b : Fin n} {l m r C A B P Q q : List (Fin n)} {S T K : Finset (Fin n)}

lemma Leaf.shortcut (h : Leaf G (u :: (r ++ v :: m)) T x b) (L : Law G c)
    (a : G.Adj b u) (d : G.Adj b v) (nr : ¬Hit G x r) : False := by
  have nt := h.tour.change (r:=[b]) (by simp [arc_cons,a.symm,d]) (by simp)
    (by simpa using h.loose) (by simp)
  have f := h.free
  have ne := h.adj.ne
  obtain ⟨z,xz,nz⟩ := L.notCovered nt (x:=x) (by simp at f ⊢; tauto)
  have old := h.only xz (by simp at nz; tauto)
  have n : z ∉ r := fun t => nr ⟨z,t,xz⟩
  simp only [List.mem_cons,List.mem_append,List.not_mem_nil] at old nz
  tauto

lemma Wire.change (a : Wire G (y :: (P ++ l ++ Q)) T y q e)
    (s : K ⊆ T) (sub : ∀ z ∈ r, z ∈ T) :
    Wire G (y :: (P ++ r ++ Q)) K y q e := by
  refine ⟨a.path,a.simple,?_,(a.source s).away⟩
  intro z hz
  have old := a.off z hz
  have nr : z ∉ r := fun t => a.away z hz (sub z t)
  simp only [List.mem_cons,List.mem_append] at old ⊢
  tauto

lemma Wire.extend (a : Wire G (y :: (P ++ l ++ Q)) T y q e)
    (s : K ⊆ T) (sub : ∀ z ∈ r, z ∈ T)
    (h : Leaf G (y :: (P ++ l ++ Q)) T x b)
    (path : Arc G e A u) (inside : ∀ z ∈ e :: A, z ∈ l) :
    ∃ t, Wire G (y :: (P ++ r ++ Q)) K y t u := by
  have a' := a.change s sub
  have good (z) (hz : z ∈ l) : z ∉ y :: (P ++ r ++ Q) ∧ z ∉ K := by
    have zt : z ∉ T := fun i => mem_out.mp (h.part.sub i) (by simp [hz])
    have zr : z ∉ r := fun i => zt (sub z i)
    have nd := h.tour.simple
    simp only [List.nodup_cons,List.nodup_append,List.mem_append,not_or] at nd
    refine ⟨?_,fun i => zt (s i)⟩
    simp only [List.mem_cons,List.mem_append]
    grind
  obtain ⟨t,ht,nd,free⟩ := arc_trim
    (S:=fun z => z ∉ y :: (P ++ r ++ Q) ∧ z ∉ K)
    (arc_cut.mpr ⟨a.path,path⟩) (by
      intro z hz
      rcases List.mem_append.mp hz with j|j
      · exact ⟨a'.off z j,a'.away z j⟩
      · exact good z (inside z j))
  exact ⟨t,ht,nd,fun z hz => (free z hz).1,fun z hz => (free z hz).2⟩

lemma Far.survives (f : Far G x e A B) (eq : A ++ e :: B = P ++ l ++ Q)
    (nd : (A ++ e :: B).Nodup) (nl : ¬Hit G x l) (ne : e ∉ l) (r : List (Fin n)) :
    ∃ p t, P ++ r ++ Q = p ++ e :: t ∧ Far G x e p t := by
  have he : e ∈ P ++ l ++ Q := by rw [←eq]; simp
  simp only [List.mem_append] at he
  rcases he with (j|j)|j
  · obtain ⟨a,d,rfl⟩ := List.mem_iff_append.mp j
    simp only [List.append_assoc,List.cons_append] at eq
    obtain ⟨rfl,rfl⟩ := split_unique nd eq
    refine ⟨A,d ++ r ++ Q,by simp,?_⟩
    simp only [Far,hit_app] at f ⊢
    tauto
  · exact (ne j).elim
  · obtain ⟨a,d,rfl⟩ := List.mem_iff_append.mp j
    rw [← List.append_assoc] at eq
    obtain ⟨rfl,rfl⟩ := split_unique nd eq
    refine ⟨P ++ r ++ a,B,by simp,?_⟩
    simp only [Far,hit_app] at f ⊢
    tauto

end Link

section Force

variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → ℤ}
  {u v w x z y e b : Fin n} {l m r C A B P Q q : List (Fin n)} {S T K : Finset (Fin n)}

/-- A chord from a neighbor of x across two other neighbors forces an edge.
The switching argument was motivated by Watkins and Mesner (1967), (4.6).
The chord can be an external path disjoint from the component of x. -/
lemma Law.force (L : Law G c) (h : Leaf G (y :: (A ++ e :: B)) T x b)
    (hy : G.Adj x y) (f : Far G x e A B)
    (a : Wire G (y :: (A ++ e :: B)) T y q e) : G.Adj b e := by
  induction T using WellFounded.induction (measure Finset.card).wf generalizing A B q e with
  | h T ih =>
    by_cases lock : Locked G (y :: (A ++ e :: B)) T x
    · apply L.force_base (h.finish L lock) hy f
      exact a.source (by simp [Finset.insert_subset_iff,h.mem,h.part.step h.mem h.adj
        (mem_out.mpr h.loose)])
    unfold Locked at lock
    push Not at lock
    obtain ⟨u,l,v,m,r,g,p,ax⟩ := lock
    obtain ⟨U,s,lt,h'⟩ := h.shrink L g p ax
    obtain ⟨P,Q,eq,rt,endpts⟩ := g.root h.tour ⟨x,h.mem,hy.symm⟩
    have nl : ¬Hit G x l := fun ⟨z,hz,xz⟩ => g.empty _ hz ⟨x,h.mem,xz.symm⟩
    have nd := (List.nodup_cons.mp h.tour.simple).2
    have ah := h'.rot (rt r)
    by_cases ne : e ∉ l
    · obtain ⟨i,j,eq',f'⟩ := f.survives eq nd nl ne r
      rw [eq] at a
      have a' := a.change s p.sub
      rw [eq'] at ah a'
      exact ih U lt ah f' a'
    push Not at ne
    obtain ⟨i,j,rfl⟩ := List.mem_iff_append.mp ne
    have eq' : A ++ e :: B = (P ++ i) ++ e :: (j ++ Q) := by simpa using eq
    obtain ⟨rfl,rfl⟩ := split_unique nd eq'
    simp only [hit_app,hit_cons,Far] at f nl
    have hp : Hit G x P := by tauto
    have hq : Hit G x Q := by tauto
    obtain ⟨k,t,rfl,rfl,rfl⟩ := endpts (by intro he; simp [he] at hp) (by intro he; simp [he] at hq)
    have path := (h.tour.rot g.rot).parts.1
    rw [eq] at a h
    obtain ⟨q₁,p₁⟩ := a.extend s p.sub h (arc_cut.mp path).1.rev (by simp; grind)
    obtain ⟨q₂,p₂⟩ := a.extend s p.sub h (arc_cut.mp path).2 (by simp; grind)
    simp only [List.append_assoc,List.cons_append,List.nil_append] at ah p₁ p₂
    have bu : G.Adj b u := by
      apply ih U lt ah _ p₁
      simp only [Far,hit_app,hit_cons,hit_nil] at hp hq ⊢
      tauto
    have bv : G.Adj b v := by
      have eqv : k ++ u :: (r ++ v :: t) = (k ++ u :: r) ++ v :: t := by simp
      rw [eqv] at ah p₂
      apply ih U lt ah _ p₂
      simp only [Far,hit_app,hit_cons,hit_nil] at hp hq ⊢
      tauto
    exfalso
    apply h'.shortcut L bu bv
    rintro ⟨z,hz,ez⟩
    have zb : z ≠ b := by intro he; exact h'.loose (by simp [←he,hz])
    exact mem_out.mp (h.part.sub (p.sub z hz)) (h.only ez zb)

end Force

section Swap

variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → ℤ}
  {u v w x z y e b : Fin n} {l m r C A B P Q q : List (Fin n)} {S T K : Finset (Fin n)}

lemma IsoEdge.place (h : IsoEdge G C x y) (hb : b ∈ C) (he : e ∈ C) (be : b ≠ e) :
    ∃ A B, IsoEdge G (b :: (A ++ e :: B)) x y := by
  obtain ⟨i,j,rfl⟩ := List.mem_iff_append.mp hb
  have : e ∈ j ++ i := by simp at he ⊢; grind
  obtain ⟨a,d,r⟩ := List.mem_iff_append.mp this
  have h' : IsoEdge G (b :: (j ++ i)) x y := h.rot List.isRotated_append
  exact ⟨_,_,r ▸ h'⟩

lemma Law.swap (L : Law G c) (h : IsoEdge G (b :: (A ++ e :: B)) x y)
    (xb : G.Adj x b) (f : Far G x e A B) :
    ∃ P Q T, Leaf G (y :: (P ++ e :: Q)) T x b ∧ Far G x e P Q := by
  obtain ⟨l,u,m,rfl,yu,nl⟩ := L.before h xb (by unfold Far at f; tauto)
  obtain ⟨s,v,t,eq,yv,ns⟩ := L.before h.rev xb (by rw [hit_rev];unfold Far at f; tauto)
  have hb : B = t.reverse ++ v :: s.reverse := by simpa using congrArg List.reverse eq
  subst B
  have a : IsoEdge G (v :: ((s.reverse ++ b :: l) ++ u :: (m ++ e :: t.reverse))) x y := by
    have r : IsoEdge G (b :: (((l ++ u :: m) ++ e :: t.reverse) ++ v :: s.reverse)) x y :=
      by simpa using h
    simpa using r.roll
  have nt := a.tour.change (r:=[y]) (by simp [arc_cons,yv.symm,yu]) (by simp)
    (by simpa using a.other) (by simp)
  have nt' : Tour G (y :: ((u :: m) ++ e :: (t.reverse ++ [v]))) := by
    have k : Tour G (v :: ([] ++ y :: (u :: (m ++ e :: t.reverse)))) := nt
    simpa using k.roll
  have f' : Far G x e (u :: m) (t.reverse ++ [v]) := by
    simp only [Far,hit_cons,hit_app,hit_rev,hit_nil] at f ⊢
    tauto
  have nx : x ∉ y :: ((u :: m) ++ e :: (t.reverse ++ [v])) := by
    have fx := h.free
    have xy := h.edge.ne
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil] at *
    tauto
  have nb : b ∉ y :: ((u :: m) ++ e :: (t.reverse ++ [v])) := by
    have fb := (List.nodup_cons.mp h.tour.simple).1
    have by' : b ≠ y := by intro eq; exact h.other (by simp [eq])
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil] at fb ⊢
    tauto
  refine ⟨_,_,_,⟨nt',blob_piece _ _ _,self_blob (mem_out.mpr nx),xb,nb,?_⟩,f'⟩
  intro z xz zb
  by_cases zy : z = y
  · simp [zy]
  have old := h.onX xz zy
  have no : z ∉ l := fun i => nl ⟨z,i,xz⟩
  have no' : z ∉ s.reverse := fun i => ns ⟨z,List.mem_reverse.mp i,xz⟩
  simp only [List.mem_cons,List.mem_append] at old ⊢
  tauto

lemma Law.remote (L : Law G c) (h : IsoEdge G (b :: (A ++ e :: B)) x y)
    (xb : G.Adj x b) (ye : G.Adj y e) (ha : Hit G x A) (hb : Hit G x B) :
    G.Adj b e := by
  obtain ⟨p,q,T,k,f⟩ := L.swap h xb (.inr ⟨ha,hb⟩)
  exact L.force k h.edge f (q:=[]) ⟨by simpa,by simp,by simp,by simp⟩

lemma Law.every (L : Law G c) (hn : 6 ≤ n) (xb : G.Adj x b) :
    ∃ C, IsoEdge G C x b := by
  obtain ⟨y,C,h⟩ := L.first hn x
  by_cases by' : b = y
  · exact ⟨_,by'.symm ▸ h⟩
  obtain ⟨e,xe,ey,eb⟩ := L.twoAway hn x y b
  obtain ⟨A,B,k⟩ := h.place (h.onX xb by') (h.onX xe ey) eb.symm
  obtain ⟨_,_,_,r,_⟩ := L.swap k xb (.inl xe)
  exact r.isolate L

end Swap

section Count

variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → ℤ}
  {u v w x z y e b : Fin n} {l m r C A B P Q q : List (Fin n)} {S T K : Finset (Fin n)}

open scoped Classical in
noncomputable def hits (G : SimpleGraph (Fin n)) (x : Fin n) (l : List (Fin n)) : ℕ :=
  (l.filter fun v => decide (G.Adj x v)).length

@[simp] lemma hits_nil : hits G x [] = 0 := by simp [hits]

lemma hits_cons [Decidable (G.Adj x u)] :
    hits G x (u :: l) = (if G.Adj x u then 1 else 0) + hits G x l := by
  classical
  by_cases a : G.Adj x u <;> simp [hits,a,add_comm]

@[simp] lemma hits_app : hits G x (l ++ m) = hits G x l + hits G x m := by simp [hits]

lemma hits_pos : 0 < hits G x l ↔ Hit G x l := by
  classical
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [hits_cons,hit_cons,←ih]
    split <;> simp_all

lemma Law.noBoth (L : Law G c) (xy : G.Adj x y) (xu : G.Adj x u) : ¬ G.Adj y u := by
  intro yu
  have := L.flip xy
  have := L.flip xu
  have := L.flip yu
  have := L.sign u
  omega

lemma Law.arcCount (L : Law G c) (h : IsoEdge G (u :: (A ++ v :: B)) x y)
    (xu : G.Adj x u) (xv : G.Adj x v) : hits G x A < hits G y A := by
  classical
  induction A using WellFounded.induction (measure List.length).wf generalizing u B with
  | h A ih =>
    by_cases hi : Hit G x A
    · obtain ⟨w,l,m,rfl,xw,nl⟩ := firstHit hi
      have k : IsoEdge G (u :: (l ++ w :: (m ++ v :: B))) x y := by simpa using h
      have hl := hits_pos.mpr (L.between k xu xw)
      have z : ¬0 < hits G x l := fun a => by
        obtain ⟨t,i,e⟩ := hits_pos.mp a
        exact nl _ i e
      have k' : IsoEdge G (w :: (m ++ v :: (B ++ u :: l))) x y := by simpa using k.roll
      have hm := ih m (by change m.length < (l ++ w :: m).length; simp; omega) k' xw
      rw [hits_app,hits_app,hits_cons,hits_cons,if_pos xw]
      omega
    have := mt hits_pos.mp hi
    have := hits_pos.mpr (L.between h xu xv)
    omega

lemma IsoEdge.deg (h : IsoEdge G C x y) :
    (G.neighborSet x).ncard = hits G x C + 1 := by
  classical
  let d := C.filter fun v => decide (G.Adj x v)
  have nd : (y :: d).Nodup := List.nodup_cons.mpr
    ⟨fun i => h.other (List.mem_filter.mp i).1,h.tour.simple.filter _⟩
  have eq : G.neighborSet x = (↑(y :: d).toFinset : Set (Fin n)) := by
    ext z
    simp only [mem_neighborSet,Finset.mem_coe,List.mem_toFinset,List.mem_cons,d,
      List.mem_filter,decide_eq_true_eq]
    exact ⟨fun e => or_iff_not_imp_left.mpr (fun a => ⟨h.onX e a,e⟩),
      fun e => e.elim (fun t => t.symm ▸ h.edge) And.right⟩
  rw [eq,Set.ncard_coe_finset,List.toFinset_card_of_nodup nd]
  rfl

lemma Law.degLe (L : Law G c) (hn : 6 ≤ n) (h : IsoEdge G C x y) :
    (G.neighborSet x).ncard ≤ (G.neighborSet y).ncard := by
  classical
  obtain ⟨u,xu,uy,_⟩ := L.twoAway hn x y y
  obtain ⟨v,xv,vy,vu⟩ := L.twoAway hn x y u
  obtain ⟨A,B,k⟩ := h.place (h.onX xu uy) (h.onX xv vy) vu.symm
  have a := L.arcCount k xu xv
  have b := L.arcCount k.roll xv xu
  rw [k.deg,k.symm.deg]
  simp only [hits_cons,hits_app,xu,xv,if_true]
  omega

lemma Law.degEq (L : Law G c) (hn : 6 ≤ n) (xy : G.Adj x y) :
    (G.neighborSet x).ncard = (G.neighborSet y).ncard := by
  obtain ⟨C,h⟩ := L.every hn xy
  exact (L.degLe hn h).antisymm (L.degLe hn h.symm)

end Count

section Reverse

variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → ℤ}
  {u v w x z y e b : Fin n} {l m r C A B D P Q q : List (Fin n)} {S T K : Finset (Fin n)}

lemma Law.silent (L : Law G c) (h : IsoEdge G (b :: (A ++ e :: B)) x y)
    (ye : G.Adj y e) (na : ¬Hit G x A) : ¬Hit G y A := by
  rintro ⟨t,ht,yt⟩
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp ht
  have k : IsoEdge G (b :: (p ++ t :: (q ++ e :: B))) x y := by simpa using h
  have r : IsoEdge G (t :: (q ++ e :: (B ++ b :: p))) x y := by simpa using k.roll
  exact na (by simp only [hit_app,hit_cons]; exact .inr (.inr (L.between r.symm yt ye)))

lemma Law.reconnect (L : Law G c)
    (h : IsoEdge G (b :: (A ++ e :: (B ++ u :: (C ++ v :: D)))) x y)
    (xb : G.Adj x b) (ye : G.Adj y e) (yu : G.Adj y u) (xv : G.Adj x v)
    (na : ¬Hit G x A) (nc : ¬Hit G x C) (hb : Hit G x B) : G.Adj b e := by
  have k : IsoEdge G (b :: ((A ++ e :: B) ++ u :: (C ++ v :: D))) x y := by simpa using h
  have j : IsoEdge G (u :: (C ++ v :: (D ++ b :: (A ++ e :: B)))) x y := by
    simpa using k.roll
  have t : IsoEdge G (v :: ((D ++ b :: A) ++ e :: (B ++ u :: C))) x y := by
    simpa using j.roll
  have bu := L.remote k xb yu (by simp [hb]) (by simp [xv])
  have ve := L.remote t xv ye (by simp [xb]) (by simp [hb])
  have ya := L.silent h ye na
  have yc : ¬Hit G y C := by
    have hh := L.silent j.roll.rev yu (by simp [nc])
    simpa using hh
  have p := (arc_cut.mp h.tour.parts.2).1.rev
  have r := j.tour.parts.2
  have q : Arc G v D b := (arc_cut.mp r).1
  have nt : Tour G (b :: ((u :: B.reverse) ++ e :: v :: D)) := by
    refine ⟨?_,arc_cut.mpr ⟨arc_cons.mpr ⟨bu,p⟩,arc_cons.mpr ⟨ve.symm,q⟩⟩,by simp; omega⟩
    apply List.nodup_iff_count_le_one.mpr
    intro i
    have hi := List.nodup_iff_count_le_one.mp h.tour.simple i
    simp only [List.count_cons,List.count_append,List.count_reverse] at hi ⊢
    omega
  have keep (z) (hz : z ∈ b :: (A ++ e :: (B ++ u :: (C ++ v :: D))))
      (az : z ∉ A) (cz : z ∉ C) : z ∈ b :: ((u :: B.reverse) ++ e :: v :: D) := by
    simp only [List.mem_cons,List.mem_append,List.mem_reverse] at *
    tauto
  have free (z) (hz : z ∉ b :: (A ++ e :: (B ++ u :: (C ++ v :: D)))) :
      z ∉ b :: ((u :: B.reverse) ++ e :: v :: D) := by
    simp only [List.mem_cons,List.mem_append,List.mem_reverse] at *
    tauto
  have new : IsoEdge G (b :: ((u :: B.reverse) ++ e :: v :: D)) x y :=
    ⟨nt,h.edge,free _ h.free,free _ h.other,
      fun z a ne => keep z (h.onX a ne) (fun i => na ⟨z,i,a⟩) (fun i => nc ⟨z,i,a⟩),
      fun z a ne => keep z (h.onY a ne) (fun i => ya ⟨z,i,a⟩) (fun i => yc ⟨z,i,a⟩)⟩
  exact L.remote new xb ye (by simp [hb]) (by simp [xv])

lemma Law.near (L : Law G c) (h : IsoEdge G (b :: (A ++ e :: B)) x y)
    (xb : G.Adj x b) (ye : G.Adj y e) (na : ¬Hit G x A)
    (hi : 4 ≤ (G.neighborSet x).ncard) : G.Adj b e := by
  classical
  have xe := L.noBoth h.edge.symm ye
  rw [h.deg,hits_cons,hits_app,hits_cons,if_neg xe,if_pos xb] at hi
  have := mt hits_pos.mp na
  have pos : 2 ≤ hits G x B := by omega
  obtain ⟨w,l,m,rfl,xw,fl⟩ := firstHit (hits_pos.mp (by omega : 0 < hits G x B))
  have nl : ¬0 < hits G x l := fun a => by
    obtain ⟨z,i,d⟩ := hits_pos.mp a
    exact fl z i d
  rw [hits_app,hits_cons,if_pos xw] at pos
  obtain ⟨v,p,D,rfl,xv,fp⟩ := firstHit (hits_pos.mp (by omega : 0 < hits G x m))
  have k : IsoEdge G (b :: ((A ++ e :: l) ++ w :: (p ++ v :: D))) x y := by simpa using h
  have j : IsoEdge G (w :: (p ++ v :: (D ++ b :: (A ++ e :: l)))) x y := by
    simpa using k.roll
  obtain ⟨u,i,yu⟩ := L.between j xw xv
  obtain ⟨s,C,rfl⟩ := List.mem_iff_append.mp i
  exact L.reconnect (A:=A) (B:=l ++ w :: s) (C:=C) (D:=D) (by simpa using h)
    xb ye yu xv na (fun ⟨z,hz,a⟩ => fp z (by simp [hz]) a) (by simp [xw])

lemma Law.large (L : Law G c) (h : IsoEdge G C x y)
    (hi : 4 ≤ (G.neighborSet x).ncard) (xb : G.Adj x b) (ye : G.Adj y e) : G.Adj b e := by
  by_cases by' : b = y
  · exact by'.symm ▸ ye
  by_cases ex : e = x
  · exact ex.symm ▸ xb.symm
  have be : b ≠ e := fun t => L.noBoth h.edge xb (t.symm ▸ ye)
  obtain ⟨A,B,k⟩ := h.place (h.onX xb by') (h.onY ye ex) be
  by_cases ha : Hit G x A
  · by_cases hb : Hit G x B
    · exact L.remote k xb ye ha hb
    exact L.near k.rev xb ye (by simp [hb]) hi
  exact L.near k xb ye ha hi

end Reverse

section Step

variable {n : ℕ} {G : SimpleGraph (Fin n)}
  {u v w x z y e b a i j : Fin n} {l m r C A B P Q q p E : List (Fin n)}
  {S T K : Finset (Fin n)}

/-- The endpoints are unrestricted. All internal vertices lie in S. -/
structure Pass (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (a : Fin n) (l : List (Fin n)) (b : Fin n) : Prop where
  path : Arc G a l b
  sub : ∀ z ∈ l, z ∈ S

lemma Pass.cut (h : Pass G S a (l ++ i :: m) b) :
    Pass G S a l i ∧ i ∈ S ∧ Pass G S i m b := by
  have s := h.sub
  simp only [List.forall_mem_append,List.forall_mem_cons] at s
  exact ⟨⟨(arc_cut.mp h.path).1,s.1⟩,s.2.1,⟨(arc_cut.mp h.path).2,s.2.2⟩⟩

lemma Pass.join (h : Pass G S a l i) (hi : i ∈ S) (k : Pass G S i m b) :
    Pass G S a (l ++ i :: m) b :=
  ⟨arc_cut.mpr ⟨h.path,k.path⟩,by
    simp only [List.forall_mem_append,List.forall_mem_cons]; exact ⟨h.sub,hi,k.sub⟩⟩

lemma Pass.rev (h : Pass G S a l b) : Pass G S b l.reverse a :=
  ⟨h.path.rev,by simpa using h.sub⟩

lemma Pass.last (h : Pass G S a l b) :
    ∃ t ∈ a :: l, G.Adj b t := by
  induction l generalizing a with
  | nil => exact ⟨_,by simp,(arc_nil.mp h.path).symm⟩
  | cons w l ih =>
    obtain ⟨t,ht,e⟩ := ih (a:=w) ⟨(arc_cons.mp h.path).2,fun z hz => h.sub z (by simp [hz])⟩
    exact ⟨t,List.mem_cons_of_mem _ ht,e⟩

lemma Pass.trim (h : Pass G S a l b) : ∃ t, Pass G S a t b ∧ t.Nodup ∧ t ⊆ l := by
  obtain ⟨t,f,nd,sub⟩ := arc_trim h.path (S:=fun z => z ∈ l) (by simp)
  exact ⟨t,⟨f,fun z hz => h.sub z (sub z hz)⟩,nd,fun {_} hz => sub _ hz⟩

lemma Pass.stop (h : Pass G S a l b) (r : List (Fin n)) :
    ∃ t j, Pass G S a t j ∧ t.Disjoint r ∧ t ⊆ l ∧ (j = b ∨ j ∈ r) := by
  by_cases cross : ∃ z ∈ l, z ∈ r
  · obtain ⟨u,f,g,rfl,hu,hf⟩ := firstHit cross
    exact ⟨_,_,h.cut.1,fun _ hj => hf _ hj,fun _ hj => List.mem_append_left _ hj,.inr hu⟩
  exact ⟨_,_,h,fun z i j => cross ⟨z,i,j⟩,List.Subset.refl _,.inl rfl⟩

def TwoSources (u : Fin n) (E : List (Fin n)) (a b : Fin n) : Prop :=
  (a = u ∧ b ∈ E) ∨ (b = u ∧ a ∈ E)

lemma TwoSources.symm (h : TwoSources u E a b) : TwoSources u E b a := Or.symm h

lemma TwoSources.left (h : TwoSources u E a b) : a ∈ u :: E := by
  simp only [List.mem_cons]; unfold TwoSources at h; tauto

/-- All routes between distinct sources and distinct sinks must meet. -/
structure Barrier (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (u : Fin n) (E : List (Fin n)) (v : Fin n) (B : List (Fin n)) : Prop where
  sources : ∀ z ∈ u :: E, z ∉ S
  sinks : ∀ z ∈ v :: B, z ∉ S
  apart : (u :: E).Disjoint (v :: B)
  first : u ∉ E
  thin : ∀ ⦃a b⦄, (a ∈ S ∨ a ∈ u :: E) → (b ∈ S ∨ b ∈ u :: E) →
    G.Adj v a → G.Adj v b → a = b
  clash : ∀ ⦃a b t p q⦄, TwoSources u E a b → t ∈ B →
    Pass G S a p t → Pass G S b q v → p.Disjoint q → False

lemma Barrier.conflict (h : Barrier G S u E v B) (d : TwoSources u E a b)
    (ht : z ∈ v :: B) (p' : Pass G S a p z) (q' : Pass G S b q v)
    (dis : p.Disjoint q) : False := by
  rcases List.mem_cons.mp ht with rfl|t
  · obtain ⟨i,hi,ei⟩ := p'.last
    obtain ⟨j,hj,ej⟩ := q'.last
    have ma := d.left
    have mb := d.symm.left
    have ne : a ≠ b := by
      intro e
      subst b
      unfold TwoSources at d
      exact h.first (by grind)
    have e := h.thin
      (by rcases List.mem_cons.mp hi with rfl|i; exact .inr ma; exact .inl (p'.sub _ i))
      (by rcases List.mem_cons.mp hj with rfl|j; exact .inr mb; exact .inl (q'.sub _ j)) ei ej
    subst j
    rcases List.mem_cons.mp hi with rfl|i <;> rcases List.mem_cons.mp hj with rfl|j
    · exact ne rfl
    · exact h.sources _ ma (q'.sub _ j)
    · exact h.sources _ mb (p'.sub _ i)
    · exact dis i j
  exact h.clash d t p' q' dis

/-- The two incoming arms end at i. The third arm goes from i to v. -/
structure Junction (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (u : Fin n) (E : List (Fin n)) (v i a b : Fin n)
    (p q r : List (Fin n)) : Prop where
  pair : TwoSources u E a b
  mem : i ∈ S
  one : Pass G S a p i
  two : Pass G S b q i
  last : Pass G S i r v
  simple : (i :: r).Nodup
  separate : p.Disjoint q
  front : p.Disjoint (i :: r)
  back : q.Disjoint (i :: r)

lemma Junction.symm (h : Junction G S u E v i a b p q r) :
    Junction G S u E v i b a q p r :=
  ⟨h.pair.symm,h.mem,h.two,h.one,h.last,h.simple,h.separate.symm,h.back,h.front⟩

end Step

section Move

variable {n : ℕ} {G : SimpleGraph (Fin n)}
  {u v w x z y e b a i j : Fin n} {l m r C A B P Q q p E : List (Fin n)}
  {S T K : Finset (Fin n)}
def Reroute (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (u : Fin n) (E : List (Fin n)) (i j : Fin n) (r : List (Fin n)) :=
  ∃ a b p q, TwoSources u E a b ∧ Pass G S a p j ∧ Pass G S b q i ∧
    p.Disjoint (q ++ i :: r) ∧ q.Disjoint (i :: r)

lemma Junction.redirect (h : Junction G S u E v i a b p q r) (hz : z ∈ p)
    (path : Pass G S z l j) (off : l.Disjoint (q ++ i :: r)) : Reroute G S u E i j r := by
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp hz
  have d : (s ++ z :: t).Disjoint (q ++ i :: r) :=
    List.disjoint_append_right.mpr ⟨h.separate,h.front⟩
  refine ⟨a,b,_,_,h.pair,h.one.cut.1.join h.one.cut.2.1 path,h.two,?_,h.back⟩
  simp only [List.disjoint_append_left,List.disjoint_cons_left] at d ⊢
  tauto

lemma Junction.reroute (h : Junction G S u E v i a b p q r)
    (hy : y ∈ u :: E) (path : Pass G S y l j) (off : l.Disjoint (i :: r)) :
    Reroute G S u E i j r := by
  obtain ⟨t,z,d,dt,sub,choice⟩ := path.rev.stop (p ++ q)
  have o : t.reverse.Disjoint (i :: r) :=
    fun _ ha => off (List.mem_reverse.mp (sub (List.mem_reverse.mp ha)))
  have dp : t.reverse.Disjoint p :=
    fun _ ha hb => dt (List.mem_reverse.mp ha) (List.mem_append_left _ hb)
  have dq : t.reverse.Disjoint q :=
    fun _ ha hb => dt (List.mem_reverse.mp ha) (List.mem_append_right _ hb)
  have lp := List.disjoint_append_right.mpr ⟨dp,o⟩
  have lq := List.disjoint_append_right.mpr ⟨dq,o⟩
  rcases choice with rfl|mem
  · have choose : TwoSources u E z a ∨ TwoSources u E z b := by
      have k := h.pair
      simp only [List.mem_cons,TwoSources] at k hy ⊢
      grind
    rcases choose with g|g
    · exact ⟨_,_,_,_,g,d.rev,h.one,lp,h.front⟩
    · exact ⟨_,_,_,_,g,d.rev,h.two,lq,h.back⟩
  rcases List.mem_append.mp mem with f|f
  · exact h.redirect f d.rev lq
  · exact h.symm.redirect f d.rev lp

def Seals (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (u : Fin n) (E : List (Fin n)) (v : Fin n) (B : List (Fin n)) (i : Fin n) :=
  ∀ ⦃a b l⦄, a ∈ u :: E → b ∈ v :: B → Pass G S a l b → i = a ∨ i ∈ l

lemma Junction.improve (h : Junction G S u E v i a b p q r) (k : Barrier G S u E v B)
    (e : ¬Seals G S u E v B i) :
    ∃ j d f s t m, m.length < r.length ∧ Junction G S u E v j d f s t m := by
  unfold Seals at e
  push Not at e
  obtain ⟨w,z,l,hw,hz,path,_,ni⟩ := e
  obtain ⟨t,j,d,dt,sub,c⟩ := path.stop r
  obtain ⟨a',b',s,q',pair,p₁,p₂,d₁,d₂⟩ := h.reroute hw d
    (List.disjoint_cons_right.mpr ⟨fun hi => ni (sub hi),dt⟩)
  rcases c with rfl|hj
  · exact False.elim (k.conflict pair hz p₁ (p₂.join h.mem h.last) d₁)
  obtain ⟨f,g,rfl⟩ := List.mem_iff_append.mp hj
  have nd := h.simple
  have hf := h.last.cut
  refine ⟨j,_,_,_,_,g,by simp;omega,pair,hf.2.1,p₁,p₂.join h.mem hf.1,hf.2.2,?_,?_,?_,?_⟩
  all_goals
    simp only [List.nodup_cons,List.mem_cons,List.mem_append,List.nodup_append',List.disjoint_append_right,
      List.disjoint_append_left,List.disjoint_cons_right,List.disjoint_cons_left] at nd d₁ d₂ ⊢
    grind

lemma Junction.seal (h : Junction G S u E v i a b p q r) (k : Barrier G S u E v B) :
    ∃ j d f s t m, Junction G S u E v j d f s t m ∧ Seals G S u E v B j := by
  induction r using WellFounded.induction (measure List.length).wf generalizing i a b p q with
  | h r ih =>
    by_cases e : Seals G S u E v B i
    · exact ⟨_,_,_,_,_,_,h,e⟩
    obtain ⟨j,d,f,s,t,m,lt,h'⟩ := h.improve k e
    exact ih m lt h'

lemma Barrier.obtainSeal (k : Barrier G S u E v B) (path : Pass G S u l v) (nd : l.Nodup) :
    Seals G S u E v B u ∨
      ∃ i a b p q r, Junction G S u E v i a b p q r ∧ Seals G S u E v B i := by
  by_cases e : Seals G S u E v B u
  · exact .inl e
  unfold Seals at e
  push Not at e
  obtain ⟨a,z,t,ha,hz,pa,ne,_⟩ := e
  have d : TwoSources u E a u := .inr ⟨rfl,(List.mem_cons.mp ha).resolve_left ne.symm⟩
  obtain ⟨m,i,pm,dm,_,c⟩ := pa.stop l
  rcases c with rfl|hi
  · exact False.elim (k.conflict d hz pm path dm)
  obtain ⟨f,g,rfl⟩ := List.mem_iff_append.mp hi
  obtain ⟨_,ni,di⟩ := List.nodup_append'.mp nd
  obtain ⟨mf,mg⟩ := List.disjoint_append_right.mp dm
  exact .inr (Junction.seal ⟨d,path.cut.2.1,pm,path.cut.1,path.cut.2.2,ni,mf,mg,di⟩ k)

end Move

section Gate

variable {n : ℕ} {G : SimpleGraph (Fin n)}
  {u v w x z y e b a i j : Fin n} {l m r C A B P Q q p E : List (Fin n)}
  {S T K : Finset (Fin n)}

def Cubic (G : SimpleGraph (Fin n)) := ∀ z : Fin n, (G.neighborSet z).ncard = 3

lemma Cubic.trio (h : Cubic G) (a : G.Adj x u) (b : G.Adj x v) (d : G.Adj x w)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (e : G.Adj x z) :
    z = u ∨ z = v ∨ z = w := by
  have sub : ({u,v,w} : Set (Fin n)) ⊆ G.neighborSet x := by
    rintro t (rfl|rfl|rfl) <;> assumption
  have eq : ({u,v,w} : Set (Fin n)) = G.neighborSet x := by
    apply Set.eq_of_subset_of_ncard_le sub
    rw [h x]
    simp [Set.ncard_insert_of_notMem,uv,uw,vw]
  exact show z ∈ ({u,v,w} : Set (Fin n)) from eq.symm ▸ (show z ∈ G.neighborSet x from e)

lemma Cubic.unique (h : Cubic G) {P : Fin n → Prop} (a : G.Adj x u) (b : G.Adj x v)
    (uv : u ≠ v) (nu : ¬P u) (nv : ¬P v)
    (pw : P w) (pz : P z) (d : G.Adj x w) (e : G.Adj x z) : w = z := by
  have k := h.trio a b d uv (by grind) (by grind) e
  grind

def High (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (u : Fin n) (E : List (Fin n))
    (v : Fin n) (B : List (Fin n)) (i z : Fin n) :=
  z ∈ v :: B ∨ (z ∈ S ∧ z ≠ i ∧
    ∀ ⦃a l⦄, a ∈ u :: E → Pass G S a l z → i = a ∨ i ∈ l)

lemma Barrier.low (_k : Barrier G S u E v B) (s : Seals G S u E v B i)
    (h : High G S u E v B i z) (e : G.Adj z w) (hw : w ∈ u :: E) : w = i := by
  have path : Pass G S w [] z := ⟨arc_nil.mpr e.symm,by simp⟩
  have a : i = w ∨ i ∈ ([] : List (Fin n)) := by
    rcases h with hz|⟨_,_,p⟩
    · exact s hw hz path
    · exact p hw path
  exact (a.resolve_right (by simp)).symm

lemma High.step (h : High G S u E v B i z) (s : Seals G S u E v B i)
    (e : G.Adj z w) (hw : w ∈ S) (ne : w ≠ i) :
    High G S u E v B i w := by
  refine .inr ⟨hw,ne,?_⟩
  intro a l ha p
  have path := p.join hw (show Pass G S w [] z from ⟨arc_nil.mpr e.symm,by simp⟩)
  have claim : i = a ∨ i ∈ l ++ [w] := by
    rcases h with hz|⟨_,_,q⟩
    · exact s ha hz path
    · exact q ha path
  simpa [ne.symm] using claim

lemma High.left (h : High G S u E v B i z) (s : Seals G S u E v B i)
    (e : Pass G S w l z) (sub : ∀ a ∈ l, a ≠ i) (hw : w ∈ S) (ne : w ≠ i) :
    High G S u E v B i w := by
  induction l generalizing w with
  | nil => exact h.step s (arc_nil.mp e.path).symm hw ne
  | cons a l ih =>
    obtain ⟨b,d⟩ := arc_cons.mp e.path
    have hi := ih (w:=a) ⟨d,fun z hz => e.sub z (by simp [hz])⟩
      (fun z hz => sub z (by simp [hz])) (e.sub a (by simp)) (sub a (by simp))
    exact hi.step s b.symm hw ne

structure Gate (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (u : Fin n) (E : List (Fin n)) (v : Fin n) (B : List (Fin n)) (i : Fin n) : Prop where
  seals : Seals G S u E v B i
  pos : i = u ∨ i ∈ S
  unique : i ≠ u → ∀ ⦃a b⦄, High G S u E v B i a → High G S u E v B i b →
    G.Adj i a → G.Adj i b → a = b

lemma Barrier.armLow (k : Barrier G S u E v B) (hi : i ∈ S) (ha : a ∈ u :: E)
    (h : Pass G S a p i) (ni : i ∉ p) (hz : z ∈ a :: p) :
    ¬High G S u E v B i z := by
  intro high
  rcases List.mem_cons.mp hz with rfl|hz
  · rcases high with t|t
    · exact k.apart ha t
    exact k.sources _ ha t.1
  obtain ⟨l,m,rfl⟩ := List.mem_iff_append.mp hz
  rcases high with t|⟨_,_,t⟩
  · exact k.sinks _ t h.cut.2.1
  rcases t ha h.cut.1 with rfl|n
  · exact k.sources _ ha hi
  exact ni (List.mem_append_left _ n)

lemma Barrier.gate (k : Barrier G S u E v B) (h : Cubic G)
    (path : Pass G S u l v) (nd : l.Nodup) : ∃ i, Gate G S u E v B i := by
  rcases k.obtainSeal path nd with s|⟨i,a,b,p,q,r,j,s⟩
  · exact ⟨u,s,.inl rfl,fun ne => (ne rfl).elim⟩
  refine ⟨i,s,.inr j.mem,?_⟩
  intro _
  obtain ⟨d,hd,ed⟩ := j.one.last
  obtain ⟨f,hf,ef⟩ := j.two.last
  have ma := j.pair.left
  have mb := j.pair.symm.left
  have nd := k.armLow j.mem ma j.one (List.disjoint_cons_right.mp j.front).1 hd
  have nf := k.armLow j.mem mb j.two (List.disjoint_cons_right.mp j.back).1 hf
  have df : d ≠ f := by
    intro eq
    subst f
    rcases List.mem_cons.mp hd with rfl|dd <;> rcases List.mem_cons.mp hf with rfl|ff
    · have pair := j.pair
      unfold TwoSources at pair
      exact k.first (by grind)
    · exact k.sources _ ma (j.two.sub _ ff)
    · exact k.sources _ mb (j.one.sub _ dd)
    · exact j.separate dd ff
  intro w z
  exact h.unique ed ef df nd nf

end Gate

section Frame

variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → ℤ}
  {u v w x z y e b a i j : Fin n} {l m r C A B D E q p : List (Fin n)}
  {S T K : Finset (Fin n)}

/-- The cubic case starts as in Gorsky and Kuske, Theorem 1.3.
The four intervals are oriented from a neighbor of x to a neighbor of y. -/
structure Frame (G : SimpleGraph (Fin n)) (x y u v w z : Fin n)
    (A B D E : List (Fin n)) : Prop where
  deg : Cubic G
  xy : G.Adj x y
  xu : G.Adj x u
  xw : G.Adj x w
  yv : G.Adj y v
  yz : G.Adj y z
  ua : Arc G u A v
  wb : Arc G w B v
  wd : Arc G w D z
  ue : Arc G u E z
  nd : (x :: y :: u :: v :: w :: z :: (A ++ B ++ D ++ E)).Nodup

lemma Frame.swap (h : Frame G x y u v w z A B D E) :
    Frame G x y w v u z B A E D := by
  refine ⟨h.deg,h.xy,h.xw,h.xu,h.yv,h.yz,h.wb,h.ua,h.ue,h.wd,?_⟩
  apply List.nodup_iff_count_le_one.mpr
  intro t
  have hi := List.nodup_iff_count_le_one.mp h.nd t
  simp only [List.count_cons,List.count_append] at hi ⊢
  omega

lemma Frame.turn (h : Frame G x y u v w z A B D E) :
    Frame G y x v w z u B.reverse D.reverse E.reverse A.reverse := by
  refine ⟨h.deg,h.xy.symm,h.yv,h.yz,h.xw,h.xu,h.wb.rev,h.wd.rev,h.ue.rev,h.ua.rev,?_⟩
  apply List.nodup_iff_count_le_one.mpr
  intro t
  have hi := List.nodup_iff_count_le_one.mp h.nd t
  simp only [List.count_cons,List.count_append,List.count_reverse] at hi ⊢
  omega

lemma Frame.far (h : Frame G x y u v w z A B D E) :
    Frame G x y u z w v E D B A := by
  simpa using h.turn.turn.swap

lemma Frame.cut (h : Frame G x y u v w z A B D E) :
    ((x :: y :: u :: v :: w :: z :: (B ++ D ++ E)) ++ A).Nodup := by
  apply List.nodup_iff_count_le_one.mpr
  intro t
  have hi := List.nodup_iff_count_le_one.mp h.nd t
  simp only [List.count_cons,List.count_append] at hi ⊢
  omega

lemma Frame.core (h : Frame G x y u v w z A B D E) :
    (x :: y :: u :: v :: w :: z :: (B ++ D ++ E)).Nodup :=
  (List.nodup_append.mp h.cut).1

def field (x y u v w z : Fin n) (B D E : List (Fin n)) :=
  out (x :: y :: u :: v :: w :: z :: (B ++ D ++ E))

lemma Frame.pass (h : Frame G x y u v w z A B D E) :
    Pass G (field x y u v w z B D E) u A v :=
  ⟨h.ua,fun _ i => mem_out.mpr (fun j => h.cut.disjoint j i)⟩

lemma Frame.threeX (h : Frame G x y u v w z A B D E) (t : G.Adj x a) :
    a = y ∨ a = u ∨ a = w := by
  have nd := h.core
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd
  exact h.deg.trio h.xy h.xu h.xw (by grind) (by grind) (by grind) t

lemma Frame.threeV (h : Frame G x y u v w z A B D E) (t : G.Adj v a) :
    a = y ∨ a ∈ u :: A ∨ a ∈ w :: B := by
  obtain ⟨f,hf,ef⟩ := h.pass.last
  obtain ⟨g,hg,eg⟩ := h.swap.pass.last
  have nd := h.nd
  simp only [List.nodup_cons,List.mem_cons,List.mem_append,List.nodup_append',
    List.disjoint_append_left,not_or] at nd hf hg
  have d := h.deg.trio h.yv.symm ef eg (by grind) (by grind) (by unfold List.Disjoint at *;grind) t
  simp only [List.mem_cons];grind

lemma Frame.src (h : Frame G x y u v w z A B D E) :
    (u :: E).Disjoint (v :: B) := by
  have nd := h.core
  simp only [List.nodup_cons,List.mem_cons,List.mem_append,List.nodup_append',
    List.disjoint_append_left,not_or] at nd
  simp only [List.disjoint_cons_left,List.disjoint_cons_right,List.mem_cons,not_or]
  have : B.Disjoint E := by grind
  exact ⟨by grind,by grind,this.symm⟩

lemma Frame.thin (h : Frame G x y u v w z A B D E)
    (pa : a ∈ field x y u v w z B D E ∨ a ∈ u :: E)
    (pb : b ∈ field x y u v w z B D E ∨ b ∈ u :: E)
    (ea : G.Adj v a) (eb : G.Adj v b) : a = b := by
  obtain ⟨g,hg,eg⟩ := h.swap.pass.last
  let P (t) := t ∈ field x y u v w z B D E ∨ t ∈ u :: E
  have nd := h.core
  simp only [List.nodup_cons,List.mem_cons,List.mem_append,List.nodup_append',
    List.disjoint_append_left,not_or] at nd hg
  have be : B.Disjoint E := by grind
  apply h.deg.unique (P:=P) h.yv.symm eg (by grind) _ _ pa pb ea eb
  · simp only [P,field,mem_out,List.mem_cons,List.mem_append]
    grind
  · simp only [P,field,mem_out,List.mem_cons,List.mem_append]
    unfold List.Disjoint at be
    grind

end Frame

section Clash

variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → ℤ}
  {u v w x z y e b a i j : Fin n} {l m r C A B D E q p : List (Fin n)}
  {S T K : Finset (Fin n)}

lemma Frame.forbidX (h : Frame G x y u v w z A B D E)
    (L : Law G c) (nd : (x :: C).Nodup) (ch : RoundTrip G C) (sz : 3 ≤ C.length)
    (hy : y ∈ C) (hu : u ∈ C) (hw : w ∈ C) : False := by
  obtain ⟨f,n⟩ := List.nodup_cons.mp nd
  obtain ⟨a,ea,na⟩ := L.notCovered (l:=C) ⟨n,ch,sz⟩ f
  rcases h.threeX ea with rfl|rfl|rfl <;> contradiction

lemma Frame.clash (h : Frame G x y u v w z A B D E) (L : Law G c)
    (d : TwoSources u E a b) (hi : i ∈ B)
    (pa : Pass G (field x y u v w z B D E) a p i)
    (pb : Pass G (field x y u v w z B D E) b q v)
    (off : p.Disjoint q) : False := by
  obtain ⟨s,ps,ns,hs⟩ := pa.trim
  obtain ⟨t,pt,nt,ht⟩ := pb.trim
  have packed : (s ++ t ++ x :: y :: u :: v :: w :: z :: (B ++ D ++ E)).Nodup := by
    apply List.Nodup.append (ns.append nt (fun _ j k => off (hs j) (ht k))) h.core
    exact List.disjoint_append_left.mpr ⟨fun _ j => mem_out.mp (ps.sub _ j),
      fun _ j => mem_out.mp (pt.sub _ j)⟩
  obtain ⟨f,g,rfl⟩ := List.mem_iff_append.mp hi
  have suffix : Arc G i (f.reverse ++ w :: (D ++ [z])) y :=
    arc_cut.mpr ⟨(arc_cut.mp h.wb).1.rev,arc_cut.mpr ⟨h.wd,arc_nil.mpr h.yz.symm⟩⟩
  have last := arc_cut.mpr ⟨ps.path,suffix⟩
  rcases d with ⟨rfl,hb⟩|⟨rfl,ha⟩
  · obtain ⟨l,m,rfl⟩ := List.mem_iff_append.mp hb
    have ch := arc_cons.mpr ⟨h.yv,arc_cut.mpr ⟨pt.path.rev,arc_cut.mpr
      ⟨(arc_cut.mp h.ue).1.rev,last⟩⟩⟩
    refine h.forbidX L (C:=y :: v :: (t.reverse ++ b :: (l.reverse ++ a ::
      (s ++ i :: (f.reverse ++ w :: (D ++ [z])))))) ?_ ch ?_ ?_ ?_ ?_
    · apply List.nodup_iff_count_le_one.mpr
      intro k
      have hk := List.nodup_iff_count_le_one.mp packed k
      simp only [List.count_cons,List.count_append,List.count_reverse,List.count_nil] at hk ⊢
      omega
    all_goals simp <;> omega
  · obtain ⟨l,m,rfl⟩ := List.mem_iff_append.mp ha
    have ch := arc_cons.mpr ⟨h.yv,arc_cut.mpr ⟨pt.path.rev,arc_cut.mpr
      ⟨(arc_cut.mp h.ue).1,last⟩⟩⟩
    refine h.forbidX L (C:=y :: v :: (t.reverse ++ b :: (l ++ a ::
      (s ++ i :: (f.reverse ++ w :: (D ++ [z])))))) ?_ ch ?_ ?_ ?_ ?_
    · apply List.nodup_iff_count_le_one.mpr
      intro k
      have hk := List.nodup_iff_count_le_one.mp packed k
      simp only [List.count_cons,List.count_append,List.count_reverse,List.count_nil] at hk ⊢
      omega
    all_goals simp <;> omega

lemma Frame.barrier (h : Frame G x y u v w z A B D E) (L : Law G c) :
    Barrier G (field x y u v w z B D E) u E v B := by
  refine ⟨?_,?_,h.src,?_,fun _ _ pa pb ea eb => h.thin pa pb ea eb,
    fun _ _ _ _ _ d t pa pb off => h.clash L d t pa pb off⟩
  · intro t ht; simp [field] at ht ⊢;tauto
  · intro t ht; simp [field] at ht ⊢;tauto
  · have nd := h.core
    simp only [List.nodup_cons,List.mem_append,List.mem_cons] at nd
    grind

lemma Frame.gate (h : Frame G x y u v w z A B D E) (L : Law G c) :
    ∃ i, Gate G (field x y u v w z B D E) u E v B i :=
  (h.barrier L).gate h.deg h.pass (List.nodup_append.mp h.cut).2.1

end Clash

section Guards

variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → ℤ}
  {u v w x z y e b a i j : Fin n} {l m r C A B D E q p : List (Fin n)}
  {S T K : Finset (Fin n)}

lemma Law.guards (L : Law G c) (h : Tour G C) (sub : T ⊆ out C)
    (adj : G.Adj a b) (ha : a ∈ T) (hb : b ∈ T)
    (small : S.card ≤ 3) (closed : ∀ t ∈ T, ∀ u, G.Adj t u → u ∈ T ∨ u ∈ S) :
    False := by
  have bound (i) (hi : i ∈ T) :
      (shore c (c i) T).card + 2 ≤ (shore c (-c i) (T ∪ S)).card := by
    apply (L.hall i hi (L.room h sub i)).trans
    apply Finset.card_le_card
    intro t ht
    obtain ⟨d,hd,e⟩ := mem_neighbors.mp ht
    obtain ⟨hd,hc⟩ := mem_shore.mp hd
    exact mem_shore.mpr ⟨Finset.mem_union.mpr (closed d hd t e),by have := L.flip e; omega⟩
  have b1 := bound a ha
  have b2 := bound b hb
  have f := L.flip adj
  rw [show c b = -c a by omega, neg_neg] at b2
  have := L.partition a T
  have := L.partition a (T ∪ S)
  have := Finset.card_union_le T S
  omega

lemma Frame.outside (h : Frame G x y u v w z A B D E) :
    Tour G (x :: u :: (E ++ z :: [y])) := by
  refine ⟨?_,arc_cons.mpr ⟨h.xu,arc_cut.mpr ⟨h.ue,arc_cons.mpr
    ⟨h.yz.symm,arc_nil.mpr h.xy.symm⟩⟩⟩,by simp⟩
  apply List.nodup_iff_count_le_one.mpr
  intro t
  have hi := List.nodup_iff_count_le_one.mp h.nd t
  simp only [List.count_cons,List.count_append,List.count_nil] at hi ⊢
  omega

def Upper (G : SimpleGraph (Fin n)) (x y u v w z : Fin n)
    (B D E : List (Fin n)) (i a : Fin n) :=
  High G (field x y u v w z B D E) u E v B i a

lemma Upper.out (t : Upper G x y u v w z B D E i a) (h : Frame G x y u v w z A B D E) :
    a ∉ x :: u :: (E ++ z :: [y]) := by
  have nd := h.core
  simp only [List.nodup_cons,List.mem_cons,List.mem_append,List.nodup_append',
    List.disjoint_append_left,not_or] at nd
  have be : B.Disjoint E := by grind
  simp only [Upper,High,field,mem_out,List.mem_cons,List.mem_append,List.not_mem_nil] at t ⊢
  unfold List.Disjoint at be
  grind

lemma Upper.expand (t : Upper G x y u v w z B D E i a)
    (h : Frame G x y u v w z A B D E) (L : Law G c)
    (g : Gate G (field x y u v w z B D E) u E v B i)
    (edge : G.Adj a b) (ne : b ≠ i) :
    Upper G x y u v w z B D E i b ∨ b = x ∨ b = y ∨ b = z ∨ b = w ∨ b ∈ D := by
  by_cases m : b ∈ field x y u v w z B D E
  · exact .inl (High.step t g.seals edge m ne)
  by_cases k : b ∈ v :: B
  · exact .inl (.inl k)
  have n : b ∉ u :: E := fun hb => ne ((h.barrier L).low g.seals t edge hb)
  simp only [field,mem_out,List.mem_cons,List.mem_append] at m k n
  tauto

lemma Frame.joint (h : Frame G x y u v w z A B D E) (L : Law G c)
    (g : Gate G (field x y u v w z B D E) u E v B i)
    (g' : Gate G (field x y w v u z A E D) w D v A j)
    (adj : G.Adj v a) (pa : Upper G x y u v w z B D E i a)
    (qa : Upper G x y w v u z A E D j a) : False := by
  classical
  let T := Finset.univ.filter fun t =>
    Upper G x y u v w z B D E i t ∧ Upper G x y w v u z A E D j t
  have mem (t) : t ∈ T ↔ Upper G x y u v w z B D E i t ∧ Upper G x y w v u z A E D j t :=
    by simp [T]
  have sub : T ⊆ out (x :: u :: (E ++ z :: [y])) :=
    fun b hb => mem_out.mpr (((mem b).mp hb).1.out h)
  apply L.guards h.outside sub adj
    ((mem v).mpr ⟨.inl (by simp),.inl (by simp)⟩) ((mem a).mpr ⟨pa,qa⟩) (S:={i,j,y})
  · exact (Finset.card_insert_le _ _).trans (by
      have := Finset.card_insert_le j ({y} : Finset _);simp only [Finset.card_singleton] at this;omega)
  intro t ht r edge
  by_cases exc : r ∈ ({i,j,y} : Finset (Fin n))
  · exact .inr exc
  have ⟨p,q⟩ := (mem t).mp ht
  have p' := p.out h
  have q' := q.out h.swap
  have nx : r ≠ x := by
    intro eq;subst r
    have := h.threeX edge.symm
    simp at p' q'
    tauto
  have nz : r ≠ z := by
    intro eq;subst r
    have := h.far.threeV edge.symm
    simp at p' q' this
    tauto
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at exc
  have a₁ := p.expand h L g edge exc.1
  have a₂ := q.expand h.swap L g' edge exc.2.1
  have nu : r ∉ u :: E := fun e => exc.1 ((h.barrier L).low g.seals p edge e)
  have nw : r ∉ w :: D := fun e => exc.2.1 ((h.swap.barrier L).low g'.seals q edge e)
  simp only [List.mem_cons] at nu nw
  exact .inl ((mem r).mpr (by tauto))

end Guards

section Block

variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → ℤ}
  {u v w x z y e b a i j : Fin n} {l m r C A B D E q p : List (Fin n)}
  {S T K : Finset (Fin n)}

def external (x y u v w z : Fin n) (A B D E : List (Fin n)) :=
  out (x :: y :: u :: v :: w :: z :: (A ++ B ++ D ++ E))

lemma Frame.atEnd (h : Frame G x y u v w z (l ++ [i]) B D E)
    (L : Law G c) (g : Gate G (field x y u v w z B D E) u E v B j) : i = j := by
  by_contra ne
  obtain ⟨k,g'⟩ := h.swap.gate L
  have e := (arc_nil.mp h.pass.cut.2.2.path).symm
  exact h.joint L g g' e (High.step (.inl (by simp)) g.seals e h.pass.cut.2.1 ne)
    (.inl (by simp))

lemma Frame.endsOnly (h : Frame G x y u v w z (l ++ [i]) B D E)
    (L : Law G c) (ha : a ∈ l ++ [i])
    (high : Upper G x y u v w z B D E i a) : False := by
  obtain ⟨j,g⟩ := h.gate L
  have ij := h.atEnd L g
  subst j
  obtain ⟨_,na⟩ := List.nodup_append.mp h.cut
  have il : i ∉ l := fun m => na.1.disjoint m (by simp)
  have nu : u ∉ field x y u v w z B D E := by simp [field]
  have iu : i ≠ u := by intro he; exact nu (he ▸ h.pass.cut.2.1)
  rcases high with t|⟨_,ne,d⟩
  · exact (h.barrier L).sinks _ t (h.pass.sub a ha)
  have al : a ∈ l := (List.mem_append.mp ha).resolve_right (by simp [ne])
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp al
  rcases d (by simp : u ∈ u :: E) h.pass.cut.1.cut.1 with n|n
  · exact iu n
  exact il (List.mem_append_left _ n)

lemma Frame.noSide (h : Frame G x y u v w z A B D E) (L : Law G c)
    (ha : a ∈ A) (hb : b ∈ B) (path : Pass G (external x y u v w z A B D E) a p b) :
    False := by
  have ne : A.reverse ≠ [] := by simp; intro he; simp [he] at ha
  obtain ⟨i,l,he⟩ := List.exists_cons_of_ne_nil ne
  have eq : A = l.reverse ++ [i] := by simpa using congrArg List.reverse he
  subst A
  obtain ⟨j,g⟩ := h.gate L
  have ij := h.atEnd L g
  subst j
  have inside (t) (ht : t ∈ p) : t ∈ field x y u v w z B D E ∧ t ≠ i := by
    have e := path.sub _ ht
    simp only [external,field,mem_out,List.mem_cons,List.mem_append] at e ⊢
    tauto
  have pass : Pass G (field x y u v w z B D E) a p b :=
    ⟨path.path,fun t ht => (inside t ht).1⟩
  have high : Upper G x y u v w z B D E i b := .inl (by simp [hb])
  by_cases ai : a ≠ i
  · exact h.endsOnly L ha (High.left high g.seals pass (fun t ht => (inside t ht).2)
      (h.pass.sub a ha) ai)
  push Not at ai
  subst a
  have iu : i ≠ u := by
    intro he
    have := h.pass.cut.2.1
    simp [field,he] at this
  have iv := arc_nil.mp h.pass.cut.2.2.path
  have lone (t) (ht : Upper G x y u v w z B D E i t) (it : G.Adj i t) :
      t = v := g.unique iu ht (.inl (by simp)) it iv
  cases p with
  | nil =>
    have bv := lone b high (arc_nil.mp pass.path)
    have nd := h.core
    simp only [List.nodup_cons,List.mem_append,List.mem_cons] at nd
    grind
  | cons z' p =>
    obtain ⟨it,d⟩ := arc_cons.mp pass.path
    have ps : Pass G (field x y u v w z B D E) z' p b :=
      ⟨d,fun t ht => pass.sub _ (by simp [ht])⟩
    have m := inside z' (by simp)
    have ht := High.left high g.seals ps (fun t ht => (inside _ (by simp [ht])).2) m.1 m.2
    have zv := lone _ ht it
    exact (h.barrier L).sinks z' (by simp [zv]) m.1

lemma Frame.noOpp (h : Frame G x y u v w z A B D E) (L : Law G c)
    (ha : a ∈ A) (hb : b ∈ D) (path : Pass G (external x y u v w z A B D E) a p b) :
    False := by
  have sub (t) (ht : t ∈ p) := path.sub t ht
  simp only [external,mem_out,List.mem_cons,List.mem_append] at sub
  refine h.turn.clash L (a:=a) (b:=v) (i:=b) (p:=p) (.inr ⟨rfl,by simp [ha]⟩)
    (by simp [hb]) ⟨path.path,?_⟩ h.turn.pass ?_
  · intro t ht
    simp only [field,mem_out,List.mem_cons,List.mem_append,List.mem_reverse]
    have := sub _ ht
    tauto
  · intro t ht tk
    have := sub _ ht
    rw [List.mem_reverse] at tk
    tauto

lemma Frame.noOther (h : Frame G x y u v w z A B D E) (L : Law G c)
    (ha : a ∈ A) (hb : b ∈ E) (path : Pass G (external x y u v w z A B D E) a p b) :
    False := by
  have k := h.turn.turn.turn
  simp only [List.reverse_reverse] at k
  refine k.noSide L (a:=b) (b:=a) (by simp [hb]) (by simp [ha]) ⟨path.path.rev,?_⟩
  intro t ht
  have f := path.sub t (List.mem_reverse.mp ht)
  simp only [external,mem_out,List.mem_cons,List.mem_append,List.mem_reverse] at f ⊢
  tauto

end Block

section Empty

variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → ℤ}
  {u v w x z y e b a i j : Fin n} {l m r C A B D E q p : List (Fin n)}
  {S T K : Finset (Fin n)}

lemma Frame.empty (h : Frame G x y u v w z A B D E) (L : Law G c) : A = [] := by
  classical
  by_contra ne
  obtain ⟨a,b,ha,hb,ab⟩ : ∃ a b, a ∈ A ∧ b ∈ A ∧ G.Adj a b := by
    cases A with
    | nil => contradiction
    | cons a A =>
      have ⟨ua,d⟩ := arc_cons.mp h.ua
      cases A with
      | nil =>
        have := L.sign x
        have := L.flip h.xy
        have := L.flip h.xu
        have := L.flip h.yv
        have := L.flip ua
        have := L.flip (arc_nil.mp d)
        omega
      | cons b T => exact ⟨a,b,by simp,by simp,(arc_cons.mp d).1⟩
  let S := external x y u v w z A B D E
  let T := Finset.univ.filter fun t => t ∈ A ∨
    (t ∈ S ∧ ∃ d ∈ A, ∃ p, Pass G S d p t)
  have mem (t) : t ∈ T ↔ t ∈ A ∨ (t ∈ S ∧ ∃ d ∈ A, ∃ p, Pass G S d p t) := by simp [T]
  have clean (t) (ht : t ∈ T) : t ∉ x :: y :: u :: v :: w :: z :: (B ++ D ++ E) := by
    rcases (mem t).mp ht with i|⟨i,_⟩
    · exact mem_out.mp (h.pass.sub _ i)
    simp only [S,external,mem_out,List.mem_cons,List.mem_append] at i ⊢
    tauto
  have sub : T ⊆ out (x :: u :: (E ++ z :: [y])) := by
    intro t ht
    have := clean t ht
    simp only [mem_out,List.mem_cons,List.mem_append,List.not_mem_nil] at this ⊢
    tauto
  apply L.guards h.outside sub ab ((mem a).mpr (.inl ha)) ((mem b).mpr (.inl hb))
    (S:={u,v}) (by have := Finset.card_insert_le u ({v} : Finset _);simp at this;omega)
  intro t ht r e
  obtain ⟨d,hd,p,path⟩ : ∃ d ∈ A, ∃ p, Pass G S d p r := by
    rcases (mem t).mp ht with i|⟨i,d,hd,p,f⟩
    · exact ⟨t,i,[],arc_nil.mpr e,by simp⟩
    · exact ⟨d,hd,_,f.join i (m:=[]) ⟨arc_nil.mpr e,by simp⟩⟩
  by_cases hr : r ∈ S
  · exact .inl ((mem r).mpr (.inr ⟨hr,d,hd,p,path⟩))
  have c' := clean t ht
  simp only [List.mem_cons,List.mem_append] at c'
  simp only [S,external,mem_out,List.mem_cons,List.mem_append,not_not] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|((i|i)|i)|i
  · have := h.threeX e.symm
    tauto
  · have := h.turn.threeX e.symm
    tauto
  · exact .inr (by simp)
  · exact .inr (by simp)
  · have := h.turn.threeV e.symm
    simp only [List.mem_cons,List.mem_reverse] at this
    tauto
  · have := h.far.threeV e.symm
    simp only [List.mem_cons] at this
    tauto
  · exact .inl ((mem _).mpr (.inl i))
  · exact (h.noSide L hd i path).elim
  · exact (h.noOpp L hd i path).elim
  · exact (h.noOther L hd i path).elim

lemma Frame.full (h : Frame G x y u v w z A B D E) (L : Law G c)
    (xa : G.Adj x a) (yb : G.Adj y b) : G.Adj a b := by
  have uv := h.ua
  have wv := h.wb
  have wz := h.wd
  have uz := h.ue
  rw [h.empty L,arc_nil] at uv
  rw [h.swap.empty L,arc_nil] at wv
  rw [h.far.empty L,arc_nil] at uz
  rw [h.far.swap.empty L,arc_nil] at wz
  rcases h.threeX xa with rfl|rfl|rfl
  · exact yb
  all_goals rcases h.turn.threeX yb with rfl|rfl|rfl
  all_goals first | exact xa.symm | assumption

end Empty

section Reach

variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → ℤ}
  {u v w x z y e b a i j : Fin n} {l m r C A B D E q p : List (Fin n)}
  {S T K : Finset (Fin n)}

lemma Law.regular (L : Law G c) (hn : 6 ≤ n) (x y : Fin n) :
    (G.neighborSet x).ncard = (G.neighborSet y).ncard := by
  obtain ⟨p⟩ := L.brace.2.2.1.preconnected x y
  induction p with
  | nil => rfl
  | cons e _ ih => exact (L.degEq hn e).trans ih

lemma Law.cubic (L : Law G c) (hn : 6 ≤ n) (k : Cubic G) (h : IsoEdge G C x y)
    (xa : G.Adj x a) (yb : G.Adj y b) : G.Adj a b := by
  obtain ⟨u,xu,uy,_⟩ := L.twoAway hn x y y
  obtain ⟨w,xw,wy,wu⟩ := L.twoAway hn x y u
  obtain ⟨p,q,r⟩ := h.place (h.onX xu uy) (h.onX xw wy) wu.symm
  obtain ⟨v,hv,yv⟩ := L.between r xu xw
  obtain ⟨z,hz,yz⟩ := L.between r.roll xw xu
  obtain ⟨A,B,rfl⟩ := List.mem_iff_append.mp hv
  obtain ⟨D,E,rfl⟩ := List.mem_iff_append.mp hz
  obtain ⟨pu,pw⟩ := r.tour.parts
  have f : Frame G x y u v w z A B.reverse D E.reverse := by
    refine ⟨k,h.edge,xu,xw,yv,yz,(arc_cut.mp pu).1,(arc_cut.mp pu).2.rev,
      (arc_cut.mp pw).1,(arc_cut.mp pw).2.rev,?_⟩
    have nd := List.nodup_cons.mpr ⟨r.other,r.tour.simple⟩
    have t := List.nodup_cons.mpr
      ⟨show x ∉ y :: (u :: ((A ++ v :: B) ++ w :: (D ++ z :: E))) by
        rw [List.mem_cons];exact not_or.mpr ⟨h.edge.ne,r.free⟩,nd⟩
    apply List.nodup_iff_count_le_one.mpr
    intro i
    have hi := List.nodup_iff_count_le_one.mp t i
    simp only [List.count_cons,List.count_append,List.count_reverse] at hi ⊢
    omega
  exact f.full L xa yb

lemma Law.square (L : Law G c) (xy : G.Adj x y)
    (xa : G.Adj x a) (yb : G.Adj y b) : G.Adj a b := by
  by_cases hn : 6 ≤ n
  · obtain ⟨C,h⟩ := L.every hn xy
    by_cases d : 4 ≤ (G.neighborSet x).ncard
    · exact L.large h d xa yb
    have := L.minThree hn x
    exact L.cubic hn (fun z => by rw [L.regular hn z x]; omega) h xa yb
  by_cases bx : b = x
  · exact bx.symm ▸ xa.symm
  have ab : a ≠ b := fun t => L.noBoth xy xa (t.symm ▸ yb)
  obtain ⟨p⟩ := (L.brace.2.2.2.1 x).preconnected ⟨a,xa.ne.symm⟩ ⟨b,bx⟩
  obtain ⟨t,at',tx⟩ : ∃ t, G.Adj a t ∧ t ≠ x := by
    obtain ⟨d,_,_,_⟩ := p.exists_boundary_dart {⟨a,xa.ne.symm⟩}
      (by simp) (by simp [ab.symm])
    have he : d.fst.val = a := by grind
    exact ⟨d.snd.val,he ▸ (show G.Adj d.fst.val d.snd.val from d.adj),d.snd.property⟩
  by_cases tb : t = b
  · exact tb ▸ at'
  have sub : ({x,b,t} : Finset (Fin n)) ⊆ shore c (c x) Finset.univ := by
    have := L.flip xy
    have := L.flip xa
    have := L.flip yb
    have := L.flip at'
    simp [Finset.insert_subset_iff]
    omega
  have hi := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem (by simp [tx.symm,Ne.symm bx]),
      Finset.card_insert_of_notMem (by simp [Ne.symm tb]),Finset.card_singleton] at hi
  have := L.equal x
  omega

/-- 每走两步，起点和终点就有相同的邻域。 -/
lemma Law.adj_or_twins (L : Law G c) (x y : Fin n) :
    G.Adj x y ∨ G.neighborSet x = G.neighborSet y := by
  obtain ⟨p⟩ := L.brace.2.2.1.preconnected x y
  induction p with
  | nil => exact Or.inr rfl
  | @cons u v w uv _ ih =>
    rcases ih with vw | eq
    · right
      ext z
      simp only [mem_neighborSet]
      exact ⟨fun uz => (L.square uv uz vw).symm, fun wz => L.square vw uv.symm wz⟩
    · left
      have hu : u ∈ G.neighborSet v := uv.symm
      rw [eq] at hu
      exact ((G.mem_neighborSet w u).mp hu).symm

end Reach

section Classification

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- 完美匹配的配偶映射将一个独立集与其独立的补集一一对应。 -/
lemma pairedSides (h : HasPerfectMatching G) (S : Set (Fin n))
    (crosses : ∀ a b, G.Adj a b → (a ∉ S ↔ b ∈ S)) :
    Nonempty (↥(Sᶜ : Set (Fin n)) ≃ ↥S) := by
  obtain ⟨M, hM⟩ := h
  choose f hf using fun a => (Subgraph.isPerfectMatching_iff.mp hM a).exists
  have inv : Function.Involutive f := fun a =>
    hM.1.eq_of_adj_left (hf (f a)) (hf a).symm
  exact ⟨(inv.toPerm f).subtypeEquiv (p := fun a => a ∈ Sᶜ) (q := fun b => b ∈ S)
    (fun a => crosses a (f a) (M.adj_sub (hf a)))⟩

/-- 选定任意顶点，其邻域与补集就是所求的两个部。 -/
lemma classifyAt (b : IsBrace G) (k : IsCycleConformal G) (x : Fin n) :
    IsCompleteBipartite G (G.neighborSet x).ncard (G.neighborSet x).ncard := by
  classical
  obtain ⟨c, L⟩ := law_exists b k
  let S := G.neighborSet x
  have outside (a : Fin n) (ha : a ∉ S) (z : Fin n) : G.Adj a z ↔ z ∈ S := by
    change z ∈ G.neighborSet a ↔ z ∈ G.neighborSet x
    rw [(L.adj_or_twins x a).resolve_left ha]
  obtain ⟨pair⟩ := pairedSides k.1 S (fun a z e =>
    ⟨fun ha => (outside a ha z).mp e, fun hz ha => L.noBoth ha hz e⟩)
  let iso : completeBipartiteGraph ↥S ↥(Sᶜ : Set (Fin n)) ≃g G :=
    { toEquiv := Equiv.Set.sumCompl S
      map_rel_iff' := by
        rintro (a | a) (z | z)
        · simpa using L.noBoth (show G.Adj x a from a.property)
            (show G.Adj x z from z.property)
        · simpa using ((outside z z.property a).mpr a.property).symm
        · simpa using (outside a a.property z).mpr z.property
        · simpa using mt (outside a a.property z).mp (show z.val ∉ S from z.property) }
  let idx : ↥S ≃ Fin S.ncard :=
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
  exact ⟨iso.symm.trans (completeBipartiteGraphCongr idx (pair.trans idx))⟩

end Classification
end BraceProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_07331.main := by
  constructor
  · intro n G b k d _ reg
    obtain ⟨x⟩ := b.2.2.1.nonempty
    simpa only [reg x] using BraceProof.classifyAt b k x
  · intro n G b k
    obtain ⟨x⟩ := b.2.2.1.nonempty
    exact ⟨_, _, BraceProof.classifyAt b k x⟩
