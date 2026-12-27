import OMAStatements.S_opg_hamiltonian_cycles_in_powers_of_infinite_graphs

open OMA.S_opg_hamiltonian_cycles_in_powers_of_infinite_graphs
open Set Filter Topology SimpleGraph

noncomputable section
namespace SubdividedStars

/- Five mutually adjacent hubs, with countably many paths of length three at each.
   We adapt the subdivided-star obstruction from Marcel Koloschin (2023),
   Tree-decompositions, Hamilton circles and Orientations of infinite Graphs, §4.1,
   https://ediss.sub.uni-hamburg.de/bitstream/ediss/10576/1/Dissertation.pdf .
   We use five hubs to allow a pigeonhole argument on the two possible directions
   of traversal and the two sides of a punctured circle. -/

abbrev Color := Fin 5
abbrev Arm := Color × ℕ

inductive V
  | hub (c : Color)
  | a (i : Arm)
  | b (i : Arm)
  | leaf (i : Arm)
  deriving Countable

open V

instance : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel

def link : V → V → Prop
  | hub c, hub d => c ≠ d
  | hub c, a i | a i, hub c => i.1 = c
  | a i, b j | b j, a i => i = j
  | b i, leaf j | leaf j, b i => i = j
  | _, _ => False

def T : SimpleGraph V where
  Adj := link
  symm := ⟨by intro x y; cases x <;> cases y <;> simp [link, ne_comm]⟩
  loopless := ⟨by intro x; cases x <;> simp [link]⟩

abbrev H := graphPower T 3

lemma ha (i : Arm) : T.Adj (hub i.1) (a i) := rfl
lemma ab (i : Arm) : T.Adj (a i) (b i) := rfl
lemma bl (i : Arm) : T.Adj (b i) (leaf i) := rfl

lemma connected : T.Connected := by
  have hh (c : Color) : T.Reachable (hub 0) (hub c) := by
    by_cases e : 0 = c
    · subst c; exact .rfl
    · exact Adj.reachable (G := T) e
  rw [connected_iff_exists_forall_reachable]
  refine ⟨hub 0, ?_⟩
  rintro (c | i | i | i)
  · exact hh c
  · exact (hh i.1).trans (ha i).reachable
  · exact (hh i.1).trans ((ha i).reachable.trans (ab i).reachable)
  · exact (hh i.1).trans ((ha i).reachable.trans
      ((ab i).reachable.trans (bl i).reachable))

lemma near {x y : V} (h : x ≠ y) (w : T.Walk x y) (hw : w.length ≤ 3) :
    H.Adj x y :=
  ⟨h, Or.inl (w.edist_le.trans (by exact_mod_cast hw))⟩

lemma clique (i j : Arm) (h : i ≠ j) : H.Adj (a i) (a j) := by
  have ne : a i ≠ a j := by simpa using h
  by_cases e : i.1 = j.1
  · have u : T.Adj (hub i.1) (a j) := e.symm
    exact near ne (.cons (ha i).symm (.cons u .nil)) (by simp)
  · have u : T.Adj (hub i.1) (hub j.1) := e
    exact near ne (.cons (ha i).symm (.cons u (.cons (ha j) .nil))) (by simp)

def Step (x y : V) := x = y ∨ T.Adj x y

lemma pad {x y : V} (n : ℕ) (w : T.Walk x y) (h : w.length ≤ n + 1) :
    ∃ z, Step x z ∧ ∃ q : T.Walk z y, q.length ≤ n := by
  cases w with
  | nil => exact ⟨_, Or.inl rfl, .nil, Nat.zero_le _⟩
  | cons e q => exact ⟨_, Or.inr e, q, by simpa using h⟩

lemma three {x y : V} (h : H.Adj x y) : ∃ u v, Step x u ∧ Step u v ∧ Step v y := by
  obtain ⟨w, hw⟩ := connected.exists_walk_length_eq_edist x y
  have d : T.edist x y ≤ (↑(3 : ℕ) : ℕ∞) := by
    rcases h.2 with e|e
    · exact e
    · rw [edist_comm]; exact e
  rw [← hw] at d
  obtain ⟨u, hu, q, hq⟩ := pad 2 w (by exact_mod_cast d)
  obtain ⟨v, hv, p, hp⟩ := pad 1 q hq
  refine ⟨u, v, hu, hv, ?_⟩
  cases p with
  | nil => exact Or.inl rfl
  | cons e r =>
    cases r with
    | nil => exact Or.inr e
    | cons => simp at hp

lemma stepL (i : Arm) (v : V) (h : Step (leaf i) v) :
    v = leaf i ∨ v = b i := by
  cases v <;> simp [Step, T, link, eq_comm] at * <;> grind

lemma stepB (i : Arm) (v : V) (h : Step (b i) v) :
    v = leaf i ∨ v = b i ∨ v = a i := by
  cases v <;> simp [Step, T, link, eq_comm] at * <;> grind

lemma stepA (i : Arm) (v : V) (h : Step (a i) v) :
    v = b i ∨ v = a i ∨ v = hub i.1 := by
  cases v <;> simp [Step, T, link, eq_comm] at * <;> grind

lemma stepH (c : Color) (v : V) (h : Step (hub c) v) (hn : v ∉ range hub) :
    ∃ j, v = a j ∧ j.1 = c := by
  cases v <;> simp [Step, T, link] at *
  grind

lemma twoB (i : Arm) (u v : V) (h : Step (b i) u) (k : Step u v) :
    v = leaf i ∨ v = b i ∨ v = a i ∨ v = hub i.1 := by
  rcases stepB i u h with rfl|rfl|rfl
  · exact (stepL i v k).imp_right Or.inl
  · rcases stepB i v k with e|e|e <;> simp [e]
  · exact Or.inr (stepA i v k)

lemma adjL (i : Arm) (v : V) (h : H.Adj (leaf i) v) (hn : v ∉ range hub) :
    v = a i ∨ v = b i := by
  obtain ⟨u,w,hu,hw,hv⟩ := three h
  have d := h.ne
  have e : v ≠ hub i.1 := fun he => hn ⟨_, he.symm⟩
  rcases stepL i u hu with rfl|rfl
  · rcases stepL i w hw with rfl|rfl
    · have := stepL i v hv; grind
    · have := stepB i v hv; grind
  · have := twoB i w v hw hv; grind

lemma adjB (i : Arm) (v : V) (h : H.Adj (b i) v) (hn : v ∉ range hub)
    (hl : v ≠ leaf i) : ∃ j, v = a j ∧ j.1 = i.1 := by
  obtain ⟨u,w,hu,hw,hv⟩ := three h
  have d := h.ne
  suffices v = a i ∨ Step (hub i.1) v by
    rcases this with e|e
    · exact ⟨_, e, rfl⟩
    · exact stepH _ _ e hn
  rcases twoB i u w hu hw with rfl|rfl|rfl|rfl
  · have := stepL i v hv; grind
  · have := stepB i v hv; grind
  · have e : v ≠ hub i.1 := fun he => hn ⟨_, he.symm⟩
    have := stepA i v hv; grind
  · exact Or.inr hv


lemma a_inj : Function.Injective a := fun _ _ h => V.a.inj h
lemma b_inj : Function.Injective b := fun _ _ h => V.b.inj h
lemma leaf_inj : Function.Injective leaf := fun _ _ h => V.leaf.inj h

lemma extendComp {s : Finset V} {r x y : V}
    (hx : x ∈ componentAfterDeletion H s r) (he : H.Adj x y) (hy : y ∉ s) :
    y ∈ componentAfterDeletion H s r := by
  obtain ⟨w, hw⟩ := hx
  refine ⟨w.concat he, fun z hz => ?_⟩
  rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
  rcases hz with hz|rfl
  · exact hw z hz
  · exact hy

lemma bigComponent (s : Finset V) :
    ∃ r, r ∉ s ∧ ∀ᶠ x in cofinite, x ∈ componentAfterDeletion H s r := by
  have g : ∀ᶠ i : Arm in cofinite, a i ∉ s ∧ b i ∉ s ∧ leaf i ∉ s :=
    (a_inj.tendsto_cofinite.eventually s.eventually_cofinite_notMem).and
      ((b_inj.tendsto_cofinite.eventually s.eventually_cofinite_notMem).and
        (leaf_inj.tendsto_cofinite.eventually s.eventually_cofinite_notMem))
  obtain ⟨j,hj,-⟩ := g.exists
  refine ⟨a j, hj, ?_⟩
  let C := componentAfterDeletion H s (a j)
  have h : ∀ᶠ i : Arm in cofinite, a i ∈ C ∧ b i ∈ C ∧ leaf i ∈ C := by
    filter_upwards [g] with i hi
    have h0 : a j ∈ C := ⟨.nil, by simpa using hj⟩
    have h1 : a i ∈ C := by
      by_cases e : j = i
      · rwa [← e]
      exact extendComp h0 (clique j i e) hi.1
    have h2 := extendComp h1 (near (ab i).ne (ab i).toWalk (by simp)) hi.2.1
    exact ⟨h1, h2, extendComp h2 (near (bl i).ne (bl i).toWalk (by simp)) hi.2.2⟩
  have f := eventually_cofinite.mp h
  apply eventually_cofinite.mpr
  apply (((finite_range hub).union (f.image a)).union ((f.image b).union (f.image leaf))).subset
  rintro (c | i | i | i) hx
  · exact .inl (.inl ⟨_,rfl⟩)
  · exact .inl (.inr ⟨i, fun h => hx h.1, rfl⟩)
  · exact .inr (.inl ⟨i, fun h => hx h.2.1, rfl⟩)
  · exact .inr (.inr ⟨i, fun h => hx h.2.2, rfl⟩)

instance oneEnd : Subsingleton (OMA.S_opg_hamiltonian_cycles_in_powers_of_infinite_graphs.End H) := by
  constructor
  intro x y
  induction x using Quot.inductionOn with | _ x =>
  induction y using Quot.inductionOn with | _ y =>
  apply Quot.sound
  intro s
  obtain ⟨r, hr, hc⟩ := bigComponent s
  have tail (z : Ray H) : z.HasTailIn (componentAfterDeletion H s r) := by
    have k := z.vertex.injective.tendsto_cofinite.eventually hc
    rw [Nat.cofinite_eq_atTop, eventually_atTop] at k
    exact k
  exact ⟨r, hr, tail x, tail y⟩

local instance : TopologicalSpace (Point H) := graphEndTopology H

abbrev arc (e : Edge H) := openEdgeInterval e 0 1

def star (v : V) := vertexNeighborhood (G := H) v (fun _ => ⟨1/2, by constructor <;> norm_num⟩)

lemma arcOpen (e : Edge H) : IsOpen (arc e) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (.inl ⟨e,0,1,rfl⟩)

lemma starOpen (v : V) : IsOpen (star v) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (.inr (.inl ⟨v,_,rfl⟩))

lemma arcMem (e : Edge H) (t : OpenUnitInterval) : Point.interior e t ∈ arc e :=
  ⟨t, rfl, t.property⟩

lemma finiteVertices {K : Set (Point H)} (hk : IsCompact K)
    (he : ∀ ω, Point.endPoint ω ∉ K) : (Point.vertex ⁻¹' K).Finite := by
  let U (v : V) := star v ∪ ⋃ e, arc e
  have hu : ∀ v, IsOpen (U v) := fun v => (starOpen v).union (isOpen_iUnion arcOpen)
  have cov : K ⊆ ⋃ v, U v := by
    rintro (v | ⟨e,t⟩ | ω) h
    · exact mem_iUnion.mpr ⟨v, Or.inl (show v = v from rfl)⟩
    · exact mem_iUnion.mpr ⟨hub 0, Or.inr (mem_iUnion.mpr ⟨e, arcMem e t⟩)⟩
    · exact (he ω h).elim
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover U hu cov
  refine s.finite_toSet.subset ?_
  intro v hv
  obtain ⟨w, hw⟩ := mem_iUnion.mp (hs hv)
  obtain ⟨hw, h⟩ := mem_iUnion.mp hw
  rcases h with h|h
  · change v = w at h
    exact h.symm ▸ hw
  · obtain ⟨e, t, ht, _⟩ := mem_iUnion.mp h
    cases ht

abbrev S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

def puncture (x : S) : ({x}ᶜ : Set S) ≃ₜ ℝ := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  exact (Homeomorph.setCongr (stereographic'_source (n := 1) x).symm).trans
    ((stereographic' 1 x).toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic'_target (n := 1) x)).trans
        ((Homeomorph.Set.univ _).trans
          (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toHomeomorph)))

lemma parametrize (hc : HasHamiltonCircle H) :
    ∃ f : ℝ → Point H, Continuous f ∧ Function.Injective f ∧
      (∀ v, Point.vertex v ∈ range f) ∧ ∀ ω, Point.endPoint ω ∉ range f := by
  obtain ⟨C, hv, ⟨e⟩⟩ := hc
  let g : S → Point H := fun x => (e x).val
  have hg : Continuous g := continuous_subtype_val.comp e.continuous
  have gi : Function.Injective g := Subtype.val_injective.comp e.injective
  have gv (v : V) : Point.vertex v ∈ range g :=
    ⟨e.symm ⟨_, hv v⟩, by simp [g]⟩
  obtain ⟨ω,x,hx⟩ : ∃ ω, Point.endPoint ω ∈ range g := by
    by_contra! no
    have hfin := finiteVertices (isCompact_range hg) no
    exact (infinite_range_of_injective leaf_inj) (hfin.subset (by
      rintro _ ⟨i,rfl⟩; exact gv _))
  let d := (puncture x).symm
  refine ⟨fun t => g (d t), hg.comp (continuous_subtype_val.comp d.continuous),
    gi.comp (Subtype.val_injective.comp d.injective), ?_, ?_⟩
  · intro v
    obtain ⟨y, hy⟩ := gv v
    have hn : y ≠ x := by rintro rfl; rw [hx] at hy; cases hy
    refine ⟨d.symm ⟨y, hn⟩, ?_⟩
    dsimp only
    rw [d.apply_symm_apply]
    exact hy
  · rintro ω' ⟨t, ht⟩
    have eq := Subsingleton.elim ω' ω
    rw [eq, ← hx] at ht
    exact (d t).property (gi ht)


lemma oneArc {D : Set (Point H)} (h : IsConnected D)
    (nv : ∀ v, Point.vertex v ∉ D) (ne : ∀ ω, Point.endPoint ω ∉ D) :
    ∃ e, D ⊆ arc e := by
  have interiorPt (x : Point H) (hx : x ∈ D) : ∃ e, x ∈ arc e := by
    cases x with
    | vertex v => exact (nv v hx).elim
    | endPoint ω => exact (ne ω hx).elim
    | interior e t => exact ⟨e,arcMem _ _⟩
  obtain ⟨x,hx⟩ := h.nonempty
  obtain ⟨e, he⟩ := interiorPt x hx
  let U := ⋃ j : {j : Edge H // j ≠ e}, arc j.val
  have hu : IsOpen U := isOpen_iUnion (fun j => arcOpen j.val)
  have dis : Disjoint (arc e) U := by
    rw [Set.disjoint_left]
    rintro _ ⟨t,rfl,_⟩ h'
    obtain ⟨j,u,hu',_⟩ := mem_iUnion.mp h'
    exact j.property (Point.interior.inj hu').1.symm
  refine ⟨e, h.isPreconnected.subset_left_of_subset_union (arcOpen e) hu dis ?_ ⟨x,hx,he⟩⟩
  intro y hy
  obtain ⟨j,hj⟩ := interiorPt y hy
  by_cases eq : j = e
  · subst j; exact Or.inl hj
  exact Or.inr (mem_iUnion.mpr ⟨⟨j,eq⟩,hj⟩)

lemma incident {v : V} {e : Edge H} (h : Point.vertex v ∈ closure (arc e)) :
    e.val.1 = v ∨ e.val.2 = v := by
  have m : Point.vertex v ∈ star v := show v = v from rfl
  obtain ⟨x, hx, t, rfl, _⟩ := mem_closure_iff_nhds.mp h (star v) ((starOpen v).mem_nhds m)
  exact Or.imp And.left And.left hx

def Next (p : V → ℝ) (x y : V) : Prop :=
  p x < p y ∧ ∀ z, p x < p z → p y ≤ p z

structure Layout (p : V → ℝ) : Prop where
  inj : Function.Injective p
  fin : ∀ l r, {x | l ≤ p x ∧ p x ≤ r}.Finite
  edge : ∀ {x y}, Next p x y → H.Adj x y

lemma getLayout (hc : HasHamiltonCircle H) : ∃ p, Layout p := by
  obtain ⟨f, hf, fi, hv, he⟩ := parametrize hc
  choose p hp using hv
  have inj : Function.Injective p := by
    intro x y e
    have h := congrArg f e
    rw [hp,hp] at h
    exact Point.vertex.inj h
  refine ⟨p, inj, ?_, ?_⟩
  · intro l r
    have hfin := finiteVertices (isCompact_Icc.image hf : IsCompact (f '' Icc l r))
      (fun ω h => he ω (image_subset_range _ _ h))
    exact hfin.subset fun v h => ⟨p v,h,hp v⟩
  · intro x y h
    let I := Ioo (p x) (p y)
    have c : IsConnected (f '' I) := (isConnected_Ioo h.1).image f hf.continuousOn
    have n (v : V) : Point.vertex v ∉ f '' I := by
      rintro ⟨t,ht,e⟩
      have eq := fi (e.trans (hp v).symm)
      subst t
      exact ht.2.not_ge (h.2 v ht.1)
    obtain ⟨e, sub⟩ := oneArc c n (fun ω h' => he ω (image_subset_range _ _ h'))
    have bound : Icc (p x) (p y) ⊆ f ⁻¹' closure (arc e) := by
      rw [← closure_Ioo h.1.ne]
      exact (closure_mono (image_subset_iff.mp sub)).trans (hf.closure_preimage_subset _)
    have vx : Point.vertex x ∈ closure (arc e) := hp x ▸
      (show f (p x) ∈ closure (arc e) from bound (left_mem_Icc.mpr h.1.le))
    have vy : Point.vertex y ∈ closure (arc e) := hp y ▸
      (show f (p y) ∈ closure (arc e) from bound (right_mem_Icc.mpr h.1.le))
    have diff : x ≠ y := ne_of_apply_ne p h.1.ne
    have adj := e.property.2
    rcases incident vx with ex|ex <;> rcases incident vy with ey|ey
    · exact (diff (ex.symm.trans ey)).elim
    · rwa [← ex, ← ey]
    · rw [← ex, ← ey]; exact adj.symm
    · exact (diff (ex.symm.trans ey)).elim


/- Away from the finitely many visits to hubs, every leaf forces a consecutive
   triple. We work in both orientations of the real line. -/
variable {p : V → ℝ} {x y z : V}

lemma next_neg : Next (-p) x y ↔ Next p y x := by
  unfold Next
  simp only [Pi.neg_apply, neg_lt_neg_iff, neg_le_neg_iff]
  constructor
  · rintro ⟨h,g⟩
    exact ⟨h, fun w hw => le_of_not_gt (fun k => hw.not_ge (g w k))⟩
  · rintro ⟨h,g⟩
    exact ⟨h, fun w hw => le_of_not_gt (fun k => hw.not_ge (g w k))⟩

lemma Layout.rev (hp : Layout p) : Layout (-p) where
  inj := fun _ _ e => hp.inj (neg_injective e)
  fin l r := (hp.fin (-r) (-l)).subset (by
    intro v h
    change l ≤ -p v ∧ -p v ≤ r at h
    exact ⟨neg_le.mp h.2, le_neg.mp h.1⟩)
  edge h := (hp.edge (next_neg.mp h)).symm

lemma Next.unique (h : Next p x y) (k : Next p x z) (hp : Layout p) : y = z :=
  hp.inj (le_antisymm (h.2 _ k.1) (k.2 _ h.1))

lemma Next.prev_unique (h : Next p x z) (k : Next p y z) (hp : Layout p) : x = y :=
  (next_neg.mpr h).unique (next_neg.mpr k) hp.rev

lemma Layout.next (hp : Layout p) (h : p x < p y) : ∃ z, Next p x z := by
  let D := {z | p x < p z ∧ p z ≤ p y}
  have fin : D.Finite := (hp.fin _ _).subset fun _ hz => ⟨hz.1.le, hz.2⟩
  obtain ⟨z,hz,minz⟩ := Set.exists_min_image D p fin ⟨y,h,le_rfl⟩
  refine ⟨z,hz.1,fun w hw => ?_⟩
  rcases le_total (p w) (p y) with h'|h'
  · exact minz w ⟨hw,h'⟩
  · exact hz.2.trans h'

lemma Layout.usuallyNext (hp : Layout p) :
    ∀ᶠ v in cofinite, ∃ w, Next p v w := by
  apply eventually_cofinite.mpr
  apply Set.Subsingleton.finite
  intro v hv w hw
  exact hp.inj (le_antisymm (le_of_not_gt (fun h => hw (hp.next h)))
    (le_of_not_gt (fun h => hv (hp.next h))))

def Safe (p : V → ℝ) (v : V) := ∀ w, Next p v w → w ∉ range hub

lemma Layout.usuallySafe (hp : Layout p) : ∀ᶠ v in cofinite, Safe p v := by
  have h : ∀ᶠ v in cofinite, ∀ c, ¬ Next p v (hub c) := by
    rw [Filter.eventually_all]
    intro c
    apply eventually_cofinite.mpr
    apply Set.Subsingleton.finite
    intro v hv w hw
    exact (not_not.mp hv).prev_unique (not_not.mp hw) hp
  filter_upwards [h] with v hv
  rintro _ k ⟨c,rfl⟩
  exact hv c k

def Forward (p : V → ℝ) (i : Arm) :=
  Next p (a i) (leaf i) ∧ Next p (leaf i) (b i)

def Good (p : V → ℝ) (i : Arm) :=
  (Forward p i ∨ Forward (-p) i) ∧ Safe p (b i) ∧ Safe (-p) (b i)

lemma good_rev {i : Arm} : Good (-p) i ↔ Good p i := by
  simp only [Good, neg_neg]
  tauto

lemma Layout.usuallyGood (hp : Layout p) : ∀ᶠ i in cofinite, Good p i := by
  filter_upwards [leaf_inj.tendsto_cofinite.eventually hp.usuallyNext,
    leaf_inj.tendsto_cofinite.eventually hp.rev.usuallyNext,
    leaf_inj.tendsto_cofinite.eventually hp.usuallySafe,
    leaf_inj.tendsto_cofinite.eventually hp.rev.usuallySafe,
    b_inj.tendsto_cofinite.eventually hp.usuallySafe,
    b_inj.tendsto_cofinite.eventually hp.rev.usuallySafe] with i hr hl sr sl br bl'
  refine ⟨?_, br, bl'⟩
  obtain ⟨r,hr⟩ := hr
  obtain ⟨l,hl⟩ := hl
  have hne : l ≠ r := ((next_neg.mp hl).1.trans hr.1).ne ∘ congrArg p
  rcases adjL i l (hp.rev.edge hl) (sl _ hl) with rfl|rfl <;>
    rcases adjL i r (hp.edge hr) (sr _ hr) with rfl|rfl
  · exact (hne rfl).elim
  · exact Or.inl ⟨next_neg.mp hl,hr⟩
  · exact Or.inr ⟨next_neg.mpr hr,hl⟩
  · exact (hne rfl).elim


def Bound (p : V → ℝ) (M : ℝ) :=
  ∀ i, M < |p (a i)| ∨ M < |p (leaf i)| → Good p i

variable {M : ℝ}

lemma Bound.rev (h : Bound p M) : Bound (-p) M := by
  intro i hi
  apply good_rev.mpr
  apply h
  simpa only [Pi.neg_apply, abs_neg] using hi

lemma Layout.bound (hp : Layout p) : ∃ M, Bound p M := by
  have bad := eventually_cofinite.mp hp.usuallyGood
  obtain ⟨M, hM⟩ := ((bad.image fun i => |p (a i)|).union
      (bad.image fun i => |p (leaf i)|)).bddAbove
  refine ⟨M, fun i hi => ?_⟩
  by_contra no
  rcases hi with hi|hi
  · exact hi.not_ge (hM (Or.inl ⟨i,no,rfl⟩))
  · exact hi.not_ge (hM (Or.inr ⟨i,no,rfl⟩))

def SameSide (M x y : ℝ) := (M < x ∧ M < y) ∨ (x < -M ∧ y < -M)

lemma SameSide.symm {x y : ℝ} (h : SameSide M x y) : SameSide M y x :=
  h.imp And.symm And.symm

lemma SameSide.neg {x y : ℝ} (h : SameSide M x y) : SameSide M (-x) (-y) := by
  rcases h with h|h
  · exact Or.inr ⟨neg_lt_neg h.1, neg_lt_neg h.2⟩
  · exact Or.inl ⟨lt_neg.mp h.1, lt_neg.mp h.2⟩

lemma SameSide.mid {x y t : ℝ} (h : SameSide M x y) (l : x ≤ t) (r : t ≤ y) :
    M < |t| := by
  rcases h with h|h
  · exact (h.1.trans_le l).trans_le (le_abs_self _)
  · exact (lt_neg.mp (r.trans_lt h.2)).trans_le (neg_le_abs _)

/- A forward triple can only be followed by a first vertex of the same colour.
   If this vertex belongs to another good arm then that arm must again be forward.
   Take the last such triple before a proposed change of colour. -/
lemma propagate (hp : Layout p) (hb : Bound p M) {i k : Arm}
    (side : SameSide M (p (leaf i)) (p (leaf k))) (hi : Forward p i)
    (lt : p (leaf i) < p (leaf k)) : i.1 = k.1 := by
  by_contra diff
  let D := {j : Arm | i.1 = j.1 ∧ Forward p j ∧
    p (leaf i) ≤ p (leaf j) ∧ p (leaf j) < p (leaf k)}
  have fd : D.Finite := by
    apply ((hp.fin (p (leaf i)) (p (leaf k))).preimage leaf_inj.injOn).subset
    intro j hj
    exact ⟨hj.2.2.1, hj.2.2.2.le⟩
  obtain ⟨j,hj,hmax⟩ := Set.exists_max_image D (fun j => p (leaf j)) fd
    ⟨i,rfl,hi,le_rfl,lt⟩
  obtain ⟨col, fj, lo, up⟩ := hj
  have gj := hb j (Or.inr (side.mid lo up.le))
  have bk : p (b j) < p (leaf k) :=
    lt_of_le_of_ne (fj.2.2 _ up) (fun e => by cases hp.inj e)
  obtain ⟨v,nv⟩ := hp.next bk
  have vl : v ≠ leaf j := fun e => (fj.2.1.trans nv.1).ne (congrArg p e.symm)
  obtain ⟨s, rfl, cs⟩ := adjB j v (hp.edge nv) (gj.2.1 _ nv) vl
  have low := lo.trans (fj.2.1.trans nv.1).le
  have high : p (a s) < p (leaf k) :=
    lt_of_le_of_ne (nv.2 _ bk) (fun e => by cases hp.inj e)
  have gs := hb s (Or.inl (side.mid low high.le))
  have fs : Forward p s := by
    rcases gs.1 with f|f
    · exact f
    · have eq := nv.prev_unique (next_neg.mp f.1) hp
      cases eq
  have last : p (leaf s) < p (leaf k) := by
    apply lt_of_le_of_ne (fs.1.2 _ high)
    intro e
    have eq := leaf_inj (hp.inj e)
    exact diff (col.trans (cs.symm.trans (congrArg Prod.fst eq)))
  have hs : s ∈ D := ⟨col.trans cs.symm, fs, low.trans fs.1.1.le, last⟩
  exact (fj.2.1.trans (nv.1.trans fs.1.1)).not_ge (hmax s hs)

lemma sameColor (hp : Layout p) (hb : Bound p M) {i k : Arm}
    (side : SameSide M (p (leaf i)) (p (leaf k))) (hi : Forward p i)
    (hk : Forward p k) : i.1 = k.1 := by
  rcases lt_trichotomy (p (leaf i)) (p (leaf k)) with e|e|e
  · exact propagate hp hb side hi e
  · exact congrArg Prod.fst (leaf_inj (hp.inj e))
  · exact (propagate hp hb side.symm hk e).symm

lemma noLayout (hp : Layout p) : False := by
  classical
  obtain ⟨M,hb⟩ := hp.bound
  have pick (c : Color) : ∃ i : Arm, i.1 = c ∧ M < |p (leaf i)| := by
    have inj : Function.Injective (fun n : ℕ => leaf (c,n)) := by
      intro m n e
      exact congrArg Prod.snd (leaf_inj e)
    obtain ⟨n,hn⟩ := (inj.tendsto_cofinite.eventually
      (hp.fin (-M) M).eventually_cofinite_notMem).exists
    refine ⟨(c,n), rfl, lt_of_not_ge (fun h => hn ?_)⟩
    exact abs_le.mp h
  choose u color far using pick
  have good (c : Color) := hb (u c) (Or.inr (far c))
  let tag (c : Color) : Bool × Bool :=
    (decide (M < p (leaf (u c))), decide (Forward p (u c)))
  obtain ⟨c,d,cd,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt tag (by decide)
  have diff : (u c).1 ≠ (u d).1 := by rw [color, color]; exact cd
  have signs : M < p (leaf (u c)) ↔ M < p (leaf (u d)) := by
    simpa [tag] using congrArg Prod.fst eq
  have dirs : Forward p (u c) ↔ Forward p (u d) := by
    simpa [tag] using congrArg Prod.snd eq
  have side : SameSide M (p (leaf (u c))) (p (leaf (u d))) := by
    by_cases h : M < p (leaf (u c))
    · exact Or.inl ⟨h, signs.mp h⟩
    have neg (e : Color) (he : ¬ M < p (leaf (u e))) : p (leaf (u e)) < -M :=
      lt_of_not_ge (fun k => (far e).not_ge (abs_le.mpr ⟨k,le_of_not_gt he⟩))
    exact Or.inr ⟨neg c h, neg d (mt signs.mpr h)⟩
  apply diff
  by_cases h : Forward p (u c)
  · exact sameColor hp hb side h (dirs.mp h)
  · exact sameColor hp.rev hb.rev side.neg ((good c).1.resolve_left h)
      ((good d).1.resolve_left (mt dirs.mpr h))

lemma counterexample : ¬ HasHamiltonCircle H := by
  intro hc
  obtain ⟨p,hp⟩ := getLayout hc
  exact noLayout hp

end SubdividedStars

open SubdividedStars

theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_hamiltonian_cycles_in_powers_of_infinite_graphs.main) := by
  intro h
  have emb : Nonempty (Fin 3 ↪ V) :=
    ⟨⟨fun n => V.leaf (0,n.val), fun _ _ e =>
      Fin.ext (congrArg Prod.snd (leaf_inj e))⟩⟩
  exact counterexample ((h V T emb).1 connected)

