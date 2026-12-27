import OMAReductions.R_minimum_wiener_cubic_diameter_plus_one_R1_H2_R1_H2_R2

-- Credit: @drdedge
-- Source: https://arxiv.org/abs/2612.04745, Question 7.1 at degree three.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/375624

/-!
# Local cycles and cubic graphs of diameter at least seven

For the two poles of a diameter path, bound the ball deficits in
their disjoint radius-three neighborhoods. At each pole choose a
breadth-first tree. A non-tree edge contributes to the deficit at
every vertex of the cycle it closes. The cut argument in charge_bound
allows these contributions to be added, even for intersecting cycles.
-/
namespace CubicDirect.LocalCycle
open OMA.R_minimum_wiener_cubic_diameter_plus_one_R1_H2_R1_H2_R2

open OMA.S_minimum_wiener_cubic_diameter_plus_one SimpleGraph Finset
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

noncomputable section

def B (G : SimpleGraph (Fin n)) (x : Fin n) (i : ℕ) :=
  univ.filter fun v => G.dist x v ≤ i

def cost (G : SimpleGraph (Fin n)) (x : Fin n) : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun a b => G.dist x a + G.dist x b + 1, fun _ _ => by dsimp; omega⟩

def R (G : SimpleGraph (Fin n)) (x : Fin n) (i : ℕ) :=
  G.edgeFinset.filter fun e => cost G x e ≤ i

/-- Number of edges that can be deleted at threshold i while retaining
a spanning tree in the corresponding ball. -/
def W (G : SimpleGraph (Fin n)) (x : Fin n) (i : ℕ) :=
  #(R G x i) + 1 - #(B G x (i/2))

def E (G : SimpleGraph (Fin n)) (x : Fin n) (i : ℕ) :=
  3 * 2^i - 2 - #(B G x i)

def chargeSet (G : SimpleGraph (Fin n)) (T : Finset (Sym2 (Fin n))) (x : Fin n) (i : ℕ) :=
  (R G x i).filter fun e => e ∉ T ∧
    ∃ a b, e = s(a,b) ∧ ∃ p : G.Walk a b, ∀ f ∈ p.edges, f ∈ T ∩ R G x i

end

lemma memB {x v : Fin n} {i : ℕ} : v ∈ B G x i ↔ G.dist x v ≤ i := by simp [B]

lemma cost_eq (G : SimpleGraph (Fin n)) (x a b : Fin n) :
    cost G x s(a,b) = G.dist x a + G.dist x b + 1 := rfl

lemma memR {x a b : Fin n} {i : ℕ} :
    s(a,b) ∈ R G x i ↔ G.Adj a b ∧ G.dist x a + G.dist x b + 1 ≤ i := by
  simp only [R, mem_filter, mem_edgeFinset, mem_edgeSet, cost_eq]

/-- A finite collection of edges crossing every cut separating x from a
vertex of U has at least #U − 1 edges. -/
lemma cut_bound (U : Finset (Fin n)) (K : Finset (Sym2 (Fin n))) (x : Fin n)
    (cross : ∀ A : Finset (Fin n), x ∈ A → ¬ U ⊆ A →
      ∃ a ∈ A, ∃ b ∉ A, s(a,b) ∈ K) :
    #U ≤ #K + 1 := by
  let edges := fun A : Finset (Fin n) => K.filter fun e => ∀ v ∈ e, v ∈ A
  let Good := fun A : Finset (Fin n) => x ∈ A ∧ #A ≤ #(edges A) + 1
  have h : (univ.filter Good).Nonempty := by
    refine ⟨{x}, mem_filter.mpr ⟨mem_univ _, mem_singleton_self _, ?_⟩⟩
    rw [card_singleton]
    omega
  obtain ⟨A,hA,maximal⟩ := exists_max_image _ card h
  obtain ⟨hxA,hsize⟩ := (mem_filter.mp hA).2
  by_cases done : U ⊆ A
  · exact (card_le_card done).trans (hsize.trans (Nat.add_le_add_right
      (card_le_card (filter_subset _ _)) _))
  obtain ⟨a,ha,b,hb,he⟩ := cross A hxA done
  have sub : edges A ⊂ edges (insert b A) := by
    refine (ssubset_iff_of_subset ?_).mpr ⟨s(a,b),?_,?_⟩
    · intro e he
      obtain ⟨hk,ha⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨hk, fun v hv => mem_insert_of_mem (ha v hv)⟩
    · exact mem_filter.mpr ⟨he,fun v hv => by
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact mem_insert_of_mem ha
        · exact mem_insert_self _ _⟩
    · exact fun h => hb ((mem_filter.mp h).2 _ (Sym2.mem_iff.mpr (.inr rfl)))
  have hlt := card_lt_card sub
  have eq := card_insert_of_notMem hb
  have g : Good (insert b A) := ⟨mem_insert_of_mem hxA, by omega⟩
  have := maximal _ (mem_filter.mpr ⟨mem_univ _,g⟩)
  omega

lemma walk_preserves {a b : Fin n} (p : G.Walk a b) (A : Finset (Fin n))
    (h : ∀ u v, s(u,v) ∈ p.edges → u ∈ A → v ∈ A) : a ∈ A → b ∈ A := by
  induction p with
  | nil => exact id
  | @cons a c b e q ih =>
    exact fun ha => ih (fun u v hv => h u v (by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ hv))
      (h a c (by simp) ha)

/-- Delete all chords that have a replacement path using protected
edges T within R. Every vertex of the ball remains reachable. -/
lemma charge_bound (hc : G.Connected) (T : Finset (Sym2 (Fin n))) (x : Fin n) (i : ℕ) :
    #(chargeSet G T x i) + #(B G x (i/2)) ≤ #(R G x i) + 1 := by
  let C := chargeSet G T x i
  let K := R G x i \ C
  have sub : C ⊆ R G x i := filter_subset _ _
  have count : #(B G x (i/2)) ≤ #K+1 := by
    apply cut_bound _ _ x
    intro A hx hbad
    by_contra no
    have step (u v) (he : s(u,v) ∈ K) (hu : u ∈ A) : v ∈ A := by
      by_contra hv
      exact no ⟨u,hu,v,hv,he⟩
    have restore (u v) (he : s(u,v) ∈ R G x i) (hu : u ∈ A) : v ∈ A := by
      by_cases m : s(u,v) ∈ C
      · obtain ⟨_,_,a,b,eq,p,hp⟩ := mem_filter.mp m
        have keep (y z) (e : s(y,z) ∈ p.edges) : s(y,z) ∈ K := by
          obtain ⟨ht,hr⟩ := mem_inter.mp (hp _ e)
          exact mem_sdiff.mpr ⟨hr,fun h => (mem_filter.mp h).2.1 ht⟩
        rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact walk_preserves p A (fun y z e => step y z (keep y z e)) hu
        · exact walk_preserves p.reverse A (fun y z e => step y z
            (keep y z (by simpa only [Walk.edges_reverse, List.mem_reverse] using e))) hu
      · exact step u v (mem_sdiff.mpr ⟨he,m⟩) hu
    have grow (k : ℕ) (hk : k ≤ i/2) (v : Fin n) (hv : G.dist x v = k) : v ∈ A := by
      induction k generalizing v with
      | zero => exact (hc.dist_eq_zero_iff.mp hv) ▸ hx
      | succ k ih =>
        obtain ⟨u,e,hu⟩ := predecessor hc x v hv
        exact restore u v (memR.mpr ⟨e.symm, by omega⟩) (ih (by omega) u hu)
    exact hbad (fun v hv => grow _ (memB.mp hv) v rfl)
  have eq : #K + #C = #(R G x i) := card_sdiff_add_card_eq_card sub
  change #C + _ ≤ _
  omega

lemma weight_eq (hc : G.Connected) (x : Fin n) (i : ℕ) :
    W G x i + #(B G x (i/2)) = #(R G x i) + 1 := by
  have := charge_bound hc ∅ x i
  unfold W
  omega

lemma charge_le (hc : G.Connected) (T : Finset (Sym2 (Fin n))) (x : Fin n) (i : ℕ) :
    #(chargeSet G T x i) ≤ W G x i := by
  have := charge_bound hc T x i
  unfold W
  omega

/-- For a fixed root, each edge is counted as often as it has ends
inside the ball, once at each of two successive cost thresholds. -/
lemma threshold_sum (hg : ConnCubic G) (x : Fin n) (k : ℕ) :
    #(R G x (2*k+1)) + #(R G x (2*k+2)) = 3 * #(B G x k) := by
  have point (e) (he : e ∈ G.edgeFinset) :
      (if cost G x e ≤ 2*k+1 then 1 else 0) + (if cost G x e ≤ 2*k+2 then 1 else 0) =
      ∑ v ∈ B G x k, if v ∈ e then 1 else 0 := by
    induction e using Sym2.ind with
    | _ a b =>
      have h : G.Adj a b := mem_edgeFinset.mp he
      have l := adjacent_levels hg.1 x h
      have eq : (B G x k).filter (fun v => v ∈ s(a,b)) =
          ({a,b} : Finset (Fin n)).filter fun v => G.dist x v ≤ k := by
        ext v
        simp only [mem_filter, memB, Sym2.mem_iff, mem_insert, mem_singleton, and_comm]
      rw [cost_eq, ← card_filter, eq, card_filter,
        sum_insert (show a ∉ ({b} : Finset (Fin n)) by simpa using h.ne), sum_singleton]
      grind only
  unfold R
  rw [card_filter, card_filter, ← sum_add_distrib, sum_congr rfl point, sum_comm]
  have count (v) : (∑ e ∈ G.edgeFinset, if v ∈ e then 1 else 0) = 3 := by
    rw [← card_filter, ← G.incidenceFinset_eq_filter, G.card_incidenceFinset_eq_degree, hg.2]
  simp only [count, sum_const, smul_eq_mul, Nat.mul_comm 3]

lemma one_ball (hg : ConnCubic G) (x : Fin n) : #(B G x 1) = 4 := by
  have eq : B G x 1 = insert x (G.neighborFinset x) := by
    ext y
    rw [memB, mem_insert, mem_neighborFinset, ← dist_eq_one_iff_adj, eq_comm (a := y),
      ← hg.1.dist_eq_zero_iff]
    omega
  rw [eq, card_insert_of_notMem (G.notMem_neighborFinset_self x),
    card_neighborFinset_eq_degree, hg.2]

lemma pair_weight (hg : ConnCubic G) (x : Fin n) (i : ℕ) :
    W G x (2*i+1) + W G x (2*i+2) + 2 * E G x i = E G x (i+1) := by
  have a := weight_eq hg.1 x (2*i+1)
  have b := weight_eq hg.1 x (2*i+2)
  rw [show (2*i+1)/2 = i by omega] at a
  rw [show (2*i+2)/2 = i+1 by omega] at b
  have h := threshold_sum hg x i
  have cap (j : ℕ) : #(B G x j) + 2 ≤ 3 * 2^j := ball_cap hg x j
  have c := cap i
  have d := cap (i+1)
  unfold E
  rw [pow_succ, ← Nat.mul_assoc] at d ⊢
  omega

noncomputable def loss (G : SimpleGraph (Fin n)) (x : Fin n) :=
  E G x 2 + E G x 3 + E G x 4

lemma weights (hg : ConnCubic G) (x : Fin n) :
    W G x 3 + W G x 4 = E G x 2 ∧
    4 * E G x 2 + 2 * (W G x 5 + W G x 6) + (W G x 7 + W G x 8) = E G x 4 ∧
    7 * (W G x 3 + W G x 4) + 3 * (W G x 5 + W G x 6) + W G x 7 + W G x 8 =
      loss G x := by
  have a := pair_weight hg x 1
  have b := pair_weight hg x 2
  have c := pair_weight hg x 3
  have h : E G x 1 = 0 := by rw [E, one_ball hg]; decide
  norm_num only [Nat.reduceMul, Nat.reduceAdd, h] at a b c
  unfold loss
  omega

/-- Select one parent at each non-root vertex. There are enough
remaining chords at every threshold, since only the non-root vertices
in the corresponding ball can supply eligible parent edges. -/
lemma choose_tree (hc : G.Connected) (x : Fin n) :
    ∃ T : Finset (Sym2 (Fin n)),
      (∀ v, ∃ p : G.Walk v x, p.length = G.dist x v ∧ ∀ e ∈ p.edges, e ∈ T) ∧
      ∀ i, W G x i ≤ #(R G x i \ T) := by
  have pred (v : Fin n) : ∃ z, v ≠ x → G.Adj v z ∧ G.dist x v = G.dist x z + 1 := by
    by_cases h : v = x
    · exact ⟨v, fun ne => (ne h).elim⟩
    have nz : G.dist x v ≠ 0 := fun eq => h (hc.dist_eq_zero_iff.mp eq).symm
    obtain ⟨z,hz,eq⟩ := predecessor hc x v (show G.dist x v = G.dist x v - 1 + 1 by omega)
    exact ⟨z, fun _ => ⟨hz,by omega⟩⟩
  choose f hf using pred
  let g := fun v => s(v, f v)
  let T := (univ.erase x).image g
  refine ⟨T, ?_, ?_⟩
  · have build (k : ℕ) (v : Fin n) (hv : G.dist x v = k) :
        ∃ p : G.Walk v x, p.length = G.dist x v ∧ ∀ e ∈ p.edges, e ∈ T := by
      induction k generalizing v with
      | zero =>
        obtain rfl := hc.dist_eq_zero_iff.mp hv
        exact ⟨.nil, by simp⟩
      | succ k ih =>
        have ne : v ≠ x := by rintro rfl; simp at hv
        obtain ⟨e,h⟩ := hf v ne
        obtain ⟨p,hp,sub⟩ := ih (f v) (by omega)
        refine ⟨.cons e p, by rw [Walk.length_cons,hp,h], ?_⟩
        intro w hw
        rw [Walk.edges_cons] at hw
        rcases List.mem_cons.mp hw with rfl | h'
        · exact mem_image.mpr ⟨v, mem_erase.mpr ⟨ne,mem_univ _⟩,rfl⟩
        · exact sub w h'
    exact fun v => build _ v rfl
  · intro i
    have sub : R G x i ∩ T ⊆ ((B G x (i/2)).erase x).image g := by
      intro e he
      obtain ⟨hR,hT⟩ := mem_inter.mp he
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hT
      have ne := (mem_erase.mp hv).1
      have := (hf v ne).2
      have hc := (memR.mp hR).2
      exact mem_image.mpr ⟨v,mem_erase.mpr ⟨ne,memB.mpr (by omega)⟩,rfl⟩
    have c := (card_le_card sub).trans card_image_le
    have h : x ∈ B G x (i/2) := memB.mpr (by simp)
    have hp := card_pos.mpr ⟨x,h⟩
    rw [card_erase_of_mem h] at c
    have := card_sdiff_add_card_inter (R G x i) T
    unfold W
    omega

/-- Every edge of a walk of length k from z back to x has cost at most
k plus the initial distance to x. -/
lemma edge_of_walk (hc : G.Connected) {a x : Fin n} (p : G.Walk a x)
    (e : Sym2 (Fin n)) (he : e ∈ p.edges) :
    cost G x e ≤ G.dist x a + p.length := by
  induction p with
  | nil => simp at he
  | @cons a b x h p ih =>
    rw [Walk.edges_cons] at he
    rw [Walk.length_cons]
    rcases List.mem_cons.mp he with rfl | he
    · have := dist_le p
      rw [G.dist_comm] at this
      rw [cost_eq]
      omega
    · have := (adjacent_levels hc x h).1
      exact (ih he).trans (by omega)

lemma at_vertex (hc : G.Connected) {x v : Fin n} (p : G.Walk x x) (hv : v ∈ p.support)
    (e : Sym2 (Fin n)) (he : e ∈ p.edges) : cost G v e ≤ p.length := by
  have := edge_of_walk hc (p.rotate v hv) e ((p.rotate_edges v hv).mem_iff.mpr he)
  simpa only [dist_self, Nat.zero_add, Walk.length_rotate] using this

lemma at_neighbour (hc : G.Connected) {x v w : Fin n} (p : G.Walk x x) (hv : v ∈ p.support)
    (adj : G.Adj v w) (e : Sym2 (Fin n)) (he : e ∈ p.edges) :
    cost G w e ≤ p.length + 2 := by
  have h := at_vertex hc p hv e he
  induction e using Sym2.ind with
  | _ a b =>
    have q (z) : G.dist w z ≤ G.dist v z + 1 := by
      rw [G.dist_comm, G.dist_comm (u := v)]
      exact (adjacent_levels hc z adj).1
    rw [cost_eq] at h ⊢
    have := q a
    have := q b
    omega

lemma support_bound (hc : G.Connected) {x a : Fin n} (p : G.Walk a x)
    {v} (hv : v ∈ p.support) :
    G.dist x v ≤ p.length ∧ (v ≠ a → G.dist x v < p.length) := by
  induction p with
  | nil =>
    simp at hv
    subst v
    simp
  | @cons a b x e p ih =>
    rw [Walk.support_cons] at hv
    rw [Walk.length_cons]
    rcases List.mem_cons.mp hv with rfl | h
    · have := dist_le p
      rw [G.dist_comm] at this
      have := (adjacent_levels hc x e).2
      exact ⟨by omega, fun ne => (ne rfl).elim⟩
    · have := (ih h).1
      omega

/- Deficit weight and the desired revenue from a pole chord. -/
noncomputable section

def ticket (C : ℕ → Finset (Sym2 (Fin n))) (e : Sym2 (Fin n)) (i : ℕ) :=
  if e ∈ C i then (1 : ℕ) else 0

def paid (G : SimpleGraph (Fin n)) (T : Finset (Sym2 (Fin n))) (v : Fin n)
    (e : Sym2 (Fin n)) :=
  let a := ticket (chargeSet G T v) e
  7*(a 3 + a 4) + 3*(a 5 + a 6) + a 7 + a 8

def tick (i k : ℕ) : ℕ := if i ≤ k then 1 else 0

/-- Lower bound for a pole chord of cost i. At i=3,...,8 this is
74, 65, 42, 28, 14 and 7, respectively. -/
def want (i : ℕ) :=
  9*tick i 3 + 23*tick i 4 + 14*(tick i 5 + tick i 6) + 7*(tick i 7 + tick i 8)

/-- Sum of the deficit coefficients at thresholds i through eight. -/
def rate (i : ℕ) :=
  7*(tick i 3 + tick i 4) + 3*(tick i 5 + tick i 6) + tick i 7 + tick i 8

end

lemma weight_mono (f g : ℕ → ℕ) (h : ∀ i, f i ≤ g i) :
    7*(f 3 + f 4) + 3*(f 5 + f 6) + f 7 + f 8 ≤
    7*(g 3 + g 4) + 3*(g 5 + g 6) + g 7 + g 8 :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.add_le_add (h 3) (h 4)))
    (Nat.mul_le_mul_left _ (Nat.add_le_add (h 5) (h 6)))) (h 7)) (h 8)

lemma enough_paid {T : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)} {v : Fin n}
    (k : ℕ) (h : ∀ i, k ≤ i → e ∈ chargeSet G T v i) : rate k ≤ paid G T v e := by
  have step (i : ℕ) : tick k i ≤ ticket (chargeSet G T v) e i := by
    unfold tick
    split
    · rename_i hi
      rw [ticket, if_pos (h i hi)]
    · exact Nat.zero_le _
  exact weight_mono _ _ step

lemma route_charge {T : Finset (Sym2 (Fin n))} {a b v : Fin n}
    (p : G.Walk a b) (sub : ∀ e ∈ p.edges, e ∈ T) (adj : G.Adj a b)
    (non : s(a,b) ∉ T) (k : ℕ)
    (bound : ∀ e ∈ (Walk.cons adj.symm p).edges, cost G v e ≤ k) :
    rate k ≤ paid G T v s(a,b) := by
  apply enough_paid k
  intro i hi
  have inside (e) (he : e ∈ (Walk.cons adj.symm p).edges) : e ∈ R G v i := by
    refine mem_filter.mpr ⟨mem_edgeFinset.mpr ?_, (bound e he).trans hi⟩
    induction e using Sym2.ind with
    | _ x y => exact (Walk.cons adj.symm p).adj_of_mem_edges he
  have hmem : s(a,b) ∈ (Walk.cons adj.symm p).edges := by
    rw [Walk.edges_cons, Sym2.eq_swap (a := a)]
    exact List.mem_cons_self
  exact mem_filter.mpr ⟨inside _ hmem, non, a, b, rfl, p, fun e he =>
    mem_inter.mpr ⟨sub e he, inside e (by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ he)⟩⟩

lemma outside_step (hc : G.Connected) (A : Finset (Fin n)) (h : 0 < #A) (small : #A < n) :
    ∃ v ∈ A, ∃ w ∉ A, G.Adj v w := by
  by_contra no
  obtain ⟨v,hv⟩ := card_pos.mp h
  have sub : univ ⊆ A := by
    intro w _
    obtain ⟨p⟩ := hc v w
    exact walk_preserves p A (fun a b e ha => by
      by_contra hb
      exact no ⟨a,ha,b,hb,p.adj_of_mem_edges e⟩) hv
  have := card_le_card sub
  rw [card_univ, Fintype.card_fin] at this
  omega

lemma small_rate {c t : ℕ} (lo : 3 ≤ t) (ht : t ≤ c) (hc : c ≤ 5) :
    want c ≤ t * rate t + rate (t+2) := by
  have : t ≤ 5 := by omega
  interval_cases t <;> interval_cases c <;> decide

lemma mid_rate {c t : ℕ} (lo : 3 ≤ t) (ht : t ≤ c) (hc : 5 < c) (hi : c ≤ 7) :
    want c ≤ t * rate t := by
  have : t ≤ 7 := by omega
  interval_cases t <;> interval_cases c <;> decide

lemma last_rate {t : ℕ} (lo : 3 ≤ t) (hi : t ≤ 8) :
    want 8 ≤ (t-1) * rate t := by
  interval_cases t <;> decide

lemma path_long {T : Finset (Sym2 (Fin n))} {a b : Fin n}
    (p : G.Walk a b) (sub : ∀ e ∈ p.edges, e ∈ T) (adj : G.Adj a b)
    (non : s(a,b) ∉ T) : 3 ≤ p.length + 1 := by
  cases p with
  | nil => exact (adj.ne rfl).elim
  | cons h q =>
    rw [Walk.length_cons]
    cases q with
    | nil => exact (non (sub _ (by simp))).elim
    | cons h' q => rw [Walk.length_cons]; omega

/-- A chord supplies one ticket at every vertex of its fundamental
cycle. A short cycle also supplies one ticket just outside it. Only
vertices within three steps of the root are charged. -/
lemma cycle_revenue (hc : G.Connected) (hn : 6 ≤ n)
    (x : Fin n) (T : Finset (Sym2 (Fin n))) {a b : Fin n}
    (adj : G.Adj a b) (non : s(a,b) ∉ T)
    (low : G.dist x a ≤ G.dist x b) (short : cost G x s(a,b) ≤ 8)
    (tree : ∀ v, ∃ p : G.Walk v x, p.length = G.dist x v ∧ ∀ e ∈ p.edges, e ∈ T) :
    want (cost G x s(a,b)) ≤ ∑ v ∈ B G x 3, paid G T v s(a,b) := by
  obtain ⟨p,hp,sp⟩ := tree a
  obtain ⟨q,hq,sq⟩ := tree b
  let path := (p.append q.reverse).bypass
  let U := path.support.toFinset
  let t := path.length + 1
  let c := cost G x s(a,b)
  have eq : c = G.dist x a + G.dist x b + 1 := rfl
  change c ≤ 8 at short
  change want c ≤ _
  have sub (e) (he : e ∈ path.edges) : e ∈ T := by
    have h := (p.append q.reverse).edges_bypass_subset_edges he
    rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at h
    exact h.elim (sp e) (sq e)
  have tlo : 3 ≤ t := path_long path sub adj non
  have thi : t ≤ c := by
    have h : path.length ≤ (p.append q.reverse).length :=
      (p.append q.reverse).length_bypass_le_length
    rw [Walk.length_append, Walk.length_reverse, hp, hq] at h
    unfold t
    omega
  have card : #U = t := by
    unfold U t
    rw [List.toFinset_card_of_nodup (p.append q.reverse).bypass_isPath.support_nodup,
      Walk.length_support]
  have near (v) (hv : v ∈ U) :
      G.dist x v ≤ G.dist x b ∧ (v ≠ b → G.dist x v ≤ G.dist x a) := by
    have h := (p.append q.reverse).support_bypass_subset_support (List.mem_toFinset.mp hv)
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at h
    have := adjacent_levels hc x adj
    rcases h with h | h
    · have := support_bound hc p h
      omega
    · have := support_bound hc q h
      omega
  have on_cycle (v) (hv : v ∈ U) :
      v ∈ (Walk.cons adj.symm path).support := by
    rw [Walk.support_cons]
    exact List.mem_cons_of_mem _ (List.mem_toFinset.mp hv)
  have charge (V : Finset (Fin n)) (hv : V ⊆ U) :
      #V * rate t ≤ ∑ v ∈ V, paid G T v s(a,b) := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun v hv' => route_charge path sub adj non t ?_
    intro e he
    exact at_vertex hc _ (on_cycle v (hv hv')) e he
  have lev := adjacent_levels hc x adj
  by_cases h₇ : c ≤ 7
  · have covered : U ⊆ B G x 3 := fun v hv => memB.mpr (by have := near v hv; omega)
    have inside := charge U (Subset.rfl)
    rw [card] at inside
    by_cases h₅ : c ≤ 5
    · obtain ⟨v,hv,w,hw,hvw⟩ := outside_step hc U (by omega) (by omega)
      have ext : rate (t+2) ≤ paid G T w s(a,b) :=
        route_charge path sub adj non _ fun e he => at_neighbour hc _ (on_cycle v hv) hvw e he
      have hwB : w ∈ B G x 3 := by
        have := near v hv
        have := adjacent_levels hc x hvw
        exact memB.mpr (by omega)
      refine (small_rate tlo thi h₅).trans ((Nat.add_le_add inside ext).trans ?_)
      rw [Nat.add_comm, ← sum_insert hw (f := fun z => paid G T z s(a,b))]
      exact sum_le_sum_of_subset (insert_subset hwB covered)
    · exact (mid_rate tlo thi (by omega) h₇).trans
        (inside.trans (sum_le_sum_of_subset covered))
  · have h8 : c = 8 := by omega
    have covered : U.erase b ⊆ B G x 3 := by
      intro v hv
      obtain ⟨hne,hv⟩ := mem_erase.mp hv
      have := (near v hv).2 hne
      exact memB.mpr (by omega)
    have last := charge (U.erase b) (erase_subset _ _)
    have hb : b ∈ U := List.mem_toFinset.mpr (Walk.end_mem_support path)
    rw [card_erase_of_mem hb, card] at last
    rw [h8]
    exact (last_rate tlo (by omega)).trans (last.trans (sum_le_sum_of_subset covered))

lemma upper_paid (hg : ConnCubic G) (T P : Finset (Sym2 (Fin n))) (x : Fin n) :
    (∑ e ∈ P, paid G T x e) ≤ loss G x := by
  have cap (i : ℕ) : (∑ e ∈ P, ticket (chargeSet G T x) e i) ≤ W G x i := by
    unfold ticket
    rw [← card_filter]
    exact (card_le_card (fun e h => (mem_filter.mp h).2)).trans (charge_le hg.1 T x i)
  simp only [paid, sum_add_distrib, ← mul_sum]
  exact (weight_mono _ _ cap).trans_eq (weights hg x).2.2

lemma sum_want (G : SimpleGraph (Fin n)) (T : Finset (Sym2 (Fin n))) (x : Fin n) :
    let m := fun i => #(R G x i \ T)
    (∑ e ∈ G.edgeFinset \ T, want (cost G x e)) =
    9*m 3 + 23*m 4 + 14*(m 5 + m 6) + 7*(m 7 + m 8) := by
  intro m
  have eq (i) : (∑ e ∈ G.edgeFinset \ T, tick (cost G x e) i) = m i := by
    unfold tick
    rw [← card_filter]
    unfold m R
    congr 1
    ext e
    simp only [mem_filter, mem_sdiff]
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c⟩,b⟩, fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c⟩,b⟩⟩
  simp only [want, sum_add_distrib, ← mul_sum, eq]

/-- The three alternatives correspond to a full second ball, one
missing vertex, and at least two missing vertices. -/
lemma pole_revenue (hg : ConnCubic G) (hn : 6 ≤ n) (x : Fin n) :
    let l := ∑ v ∈ B G x 3, loss G v
    (E G x 2 = 0 → 7 * E G x 4 ≤ l) ∧
    (1 ≤ E G x 2 → 65 ≤ l) ∧ 37 * E G x 2 ≤ l := by
  intro l
  obtain ⟨T,tree,count⟩ := choose_tree hg.1 x
  let P := G.edgeFinset \ T
  have row (e) (he : e ∈ P) : want (cost G x e) ≤ ∑ v ∈ B G x 3, paid G T v e := by
    by_cases hi : cost G x e ≤ 8
    · induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨h,non⟩ := mem_sdiff.mp he
        have adj : G.Adj a b := mem_edgeFinset.mp h
        rcases le_total (G.dist x a) (G.dist x b) with low | low
        · exact cycle_revenue hg.1 hn x T adj non low hi tree
        · rw [Sym2.eq_swap] at non hi ⊢
          exact cycle_revenue hg.1 hn x T adj.symm non low hi tree
    · have zero (i) (hs : i ≤ 8) : tick (cost G x e) i = 0 := if_neg (by omega)
      simp only [want, zero 3 (by decide), zero 4 (by decide), zero 5 (by decide),
        zero 6 (by decide), zero 7 (by decide), zero 8 (by decide), mul_zero, add_zero, Nat.zero_le]
  have revenue := sum_le_sum row
  rw [sum_comm] at revenue
  have budget := revenue.trans (sum_le_sum (fun v _ => upper_paid hg T P v))
  change (∑ e ∈ G.edgeFinset \ T, want (cost G x e)) ≤ l at budget
  rw [sum_want] at budget
  let m := fun i => #(R G x i \ T)
  have mono (i j : ℕ) (h : i ≤ j) : m i ≤ m j := by
    refine card_le_card fun e he => ?_
    obtain ⟨hin,ho⟩ := mem_sdiff.mp he
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hin
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨h₁,h₂.trans h⟩,ho⟩
  have := mono 3 4 (by decide)
  have := mono 4 5 (by decide)
  have := mono 4 6 (by decide)
  have := mono 4 7 (by decide)
  have := mono 4 8 (by decide)
  have := count 3
  have := count 4
  have := count 5
  have := count 6
  have := count 7
  have := count 8
  obtain ⟨a,b,_⟩ := weights hg x
  dsimp only at budget
  unfold m at *
  omega

lemma near_other (hg : ConnCubic G) (x y : Fin n) (hxy : 7 ≤ G.dist x y) :
    56 ≤ n + E G x 4 + E G y 2 := by
  have h : #(B G x 4) + #(B G y 2) ≤ n := distant_balls hg.1 x y 4 2 hxy
  norm_num only [E, Nat.reducePow, Nat.reduceMul, Nat.reduceSub]
  omega

lemma both_poles (hg : ConnCubic G) (hn : n = 46 ∨ 48 ≤ n) (hd : 7 ≤ G.diam) :
    784 ≤ (∑ v, loss G v) + 14*n + (if n = 46 then 12 else 0) := by
  have : Nonempty (Fin n) := hg.1.nonempty
  obtain ⟨x,y,hxy⟩ := G.exists_dist_eq_diam
  have hh := hd.trans_eq hxy.symm
  have dis : Disjoint (B G x 3) (B G y 3) := by
    rw [Finset.disjoint_left]
    intro z hx hy
    have a := memB.mp hx
    have b := memB.mp hy
    have h := hg.1.dist_triangle (u := x) (v := z) (w := y)
    rw [G.dist_comm (u := z)] at h
    omega
  have tot : (∑ v ∈ B G x 3 ∪ B G y 3, loss G v) ≤ ∑ v, loss G v :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_union dis] at tot
  have hx := near_other hg x y hh
  have hy := near_other hg y x (hh.trans_eq G.dist_comm)
  have a := pole_revenue hg (by omega) x
  have b := pole_revenue hg (by omega) y
  dsimp only at a b
  split <;> omega

lemma loss_identity (hg : ConnCubic G) :
    (∑ x, ∑ y, G.dist x y) + n*83 =
      n*(n*5) + (∑ x, ∑ y, (G.dist x y - 5)) + ∑ x, loss G x := by
  have row (x) : (∑ i ∈ range 5, #(B G x i)) + loss G x = 83 := by
    have zero : B G x 0 = {x} := by
      ext i
      rw [memB, Nat.le_zero, hg.1.dist_eq_zero_iff, mem_singleton, eq_comm]
    have a : #(B G x 2) + 2 ≤ 3 * 2^2 := ball_cap hg x 2
    have b : #(B G x 3) + 2 ≤ 3 * 2^3 := ball_cap hg x 3
    have c : #(B G x 4) + 2 ≤ 3 * 2^4 := ball_cap hg x 4
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_zero, zero, card_singleton, one_ball hg, loss, E, E, E]
    norm_num only [Nat.reducePow, Nat.reduceMul] at a b c
    norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub]
    omega
  have h := sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun x _ => row x)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  unfold B at h
  have := layers G 5
  omega

/-- Cubic diameter-seven penalty. At order 46 this is an ordered
distance sum of at least 6906. At order 48 it is at least 7664. -/
lemma diameter_seven_bound (hg : ConnCubic G) (hn : n = 46 ∨ 48 ≤ n)
    (hd : 7 ≤ G.diam) :
    n*(n*5) + 800 ≤ (∑ x, ∑ y, G.dist x y) + n*97 + (if n = 46 then 12 else 0) := by
  have := loss_identity hg
  have := both_poles hg hn hd
  have := distant_penalty hg 5 0 (by decide) hd
  omega

end CubicDirect.LocalCycle

theorem OMA.solution : OMA.R_minimum_wiener_cubic_diameter_plus_one_R1_H2_R1_H2_R2.H1 := by
  intro n hn G hg hd
  exact CubicDirect.LocalCycle.diameter_seven_bound hg hn hd
