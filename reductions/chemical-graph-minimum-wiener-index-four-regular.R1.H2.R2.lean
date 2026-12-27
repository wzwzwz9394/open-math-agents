import OMAReductions.R_chemical_graph_minimum_wiener_index_four_regular_R1

-- Reduction chemical-graph-minimum-wiener-index-four-regular.R1.H2.R2
-- Credit: @drdedge

/-! Edge rerouting in a potential minimum of total deficit four.

Replace any edge xy by x–u–y through an existing vertex u of degree at
most two. All gains are visible from the original distance matrix, and
an increase is possible only for pairs for which every shortest walk
used xy. Summing the resulting test over directed edges and bounding
their potential savings by the row at u gives an upper bound on the
transmission of u. Counting predecessor edges instead gives a second
bound in terms of distance balls. These bounds and explicit quartic
comparison graphs exclude all orders from 5 through 100.

The previous reduction R1.H2.R1 treated orders through 52. Here the
radial estimates and graph certificates for those orders are independent
so that the two residual hypotheses are restricted to larger orders. -/

namespace OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H2_R2

open SimpleGraph Classical
open OMA.S_chemical_graph_minimum_wiener_index_four_regular

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {u x y : Fin n}

/-- The two endpoints lose a bond and can gain at most one.
Only the vertex through which the edge is rerouted needs spare capacity. -/
private lemma reroute_degree (hc : Chemical G) (hxy : G.Adj x y) (hu : G.degree u ≤ 2)
    (hH : H = G \ edge x y ⊔ edge u x ⊔ edge u y) (w : Fin n) : H.degree w ≤ 4 := by
  have hnew (a b : Fin n) (hab : H.Adj a b) :
      (G.Adj a b ∧ ¬ (edge x y).Adj a b) ∨
        (a = u ∧ (b = x ∨ b = y)) ∨ (b = u ∧ (a = x ∨ a = y)) := by
    rw [hH] at hab
    rcases hab with ((h | h) | h)
    · exact .inl h
    · rcases ((edge_adj u x a b).mp h).1 with h | h
      · exact .inr (.inl ⟨h.1, .inl h.2⟩)
      · exact .inr (.inr ⟨h.2, .inl h.1⟩)
    · rcases ((edge_adj u y a b).mp h).1 with h | h
      · exact .inr (.inl ⟨h.1, .inr h.2⟩)
      · exact .inr (.inr ⟨h.2, .inr h.1⟩)
  rw [← card_neighborFinset_eq_degree]
  by_cases hw : w = u
  · subst w
    have hsub : H.neighborFinset u ⊆ insert x (insert y (G.neighborFinset u)) := by
      intro z hz
      have hadj := (H.mem_neighborFinset _ _).mp hz
      rcases hnew u z hadj with h | h | h
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr h.1))
      · exact Finset.mem_insert.mpr (h.2.imp_right fun hz => Finset.mem_insert.mpr (.inl hz))
      · exact (hadj.ne h.1.symm).elim
    have h1 := Finset.card_insert_le x (insert y (G.neighborFinset u))
    have h2 := Finset.card_insert_le y (G.neighborFinset u)
    rw [card_neighborFinset_eq_degree] at h2
    exact (Finset.card_le_card hsub).trans (by omega)
  by_cases h : w = x ∨ w = y
  · obtain ⟨z, hz, he⟩ : ∃ z, G.Adj w z ∧ (edge x y).Adj w z := by
      rcases h with rfl | rfl
      · exact ⟨y, hxy, (edge_adj ..).mpr ⟨.inl ⟨rfl, rfl⟩, hxy.ne⟩⟩
      · exact ⟨x, hxy.symm, (edge_adj ..).mpr ⟨.inr ⟨rfl, rfl⟩, hxy.ne.symm⟩⟩
    have hsub : H.neighborFinset w ⊆ insert u ((G.neighborFinset w).erase z) := by
      intro a ha
      rcases hnew w a ((H.mem_neighborFinset _ _).mp ha) with h | h | h
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨fun h' => h.2 (h'.symm ▸ he), (G.mem_neighborFinset _ _).mpr h.1⟩)
      · exact (hw h.1).elim
      · exact Finset.mem_insert.mpr (.inl h.1)
    have hz' := (G.mem_neighborFinset _ _).mpr hz
    have hpos := Finset.card_pos.mpr ⟨z, hz'⟩
    have h1 := Finset.card_insert_le u ((G.neighborFinset w).erase z)
    rw [Finset.card_erase_of_mem hz'] at h1
    refine (Finset.card_le_card hsub).trans (h1.trans ?_)
    rw [Nat.sub_add_cancel hpos, card_neighborFinset_eq_degree]
    exact hc.2 w
  · have hsub : H.neighborFinset w ⊆ G.neighborFinset w := by
      intro a ha
      rcases hnew w a ((H.mem_neighborFinset _ _).mp ha) with h' | h' | h'
      · exact (G.mem_neighborFinset _ _).mpr h'.1
      · exact (hw h'.1).elim
      · exact (h h'.2).elim
    exact (Finset.card_le_card hsub).trans ((card_neighborFinset_eq_degree ..).le.trans (hc.2 w))

private lemma reroute_connected (hc : G.Connected)
    (hr : ∀ a b, G.Adj a b → H.Adj a b ∨ (H.Adj u a ∧ H.Adj u b)) : H.Connected := by
  have transfer {a b : Fin n} (p : G.Walk a b) : H.Reachable a b := by
    induction p with
    | nil => exact .refl _
    | cons he _ ih =>
      rcases hr _ _ he with h | h
      · exact h.reachable.trans ih
      · exact h.1.symm.reachable.trans (h.2.reachable.trans ih)
  have := hc.nonempty
  exact ⟨fun a b => (hc a b).elim transfer⟩

private lemma to_hub (h : H.Connected)
    (hr : ∀ a b, G.Adj a b → H.Adj a b ∨ (H.Adj u a ∧ H.Adj u b))
    {a b : Fin n} (p : G.Walk a b) : H.dist u b ≤ H.dist u a + p.length := by
  induction p with
  | nil => exact le_rfl
  | @cons a c b he p ih =>
    have hac : H.dist u c ≤ H.dist u a + 1 := by
      rcases hr _ _ he with h' | h'
      · exact (h.dist_triangle (v := a)).trans (by rw [dist_eq_one_iff_adj.mpr h'])
      · rw [dist_eq_one_iff_adj.mpr h'.2]
        exact Nat.le_add_left _ _
    rw [Walk.length_cons]
    omega

private lemma through_hub (h : H.Connected)
    (hr : ∀ a b, G.Adj a b → H.Adj a b ∨ (H.Adj u a ∧ H.Adj u b))
    {a b : Fin n} (p : G.Walk a b) : H.dist a b ≤ p.length + 1 := by
  induction p with
  | nil => simp
  | @cons a c b he p ih =>
    rw [Walk.length_cons]
    rcases hr _ _ he with h' | h'
    · have ht := h.dist_triangle (u := a) (v := c) (w := b)
      rw [dist_eq_one_iff_adj.mpr h'] at ht
      omega
    · have ht := h.dist_triangle (u := a) (v := u) (w := b)
      have hu := to_hub h hr p
      rw [dist_eq_one_iff_adj.mpr h'.2] at hu
      rw [dist_eq_one_iff_adj.mpr h'.1.symm] at ht
      omega

private lemma hub_bound (hc : G.Connected) (h : H.Connected)
    (hr : ∀ a b, G.Adj a b → H.Adj a b ∨ (H.Adj u a ∧ H.Adj u b))
    (hx : H.Adj u x) (hy : H.Adj u y) (t : Fin n) :
    H.dist u t ≤ min (G.dist u t) (1 + min (G.dist x t) (G.dist y t)) := by
  have bound (s : Fin n) : H.dist u t ≤ H.dist u s + G.dist s t := by
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist s t
    exact hp ▸ to_hub h hr p
  refine le_min ?_ ?_
  · simpa using bound u
  · rw [min_def]
    split
    · simpa only [dist_eq_one_iff_adj.mpr hx] using bound x
    · simpa only [dist_eq_one_iff_adj.mpr hy] using bound y

/-- Inserting u into x–y has a cost of at most one only when every shortest
walk used that edge. New routes through u can instead shorten the distance. -/
private lemma distance_bound (hc : G.Connected) (h : H.Connected)
    (hr : ∀ a b, G.Adj a b → H.Adj a b ∨ (H.Adj u a ∧ H.Adj u b))
    (hx : H.Adj u x) (hy : H.Adj u y) (hbase : G \ edge x y ≤ H) (s t : Fin n) :
    let f := fun z => min (G.dist u z) (1 + min (G.dist x z) (G.dist y z))
    let survives := ∃ p : (G \ edge x y).Walk s t, p.length = G.dist s t
    H.dist s t ≤ min (G.dist s t + if survives then 0 else 1) (f s + f t) := by
  intro f survives
  refine le_min ?_ ?_
  · split
    · next hsurv =>
        obtain ⟨p, hp⟩ := hsurv
        exact ((p.reachable.dist_anti hbase).trans (dist_le p)).trans_eq hp
    · obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist s t
      rw [← hp]
      exact through_hub h hr p
  · have hs := hub_bound hc h hr hx hy s
    rw [SimpleGraph.dist_comm (G := H) (u := u) (v := s)] at hs
    exact (h.dist_triangle (v := u)).trans (Nat.add_le_add hs (hub_bound hc h hr hx hy t))

private lemma balance {a b c : ℕ} {p : Prop}
    (h : a ≤ min (b + if p then 0 else 1) c) :
    a + (b - c) ≤ b + if ¬ p ∧ b < c then 1 else 0 := by
  by_cases hp : p
  · simp [hp] at h ⊢
    omega
  · simp [hp] at h ⊢
    split <;> omega


open Finset

/-- The distance sum is even. Working with this exact identity keeps the edge
test sharp after summation over all darts. -/
private lemma twice_wiener (G : SimpleGraph (Fin n)) :
    2 * wiener G = ∑ s, ∑ t, G.dist s t := by
  let f (s t : Fin n) := if s < t then G.dist s t else 0
  have hp (s t) : G.dist s t = f s t + f t s := by
    rcases lt_trichotomy s t with h | h | h
    · simp [f, h, h.not_gt]
    · simp [f, h]
    · simp [f, h, h.not_gt, SimpleGraph.dist_comm (G := G) (u := s) (v := t)]
  have hs : (∑ s, ∑ t, G.dist s t) = 2 * ∑ s, ∑ t, f s t := by
    simp_rw [hp, sum_add_distrib]
    rw [sum_comm (f := fun s t => f t s), two_mul]
  unfold wiener
  rw [hs, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private lemma minimal_reroute (hc : Chemical G) (hu : G.degree u ≤ 2)
    (hm : ∀ H : SimpleGraph (Fin n), Chemical H → wiener G ≤ wiener H)
    (hxy : G.Adj x y) (hux : u ≠ x) (huy : u ≠ y) :
    let f := fun z => min (G.dist u z) (1 + min (G.dist x z) (G.dist y z))
    let survives := fun s t => ∃ p : (G \ edge x y).Walk s t, p.length = G.dist s t
    (∑ s, ∑ t, (G.dist s t - (f s + f t))) ≤
      ∑ s, ∑ t, if ¬ survives s t ∧ G.dist s t < f s + f t then 1 else 0 := by
  let H := G \ edge x y ⊔ edge u x ⊔ edge u y
  have hx : H.Adj u x := Or.inl (Or.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl, rfl⟩, hux⟩))
  have hy : H.Adj u y := Or.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl, rfl⟩, huy⟩)
  have hbase : G \ edge x y ≤ H := le_sup_left.trans le_sup_left
  have hr (a b : Fin n) (he : G.Adj a b) : H.Adj a b ∨ (H.Adj u a ∧ H.Adj u b) := by
    by_cases h : (edge x y).Adj a b
    · rcases ((edge_adj ..).mp h).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr ⟨hx, hy⟩
      · exact .inr ⟨hy, hx⟩
    · exact .inl (hbase ⟨he, h⟩)
  have h := reroute_connected hc.1 hr
  have hw := hm H ⟨h, reroute_degree hc hxy hu rfl⟩
  let f := fun z => min (G.dist u z) (1 + min (G.dist x z) (G.dist y z))
  let survives := fun s t => ∃ p : (G \ edge x y).Walk s t, p.length = G.dist s t
  have hcost (s t : Fin n) :
      H.dist s t + (G.dist s t - (f s + f t)) ≤
        G.dist s t + if ¬ survives s t ∧ G.dist s t < f s + f t then 1 else 0 := by
    exact balance (p := survives s t) (distance_bound hc.1 h hr hx hy hbase s t)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun s _ =>
      Finset.sum_le_sum (s := Finset.univ) fun t _ => hcost s t
  simp only [Finset.sum_add_distrib] at hs
  rw [← twice_wiener H, ← twice_wiener G] at hs
  change (∑ s, ∑ t, (G.dist s t - (f s + f t))) ≤
      ∑ s, ∑ t, if ¬ survives s t ∧ G.dist s t < f s + f t then 1 else 0
  omega

/-- For any rerouting the prospective distance savings are at most the
number of ordered pairs whose shortest walks all need the deleted edge
and for which the new route via u is longer. -/
private lemma minimal_gain (hc : Chemical G) (hu : G.degree u ≤ 2)
    (hm : ∀ H : SimpleGraph (Fin n), Chemical H → wiener G ≤ wiener H) (d : G.Dart) :
    let f := fun z => min (G.dist u z) (1 + min (G.dist d.fst z) (G.dist d.snd z))
    let survives := fun s t => ∃ p : (G.deleteEdges {d.edge}).Walk s t, p.length = G.dist s t
    (∑ s, ∑ t, (G.dist s t - (f s + f t))) ≤
      ∑ s, ∑ t, if ¬ survives s t ∧ G.dist s t < f s + f t then 1 else 0 := by
  intro f survives
  by_cases h : u = d.fst ∨ u = d.snd
  · have hf (t : Fin n) : G.dist u t ≤ f t := by
      apply le_min le_rfl
      rcases h with h | h
      · rw [h]
        have ht := hc.1.dist_triangle (u := d.fst) (v := d.snd) (w := t)
        rw [dist_eq_one_iff_adj.mpr d.adj] at ht
        omega
      · rw [h]
        have ht := hc.1.dist_triangle (u := d.snd) (v := d.fst) (w := t)
        rw [dist_eq_one_iff_adj.mpr d.adj.symm] at ht
        omega
    refine sum_le_sum fun s _ => sum_le_sum fun t _ => ?_
    have hst := hc.1.dist_triangle (u := s) (v := u) (w := t)
    rw [SimpleGraph.dist_comm (G := G) (u := s) (v := u)] at hst
    rw [Nat.sub_eq_zero_of_le (hst.trans (Nat.add_le_add (hf s) (hf t)))]
    exact Nat.zero_le _
  exact minimal_reroute hc hu hm d.adj (fun e => h (.inl e)) (fun e => h (.inr e))

/-- Compare both ordered copies of the row for u. -/
private lemma row_saving (G : SimpleGraph (Fin n)) (u : Fin n) (f : Fin n → ℕ) (hu : f u = 0) :
    2 * (∑ t, G.dist u t) ≤ (∑ s, ∑ t, (G.dist s t - (f s + f t))) + 2 * (∑ t, f t) := by
  have point (s t : Fin n) :
      (if s = u then G.dist u t else 0) + (if t = u then G.dist u s else 0) ≤
      G.dist s t - (f s + f t) + (if s = u then f t else 0) + (if t = u then f s else 0) := by
    by_cases hs : s = u
    · subst s
      simp [hu]
      omega
    by_cases ht : t = u
    · subst t
      rw [SimpleGraph.dist_comm (G := G) (u := s) (v := u)]
      simp [hu, hs]
      omega
    simp [hs, ht]
  have h := sum_le_sum (s := univ) fun s _ => sum_le_sum (s := univ) fun t _ => point s t
  simp only [sum_add_distrib] at h
  rw [sum_comm (f := fun s t => if s = u then G.dist u t else 0),
      sum_comm (f := fun s t => if s = u then f t else 0)] at h
  simpa [two_mul, add_assoc] using h

/-- Count each lost route at most twice per edge of a fixed geodesic,
once for each orientation of the edge. -/
private lemma lost_routes (hc : G.Connected) (s t : Fin n) :
    (∑ d : G.Dart, if ¬ ∃ q : (G.deleteEdges {d.edge}).Walk s t, q.length = G.dist s t
      then 1 else 0) ≤ 2 * G.dist s t := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist s t
  have hsub : (univ.filter fun d : G.Dart =>
      ¬ ∃ q : (G.deleteEdges {d.edge}).Walk s t, q.length = G.dist s t) ⊆
      p.edges.toFinset.biUnion (fun e => univ.filter fun d : G.Dart => d.edge = e) := by
    intro d hd
    have hmem : d.edge ∈ p.edges := by
      by_contra hm
      apply (mem_filter.mp hd).2
      exact ⟨p.toDeleteEdge d.edge hm, (p.length_transfer _).trans hp⟩
    exact mem_biUnion.mpr ⟨_, List.mem_toFinset.mpr hmem, mem_filter.mpr ⟨mem_univ d, rfl⟩⟩
  rw [← sum_filter, ← card_eq_sum_ones]
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc
    _ = ∑ _ ∈ p.edges.toFinset, 2 := sum_congr rfl fun e he =>
        G.dart_edge_fiber_card e (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
    _ = 2 * p.edges.toFinset.card := by simp [mul_comm]
    _ ≤ 2 * G.dist s t := Nat.mul_le_mul_left _ (by simpa [hp] using p.edges.toFinset_card_le)

private lemma cost_bound (G : SimpleGraph (Fin n)) (u : Fin n) (d : G.Dart) :
    let f := fun z => min (G.dist u z) (1 + min (G.dist d.fst z) (G.dist d.snd z))
    let survives := fun s t => ∃ p : (G.deleteEdges {d.edge}).Walk s t, p.length = G.dist s t
    (∑ s, ∑ t, if ¬ survives s t ∧ G.dist s t < f s + f t then 1 else 0) ≤
      ∑ s, ∑ t, if s ≠ u ∧ t ≠ u ∧ ¬ survives s t then 1 else 0 := by
  intro f survives
  have hf (z) : f z ≤ G.dist u z := min_le_left _ _
  have hfu : f u = 0 := by simpa using hf u
  have hcost (s t) : (if ¬ survives s t ∧ G.dist s t < f s + f t then 1 else 0) ≤
      (if s ≠ u ∧ t ≠ u ∧ ¬ survives s t then 1 else 0) := by
    split
    · next hp =>
      have hs : s ≠ u := by
        rintro rfl
        have h := hf t
        omega
      have ht : t ≠ u := by
        rintro rfl
        have h := hf s
        have hcomm := SimpleGraph.dist_comm (G := G) (u := s) (v := t)
        omega
      rw [if_pos ⟨hs, ht, hp.1⟩]
    · exact Nat.zero_le _
  exact sum_le_sum fun s _ => sum_le_sum fun t _ => hcost s t

private lemma total_loss (hc : G.Connected) (u : Fin n) :
    (∑ d : G.Dart, ∑ s, ∑ t,
        if s ≠ u ∧ t ≠ u ∧ ¬ ∃ p : (G.deleteEdges {d.edge}).Walk s t, p.length = G.dist s t
        then 1 else 0) + 4 * (∑ t, G.dist u t) ≤ 2 * (∑ s, ∑ t, G.dist s t) := by
  have pair (s t : Fin n) :
      (∑ d : G.Dart, if s ≠ u ∧ t ≠ u ∧
          ¬ ∃ p : (G.deleteEdges {d.edge}).Walk s t, p.length = G.dist s t then 1 else 0) +
        (if s = u then 2 * G.dist u t else 0) + (if t = u then 2 * G.dist u s else 0) ≤
        2 * G.dist s t := by
    by_cases hs : s = u
    · subst s
      by_cases ht : t = u <;> simp [ht]
    by_cases ht : t = u
    · subst t
      simp [hs, SimpleGraph.dist_comm (G := G) (u := s) (v := u)]
    simpa [hs, ht] using lost_routes hc s t
  have hs := sum_le_sum (s := univ) fun s _ => sum_le_sum (s := univ) fun t _ => pair s t
  simp only [sum_add_distrib] at hs
  rw [sum_comm (f := fun s t => if s = u then 2 * G.dist u t else 0)] at hs
  simp only [sum_ite_eq', mem_univ, if_true, ← mul_sum] at hs
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset G.Dart)) (t := (univ : Finset (Fin n)))]
  omega

/-- A condition solely on the old distance matrix after charging the losses
of each ordered pair to at most two darts per step of a shortest walk. -/
private lemma sum_gain (hc : Chemical G) (hu : G.degree u ≤ 2)
    (hm : ∀ H : SimpleGraph (Fin n), Chemical H → wiener G ≤ wiener H) :
    (∑ d : G.Dart,
      let f := fun z => min (G.dist u z) (1 + min (G.dist d.fst z) (G.dist d.snd z))
      ∑ s, ∑ t, (G.dist s t - (f s + f t))) + 4 * (∑ t, G.dist u t) ≤
      2 * (∑ s, ∑ t, G.dist s t) := by
  refine le_trans (Nat.add_le_add_right ?_ _) (total_loss hc.1 u)
  exact sum_le_sum fun d _ => (minimal_gain hc hu hm d).trans (cost_bound G u d)

/-- At each vertex other than t at least one incident edge heads towards t.
Counting that one extra unit is material for the uniform bound. -/
private lemma dart_bound (hc : G.Connected) (u t x : Fin n) :
    (∑ d : G.Dart with d.fst = x,
      min (G.dist u t) (1 + min (G.dist d.fst t) (G.dist d.snd t))) +
      (if x = t then 0 else 1) ≤ G.degree x * (1 + G.dist x t) := by
  let f := fun d : G.Dart => min (G.dist u t) (1 + min (G.dist d.fst t) (G.dist d.snd t))
  let E := univ.filter fun d : G.Dart => d.fst = x
  have hle (d : G.Dart) (hd : d ∈ E) : f d ≤ 1 + G.dist x t := by
    have h : d.fst = x := (mem_filter.mp hd).2
    exact (min_le_right _ _).trans (Nat.add_le_add_left (by rw [h]; exact min_le_left _ _) _)
  have hsum : (∑ _ ∈ E, (1 + G.dist x t)) = G.degree x * (1 + G.dist x t) := by
    rw [sum_const, smul_eq_mul, G.dart_fst_fiber_card_eq_degree]
  rw [← hsum]
  split
  · exact sum_le_sum hle
  · next h =>
    refine Nat.succ_le_of_lt (sum_lt_sum hle ?_)
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x t
    cases p with
    | nil => exact (h rfl).elim
    | @cons _ y _ he q =>
      let d : G.Dart := ⟨(x, y), he⟩
      refine ⟨d, mem_filter.mpr ⟨mem_univ d, rfl⟩, ?_⟩
      have hy : G.dist d.snd t < G.dist x t := by
        rw [← hp, Walk.length_cons]
        exact Nat.lt_succ_of_le (dist_le q)
      exact lt_of_le_of_lt (min_le_right _ _) (Nat.add_lt_add_left
        (lt_of_le_of_lt (min_le_right _ _) hy) _)

private lemma vertex_budget (hc : Chemical G) (hu : G.degree u ≤ 2)
    (hcl : ∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b)
    (t x : Fin n) :
    G.degree x * (1 + G.dist x t) + (4 - G.degree x) * G.dist u t +
      (if x = u then 4 - G.degree u else 0) ≤ 4 * (1 + G.dist x t) := by
  by_cases hx : x = u
  · subst x
    have heq := congrArg (fun m => m * G.dist u t) (Nat.add_sub_of_le (show G.degree u ≤ 4 by omega))
    rw [if_pos rfl, Nat.mul_add, Nat.mul_one]
    simp only [add_mul] at heq
    omega
  rw [if_neg hx, add_zero]
  have hdeg := hc.2 x
  rcases hdeg.eq_or_lt with h | h
  · rw [h]
    simp
  · have hdist := hc.1.dist_triangle (u := u) (v := x) (w := t)
    rw [dist_eq_one_iff_adj.mpr (hcl u x (by omega) h (Ne.symm hx))] at hdist
    apply le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hdist) _)
    rw [← add_mul, Nat.add_sub_of_le hdeg]

private lemma sum_spokes (hc : Chemical G) (hu : G.degree u ≤ 2)
    (hcl : ∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b)
    (hdef : (∑ x, (4 - G.degree x)) = 4) (t : Fin n) :
    (∑ d : G.Dart, min (G.dist u t) (1 + min (G.dist d.fst t) (G.dist d.snd t))) +
      n + 4 * G.dist u t + (4 - G.degree u) +
      (if t = u then 4 * (∑ z, G.dist u z) + 3 * n + G.degree u - 3 else 0) ≤
      1 + 4 * (n + ∑ x, G.dist x t) := by
  by_cases ht : t = u
  · subst t
    have hsum : (∑ x, G.dist x u) = ∑ x, G.dist u x :=
      sum_congr rfl fun _ _ => SimpleGraph.dist_comm
    simp [hsum]
    have hn : 0 < n := Nat.zero_lt_of_lt u.isLt
    omega
  have h1 := sum_le_sum (s := univ) fun x _ => dart_bound hc.1 u t x
  have h2 := sum_le_sum (s := univ) fun x _ => vertex_budget hc hu hcl t x
  rw [sum_add_distrib, sum_fiberwise] at h1
  have hcount : (∑ x : Fin n, if x = t then 0 else 1) + 1 = n := by
    have aux := sum_congr (s₁ := univ) (s₂ := univ) rfl
      (fun (x : Fin n) _ => show (if x = t then 0 else 1) + (if x = t then 1 else 0) = (1 : ℕ)
        by split <;> rfl)
    simpa [sum_add_distrib] using aux
  simp only [sum_add_distrib, ← sum_mul, hdef, sum_ite_eq', mem_univ, if_true, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
  rw [if_neg ht]
  omega

/-- A necessary upper bound on the transmission of any vertex with room
for two bonds in a minimum-Wiener graph of total deficiency four. -/
private lemma transmission (hc : Chemical G) (hu : G.degree u ≤ 2)
    (hcl : ∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b)
    (hdef : (∑ x, (4 - G.degree x)) = 4)
    (hm : ∀ H : SimpleGraph (Fin n), Chemical H → wiener G ≤ wiener H) :
    (4 * n + 6) * (∑ t, G.dist u t) + n * (6 - G.degree u) + G.degree u ≤
      5 * (∑ s, ∑ t, G.dist s t) + 3 * (n * n) + 3 := by
  have hd : Fintype.card G.Dart + 4 = 4 * n := by
    rw [G.dart_card_eq_sum_degrees, ← hdef, ← sum_add_distrib]
    calc
      _ = ∑ _ : Fin n, 4 := sum_congr rfl fun x _ => Nat.add_sub_of_le (hc.2 x)
      _ = _ := by simp [hdef, mul_comm]
  have h1 := sum_le_sum (s := univ) fun (d : G.Dart) _ => row_saving G u
    (fun z => min (G.dist u z) (1 + min (G.dist d.fst z) (G.dist d.snd z))) (by simp)
  have h2 := sum_gain hc hu hm
  dsimp only at h2
  have h3 := sum_le_sum (s := univ) fun t _ => sum_spokes hc hu hcl hdef t
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum] at h1
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    sum_ite_eq', mem_univ, if_true, ← mul_sum] at h3
  rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset G.Dart)),
      sum_comm (f := fun t x => G.dist x t)] at h3
  have ht := congrArg (fun k => k * (∑ t, G.dist u t)) hd
  simp only [add_mul, mul_assoc] at ht
  rw [mul_left_comm] at h1
  rw [add_mul, mul_assoc, show 6 - G.degree u = 4 - G.degree u + 2 by omega, mul_add]
  have hn : 0 < n := Nat.zero_lt_of_lt u.isLt
  omega

/-- At a contact x with a regular vertex y, the other neighbors have
total deficit 4 − (4 − deg x) = deg x. One of them has at least two
units, since y accounts for none. -/
private lemma another_low (hcl : ∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b)
    (hdef : (∑ z, (4 - G.degree z)) = 4) (hx : G.degree x < 4)
    (hxy : G.Adj x y) (hy : 4 ≤ G.degree y) : ∃ u, x ≠ u ∧ G.degree u ≤ 2 := by
  by_contra! h
  have hloc (z : Fin n) : (4 - G.degree z) + (if z = y then 1 else 0) ≤
      (if z = x then 4 - G.degree x else 0) + (if z ∈ G.neighborFinset x then 1 else 0) := by
    by_cases hz : z = y
    · subst z
      rw [if_pos rfl, if_pos ((G.mem_neighborFinset _ _).mpr hxy)]
      omega
    rw [if_neg hz]
    by_cases hxz : z = x
    · subst z
      rw [if_pos rfl]
      omega
    have hlow := h z (Ne.symm hxz)
    by_cases hd : G.degree z < 4
    · rw [if_pos ((G.mem_neighborFinset _ _).mpr (hcl x z hx hd (Ne.symm hxz)))]
      omega
    · omega
  have ht := sum_le_sum (s := univ) fun z _ => hloc z
  have hcount : (∑ z, if z ∈ G.neighborFinset x then 1 else 0) = G.degree x := by
    rw [← sum_filter, ← card_eq_sum_ones, filter_mem_eq_inter, univ_inter, card_neighborFinset_eq_degree]
  simp only [sum_add_distrib, hdef, hcount, sum_ite_eq', mem_univ, if_true] at ht
  omega

private lemma low_vertex (hn : 5 ≤ n) (hc : Chemical G)
    (hcl : ∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b)
    (hdef : (∑ z, (4 - G.degree z)) = 4) : ∃ u, G.degree u ≤ 2 := by
  obtain ⟨a, ha⟩ : ∃ a, G.degree a < 4 := by
    by_contra! h
    have ht := sum_eq_zero (s := univ) (f := fun z => 4 - G.degree z)
      fun z _ => Nat.sub_eq_zero_of_le (h z)
    omega
  obtain ⟨b, hb⟩ : ∃ b, 4 ≤ G.degree b := by
    by_contra! h
    have ht := sum_le_sum (s := univ) (f := fun _ : Fin n => 1) (g := fun z => 4 - G.degree z)
      fun z _ => show 1 ≤ 4 - G.degree z from Nat.sub_pos_of_lt (h z)
    simp [hdef] at ht
    omega
  obtain ⟨p⟩ := hc.1 a b
  induction p with
  | nil => omega
  | @cons a c b he p ih =>
    rcases lt_or_ge (G.degree c) 4 with h | h
    · exact ih h hb
    · obtain ⟨u, _, hu⟩ := another_low hcl hdef ha he h
      exact ⟨u, hu⟩

private lemma dart_reverse (G : SimpleGraph (Fin n)) (f : G.Dart → ℕ) :
    (∑ d : G.Dart, f d.symm) = ∑ d, f d :=
  Equiv.sum_comp (Dart.symm_involutive.toPerm : G.Dart ≃ G.Dart) f

/-- For each vertex other than t take both orientations of an edge one step
closer to t. No edge can be used for two different vertices. -/
private lemma predecessor_sum (hc : G.Connected) (t : Fin n) (p : ℕ → ℕ) :
    2 * (∑ x ∈ univ.erase t, p (G.dist x t)) ≤
      ∑ d : G.Dart, p (1 + min (G.dist d.fst t) (G.dist d.snd t)) := by
  let q := fun d : G.Dart => if G.dist d.fst t = 1 + G.dist d.snd t then p (G.dist d.fst t) else 0
  have step (x : Fin n) (hx : x ∈ univ.erase t) :
      p (G.dist x t) ≤ ∑ d : G.Dart with d.fst = x, q d := by
    obtain ⟨r, hr⟩ := hc.exists_walk_length_eq_dist x t
    cases r with
    | nil => exact (notMem_erase _ _ hx).elim
    | @cons _ y _ he r =>
      let d : G.Dart := ⟨(x, y), he⟩
      have hy : G.dist x t = 1 + G.dist y t := by
        have ht := hc.dist_triangle (u := x) (v := y) (w := t)
        rw [dist_eq_one_iff_adj.mpr he] at ht
        rw [Walk.length_cons] at hr
        have := dist_le r
        omega
      have hq : q d = p (G.dist x t) := if_pos hy
      exact hq.ge.trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ d, rfl⟩))
  have hsum : (∑ x ∈ univ.erase t, p (G.dist x t)) ≤ ∑ d, q d := by
    refine (sum_le_sum step).trans ?_
    rw [← sum_fiberwise (univ : Finset G.Dart) (fun d : G.Dart => d.fst) q]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  refine (Nat.mul_le_mul_left 2 hsum).trans ?_
  rw [two_mul]
  have hrev := dart_reverse G q
  nth_rw 2 [← hrev]
  rw [← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  change (if G.dist d.fst t = 1 + G.dist d.snd t then p (G.dist d.fst t) else 0) +
    (if G.dist d.snd t = 1 + G.dist d.fst t then p (G.dist d.snd t) else 0) ≤ _
  split
  · next h =>
    rw [if_neg (by omega), add_zero, min_eq_right (by omega), h]
  · rw [zero_add]
    split
    · next h => rw [min_eq_left (by omega), h]
    · exact Nat.zero_le _

private lemma gain_orientation {a b c d m : ℕ} (h₁ : m ≤ a + b) (h₂ : m ≤ c + d) :
    m - (a + d) + (m - (b + c)) ≤ m - (min a c + min b d) := by
  omega

private lemma both_gains (hc : G.Connected) (u : Fin n) (d : G.Dart) :
    let r := fun z => 1 + min (G.dist d.fst z) (G.dist d.snd z)
    let f := fun z => min (G.dist u z) (r z)
    2 * (∑ s, ∑ t, (G.dist s t - (G.dist u s + r t))) ≤
      ∑ s, ∑ t, (G.dist s t - (f s + f t)) := by
  intro r f
  have hp (z) : G.dist d.fst z ≤ r z := by
    have hd := hc.dist_triangle (u := d.fst) (v := d.snd) (w := z)
    rw [dist_eq_one_iff_adj.mpr d.adj] at hd
    dsimp only [r]
    omega
  have via (z s t) : G.dist s t ≤ G.dist z s + G.dist z t := by
    rw [SimpleGraph.dist_comm (G := G) (u := z) (v := s)]
    exact hc.dist_triangle
  have hst (s t) : G.dist s t - (G.dist u s + r t) + (G.dist t s - (G.dist u t + r s)) ≤
      G.dist s t - (f s + f t) := by
    rw [SimpleGraph.dist_comm (G := G) (u := t) (v := s)]
    exact gain_orientation (via u s t) ((via d.fst s t).trans (Nat.add_le_add (hp s) (hp t)))
  have h := sum_le_sum (s := univ) fun s _ => sum_le_sum (s := univ) fun t _ => hst s t
  simp only [sum_add_distrib] at h
  rw [sum_comm (f := fun s t => G.dist t s - (G.dist u t + r s)), ← two_mul] at h
  exact h

/-- Sum over the predecessor edges for t. The factor four comes from
reversing each dart, and from interchanging s and t. -/
private lemma radial_gain (hc : Chemical G) (hu : G.degree u ≤ 2)
    (hm : ∀ H : SimpleGraph (Fin n), Chemical H → wiener G ≤ wiener H) :
    (∑ s, ∑ t, ∑ x ∈ univ.erase t, (G.dist s t - (G.dist u s + G.dist x t))) +
      (∑ t, G.dist u t) ≤ wiener G := by
  have hp := sum_le_sum (s := univ) fun s _ => sum_le_sum (s := univ) fun t _ =>
    predecessor_sum hc.1 t (fun k => G.dist s t - (G.dist u s + k))
  simp only [← mul_sum] at hp
  simp_rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset G.Dart))] at hp
  have hg := sum_le_sum (s := univ) fun d _ => both_gains hc.1 u d
  have hb := sum_gain hc hu hm
  dsimp only at hg hb
  rw [← mul_sum] at hg
  rw [← twice_wiener G] at hb
  omega

variable {b : Fin n → ℕ → ℕ}

private lemma first_ball (hc : G.Connected) (s : Fin n) :
    (univ.filter fun t => G.dist t s ≤ 1) = insert s (G.neighborFinset s) := by
  ext t
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_neighborFinset]
  rw [← hc.dist_eq_zero_iff, SimpleGraph.adj_comm (u := s), ← dist_eq_one_iff_adj]
  omega

private lemma first_size (hc : G.Connected)
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0) (t : Fin n) :
    b t 1 = G.degree t + 1 := by
  rw [hb, ← sum_filter, ← card_eq_sum_ones, first_ball hc t, card_insert_of_notMem]
  · rw [card_neighborFinset_eq_degree]
  · simp

/-- Count two orientations of every predecessor edge. Edges internal to
the ball at radius r are counted in both radii. -/
private lemma ball_growth (hc : Chemical G)
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0) (t : Fin n) (r : ℕ) :
    b t (r + 1) + (∑ x with G.dist x t ≤ r, (4 - G.degree x)) ≤
      3 * b t r + 2 := by
  let p := fun m : ℕ => (if m ≤ r then 1 else 0) + (if m ≤ r + 1 then 1 else 0)
  let q := fun d : G.Dart => if G.dist d.fst t ≤ r then 1 else 0
  have he (d : G.Dart) : p (1 + min (G.dist d.fst t) (G.dist d.snd t)) ≤ q d + q d.symm := by
    have hxy := hc.1.dist_triangle (u := d.fst) (v := d.snd) (w := t)
    have hyx := hc.1.dist_triangle (u := d.snd) (v := d.fst) (w := t)
    rw [dist_eq_one_iff_adj.mpr d.adj] at hxy
    rw [dist_eq_one_iff_adj.mpr d.adj.symm] at hyx
    change _ ≤ (if G.dist d.fst t ≤ r then 1 else 0) + (if G.dist d.snd t ≤ r then 1 else 0)
    dsimp only [p]
    split_ifs <;> omega
  have hsum := (predecessor_sum hc.1 t p).trans (sum_le_sum fun d _ => he d)
  rw [sum_add_distrib (s := (univ : Finset G.Dart)), dart_reverse G q] at hsum
  have hvol : (∑ x ∈ univ.erase t, p (G.dist x t)) + 2 = b t r + b t (r + 1) := by
    have h := sum_erase_add univ (fun x => p (G.dist x t)) (mem_univ t)
    rw [hb, hb]
    simpa [p, sum_add_distrib] using h
  have hdeg : (∑ d, q d) + (∑ x with G.dist x t ≤ r, (4 - G.degree x)) = 4 * b t r := by
    rw [← sum_fiberwise (univ : Finset G.Dart) (fun d : G.Dart => d.fst) q, sum_filter,
        hb, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have hx : (∑ d : G.Dart with d.fst = x, q d) =
        (if G.dist x t ≤ r then G.degree x else 0) := by
      calc
        _ = ∑ d : G.Dart with d.fst = x, (if G.dist x t ≤ r then 1 else 0) := by
          refine sum_congr rfl fun d hd => ?_
          dsimp only [q]
          rw [(mem_filter.mp hd).2]
        _ = _ := by split <;> simp [G.dart_fst_fiber_card_eq_degree]
    rw [hx]
    split
    · simpa using Nat.add_sub_of_le (hc.2 x)
    · simp
  omega

private lemma ball_caps (hc : Chemical G)
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0) (t : Fin n) :
    b t 2 ≤ 17 ∧ b t 3 ≤ 3 * b t 2 + 2 := by
  have h1 := ball_growth hc hb t 1
  have h2 := ball_growth hc hb t 2
  rw [first_size hc.1 hb, one_add_one_eq_two] at h1
  rw [show 2 + 1 = (3 : ℕ) by rfl] at h2
  have := hc.2 t
  omega

/-- The closed neighborhood of a vertex u with spare valence contains
the entire deficient clique. Each neighbor sees it within two steps. -/
private lemma local_balls (hc : Chemical G) (hu : G.degree u ≤ 2)
    (hcl : ∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b)
    (hdef : (∑ z, (4 - G.degree z)) = 4)
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0) :
    b u 2 ≤ 3 * G.degree u + 1 ∧ b u 3 + 2 ≤ 3 * b u 2 ∧ b u 4 + 2 ≤ 3 * b u 3 ∧
    (∑ s ∈ G.neighborFinset u, b s 2) ≤ G.degree u * (9 + G.degree u) ∧
    (∑ s ∈ G.neighborFinset u, b s 3) + 2 * G.degree u ≤
      3 * (∑ s ∈ G.neighborFinset u, b s 2) ∧
    ∀ s ∈ G.neighborFinset u, b s 4 + 2 ≤ 3 * b s 3 := by
  have cover (t : Fin n) (r : ℕ) (ht : G.dist u t + 1 ≤ r) :
      (∑ x with G.dist x t ≤ r, (4 - G.degree x)) = 4 := by
    refine Eq.trans (sum_subset (subset_univ _) ?_) hdef
    intro x _ hx
    have hne : x ≠ u := by
      rintro rfl
      exact hx (mem_filter.mpr ⟨mem_univ _, by omega⟩)
    have hlt : ¬ G.degree x < 4 := by
      intro h
      have hdist := hc.1.dist_triangle (u := x) (v := u) (w := t)
      rw [dist_eq_one_iff_adj.mpr (hcl x u h (by omega) hne)] at hdist
      exact hx (mem_filter.mpr ⟨mem_univ x, by omega⟩)
    omega
  have hu1 := cover u 1 (by simp)
  have hu2 := ball_growth hc hb u 1
  have hu3 := ball_growth hc hb u 2
  rw [hu1, first_size hc.1 hb, one_add_one_eq_two] at hu2
  rw [cover u 2 (by simp), show 2 + 1 = (3 : ℕ) by rfl] at hu3
  have hu4 := ball_growth hc hb u 3
  rw [cover u 3 (by simp), show 3 + 1 = (4 : ℕ) by rfl] at hu4
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
  · have hx (s : Fin n) (hs : s ∈ G.neighborFinset u) :
        b s 2 + 4 * (4 - G.degree s) ≤ 13 + G.degree u := by
      have h := ball_growth hc hb s 1
      rw [first_ball hc.1, first_size hc.1 hb, one_add_one_eq_two, sum_insert (by simp)] at h
      have hsu := ((G.mem_neighborFinset _ _).mp hs).symm
      have hle := single_le_sum (f := fun x => 4 - G.degree x) (fun _ _ => Nat.zero_le _)
        ((G.mem_neighborFinset _ _).mpr hsu)
      have := hc.2 s
      omega
    have hall := sum_le_sum hx
    rw [first_ball hc.1, sum_insert (by simp)] at hu1
    rw [sum_add_distrib, ← mul_sum, sum_const, card_neighborFinset_eq_degree, smul_eq_mul] at hall
    have hd : (∑ s ∈ G.neighborFinset u, (4 - G.degree s)) = G.degree u := by omega
    rw [hd, mul_add, mul_comm (G.degree u) 13] at hall
    rw [mul_add, mul_comm (G.degree u) 9]
    omega
  · have hx (s : Fin n) (hs : s ∈ G.neighborFinset u) : b s 3 + 2 ≤ 3 * b s 2 := by
      have h := ball_growth hc hb s 2
      rw [show 2 + 1 = (3 : ℕ) by rfl, cover s 2 (by rw [dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp hs)])] at h
      omega
    have hall := sum_le_sum hx
    rw [sum_add_distrib, ← mul_sum, sum_const, card_neighborFinset_eq_degree, smul_eq_mul,
        mul_comm _ 2] at hall
    exact hall
  · intro s hs
    have h := ball_growth hc hb s 3
    have hdist := dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp hs)
    rw [show 3 + 1 = (4 : ℕ) by rfl, cover s 3 (by rw [hdist]; decide)] at h
    omega

private lemma layer_count {q k : ℕ} :
    (if 1 < q then if k ≤ 1 then 1 else 0 else 0) +
      (if 2 < q then if k ≤ 2 then 1 else 0 else 0) +
      (if 3 < q then if k ≤ 3 then 1 else 0 else 0) +
      (if 4 < q then if k ≤ 4 then 1 else 0 else 0) ≤ q - k := by
  have step (a r : ℕ) (ha : a ≤ min r q - k) :
      a + (if r < q then if k ≤ r then 1 else 0 else 0) ≤ min (r + 1) q - k := by
    have hnext := ha.trans (Nat.sub_le_sub_right (min_le_min_right q (Nat.le_succ r)) k)
    split
    · split
      · omega
      · exact hnext
    · exact hnext
  have h1 := step 0 1 (Nat.zero_le _)
  rw [zero_add] at h1
  have h2 := step _ 2 h1
  have h3 := step _ 3 h2
  have h4 := step _ 4 h3
  exact h4.trans (Nat.sub_le_sub_right (min_le_right _ _) _)

/-- Prefixes of four concentric balls, excluding their common center,
give lower bounds for the savings against an arbitrary distance threshold q. -/
private lemma layers (hc : G.Connected)
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0)
    (t : Fin n) (ht : G.degree t = 4) (q : ℕ) :
    (if 1 < q then 4 else 0) + (if 2 < q then b t 2 - 1 else 0) +
      (if 3 < q then b t 3 - 1 else 0) +
      (if 4 < q then b t 4 - 1 else 0) ≤ ∑ x ∈ univ.erase t, (q - G.dist x t) := by
  have vol (i : ℕ) : (∑ x ∈ univ.erase t, if G.dist x t ≤ i then 1 else 0) = b t i - 1 := by
    have h := sum_erase_add univ (fun x => if G.dist x t ≤ i then 1 else 0) (mem_univ t)
    rw [← hb, dist_self, if_pos (Nat.zero_le _)] at h
    omega
  have step (i : ℕ) :
      (∑ x ∈ univ.erase t, if i < q then if G.dist x t ≤ i then 1 else 0 else 0) =
      (if i < q then b t i - 1 else 0) := by
    by_cases hi : i < q <;> simp only [hi, if_true, if_false, vol, sum_const_zero]
  have h := sum_le_sum (s := univ.erase t) fun x _ => layer_count (q := q) (k := G.dist x t)
  simp only [sum_add_distrib, step, first_size hc hb, ht] at h
  exact h

private lemma outside_regular (hu : G.degree u ≤ 2)
    (hcl : ∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b)
    (hc : Chemical G) (t : Fin n) (h : ¬ G.dist u t ≤ 1) : G.degree t = 4 := by
  refine (hc.2 t).eq_or_lt.resolve_right fun ht => ?_
  have hut : u ≠ t := fun e => h (by simp [e])
  exact h (dist_eq_one_iff_adj.mpr (hcl u t (by omega) ht hut)).le

private lemma ball_row (hc : Chemical G) (hu : G.degree u ≤ 2)
    (hcl : ∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b)
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0) (t : Fin n) :
    71 + n + (if G.dist u t ≤ 4 then 1 else 0) ≤ (∑ x ∈ univ.erase t, (G.dist u t - (G.dist u u + G.dist x t))) +
      4 * (if G.dist u t ≤ 1 then 1 else 0) + 16 * (if G.dist u t ≤ 2 then 1 else 0) +
      52 * (if G.dist u t ≤ 3 then 1 else 0) +
      n * (if G.dist u t ≤ 4 then 1 else 0) +
      (if G.dist u t ≤ 1 then 0 else (17 - b t 2) + (53 - b t 3) + (n - b t 4)) := by
  simp only [dist_self, zero_add]
  by_cases hm : G.dist u t ≤ 1
  · rw [if_pos hm, if_pos (by omega : G.dist u t ≤ 2), if_pos (by omega : G.dist u t ≤ 3),
      if_pos (by omega : G.dist u t ≤ 4)]
    omega
  have h := layers hc.1 hb t (outside_regular hu hcl hc t hm) (G.dist u t)
  rw [if_pos (by omega : 1 < G.dist u t)] at h
  simp only [if_neg hm]
  by_cases h2 : G.dist u t ≤ 2
  · rw [if_pos h2, if_pos (by omega : G.dist u t ≤ 3), if_pos (by omega : G.dist u t ≤ 4)]
    omega
  rw [if_pos (lt_of_not_ge h2)] at h
  by_cases h3 : G.dist u t ≤ 3
  · rw [if_pos h3, if_pos (by omega : G.dist u t ≤ 4)]
    omega
  rw [if_pos (lt_of_not_ge h3)] at h
  by_cases h4 : G.dist u t ≤ 4
  · rw [if_pos h4]
    omega
  rw [if_pos (lt_of_not_ge h4)] at h
  rw [if_neg h4]
  omega

/-- Each vertex in the second sphere has a predecessor in the first,
so at most three of its neighbors can lie in the third. -/
private lemma third_sphere (hc : Chemical G)
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0) (t : Fin n) :
    b t 3 + 3 * b t 1 ≤ 4 * b t 2 := by
  let S := fun r => univ.filter fun x => G.dist x t = r
  have hsize (r : ℕ) : b t r + #(S (r + 1)) = b t (r + 1) := by
    rw [hb, hb, card_eq_sum_ones]
    dsimp only [S]
    rw [sum_filter, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by split_ifs <;> omega
  have hp (x : Fin n) (r : ℕ) (hx : x ∈ S (r + 1)) :
      ∃ y, G.Adj x y ∧ G.dist y t = r := by
    have hm := (mem_filter.mp hx).2
    obtain ⟨p, he⟩ := hc.1.exists_walk_length_eq_dist x t
    cases p with
    | nil => simp at hm
    | @cons _ y _ h p =>
      refine ⟨y, h, ?_⟩
      have hd := hc.1.dist_triangle (u := x) (v := y) (w := t)
      rw [dist_eq_one_iff_adj.mpr h] at hd
      rw [Walk.length_cons] at he
      have := dist_le p
      omega
  let forward := fun x => (G.neighborFinset x).filter fun y => G.dist y t = 3
  have bound (x) (hx : x ∈ S 2) : #(forward x) ≤ 3 := by
    obtain ⟨y, hy, hyt⟩ := hp x 1 hx
    have hs : forward x ⊂ G.neighborFinset x := by
      refine ⟨filter_subset _ _, fun h => ?_⟩
      have h3 := (mem_filter.mp (h ((G.mem_neighborFinset x y).mpr hy))).2
      omega
    have h := card_lt_card hs
    rw [card_neighborFinset_eq_degree] at h
    exact Nat.le_of_lt_succ (h.trans_le (hc.2 x))
  have cover : S 3 ⊆ (S 2).biUnion forward := by
    intro y hy
    obtain ⟨x, hxy, hx⟩ := hp y 2 hy
    exact mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩,
      mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hxy.symm, (mem_filter.mp hy).2⟩⟩
  have h := (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum bound))
  rw [sum_const, smul_eq_mul] at h
  have h1 := hsize 1
  have h2 := hsize 2
  rw [one_add_one_eq_two] at h1
  rw [show 2 + 1 = (3 : ℕ) by rfl] at h2
  omega

private lemma ball_neighbor (hc : Chemical G) (hu : G.degree u ≤ 2)
    (hcl : ∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b)
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0)
    (s t : Fin n) (hs : G.Adj u s) :
    100 ≤ 5 * (∑ x ∈ univ.erase t, (G.dist s t - (G.dist u s + G.dist x t))) +
      20 * (if G.dist s t ≤ 2 then 1 else 0) + 80 * (if G.dist s t ≤ 3 then 1 else 0) +
      (if G.dist u t ≤ 1 then 0 else (17 - b t 2) + (53 - b t 3) + (n - b t 4)) ∧
    72 ≤ (∑ x ∈ univ.erase t, (G.dist s t - (G.dist u s + G.dist x t))) +
      4 * (if G.dist s t ≤ 2 then 1 else 0) + 16 * (if G.dist s t ≤ 3 then 1 else 0) +
      52 * (if G.dist s t ≤ 4 then 1 else 0) +
      (if G.dist u t ≤ 1 then 0 else (17 - b t 2) + (53 - b t 3) + (n - b t 4)) := by
  simp only [dist_eq_one_iff_adj.mpr hs, ← Nat.sub_sub]
  by_cases h2 : G.dist s t ≤ 2
  · rw [if_pos h2, if_pos (by omega : G.dist s t ≤ 3), if_pos (by omega : G.dist s t ≤ 4)]
    omega
  have hst := hc.1.dist_triangle (u := s) (v := u) (w := t)
  rw [dist_eq_one_iff_adj.mpr hs.symm] at hst
  have hm : ¬ G.dist u t ≤ 1 := by omega
  have ht := outside_regular hu hcl hc t hm
  have h := layers hc.1 hb t ht (G.dist s t - 1)
  rw [if_pos (by omega : 1 < G.dist s t - 1)] at h
  by_cases h3 : G.dist s t ≤ 3
  · rw [if_pos h3, if_pos (by omega : G.dist s t ≤ 4)]
    omega
  rw [if_pos (by omega : 2 < G.dist s t - 1)] at h
  have hcap := third_sphere hc hb t
  rw [first_size hc.1 hb, ht] at hcap
  simp only [if_neg hm]
  by_cases h4 : G.dist s t ≤ 4
  · rw [if_pos h4]
    omega
  rw [if_pos (by omega : 3 < G.dist s t - 1)] at h
  omega

private lemma ball_volume_row
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0) (s : Fin n) (r : ℕ) :
    (∑ t, if G.dist s t ≤ r then 1 else 0) = b s r := by
  rw [hb]
  exact sum_congr rfl fun t _ => by rw [SimpleGraph.dist_comm]

private lemma ball_card
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0) (t : Fin n) (r : ℕ) :
    b t r ≤ n := by
  rw [hb, ← sum_filter, ← card_eq_sum_ones]
  exact (card_filter_le _ _).trans (by simp)

/-- The first r distance layers count the portion of transmission up to r. -/
private lemma distance_row (K : SimpleGraph (Fin n)) (i : Fin n) (r : ℕ) :
    (∑ j, K.dist i j) + (∑ k ∈ range r, #{j | K.dist i j ≤ k}) =
      n * r + ∑ j, (K.dist i j - r) := by
  have point (d : ℕ) : d + (∑ k ∈ range r, if d ≤ k then 1 else 0) = r + (d - r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ]
      split <;> omega
  have card (k : ℕ) : #{j | K.dist i j ≤ k} =
      ∑ j, if K.dist i j ≤ k then 1 else 0 := by simp
  simp_rw [card]
  rw [sum_comm (s := range r), ← sum_add_distrib]
  simp_rw [point]
  simp [sum_add_distrib]

private lemma ball_transmission (hc : G.Connected)
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0) (s : Fin n) :
    5 * n ≤ (∑ t, G.dist s t) + 1 + b s 1 + b s 2 + b s 3 + b s 4 := by
  have card (r : ℕ) : #{x | G.dist s x ≤ r} = b s r := by
    rw [← ball_volume_row hb]
    simp
  have hz : b s 0 = 1 := by simp [hb, hc.dist_eq_zero_iff]
  have h := distance_row G s 5
  simp_rw [card] at h
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_zero, hz] at h
  omega

/-- Bound the total slack in the second, third and fourth balls outside
the closed neighborhood of u. We use k equal to n or 53. -/
private lemma deficit_budget (hc : Chemical G) (u : Fin n) (k : ℕ)
    (hdef : (∑ z, (4 - G.degree z)) = 4)
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0)
    (hk : ∀ t, b t 3 ≤ k) :
    (∑ t, if G.dist u t ≤ 1 then 0 else (17 - b t 2) + (k - b t 3) + (n - b t 4)) +
      (17 + k) * (G.degree u + 1) + 4 * (n * n) + 4 + n ≤
      2 * wiener G + (23 + k) * n + b u 2 + b u 3 + b u 4 +
        (∑ s ∈ G.neighborFinset u, b s 2) + (∑ s ∈ G.neighborFinset u, b s 3) := by
  let v := fun t => b t 2 + b t 3
  let E := fun t => if G.dist u t ≤ 1 then 0 else (17 - b t 2) + (k - b t 3) + (n - b t 4)
  have one (t : Fin n) :
      E t + (if G.dist t u ≤ 1 then 17 + k else 0) + 4 * n + (4 - G.degree t) +
        (if t = u then n - b t 4 else 0) ≤
        (∑ x, G.dist t x) + (23 + k) + (if G.dist t u ≤ 1 then v t else 0) := by
    have ht := ball_transmission hc.1 hb t
    rw [first_size hc.1 hb] at ht
    have hd := hc.2 t
    have hthird := hk t
    have hcap := ball_caps hc hb t
    have hlast := ball_card hb t 4
    dsimp only [E, v]
    rw [SimpleGraph.dist_comm (G := G) (u := u) (v := t)]
    by_cases eq : t = u
    · subst t
      simp only [SimpleGraph.dist_self, zero_le, if_true]
      omega
    rw [if_neg eq]
    split <;> omega
  have hsum := sum_le_sum (s := univ) fun t _ => one t
  simp only [sum_add_distrib, hdef, ← twice_wiener G, sum_ite_eq', mem_univ, if_true] at hsum
  rw [← sum_filter, ← sum_filter, first_ball hc.1 u, sum_insert (by simp), sum_insert (by simp)] at hsum
  simp only [sum_const, card_univ, Fintype.card_fin, card_neighborFinset_eq_degree,
    smul_eq_mul, v, E, sum_add_distrib] at hsum
  rw [mul_left_comm, mul_comm _ (17 + k), ← mul_add n 23 k, mul_comm _ (23 + k)] at hsum
  rw [mul_add (17 + k), mul_one]
  omega

/-- A vertex s two steps from u misses the valence deficit of u in its
own radius-three ball. Each vertex outside that ball contributes four. -/
private lemma two_steps (hc : Chemical G) (hu : G.degree u ≤ 2)
    (hcl : ∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b)
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0)
    (s : Fin n) (hs : G.dist u s = 2) :
    4 * (n - (49 + G.degree u)) ≤
      ∑ t, ∑ x ∈ univ.erase t, (G.dist s t - (G.dist u s + G.dist x t)) := by
  have one (t : Fin n) : 4 ≤ (∑ x ∈ univ.erase t, (G.dist s t - (G.dist u s + G.dist x t))) +
      4 * (if G.dist s t ≤ 3 then 1 else 0) := by
    split
    · omega
    · next h =>
      have hst := hc.1.dist_triangle (u := s) (v := u) (w := t)
      rw [SimpleGraph.dist_comm (G := G) (u := s) (v := u), hs] at hst
      have ht := outside_regular hu hcl hc t (by omega)
      have hsave := layers hc.1 hb t ht (G.dist s t - 2)
      rw [if_pos (by omega)] at hsave
      simp only [hs, ← Nat.sub_sub]
      omega
  have htotal := sum_le_sum (s := univ) fun t _ => one t
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_add_distrib, ← mul_sum,
      ball_volume_row hb] at htotal
  have hg := ball_growth hc hb s 2
  rw [show 2 + 1 = (3 : ℕ) by rfl] at hg
  have hd := single_le_sum (f := fun z => 4 - G.degree z) (fun _ _ => Nat.zero_le _)
    (show u ∈ univ.filter (fun x => G.dist x s ≤ 2) from mem_filter.mpr ⟨mem_univ u, hs.le⟩)
  have hcap := ball_caps hc hb s
  omega

private lemma second_layer (hc : Chemical G) (hu : G.degree u ≤ 2)
    (hcl : ∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b)
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0)
    (hm : ∀ H : SimpleGraph (Fin n), Chemical H → wiener G ≤ wiener H) :
    let C := fun s => ∑ t, ∑ x ∈ univ.erase t, (G.dist s t - (G.dist u s + G.dist x t))
    C u + (∑ s ∈ G.neighborFinset u, C s) +
      (b u 2 - b u 1) * (4 * (n - (49 + G.degree u))) + (∑ t, G.dist u t) ≤ wiener G := by
  intro C
  let B := fun i : ℕ => univ.filter fun s => G.dist s u ≤ i
  have hsub : B 1 ⊆ B 2 := by
    intro x hx
    have h := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  have hex (s) (hs : s ∈ B 2 \ B 1) : 4 * (n - (49 + G.degree u)) ≤ C s := by
    obtain ⟨h₂, h₁⟩ := mem_sdiff.mp hs
    simp only [B, mem_filter, mem_univ, true_and] at h₂ h₁
    exact two_steps hc hu hcl hb s (by rw [SimpleGraph.dist_comm]; omega)
  have he := sum_le_sum hex
  have hsize (r) : #(B r) = b u r := by rw [hb, ← sum_filter, ← card_eq_sum_ones]
  rw [sum_const, smul_eq_mul, card_sdiff_of_subset hsub, hsize, hsize] at he
  have hsum : (∑ s ∈ B 2, C s) + (∑ t, G.dist u t) ≤ wiener G :=
    (Nat.add_le_add_right (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)) _).trans
      (radial_gain hc hu hm)
  have h1 : (∑ s ∈ B 1, C s) = C u + ∑ s ∈ G.neighborFinset u, C s := by
    dsimp only [B]
    rw [first_ball hc.1, sum_insert (by simp)]
  rw [← sum_sdiff hsub, h1] at hsum
  omega

/-- A second low-degree vertex can supply a further saving from outside
its fourth ball. Use whichever of the two radial estimates is larger. -/
private lemma neighbor_savings (hc : Chemical G) (hu : G.degree u ≤ 2)
    (hcl : ∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b)
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0)
    (s : Fin n) (hs : G.Adj u s) :
    let E := ∑ t, if G.dist u t ≤ 1 then 0 else (17 - b t 2) + (53 - b t 3) + (n - b t 4)
    n * 100 + (260 * n - (260 * b s 4 + 4 * E)) ≤
      5 * (∑ t, ∑ x ∈ univ.erase t, (G.dist s t - (G.dist u s + G.dist x t))) +
        20 * b s 2 + 80 * b s 3 + E := by
  have h1 := sum_le_sum (s := univ) fun t _ => (ball_neighbor hc hu hcl hb s t hs).1
  have h2 := sum_le_sum (s := univ) fun t _ => (ball_neighbor hc hu hcl hb s t hs).2
  simp only [sum_add_distrib, ← mul_sum, ball_volume_row hb, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul] at h1 h2
  dsimp only
  omega

private lemma near_savings (hc : Chemical G) (hu : G.degree u ≤ 2)
    (hcl : ∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b)
    (hm : ∀ H : SimpleGraph (Fin n), Chemical H → wiener G ≤ wiener H)
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0) :
    380 * n + 5 * (n * n) + G.degree u * (n * 100) +
      5 * ((b u 2 - b u 1) * (4 * (n - (49 + G.degree u)))) +
      (∑ s ∈ G.neighborFinset u, (260 * n - (260 * b s 4 + 4 *
        (∑ t, if G.dist u t ≤ 1 then 0 else (17 - b t 2) + (53 - b t 3) + (n - b t 4))))) ≤
      5 * (n * b u 4) + 5 * wiener G + 5 + 25 * b u 1 + 85 * b u 2 + 265 * b u 3 +
        20 * (∑ s ∈ G.neighborFinset u, b s 2) + 80 * (∑ s ∈ G.neighborFinset u, b s 3) +
        (5 + G.degree u) * (∑ t, if G.dist u t ≤ 1 then 0 else (17 - b t 2) + (53 - b t 3) + (n - b t 4)) := by
  have hsub := second_layer hc hu hcl hb hm
  have hrow := sum_le_sum (s := univ) fun t _ => ball_row hc hu hcl hb t
  have hnear := sum_le_sum (s := G.neighborFinset u) fun s hs =>
    neighbor_savings hc hu hcl hb s ((G.mem_neighborFinset _ _).mp hs)
  simp only [sum_add_distrib, ← mul_sum, ball_volume_row hb, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, card_neighborFinset_eq_degree] at hrow hnear
  have ht := ball_transmission hc.1 hb u
  dsimp only at hsub
  rw [mul_left_comm] at hnear
  rw [add_mul]
  omega

/-- Trade the radius-four term against the savings from the second
sphere. Missing a vertex there lowers the attainable fourth ball. -/
private lemma net_cost {n a y cap m k : ℕ} (h : y ≤ cap + 4 * a) (ha : a ≤ m) :
    n * y ≤ a * (4 * (n - k)) + n * cap + m * (4 * k) := by
  have h1 := Nat.mul_le_mul_left n h
  rw [mul_add, mul_comm n (4 * a), mul_assoc, mul_left_comm] at h1
  have h2 := Nat.mul_le_mul_left a (Nat.mul_le_mul_left 4 (show n ≤ n - k + k by omega))
  rw [mul_add, mul_add] at h2
  have h3 := Nat.mul_le_mul_right (4 * k) ha
  omega

/-- Explicit Wiener-index bounds, using just the vertices at distance
at most two from u in the radial-gain inequality. -/
private lemma near_moore (hc : Chemical G) (hu : G.degree u ≤ 2)
    (hcl : ∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b)
    (hdef : (∑ z, (4 - G.degree z)) = 4)
    (hm : ∀ H : SimpleGraph (Fin n), Chemical H → wiener G ≤ wiener H) :
    (G.degree u = 1 →
      29 * (n * n) ≤ 17 * wiener G + 70 * n + 7101 ∧
      9 * (n * n) ≤ 5 * wiener G + 22 * n + 5633) ∧
    (G.degree u = 2 →
      33 * (n * n) ≤ 19 * wiener G + 140 * n + 14847 ∧
      28 * (n * n) + 135 * n ≤ 19 * wiener G + 14847) := by
  let vol := fun t (r : ℕ) => ∑ x, if G.dist x t ≤ r then 1 else 0
  have hb (t r) : vol t r = ∑ x, if G.dist x t ≤ r then 1 else 0 := rfl
  have h1 := first_size hc.1 hb u
  have h2 := local_balls hc hu hcl hdef hb
  have h3 := deficit_budget hc u 53 hdef hb (fun t => by
    have := ball_caps hc hb t
    omega)
  have h4 := near_savings hc hu hcl hm hb

  have h5 := net_cost (n := n) (a := vol u 2 - vol u 1)
      (m := 2 * G.degree u) (k := 49 + G.degree u) (cap := 19 * G.degree u + 1)
      (y := vol u 4) (by omega) (by omega)
  constructor
  · intro h
    rw [h] at h1 h2 h3 h4 h5
    obtain ⟨x, hx⟩ := card_eq_one.mp ((card_neighborFinset_eq_degree G u).trans h)
    rw [hx] at h2 h3 h4
    simp only [sum_singleton, mem_singleton, forall_eq] at h2 h3 h4
    constructor <;> omega
  · intro h
    rw [h] at h1 h2 h3 h4 h5
    have higher : 33 * (n * n) ≤ 19 * wiener G + 140 * n + 14847 := by omega
    refine ⟨higher, ?_⟩
    rcases le_total 55 n with hn | hn
    · have := Nat.mul_le_mul_left n hn
      omega
    have h6 := Nat.mul_le_mul_left n (ball_card hb u 4)
    by_cases hf : vol u 2 = 7
    · rw [h1, hf] at h4
      omega
    · omega

/-- If both neighbors of a degree-two vertex are deficient, they are
adjacent. Each has at most one remaining edge leaving this triangle. -/
private lemma closed_pair (hc : G.Connected) (hu : G.degree u = 2)
    (hcl : ∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b)
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0)
    (hall : ∀ v, G.Adj u v → G.degree v < 4) : b u 2 ≤ 5 := by
  let N := G.neighborFinset u
  let A := insert u N
  let ext := fun x => G.neighborFinset x \ A
  have hn : #N = 2 := (card_neighborFinset_eq_degree ..).trans hu
  have ha : #A = 3 := by
    rw [show A = insert u N from rfl, card_insert_of_notMem (by simp [N]), hn]
  have hdef (y) (hy : y ∈ A) : G.degree y < 4 := by
    rcases mem_insert.mp hy with rfl | h
    · omega
    · exact hall _ ((G.mem_neighborFinset _ _).mp h)
  have small (x) (hx : x ∈ N) : #(ext x) ≤ 1 := by
    have hxa : x ∈ A := mem_insert_of_mem hx
    have hs : A.erase x ⊆ G.neighborFinset x := by
      intro y hy
      obtain ⟨hyx, hya⟩ := mem_erase.mp hy
      exact (G.mem_neighborFinset _ _).mpr (hcl x y (hdef x hxa) (hdef y hya) (Ne.symm hyx))
    have hle : ext x ⊆ G.neighborFinset x \ A.erase x := by
      intro y hy
      obtain ⟨h, he⟩ := mem_sdiff.mp hy
      exact mem_sdiff.mpr ⟨h, fun h' => he (mem_of_mem_erase h')⟩
    refine (card_le_card hle).trans ?_
    rw [card_sdiff_of_subset hs, card_erase_of_mem hxa, ha, card_neighborFinset_eq_degree]
    have := hdef x hxa
    omega
  have cover : (univ.filter fun x => G.dist x u ≤ 2) ⊆ A ∪ N.biUnion ext := by
    intro x hx
    by_cases hxa : x ∈ A
    · exact mem_union.mpr (.inl hxa)
    have h2 : G.dist x u = 2 := by
      have h := (mem_filter.mp hx).2
      have h' : ¬ G.dist x u ≤ 1 := fun he =>
        hxa (by rw [show A = insert u (G.neighborFinset u) from rfl, ← first_ball hc u]; exact mem_filter.mpr ⟨mem_univ x, he⟩)
      omega
    have he : G.edist x u = 2 := by
      rw [← (hc x u).coe_dist_eq_edist, h2]
      norm_num
    obtain ⟨y, hy⟩ := (edist_eq_two_iff.mp he).2.2
    obtain ⟨hxy, huy⟩ := G.mem_commonNeighbors.mp hy
    exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨y, (G.mem_neighborFinset _ _).mpr huy,
      mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hxy.symm, hxa⟩⟩))
  rw [hb, ← sum_filter, ← card_eq_sum_ones]
  have h1 := (card_le_card cover).trans (card_union_le _ _)
  have h2 := card_biUnion_le.trans (sum_le_sum small)
  rw [sum_const, hn, smul_eq_mul] at h2
  omega

/-- The two possible shapes of the deficient clique give different
large-order estimates. A triangle shrinks the fourth ball at u. In the
other case, a neighbor of degree two shrinks a second fourth ball. -/
private lemma paired_bound (hc : Chemical G) (hu : G.degree u = 2)
    (hcl : ∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b)
    (hdef : (∑ z, (4 - G.degree z)) = 4)
    (hm : ∀ H : SimpleGraph (Fin n), Chemical H → wiener G ≤ wiener H) :
    33 * (n * n) ≤ 19 * wiener G + 60 * n + 10279 ∨
      49 * (n * n) ≤ 27 * wiener G + 180 * n + 28951 := by
  let vol := fun t (r : ℕ) => ∑ x, if G.dist x t ≤ r then 1 else 0
  have hb (t r) : vol t r = ∑ x, if G.dist x t ≤ r then 1 else 0 := rfl
  have h1 := first_size hc.1 hb u
  have h2 := local_balls hc hu.le hcl hdef hb
  have h3 := deficit_budget hc u 53 hdef hb (fun t => by
    have := ball_caps hc hb t
    omega)
  have h4 := near_savings hc hu.le hcl hm hb
  rw [hu] at h1 h2 h3 h4
  by_cases h : ∀ v, G.Adj u v → G.degree v < 4
  · have hvol := closed_pair hc.1 hu hcl hb h
    have hcap := third_sphere hc hb u
    have h5 := net_cost (n := n) (a := vol u 2 - vol u 1) (m := 2) (k := 49 + 2)
      (cap := 23) (y := vol u 4) (by omega) (by omega)
    exact .inl (by omega)
  push Not at h
  obtain ⟨y, hy, hreg⟩ := h
  obtain ⟨v, huv, hv⟩ := another_low hcl hdef (by omega : G.degree u < 4) hy hreg
  have hadj := hcl u v (by omega) (by omega) huv
  have hvol := local_balls hc hv hcl hdef hb
  have he := single_le_sum
    (f := fun s => 260 * n - (260 * vol s 4 + 4 *
      (∑ t, if G.dist u t ≤ 1 then 0 else (17 - vol t 2) + (53 - vol t 3) + (n - vol t 4))))
    (fun _ _ => Nat.zero_le _) ((G.mem_neighborFinset _ _).mpr hadj)
  have h5 := net_cost (n := n) (a := vol u 2 - vol u 1) (m := 4) (k := 49 + 2)
    (cap := 39) (y := vol u 4) (by omega) (by omega)
  exact .inr (by omega)

/-- For smaller orders keep just three layers of the radial sum. -/
private lemma short_row (hc : Chemical G) (hu : G.degree u ≤ 2)
    (hcl : ∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b)
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0) (t : Fin n) :
    19 + n + (if G.dist u t ≤ 3 then 1 else 0) ≤
      (∑ x ∈ univ.erase t, (G.dist u t - (G.dist u u + G.dist x t))) +
      4 * (if G.dist u t ≤ 1 then 1 else 0) + 16 * (if G.dist u t ≤ 2 then 1 else 0) +
      n * (if G.dist u t ≤ 3 then 1 else 0) +
      (if G.dist u t ≤ 1 then 0 else (17 - b t 2) + (n - b t 3) + (n - b t 4)) := by
  simp only [dist_self, zero_add]
  by_cases hm : G.dist u t ≤ 1
  · rw [if_pos hm, if_pos (by omega : G.dist u t ≤ 2), if_pos (by omega : G.dist u t ≤ 3)]
    omega
  have h := layers hc.1 hb t (outside_regular hu hcl hc t hm) (G.dist u t)
  rw [if_pos (by omega : 1 < G.dist u t)] at h
  simp only [if_neg hm]
  by_cases h2 : G.dist u t ≤ 2
  · rw [if_pos h2, if_pos (by omega : G.dist u t ≤ 3)]
    omega
  rw [if_pos (lt_of_not_ge h2)] at h
  by_cases h3 : G.dist u t ≤ 3
  · rw [if_pos h3]
    omega
  rw [if_pos (lt_of_not_ge h3)] at h
  rw [if_neg h3]
  omega

private lemma short_neighbor (hc : Chemical G) (hu : G.degree u ≤ 2)
    (hcl : ∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b)
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0)
    (s t : Fin n) (hs : G.Adj u s) :
    let C := ∑ x ∈ univ.erase t, (G.dist s t - (G.dist u s + G.dist x t))
    4 ≤ C + 4 * (if G.dist s t ≤ 2 then 1 else 0) ∧
    20 ≤ C + 4 * (if G.dist s t ≤ 2 then 1 else 0) + 16 * (if G.dist s t ≤ 3 then 1 else 0) +
      (if G.dist u t ≤ 1 then 0 else (17 - b t 2) + (n - b t 3) + (n - b t 4)) := by
  simp only [dist_eq_one_iff_adj.mpr hs, ← Nat.sub_sub]
  by_cases h2 : G.dist s t ≤ 2
  · rw [if_pos h2, if_pos (by omega : G.dist s t ≤ 3)]
    omega
  have hst := hc.1.dist_triangle (u := s) (v := u) (w := t)
  rw [dist_eq_one_iff_adj.mpr hs.symm] at hst
  have hm : ¬ G.dist u t ≤ 1 := by omega
  have h := layers hc.1 hb t (outside_regular hu hcl hc t hm) (G.dist s t - 1)
  rw [if_pos (by omega : 1 < G.dist s t - 1)] at h
  simp only [if_neg hm]
  by_cases h3 : G.dist s t ≤ 3
  · rw [if_pos h3]
    omega
  rw [if_pos (by omega : 2 < G.dist s t - 1)] at h
  rw [if_neg h3]
  omega

private lemma short_savings (hc : Chemical G) (hu : G.degree u ≤ 2)
    (hcl : ∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b)
    (hm : ∀ H : SimpleGraph (Fin n), Chemical H → wiener G ≤ wiener H)
    (hb : ∀ t r, b t r = ∑ x, if G.dist x t ≤ r then 1 else 0) :
    let E := ∑ t, if G.dist u t ≤ 1 then 0 else (17 - b t 2) + (n - b t 3) + (n - b t 4)
    n * n + 23 * n + G.degree u * (4 * n) +
      (∑ s ∈ G.neighborFinset u, (16 * n - (16 * b s 3 + E))) ≤
      wiener G + E + 1 + 5 * b u 1 + 17 * b u 2 + n * b u 3 +
        4 * (∑ s ∈ G.neighborFinset u, b s 2) := by
  intro E
  have one (s : Fin n) (hs : s ∈ G.neighborFinset u) :
      4 * n + (16 * n - (16 * b s 3 + E)) ≤
        (∑ t, ∑ x ∈ univ.erase t, (G.dist s t - (G.dist u s + G.dist x t))) + 4 * b s 2 := by
    have aux := fun t => short_neighbor hc hu hcl hb s t ((G.mem_neighborFinset _ _).mp hs)
    have h1 := sum_le_sum (s := univ) fun t _ => (aux t).1
    have h2 := sum_le_sum (s := univ) fun t _ => (aux t).2
    simp only [sum_add_distrib, ← mul_sum, ball_volume_row hb, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul] at h1 h2
    dsimp only [E]
    omega
  have hnear := sum_le_sum one
  have hrow := sum_le_sum (s := univ) fun t _ => short_row hc hu hcl hb t
  simp only [sum_add_distrib, ← mul_sum, ball_volume_row hb, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, card_neighborFinset_eq_degree] at hrow hnear
  have hsub := second_layer hc hu hcl hb hm
  dsimp only at hsub
  have ht := ball_transmission hc.1 hb u
  have hc4 := ball_card hb u 4
  dsimp only [E] at hnear ⊢
  rw [mul_left_comm (G.degree u) 4 n]
  omega

/-- The two-edge deficit itself costs two units relative to the
diameter-two distance count. -/
private lemma edge_floor (hc : Chemical G)
    (hdef : (∑ z, (4 - G.degree z)) = 4) :
    2 * (n * n) + 4 ≤ 2 * wiener G + 6 * n := by
  let vol := fun t (r : ℕ) => ∑ x, if G.dist x t ≤ r then 1 else 0
  have hb (t r) : vol t r = ∑ x, if G.dist x t ≤ r then 1 else 0 := rfl
  have one (t : Fin n) : 2 * n + (4 - G.degree t) ≤ (∑ x, G.dist t x) + 6 := by
    have ht := ball_transmission hc.1 hb t
    rw [first_size hc.1 hb] at ht
    have h2 := ball_card hb t 2
    have h3 := ball_card hb t 3
    have h4 := ball_card hb t 4
    have := hc.2 t
    omega
  have hsum := sum_le_sum (s := univ) fun t _ => one t
  simp only [sum_add_distrib, hdef, ← twice_wiener G, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul] at hsum
  rw [mul_left_comm, mul_comm _ 6] at hsum
  exact hsum

private lemma short_bound (hc : Chemical G) (hu : G.degree u ≤ 2) (hd : 0 < G.degree u)
    (hcl : ∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b)
    (hdef : (∑ z, (4 - G.degree z)) = 4)
    (hm : ∀ H : SimpleGraph (Fin n), Chemical H → wiener G ≤ wiener H) :
    3 * (n * n) + 24 ≤ 2 * wiener G + 23 * n ∧
      (4 * (n * n) ≤ 3 * wiener G + 4 * n + 133 ∨
        4 * (n * n) ≤ 3 * wiener G + 234 ∨
        7 * (n * n) ≤ 5 * wiener G + 12 * n + 637) := by
  let vol := fun t (r : ℕ) => ∑ x, if G.dist x t ≤ r then 1 else 0
  have hb (t r) : vol t r = ∑ x, if G.dist x t ≤ r then 1 else 0 := rfl
  have h1 := first_size hc.1 hb u
  have h2 := local_balls hc hu hcl hdef hb
  have h3 := deficit_budget hc u n hdef hb (fun t => ball_card hb t 3)
  rw [add_mul 23] at h3
  have h4 := short_savings hc hu hcl hm hb
  dsimp only at h4
  have h5 := ball_card hb u 4
  have h6 := ball_card hb u 3
  have h7 := sum_le_sum (s := G.neighborFinset u) fun s _ => ball_card hb s 3
  rw [sum_const, card_neighborFinset_eq_degree, smul_eq_mul] at h7
  rcases show G.degree u = 1 ∨ G.degree u = 2 from by omega with he | he
  · rw [he] at h1 h2 h3 h4 h7
    have h8 := Nat.mul_le_mul_left n (show vol u 3 ≤ 10 from by omega)
    exact ⟨by omega, .inl (by omega)⟩
  rw [he] at h1 h2 h3 h4 h7
  refine ⟨by omega, .inr ?_⟩
  by_cases h : ∀ v, G.Adj u v → G.degree v < 4
  · have hvol := closed_pair hc.1 he hcl hb h
    have hcap := third_sphere hc hb u
    have h8 := Nat.mul_le_mul_left n (show vol u 3 ≤ 11 from by omega)
    exact .inl (by omega)
  push Not at h
  obtain ⟨y, hy, hreg⟩ := h
  obtain ⟨v, huv, hv⟩ := another_low hcl hdef (by omega : G.degree u < 4) hy hreg
  have hadj := hcl u v (by omega) (by omega) huv
  have hvol := local_balls hc hv hcl hdef hb
  have hs := single_le_sum
    (f := fun s => 16 * n - (16 * vol s 3 +
      (∑ t, if G.dist u t ≤ 1 then 0 else (17 - vol t 2) + (n - vol t 3) + (n - vol t 4))))
    (fun _ _ => Nat.zero_le _) ((G.mem_neighborFinset _ _).mpr hadj)
  have h8 := Nat.mul_le_mul_left n (show vol u 3 ≤ 19 from by omega)
  exact .inr (by omega)

/-- A cyclic symmetry transports a row bound from an earlier vertex. Only
the first vertex of each orbit requires a fresh distance computation. -/
private lemma orbit_rows (K : SimpleGraph (Fin n)) (e : Fin n ≃ Fin n)
    (lim : Fin n → ℕ) (hmap : ∀ i j, K.Adj i j → K.Adj (e i) (e j))
    (hrow : ∀ i, if e.symm i < i then lim (e.symm i) ≤ lim i else
      (∀ j, K.Reachable i j) ∧ (∑ j, K.dist i j) ≤ lim i) (i : Fin n) :
    (∀ j, K.Reachable i j) ∧ (∑ j, K.dist i j) ≤ lim i := by
  let φ : K →g K := ⟨e, fun h => hmap _ _ h⟩
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have h := hrow i
    split at h
    · next hi =>
      obtain ⟨hr, hw⟩ := ih _ hi
      constructor
      · intro j
        have hreach : K.Reachable (e (e.symm i)) (e (e.symm j)) := (hr (e.symm j)).map φ
        simpa using hreach
      · rw [← Equiv.sum_comp e (fun j => K.dist i j)]
        refine le_trans (sum_le_sum ?_) (hw.trans h)
        intro j _
        obtain ⟨p, hp⟩ := (hr j).exists_walk_length_eq_dist
        have hdist : K.dist (e (e.symm i)) (e j) ≤ K.dist (e.symm i) j :=
          (dist_le (p.map φ)).trans_eq ((p.length_map φ).trans hp)
        simpa using hdist
    · exact h


/-- A reachable vertex j is marked by the bit at position 7j.
Modulo 127 each mark contributes one since 2^7 = 128. Thus the remainder
is a certified lower bound for the size of the marked set. -/
private lemma count_marks (m : ℕ) (s : Finset (Fin n))
    (h : ∀ i, m.testBit i → ∃ v ∈ s, 7 * v.val = i) : m % 127 ≤ #s := by
  have sub : m.bitIndices.toFinset ⊆ s.image (fun v => 7 * v.val) := by
    intro i hi
    exact mem_image.mpr (h i (Nat.mem_bitIndices.mp (List.mem_toFinset.mp hi)))
  have hm : (∑ i ∈ m.bitIndices.toFinset, 2 ^ i) ≡
      (∑ _i ∈ m.bitIndices.toFinset, 1) [MOD 127] := by
    apply Nat.ModEq.sum
    intro i hi
    obtain ⟨v, _, rfl⟩ := mem_image.mp (sub hi)
    rw [pow_mul]
    simpa only [one_pow] using (show (2 : ℕ)^7 ≡ 1 [MOD 127] by decide).pow v.val
  rw [List.sum_toFinset _ Nat.bitIndices_nodup, Nat.sum_map_two_pow_bitIndices] at hm
  simp only [sum_const, smul_eq_mul, mul_one] at hm
  exact le_trans (le_of_eq hm) ((Nat.mod_le _ _).trans ((card_le_card sub).trans card_image_le))


/-- In a four-regular graph, a radius-four ball missing at most four
vertices must meet the closed neighborhood of every vertex. -/
private lemma radius_five (K : SimpleGraph (Fin n)) (hreg : ∀ v, K.degree v = 4)
    (i : Fin n) (s : Finset (Fin n))
    (hs : ∀ x ∈ s, K.Reachable i x ∧ K.dist i x ≤ 4)
    (hsize : n ≤ #s + 4) (j : Fin n) : K.Reachable i j ∧ K.dist i j ≤ 5 := by
  by_cases hj : j ∈ s
  · exact ⟨(hs j hj).1, (hs j hj).2.trans (by decide)⟩
  obtain ⟨x, hx, hxy⟩ : ∃ x ∈ s, K.Adj x j := by
    by_contra! h
    have sub : insert j (K.neighborFinset j) ⊆ univ \ s := by
      intro y hy
      refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      rcases mem_insert.mp hy with h' | h'
      · exact h'.symm ▸ hj
      · exact fun hy' => h y hy' ((K.mem_neighborFinset j y).mp h').symm
    have ht := card_le_card sub
    rw [card_insert_of_notMem (by simp), card_neighborFinset_eq_degree, hreg,
        card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at ht
    omega
  obtain ⟨hr, hd⟩ := hs x hx
  refine ⟨hr.trans hxy.reachable, ?_⟩
  exact (hr.dist_triangle_left j).trans (by rw [dist_eq_one_iff_adj.mpr hxy]; omega)

/-- Fields in each decimal block, read left to right starting at vertex
zero, are four two-digit neighbors, two two-digit labels for inverse and
forward symmetry, and a three-digit transmission bound. We check that
the fourth ball misses at most four vertices, hence five steps suffice.
The identity atIndex evaluates a vertex label before computing its mask.
This lets kernel reduction reuse the same mask across different paths. -/
private lemma packed_graph [NeZero n] (data W : ℕ) (valid :
    let row := fun i : Fin n => data / 1000000000000000 ^ (n - 1 - i.val) % 1000000000000000
    let a := fun i => Fin.ofNat n (row i / 10000000000000)
    let b := fun i => Fin.ofNat n (row i / 100000000000 % 100)
    let c := fun i => Fin.ofNat n (row i / 1000000000 % 100)
    let d := fun i => Fin.ofNat n (row i / 10000000 % 100)
    let p := fun i => Fin.ofNat n (row i / 100000 % 100)
    let q := fun i => Fin.ofNat n (row i / 1000 % 100)
    let lim := fun i => row i % 1000
    let adj := fun i j => j = a i ∨ j = b i ∨ j = c i ∨ j = d i
    let atIndex := fun (f : Fin n → ℕ) (i : Fin n) =>
      Nat.rec (motive := fun _ => ℕ) (f 0) (fun j _ => f (Fin.ofNat n (j + 1))) i.val
    let mark : ℕ → Fin n → ℕ := Nat.rec (motive := fun _ => Fin n → ℕ)
      (atIndex fun v => 2 ^ (7 * v.val))
      (fun _ prev => atIndex fun v =>
        2 ^ (7 * v.val) ||| prev (a v) ||| prev (b v) ||| prev (c v) ||| prev (d v))
    (∀ i, ¬ adj i i ∧ adj (a i) i ∧ adj (b i) i ∧ adj (c i) i ∧ adj (d i) i ∧
      p (q i) = i ∧ q (p i) = i ∧ adj (q i) (q (a i)) ∧ adj (q i) (q (b i)) ∧
      adj (q i) (q (c i)) ∧ adj (q i) (q (d i)) ∧ a i < b i ∧ b i < c i ∧ c i < d i) ∧
    (∀ i, if p i < i then lim (p i) ≤ lim i else
      n ≤ mark 4 i % 127 + 4 ∧ n * 5 ≤ lim i + ∑ k ∈ range 5, mark k i % 127) ∧
    (∑ i, lim i) ≤ 2 * W) :
    ∃ K : SimpleGraph (Fin n), Chemical K ∧ wiener K ≤ W := by
  let row := fun i : Fin n => data / 1000000000000000 ^ (n - 1 - i.val) % 1000000000000000
  let a := fun i => Fin.ofNat n (row i / 10000000000000)
  let b := fun i => Fin.ofNat n (row i / 100000000000 % 100)
  let c := fun i => Fin.ofNat n (row i / 1000000000 % 100)
  let d := fun i => Fin.ofNat n (row i / 10000000 % 100)
  let p := fun i => Fin.ofNat n (row i / 100000 % 100)
  let q := fun i => Fin.ofNat n (row i / 1000 % 100)
  let lim := fun i => row i % 1000
  let adj := fun i j => j = a i ∨ j = b i ∨ j = c i ∨ j = d i
  let atIndex := fun (f : Fin n → ℕ) (i : Fin n) =>
    Nat.rec (motive := fun _ => ℕ) (f 0) (fun j _ => f (Fin.ofNat n (j + 1))) i.val
  let mark : ℕ → Fin n → ℕ := Nat.rec (motive := fun _ => Fin n → ℕ)
    (atIndex fun v => 2 ^ (7 * v.val))
    (fun _ prev => atIndex fun v =>
      2 ^ (7 * v.val) ||| prev (a v) ||| prev (b v) ||| prev (c v) ||| prev (d v))
  let K : SimpleGraph (Fin n) := {
    Adj := adj
    symm := ⟨by
      intro i j h
      obtain ⟨_, ha, hb, hc, hd, _⟩ := valid.1 i
      rcases h with rfl | rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
      · exact hd⟩
    loopless := ⟨fun i => (valid.1 i).1⟩ }
  let e : Fin n ≃ Fin n := {
    toFun := q
    invFun := p
    left_inv := fun i => (valid.1 i).2.2.2.2.2.1
    right_inv := fun i => (valid.1 i).2.2.2.2.2.2.1 }
  have hmap (i j) (h : K.Adj i j) : K.Adj (e i) (e j) := by
    obtain ⟨_, _, _, _, _, _, _, ha, hb, hc, hd, _⟩ := valid.1 i
    rcases h with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  have idx (f : Fin n → ℕ) (i : Fin n) : atIndex f i = f i := by
    obtain ⟨_ | i, h⟩ := i
    · rfl
    change f (Fin.ofNat n (i + 1)) = f ⟨i+1,h⟩
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt h)
  have seen (k : ℕ) (i : Fin n) (l : ℕ) (hl : (mark k i).testBit l) :
      ∃ j : Fin n, (K.Reachable i j ∧ K.dist i j ≤ k) ∧ 7 * j.val = l := by
    induction k generalizing i with
    | zero =>
      have eq : mark 0 i = 2 ^ (7 * i.val) := idx (fun v => 2 ^ (7 * v.val)) i
      rw [eq] at hl
      rw [Nat.testBit_two_pow] at hl
      exact ⟨i, ⟨.refl i, (SimpleGraph.dist_self).le⟩, of_decide_eq_true hl⟩
    | succ k ih =>
      have via (t : Fin n) (e : K.Adj i t) (ht : (mark k t).testBit l) :
          ∃ j : Fin n, (K.Reachable i j ∧ K.dist i j ≤ k+1) ∧ 7 * j.val = l := by
        obtain ⟨j, ⟨p, h⟩, eq⟩ := ih t ht
        refine ⟨j, ⟨e.reachable.trans p, ?_⟩, eq⟩
        exact (e.reachable.dist_triangle_left j).trans (by rw [dist_eq_one_iff_adj.mpr e]; omega)
      have eq : mark (k+1) i = 2 ^ (7 * i.val) ||| mark k (a i) ||| mark k (b i) |||
          mark k (c i) ||| mark k (d i) := idx (fun v => 2 ^ (7 * v.val) |||
            mark k (a v) ||| mark k (b v) ||| mark k (c v) ||| mark k (d v)) i
      rw [eq] at hl
      simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hl
      rcases hl with (((eq | ha) | hb) | hc) | hd
      · exact ⟨i, ⟨.refl i, by simp⟩, eq⟩
      · exact via _ (.inl rfl) ha
      · exact via _ (.inr (.inl rfl)) hb
      · exact via _ (.inr (.inr (.inl rfl))) hc
      · exact via _ (.inr (.inr (.inr rfl))) hd
  have hreg (L : SimpleGraph (Fin n)) (heq : L = K) (i : Fin n) : L.degree i = 4 := by
    have hne : L.neighborFinset i = {a i, b i, c i, d i} := by
      subst L
      ext j
      simp only [mem_neighborFinset, mem_insert, mem_singleton]
      rfl
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hab, hbc, hcd⟩ := valid.1 i
    rw [← card_neighborFinset_eq_degree, hne]
    rw [card_insert_of_notMem (by
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨hab.ne, (hab.trans hbc).ne, ((hab.trans hbc).trans hcd).ne⟩),
        card_insert_of_notMem (by
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨hbc.ne, (hbc.trans hcd).ne⟩),
        card_insert_of_notMem (fun h => hcd.ne (mem_singleton.mp h)), card_singleton]
  have hrow (i : Fin n) : if e.symm i < i then lim (e.symm i) ≤ lim i else
      (∀ j, K.Reachable i j) ∧ (∑ j, K.dist i j) ≤ lim i := by
    have test := valid.2.1 i
    change (if p i < i then lim (p i) ≤ lim i else
      n ≤ mark 4 i % 127 + 4 ∧ n * 5 ≤ lim i + ∑ k ∈ range 5, mark k i % 127) at test
    change if p i < i then lim (p i) ≤ lim i else
        (∀ j, K.Reachable i j) ∧ (∑ j, K.dist i j) ≤ lim i
    split
    · next hi =>
      rw [if_pos hi] at test
      exact test
    · next hi =>
      rw [if_neg hi] at test
      let s := univ.filter fun v => K.Reachable i v ∧ K.dist i v ≤ 4
      have sub : n ≤ #s + 4 := by
        refine test.1.trans (Nat.add_le_add_right (count_marks _ _ ?_) _)
        intro l hl
        obtain ⟨v, hv, eq⟩ := seen 4 i l hl
        exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩, eq⟩
      have cover := radius_five K (hreg K rfl) i s (fun _ hv => (mem_filter.mp hv).2) sub
      have bound : (∑ k ∈ range 5, mark k i % 127) ≤
          ∑ k ∈ range 5, #{j | K.dist i j ≤ k} := by
        refine sum_le_sum fun k _ => count_marks _ _ ?_
        intro l hl
        obtain ⟨v, hv, eq⟩ := seen k i l hl
        exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv.2⟩, eq⟩
      have eq := distance_row K i 5
      have hzero : (∑ j, (K.dist i j - 5)) = 0 :=
        sum_eq_zero fun j _ => Nat.sub_eq_zero_of_le (cover j).2
      rw [hzero, add_zero] at eq
      exact ⟨fun j => (cover j).1, Nat.le_of_add_le_add_right
        (eq.trans_le (test.2.trans (Nat.add_le_add_left bound _)))⟩
  have hall := orbit_rows K e lim hmap hrow
  refine ⟨K, ⟨⟨fun i j => (hall i).1 j⟩, ?_⟩, ?_⟩
  · intro i
    exact (hreg K rfl i).le
  · have h : (∑ i, ∑ j, K.dist i j) ≤ 2 * W :=
      (sum_le_sum fun i _ => (hall i).2).trans valid.2.2
    unfold wiener
    omega

private lemma witness5 :
    ∃ G : SimpleGraph (Fin 5), Chemical G ∧ wiener G ≤ 10 := by
  exact packed_graph
    10203040401004_000203040002004_000103040103004_000102040204004_000102030300004
    10 (by decide +kernel)

private lemma witness6 :
    ∃ G : SimpleGraph (Fin 6), Chemical G ∧ wiener G ≤ 18 := by
  exact packed_graph
    10204050501006_000203050002006_000103040103006_010204050204006_000203050305006_000103040400006
    18 (by decide +kernel)

private lemma witness7 :
    ∃ G : SimpleGraph (Fin 7), Chemical G ∧ wiener G ≤ 28 := by
  exact packed_graph
    10205060601008_000203060002008_000103040103008_010204050204008_020305060305008_000304060406008_000104050500008
    28 (by decide +kernel)

private lemma witness8 :
    ∃ G : SimpleGraph (Fin 8), Chemical G ∧ wiener G ≤ 40 := by
  exact packed_graph
    10206070701010_000203070002010_000103040103010_010204050204010_020305060305010_030406070406010_000405070507010_000105060600010
    40 (by decide +kernel)

private lemma witness9 :
    ∃ G : SimpleGraph (Fin 9), Chemical G ∧ wiener G ≤ 54 := by
  exact packed_graph
    10405080801012_000205060002012_010306070103012_020407080204012_000305080305012_000104060406012_010205070507012_020306080608012_000304070700012
    54 (by decide +kernel)

private lemma witness10 :
    ∃ G : SimpleGraph (Fin 10), Chemical G ∧ wiener G ≤ 70 := by
  exact packed_graph
    10406090901014_000205070002014_010306080103014_020407090204014_000305080305014_010406090406014_000205070507014_010306080608014_020407090709014_000305080800014
    70 (by decide +kernel)

private lemma witness11 :
    ∃ G : SimpleGraph (Fin 11), Chemical G ∧ wiener G ≤ 88 := by
  exact packed_graph
    40506071001016_050607080002016_060708090103016_070809100204016_000809100305016_000109100406016_000102100507016_000102030608016_010203040709016_020304050810016_030405060900016
    88 (by decide +kernel)

private lemma witness12 :
    ∃ G : SimpleGraph (Fin 12), Chemical G ∧ wiener G ≤ 108 := by
  exact packed_graph
    20309101101018_030410110002018_000405110103018_000105060204018_010206070305018_020307080406018_030408090507018_040509100608018_050610110709018_000607110810018_000107080911018_010208091000018
    108 (by decide +kernel)

private lemma witness13 :
    ∃ G : SimpleGraph (Fin 13), Chemical G ∧ wiener G ≤ 130 := by
  exact packed_graph
    40607091201020_050708100002020_060809110103020_070910120204020_000810110305020_010911120406020_000210120507020_000103110608020_010204120709020_000203050810020_010304060911020_020405071012020_030506081100020
    130 (by decide +kernel)

private lemma witness14 :
    ∃ G : SimpleGraph (Fin 14), Chemical G ∧ wiener G ≤ 155 := by
  exact packed_graph
    10306080301022_000207090002022_010304100103022_000205110200022_020811120705022_030809130406022_000910120507022_011011130604022_000405131109022_010506120810022_020607130911022_030407121008022_040609111313023_050708101212023
    155 (by decide +kernel)

private lemma witness15 :
    ∃ G : SimpleGraph (Fin 15), Chemical G ∧ wiener G ≤ 180 := by
  exact packed_graph
    30408100201024_040506110002024_030507090100024_000206130504024_000107140305024_010208120403024_010309100807024_020410110608024_000509110706024_020608141110024_000607120911024_010708131009024_051013141413024_031112141214024_040912131312024
    180 (by decide +kernel)

private lemma witness16 :
    ∃ G : SimpleGraph (Fin 16), Chemical G ∧ wiener G ≤ 210 := by
  exact packed_graph
    20407090301026_030405100002026_000506110103026_010607080200026_000112150705027_010212130406027_020313140507027_000314150604027_030911121109026_000810130810026_010911140911026_020810151008026_040508141513026_050609151214026_060710121315026_040711131412026
    210 (by decide +kernel)

private lemma witness17 :
    ∃ G : SimpleGraph (Fin 17), Chemical G ∧ wiener G ≤ 247 := by
  exact packed_graph
    40810130201030_050611140002030_030709120100030_020814160504028_000612160305028_010713160403028_010409140807030_020510120608030_000311130706030_020613151110028_000714150911028_010812151009028_020407111413030_000508091214030_010306101312030_091011161515028_030405151616028
    247 (by decide +kernel)

private lemma witness18 :
    ∃ G : SimpleGraph (Fin 18), Chemical G ∧ wiener G ≤ 285 := by
  exact packed_graph
    41314170201031_051214150002031_031213160100031_020405060504033_000305070305033_010304080403033_031015170807031_041115160608031_050916170706031_081011131110033_060911140911033_070910121009033_010211171413031_000209151214031_000110161312031_010607131716031_020708141517031_000608121615031
    285 (by decide +kernel)

private lemma witness19 :
    ∃ G : SimpleGraph (Fin 19), Chemical G ∧ wiener G ≤ 329 := by
  exact packed_graph
    21012130301034_031113140002034_000814150103034_010912150200034_101416180705035_111517180406035_081216180507035_091317180604035_020609111109035_030708100810035_000409110911035_010508101008035_000306171513034_000107161214034_010204171315034_020305161412034_040613151717035_050712141616035_040506071818036
    329 (by decide +kernel)

private lemma witness20 :
    ∃ G : SimpleGraph (Fin 20), Chemical G ∧ wiener G ≤ 380 := by
  exact packed_graph
    30710150901038_040811160002038_050912170103038_000613180204038_010714190305038_020810150406038_030911160507038_000412170608038_010513180709038_020614190800038_000514161911038_010615171012038_020716181113038_030817191214038_040910181315038_000511191416038_010610121517038_020711131618038_030812141719038_040913151810038
    380 (by decide +kernel)

private lemma witness21 :
    ∃ G : SimpleGraph (Fin 21), Chemical G ∧ wiener G ≤ 420 := by
  exact packed_graph
    91418190601040_101519200002040_111416200103040_121415170204040_131516180305040_071617190406040_081718200500040_050912201308040_061013140709040_000711150810040_010812160911040_020913171012040_030710181113040_040811191207040_000203082015040_010304091416040_020405101517040_030506111618040_000406121719040_000105131820040_010206071914040
    420 (by decide +kernel)

private lemma witness22 :
    ∃ G : SimpleGraph (Fin 22), Chemical G ∧ wiener G ≤ 495 := by
  exact packed_graph
    50615161001046_060716170002046_070817180103046_080918190204046_091019200305046_001020210406046_000111210507046_010211120608046_020312130709046_030413140810046_040514150900046_060713202112044_070814211113044_080911151214044_091012161315044_001013171416044_000114181517044_010215191618044_020316201719044_030417211820044_040511181921044_050612192011044
    495 (by decide +kernel)

private lemma witness23 :
    ∃ G : SimpleGraph (Fin 23), Chemical G ∧ wiener G ≤ 553 := by
  exact packed_graph
    30708160501048_040809170002048_050910120103048_001011130204048_010611140305048_020607150400048_040512161107047_000513170608047_000112140709047_010213150810047_020314160911047_030415171006047_020608201713047_030709181214047_040810191315047_050911201416047_000610181517047_010711191612047_131621222019050_141721221820050_121521221918050_181920222121052_181920212222052
    553 (by decide +kernel)

private lemma witness24 :
    ∃ G : SimpleGraph (Fin 24), Chemical G ∧ wiener G ≤ 618 := by
  exact packed_graph
    21012211101051_031113220002051_000414230103051_010512150204051_020613160305051_030714170406051_040815180507051_050916190608051_061017200709051_071118210810051_000819220911051_010920231000051_000313232313052_010412141214052_020513151315052_030614161416052_040715171517052_050816181618052_060917191719052_071018201820052_081119211921052_000920222022052_011021232123052_021112222212052
    618 (by decide +kernel)

private lemma witness25 :
    ∃ G : SimpleGraph (Fin 25), Chemical G ∧ wiener G ≤ 675 := by
  exact packed_graph
    61719230401054_071518240002054_081619200103054_091517210204054_051618220300054_041011130906054_001112140507054_011012130608054_021113140709054_031012140805054_050709201411054_050608211012054_060709221113054_050708231214054_060809241310054_010323241916054_020420241517054_000320211618054_010421221719054_000222231815054_021016172421054_031117182022054_041218192123054_001315192224054_011415162320054
    675 (by decide +kernel)

private lemma witness26 :
    ∃ G : SimpleGraph (Fin 26), Chemical G ∧ wiener G ≤ 715 := by
  exact packed_graph
    60713221201055_070814230002055_080915240103055_091016250204055_101113170305055_111214180406055_001215190507055_000116200608055_010217210709055_020318220810055_030419230911055_040520241012055_050621251100055_000418212514055_010519221315055_020620231416055_030721241517055_040822251618055_050913231719055_061014241820055_071115251921055_081213162022055_000914172123055_011015182224055_021116192325055_031217202413055
    715 (by decide +kernel)

private lemma witness27 :
    ∃ G : SimpleGraph (Fin 27), Chemical G ∧ wiener G ≤ 828 := by
  exact packed_graph
    30609180801064_040710190002064_050811200103064_000612210204064_010713220305064_020814230406064_000315240507064_010416250608064_020517260700064_001314241710059_011415250911059_021516261012059_031617181113059_040917191214059_050910201315059_061011211416059_071112221517059_081213231609059_001220252619061_011321261820061_021418221921061_031519232022061_041620242123061_051721252224061_060922262325061_071018232426061_081119242518061
    828 (by decide +kernel)

private lemma witness28 :
    ∃ G : SimpleGraph (Fin 28), Chemical G ∧ wiener G ≤ 896 := by
  exact packed_graph
    41021221301064_051122230002064_061223240103064_071324250204064_000825260305064_010926270406064_021014270507064_031114150608064_041215160709064_051316170810064_000617180911064_010718191012064_020819201113064_030920211200064_060717252715064_070818261416064_080919271517064_091014201618064_101115211719064_111216221820064_121317231921064_001318242022064_000119252123064_010220262224064_020321272325064_030414222426064_040515232527064_050616242614064
    896 (by decide +kernel)

private lemma witness29 :
    ∃ G : SimpleGraph (Fin 29), Chemical G ∧ wiener G ≤ 966 := by
  exact packed_graph
    112021230701064_121621220002064_131722230103064_141618230204064_151617190305064_081718200406064_091819210507064_101920220600064_051112131509069_061213140810069_071314150911069_000814151012069_010809151113069_020809101214069_030910111315069_041011121408069_010304272317065_020405241618065_030506251719065_040607261820065_000507271921065_000106242022065_010207252123065_000203262216065_172126282725068_182227282426068_192324282527068_162025282624068_242526272828076
    966 (by decide +kernel)

private lemma witness30 :
    ∃ G : SimpleGraph (Fin 30), Chemical G ∧ wiener G ≤ 1005 := by
  exact packed_graph
    70815251401067_080916260002067_091017270103067_101118280204067_111219290305067_121315200406067_131416210507067_001417220608067_000118230709067_010219240810067_020320250911067_030421261012067_040522271113067_050623281214067_060724291300067_000519262916067_010620271517067_020721281618067_030822291719067_040915231820067_051016241921067_061117252022067_071218262123067_081319272224067_091420282325067_001021292426067_011115222527067_021216232628067_031317242729067_041418252815067
    1005 (by decide +kernel)

private lemma witness31 :
    ∃ G : SimpleGraph (Fin 31), Chemical G ∧ wiener G ≤ 1126 := by
  exact packed_graph
    82122290301071_092223280002071_102023290103071_112021280200071_151619210705073_121617220406073_131718230507073_141819200604073_001725301109070_011826300810070_021927300911070_031624301008070_051922251513074_061623261214074_071720271315074_041821241412074_040511131917071_050608141618071_060709151719071_040710121816071_020307142321073_000304152022073_000105122123073_010206132220073_111526292725077_081227282426077_091324292527077_101425282624077_010325272929073_000224262828073_080910113030070
    1126 (by decide +kernel)

private lemma witness32 :
    ∃ G : SimpleGraph (Fin 32), Chemical G ∧ wiener G ≤ 1196 := by
  exact packed_graph
    20614200701077_030715210002077_000408220103077_010509230204077_020610160305077_030711170406077_000412180507077_010513190600077_021821271509074_031922280810074_042023290911074_051621301012074_061722311113074_071823241214074_001619251315074_011720261408074_041114292317074_051215301618074_060813311719074_070914241820074_001015251921074_010811262022074_020912272123074_031013282216074_131927293125074_142028302426074_152129312527074_082224302628074_092325312729074_101624262830074_111725272931074_121826283024074
    1196 (by decide +kernel)

private lemma witness33 :
    ∃ G : SimpleGraph (Fin 33), Chemical G ∧ wiener G ≤ 1287 := by
  exact packed_graph
    40716221001079_050817230002079_060918240103079_071019250204079_000820260305079_010921270406079_021011280507079_000312290608079_010413300709079_020514310810079_030615320900079_061617292112078_071718301113078_081819311214078_091920321315078_102021221416078_001121231517078_011112241618078_021213251719078_031314261820078_041415271921078_051516282011078_001525303223077_011626312224077_021727322325077_031822282426077_041923292527077_052024302628077_062125312729077_071126322830077_081222272931077_091323283032077_101424293122077
    1287 (by decide +kernel)

private lemma witness34 :
    ∃ G : SimpleGraph (Fin 34), Chemical G ∧ wiener G ≤ 1409 := by
  exact packed_graph
    10712240701080_000213250002080_010314260103080_020415270204080_030508280305080_040609290406080_050710300507080_000611310600080_041820211509082_051921220810082_062022230911082_071621231012082_001617221113082_011718231214082_021618191315082_031719201408082_111214272317081_121315281618081_081314291719081_091415301820081_081015311921081_080911242022081_091012252123081_101113262216081_002128333125086_012229322426086_022330332527086_031631322628086_041724332729086_051825322830086_061926332931086_072027323024086_252729313333093_242628303232093
    1409 (by decide +kernel)

private lemma witness35 :
    ∃ G : SimpleGraph (Fin 35), Chemical G ∧ wiener G ≤ 1484 := by
  exact packed_graph
    141730320601084_151831330002084_161932340103084_172028330204084_141829340305084_151928300406084_162029310500084_161821251308086_171922260709086_182023270810086_141921240911086_152022251012086_141623261113086_151724271207086_000410122015085_010511131416085_020607121517085_000308131618085_010407091719085_020508101820085_030609111914085_071033342722084_081128342123084_091228292224084_101329302325084_071130312426084_081231322527084_091332332621084_030522233429085_040623242830085_000524252931085_010625263032085_000226273133085_010321273234085_020421223328085
    1484 (by decide +kernel)

private lemma witness36 :
    ∃ G : SimpleGraph (Fin 36), Chemical G ∧ wiener G ≤ 1578 := by
  exact packed_graph
    121622261101089_131723270002089_121418280103089_131519290204089_141620300305089_151721310406089_161822320507089_171923330608089_121820340709089_131921350810089_142022240911089_152123251000089_000208352313089_010309241214089_020410251315089_030511261416089_000406271517089_010507281618089_020608291719089_030709301820089_040810311921089_050911322022089_000610332123089_010711342212089_101326343525085_111427352426085_001524282527085_011625292628085_021726302729085_031827312830085_041928322931085_052029333032085_062130343133085_072231353234085_082324323335085_091225333424085
    1578 (by decide +kernel)

private lemma witness37 :
    ∃ G : SimpleGraph (Fin 37), Chemical G ∧ wiener G ≤ 1698 := by
  exact packed_graph
    151827290701091_081928300002091_092029310103091_102124300204091_112225310305091_122324260406091_131625270507091_141726280600091_012021271509090_022122280810090_032223290911090_041623301012090_051617311113090_061718241214090_071819251315090_001920261408090_061112342317092_071213351618092_001314321719092_011415331820092_020815341921092_030809352022092_040910322123092_051011332216092_030513283125092_040614292426092_050715302527092_000608312628092_010709242729092_000210252830092_010311262931092_020412273024092_182234363533094_192335363234094_162032363335094_172133363432094_323334353636100
    1698 (by decide +kernel)

private lemma witness38 :
    ∃ G : SimpleGraph (Fin 38), Chemical G ∧ wiener G ≤ 1794 := by
  exact packed_graph
    112128350701094_122229320002094_132330330103094_141631340204094_151724350305094_081825320406094_091926330507094_102027340600094_051920291509093_062021300810093_072122310911093_002223241012093_011623251113093_021617261214093_031718271315093_041819281408093_031213202317095_041314211618095_051415221719095_060815231820095_070809161921095_000910172022095_011011182123095_021112192216095_041125313125093_051224262426093_061325272527093_071426282628093_001527292729093_010828302830093_020929312931093_031024303024093_010536373533100_020636373234100_030736373335100_000436373432100_323334353636094_323334353737094
    1794 (by decide +kernel)

private lemma witness39 :
    ∃ G : SimpleGraph (Fin 39), Chemical G ∧ wiener G ≤ 1859 := by
  exact packed_graph
    21123341201094_031224350002094_000425360103094_010513370204094_020614380305094_030715260406094_040816270507094_050917280608094_061018290709094_071119300810094_081220310911094_000921321012094_011022331100094_031623382514094_041724261315094_051825271416094_061319281517094_071420291618094_081521301719094_091622311820094_101723321921094_111824332022094_121925342123094_001320352224094_011421362325094_021522372413094_051431343827098_061532352628098_071633362729098_081734372830098_091835382931098_101926363032098_112027373133098_122128383234098_002226293335098_012327303436098_022428313537098_032529323638098_041330333726098
    1859 (by decide +kernel)

private lemma witness40 :
    ∃ G : SimpleGraph (Fin 40), Chemical G ∧ wiener G ≤ 1990 := by
  exact packed_graph
    252728300901099_262829310002099_202729320103099_202128330204099_212229340305099_202223350406099_212324360507099_222425370608099_232526380709099_242627390800099_121831361911100_131932371012100_101433381113100_111534391214100_121630351315100_131731361416100_141832371517100_151933381618100_101634391719100_111730351810100_020305312921099_030406322022099_040507332123099_050608342224099_060709352325099_000708362426099_010809372527099_000209382628099_000103392729099_010204302820099_001419293931100_011015203032100_021116213133100_031217223234100_041318233335100_051419243436100_061015253537100_071116263638100_081217273739100_091318283830100
    1990 (by decide +kernel)

private lemma witness41 :
    ∃ G : SimpleGraph (Fin 41), Chemical G ∧ wiener G ≤ 2122 := by
  exact packed_graph
    172025320501102_122126330002102_132227340103102_142328350204102_151829300305102_161924310400102_071115261107103_060816270608103_070917280709103_081012290810103_091113240911103_061014251006103_010920311713102_021021321214102_031122331315102_040623341416102_050718351517102_000819301612102_041621252319102_051722261820102_001223271921102_011318282022102_021419292123102_031520242218102_051023302925102_001118312426102_010619322527102_020720332628102_030821342729102_040922352824102_041724373531102_051225383032102_001326363133102_011427373234102_021528383335102_031629363430102_323539403837110_303339403638110_313439403736110_363738403939118_363738394040118
    2122 (by decide +kernel)

private lemma witness42 :
    ∃ G : SimpleGraph (Fin 42), Chemical G ∧ wiener G ≤ 2240 := by
  exact packed_graph
    21214151301106_031315160002106_000416170103106_010517180204106_020618190305106_030719200406106_040820210507106_050921220608106_061022230709106_071123240810106_081224250911106_091325261012106_001026271113106_011114271200106_001330362715107_000131371416107_010232381517107_020333391618107_030434401719107_040535411820107_050628361921107_060729372022107_070830382123107_080931392224107_091032402325107_101133412426107_111228342527107_121329352614107_202633374129107_212734382830107_142235392931107_152336403032107_162437413133107_172528383234107_182629393335107_192730403436107_142031413537107_152128323638107_162229333739107_172330343840107_182431353941107_192532364028107
    2240 (by decide +kernel)

private lemma witness43 :
    ∃ G : SimpleGraph (Fin 43), Chemical G ∧ wiener G ≤ 2352 := by
  exact packed_graph
    142329400301110_152030410002110_122131400103110_132228410200110_081333390705109_091434360406109_101535370507109_111232380604109_041229411109109_051330400810109_061431410911109_071528401008109_020708341513109_030409351214109_000510321315109_010611331412109_182125281917111_192226291618111_162327301719111_172024311816111_011936422321109_021637422022109_031738422123109_001839422220109_192628322725111_162729332426111_172430342527111_182531352624111_031116243129108_000817252830108_010918262931108_021019273028108_071424393533109_041525363234109_051226373335109_061327383432109_052033383937109_062134393638109_072235363739109_042332373836109_000209114141109_010308104040109_202122234242110
    2352 (by decide +kernel)

private lemma witness44 :
    ∃ G : SimpleGraph (Fin 44), Chemical G ∧ wiener G ≤ 2475 := by
  exact packed_graph
    112328331001113_122429340002113_132530350103113_142631360204113_152732370305113_162228380406113_172329390507113_182430400608113_192531410709113_202632420810113_212227430900113_001617422112112_011718431113112_021819331214112_031920341315112_042021351416112_051121361517112_061112371618112_071213381719112_081314391820112_091415401921112_101516412011112_051035393223113_000636402224113_010737412325113_020838422426113_030939432527113_041033402628113_000534412729113_010635422830113_020736432931113_030833373032113_040934383122113_001327314334112_011428323335112_021522293436112_031623303537112_041724313638112_051825323739112_061922263840112_072023273941112_082124284042112_091125294143112_101226304233112
    2475 (by decide +kernel)

private lemma witness45 :
    ∃ G : SimpleGraph (Fin 45), Chemical G ∧ wiener G ≤ 2580 := by
  exact packed_graph
    152123321401115_162224330002115_172325340103115_182426350204115_192527360305115_202628370406115_212729380507115_152228390608115_162329400709115_151724410810115_161825420911115_171926431012115_182027441113115_192128301214115_202229311300115_000709362916115_010810371517115_020911381618115_031012391719115_041113401820115_051214411921115_000613422022115_010714432123115_000208442224115_010309302325115_020410312426115_030511322527115_040612332628115_050713342729115_060814352815115_132437384431114_142538393032114_002639403133114_012740413234114_022841423335114_032942433436114_041543443537114_051630443638114_061730313739114_071831323840114_081932333941114_092033344042114_102134354143114_112235364244114_122336374330114
    2580 (by decide +kernel)

private lemma witness46 :
    ∃ G : SimpleGraph (Fin 46), Chemical G ∧ wiener G ≤ 2703 := by
  exact packed_graph
    31319200501118_041420210002118_051521220103118_001622230204118_011718230305118_021218190400118_202538441107117_212639450608117_222740440709117_232841450810117_182936440911117_192437451006117_052836421713118_002937431214118_012438421315118_022539431416118_032640421517118_042741431612118_040510352319117_000511301820117_000106311921117_010207322022117_020308332123117_030409342218117_111433362925116_061534372426116_071635382527116_081730392628116_091231402729116_101332412824116_192731353531117_202830323032117_212931333133117_222432343234117_232533353335117_182630343430117_101224394137119_111325403638119_061426413739119_071527363840119_081628373941119_091729384036119_121416434343120_131517424242120_060810454545117_070911444444117
    2703 (by decide +kernel)

private lemma witness47 :
    ∃ G : SimpleGraph (Fin 47), Chemical G ∧ wiener G ≤ 2829 := by
  exact packed_graph
    111321260301119_081422270002119_091523240103119_101220250200119_192229440705123_162330440406123_172031440507123_182128440604123_011824251109121_021925260810121_031626270911121_001724271008121_032829331513120_002930341214120_013031351315120_022831321412120_051032361917119_061133371618119_070834381719119_040935391816119_030639462321121_000736462022121_010437462123121_020538462220121_020811432725122_030809402426122_000910412527122_011011422624122_071215423129121_041213432830121_051314402931121_061415413028121_151634373533118_121735383234118_131832393335118_141933363432118_162135433937120_172232403638120_182333413739120_192034423836120_253037454341120_263138454042120_272839454143120_242936454240120_040506074444123_404142434545120_202122234646119
    2829 (by decide +kernel)

private lemma witness48 :
    ∃ G : SimpleGraph (Fin 48), Chemical G ∧ wiener G ≤ 2960 := by
  exact packed_graph
    91937440701123_102038450002123_112139460103123_122232470204123_132333400305123_141634410406123_151735420507123_081836430600123_070915331509122_000810340810122_010911350911122_021012361012122_031113371113122_041214381214122_051315391315122_060814321408122_052436442317124_062537451618124_072638461719124_002739471820124_012832401921124_022933412022124_033034422123124_043135432216124_163345473125124_173440462426124_183541472527124_193640422628124_203741432729124_213842442830124_223943452931124_233244463024124_031520313933123_040821243234123_050922253335123_061023263436123_071116273537123_001217283638123_011318293739123_021419303832123_042025274741124_052126284042124_062227294143124_072328304244124_001629314345124_011724304446124_021825314547124_031924264640124
    2960 (by decide +kernel)

private lemma witness49 :
    ∃ G : SimpleGraph (Fin 49), Chemical G ∧ wiener G ≤ 3101 := by
  exact packed_graph
    81524290601126_091625300002126_101726310103126_111827320204126_121921330305126_132022340406126_071423280500126_063743441308125_003844450709125_013945460810125_024046470911125_034147481012125_043542481113125_053642431207125_061718212015126_001819221416126_011920231517126_021420241618126_031415251719126_041516261820126_051617271914126_041436452722128_051537462123128_061638472224128_001739482325128_011840422426128_021941432527128_032035442621128_062934353429128_002830362830128_012931372931128_023032383032128_033133393133128_043234403234128_052833413328128_122728464136127_132129473537127_072230483638127_082331423739127_092432433840127_102533443941127_112634454035127_121325384843126_071326394244126_070827404345126_080921414446126_091022354547126_101123364648126_111224374742126
    3101 (by decide +kernel)

private lemma witness50 :
    ∃ G : SimpleGraph (Fin 50), Chemical G ∧ wiener G ≤ 3235 := by
  exact packed_graph
    10921370901130_000222380002130_010323390103130_020424300204130_030525310305130_040626320406130_050727330507130_060828340608130_070929350709130_000820360800130_152143441911130_162244451012130_172345461113130_182446471214130_192547481315130_102648491416130_112740491517130_122840411618130_132941421719130_142042431810130_091922282921130_001023292022130_011120242123130_021221252224130_031322262325130_041423272426130_051524282527130_061625292628130_071720262729130_081821272820130_033540433931130_043641443032130_053742453133130_063843463234130_073944473335130_083045483436130_093146493537130_003240473638130_013341483739130_023442493830130_161730374941127_171831384042127_181932394143127_101930334244127_101131344345127_111232354446127_121333364547127_131434374648127_141535384749127_151636394840127
    3235 (by decide +kernel)

private lemma witness51 :
    ∃ G : SimpleGraph (Fin 51), Chemical G ∧ wiener G ≤ 3408 := by
  exact packed_graph
    142226430201130_122324440002130_132125420100130_293038460504131_273136470305131_283237450403131_293441450807135_273539460608135_283340470706135_173437431110136_153538440911136_163336421009136_013047491413131_023145501214131_003246481312131_102026331716137_111824341517137_091925351615137_162228382019136_172329361820136_152127371918136_022040442322135_001841422123135_011939432221135_011641502625137_021739482426137_001540492524137_040720412928130_050818392729130_030619402827130_031237423231131_041338433032131_051436443130131_081115503534136_060916483335136_071017493433136_041119323837132_050920303638132_031018313736132_072325284140135_082126293941135_062224274039135_021122304443134_000923314244134_011021324342134_050613494746132_030714504547132_040812484645132_142534475049134_122635454850134_132433464948134
    3408 (by decide +kernel)

private lemma witness52 :
    ∃ G : SimpleGraph (Fin 52), Chemical G ∧ wiener G ≤ 3570 := by
  exact packed_graph
    274346510701137_284447480002137_294045490103137_304146500204137_314247510305137_244043480406137_254144490507137_264245500600137_232935471509138_163036400810138_173137410911138_182438421012138_192539431113138_202632441214138_212733451315138_222834461408138_092533342317136_102634351618136_112735361719136_122836371820136_132937381921136_143038392022136_153132392123136_082432332216136_051123413125138_061216422426138_071317432527138_001418442628138_011519452729138_020820462830138_030921472931138_041022403024138_132223503933137_141623513234137_151617483335137_081718493436137_091819503537137_101920513638137_112021483739137_122122493832137_020509314741136_030610244042136_040711254143136_000512264244136_010613274345136_020714284446136_000315294547136_010408304640136_010534385149141_020635394850141_030732364951141_000433375048141
    3570 (by decide +kernel)

private lemma witness53 :
    ∃ G : SimpleGraph (Fin 53), Chemical G ∧ wiener G ≤ 3722 := by
  exact packed_graph
    71128360301140_040829370002140_050930380103140_061031390200140_012536400705141_022637410406141_032738420507141_002439430604141_011642451109138_021743460810138_031840470911138_001941441008138_263649501513141_273750511214141_243848511315141_253948491412141_081843491917139_091940501618139_101641511719139_111742481816139_222535412321142_232632422022142_202733432123142_212434402220142_071423452725142_041520462426142_051221472527142_061322442624142_002931323129144_012830332830144_022931342931144_032830353028144_212846513533139_222947483234139_233044493335139_203145503432139_000412383937141_010513393638141_020614363739141_030715373836141_041017234341140_051118204042140_060819214143140_070916224240140_112734524745140_082435524446140_092532524547140_102633524644140_141519335149139_121516344850139_121317354951139_131418325048139_444546475252140
    3722 (by decide +kernel)

private lemma witness54 :
    ∃ G : SimpleGraph (Fin 54), Chemical G ∧ wiener G ≤ 3879 := by
  exact packed_graph
    51011370201146_030911380002146_040910360100146_013341530504145_023439510305145_003540520403145_121832390807146_131930400608146_142031410706146_010226291110145_000224270911145_000125281009145_062947481413142_072745491214142_082846501312142_212644531716144_222442511517144_232543521615144_064143512019144_073944521820144_084042531918144_153547502322142_163345482123142_173446492221142_101644462625144_111742472426144_091543452524144_101341472928142_111439452729142_091240462827142_073743503231145_083844483032145_063642493130145_032236523534142_042337533335142_052138513433142_023233503837143_003034483638143_013135493736143_040619284140144_050720293941144_030818274039144_162025324443144_171826304244144_151924314342144_132226284746143_142324294547143_122125274645143_122231375049141_132332384850141_142130364948141_041618355352144_051719335153144_031520345251144
    3879 (by decide +kernel)

private lemma witness55 :
    ∃ G : SimpleGraph (Fin 55), Chemical G ∧ wiener G ≤ 4066 := by
  exact packed_graph
    81922430301149_091623400002149_101720410103149_111821420200149_091831340705149_101928350406149_111629320507149_081730330604149_000729421109148_010430430810148_020531400911148_030628411008148_223137521513147_232838521214147_202939521315147_213036521412147_010637441917147_020738451618147_030439461719147_000536471816147_021443512321149_031540482022149_001241492123149_011342502220149_333940532725147_343641532426147_353742532527147_323843532624147_051113333129149_060814342830149_070915352931149_041012323028149_062731503533149_072428513234149_042529483335149_052630493432149_151925443937147_121626453638147_131727463739147_141824473836147_011021244341149_021122254042149_030823264143149_000920274240149_163646514745146_173747484446146_183844494547146_193945504644146_213445545149148_223546544850148_233247544951148_203344545048148_121314155252144_242526275353144_484950515454148
    4066 (by decide +kernel)

private lemma witness56 :
    ∃ G : SimpleGraph (Fin 56), Chemical G ∧ wiener G ≤ 4228 := by
  exact packed_graph
    41322510201152_051423520002152_031221530100152_021043500504152_001144480305152_010942490403152_192249540807153_202350540608153_182148540706153_053640441110150_033741420911150_043839431009150_022939491413152_002740501214152_012841481312152_192442461716150_202543471517150_182644451615150_081737472019151_061538451820151_071636461918151_020831512322150_000632522123150_010730532221150_152734532625150_162835512426150_172933522524150_132433472928150_142534452729150_122635462827150_233537383231149_213336383032149_223436373130149_262731413534151_242832393335151_252930403433151_092031323837149_101830323638149_111930313736149_111234554140153_091335553941153_101433554039153_051015514443151_031116524244151_040917534342151_171928504746150_152029484547150_161827494645150_040814465049152_050612474850152_030713454948152_002125425352151_012226435153151_022324445251151_060708555454154_394041545555154
    4228 (by decide +kernel)

private lemma witness57 :
    ∃ G : SimpleGraph (Fin 57), Chemical G ∧ wiener G ≤ 4418 := by
  exact packed_graph
    213240530301155_223341540002155_233442550103155_203543520200155_061227510705154_071324480406154_041425490507154_051526500604154_283242441109155_293343450810155_303440460911155_313541471008155_042438471513156_052539441214156_062636451315156_072737461412156_333840501917156_343941511618156_353642481719156_323743491816156_035051542321155_004851552022155_014849522123155_024950532220155_051234432725154_061335402426154_071432412527154_041533422624154_083839523129155_093639532830155_103637542931155_113738553028155_000819263533155_010916273234155_021017243335155_031118253432155_141829303937155_151930313638155_121628313739155_131728293836155_001016254341153_011117264042153_020818274143153_030919244240153_081354564745156_091455564446156_101552564547156_111253564644156_051821225149155_061922234850155_071620234951155_041720215048155_032228465553156_002329475254156_012030445355156_022131455452156_444546475656156
    4418 (by decide +kernel)

private lemma witness58 :
    ∃ G : SimpleGraph (Fin 58), Chemical G ∧ wiener G ≤ 4599 := by
  exact packed_graph
    193244450301158_163345460002158_173446470103158_183544470200158_081516310705159_091217280406159_101318290507159_111419300604159_041250521109159_051351530810159_061448540911159_071549551008159_050818371513159_060919381214159_071016391315159_041117361412159_010414511917159_020515481618159_030612491719159_000713501816159_244348532321159_254049542022159_264150552123159_274251522220159_203037562725159_213138572426159_222839562527159_232936572624159_052645573129159_062746562830159_072447572931159_042544563028159_003637543533158_013738553234158_023839523335158_033639533432158_152732353937157_122432333638157_132533343739157_142634353836157_214650534341159_224751544042159_234448554143159_204549524240159_000331424745157_000128434446157_010229404547157_020330414644157_101720425149159_111821434850159_081922404951159_091623415048159_082334435553159_092035405254159_102132415355159_112233425452159_242629315757159_252728305656159
    4599 (by decide +kernel)

private lemma witness59 :
    ∃ G : SimpleGraph (Fin 59), Chemical G ∧ wiener G ≤ 4786 := by
  exact packed_graph
    81215490201164_061316500002164_071417480100164_192122280504161_202223290305161_182123270403161_011724420807164_021525430608164_001626440706164_333646541110161_343747550911161_353845561009161_002838461413163_012936471214163_022737451312163_000747511716160_010845521517160_020646531615160_052532442019162_032630421820162_042431431918162_030535412322161_030433392123161_040534402221161_062035582625164_071833582426164_081934582524164_051436492928162_031237502729162_041338482827162_193643563231161_203744543032161_183842553130161_092225453534162_102326463335162_112124473433162_091327303837161_101428313638161_111229323736161_224953554140162_235051563941162_214852544039162_061932514443163_072030524244163_081831534342163_111416334746162_091217344547162_101315354645162_022941575049164_002739574850164_012840574948164_154042545352162_164143555153162_173944565251162_093141515655161_103239525456161_113040535554161_484950585757166_242526575858166
    4786 (by decide +kernel)

private lemma witness60 :
    ∃ G : SimpleGraph (Fin 60), Chemical G ∧ wiener G ≤ 4995 := by
  exact packed_graph
    253145580901167_263246590002167_273347500103167_283448510204167_293549520305167_203640530406167_213741540507167_223842550608167_233943560709167_243044570800167_354751581911167_364852591012167_374950531113167_384051541214167_394152551315167_304253561416167_314354571517167_324455581618167_334556591719167_344650571810167_052129462921164_062022472022164_072123482123164_082224492224164_092325402325164_002426412426164_012527422527164_022628432628164_032729442729164_042028452820164_091547523931167_001648533032167_011749543133167_021840553234167_031941563335167_041042573436167_051143583537167_061244593638167_071345503739167_081446513830167_051324334941167_061425344042167_071526354143167_081627364244167_091728374345167_001829384446167_011920394547167_021021304648167_031122314749167_041223324840167_021219385951167_031013395052167_041114305153167_051215315254167_061316325355167_071417335456167_081518345557167_091619355658167_001017365759167_011118375850167
    4995 (by decide +kernel)

private lemma witness61 :
    ∃ G : SimpleGraph (Fin 61), Chemical G ∧ wiener G ≤ 5192 := by
  exact packed_graph
    92124420301173_102225430002173_112326400103173_082027410200173_293946580705169_303647590406169_313744560507169_283845570604169_032125471109172_002226440810172_012327450911172_022024461008172_141733411513170_151834421214170_121935431315170_131632401412170_154853541917170_124954551618170_135052551719170_145152531816170_031131482321170_000828492022170_010929502123170_021030512220170_001136522725172_010837532426172_020938542527172_031039552624172_072135503129170_042232512830170_052333482931170_062034493028170_152936413533169_123037423234169_133138433335169_142839403432169_052432603937170_062533603638170_072634603739170_042735603836170_021535444341171_031232454042171_001333464143171_011434474240171_060940594745170_071041564446170_041142574547170_050843584644170_162030505149170_172131514850170_182228484951170_192329495048170_181924565553169_161925575254169_161726585355169_171827595452169_064552585957168_074653595658168_044754565759168_054455575856168_363738396060172
    5192 (by decide +kernel)

private lemma witness62 :
    ∃ G : SimpleGraph (Fin 62), Chemical G ∧ wiener G ≤ 5378 := by
  exact packed_graph
    333740540301173_343841550002173_353942520103173_323643530200173_181937520705172_161938530406172_161739540507172_171836550604172_294251611109174_304348610810174_314049610911174_284150611008174_141921491513172_151622501214172_121723511315172_131820481412172_050613311917172_060714281618172_040715291719172_040512301816172_153449592321173_123550562022173_133251572123173_143348582220173_303439442725176_313536452426176_283237462527176_293338472624176_111726593129173_081827562830173_091924572931173_101625583028173_032226473533175_002327443234175_012024453335175_022125463432175_030725443937174_000426453638174_010527463739174_020624473836174_001042554341174_011143524042174_020840534143174_030941544240174_243336504745175_253437514446175_263538484547175_273239494644175_091523465149173_101220474850173_111321444951173_081422455048173_020441585553173_030542595254173_000643565355173_010740575452173_212954605957173_223055605658173_233152605759173_202853605856173_565758596060172_080910116161176
    5378 (by decide +kernel)

private lemma witness63 :
    ∃ G : SimpleGraph (Fin 63), Chemical G ∧ wiener G ≤ 5589 := by
  exact packed_graph
    353744490801178_273638500002178_283739510103178_293840520204178_303941530305178_314042450406178_324143460507178_334244470608178_343643480700178_101731571710176_091132580911176_101233591012176_111334601113176_121435611214176_131527621315176_141628541416176_151729551517176_091630561609176_325152612619178_335253621820178_344553541921178_354546552022178_274647562123178_284748572224178_294849582325178_304950592426178_315051602518178_011422583528176_021523592729176_031624602830176_041725612931176_050926623032176_061018543133176_071119553234176_081220563335176_001321573427176_010851554437178_000252563638178_010353573739178_020445583840178_030546593941178_040647604042178_050748614143178_060849624244178_000750544336178_052021395346180_062122404547180_072223414648180_082324424749180_002425434850180_012526444951180_021826365052180_031819375153180_041920385245180_152032446255176_162133365456176_172234375557176_092335385658176_102427395759176_112528405860176_122629415961176_131830426062176_141931436154176
    5589 (by decide +kernel)

private lemma witness64 :
    ∃ G : SimpleGraph (Fin 64), Chemical G ∧ wiener G ≤ 5808 := by
  exact packed_graph
    41826580301183_051927590002183_061624560103183_071725570200183_003637490705184_013738500406184_023839510507184_033639480604184_272841461109182_242942470810182_253043440911182_263140451008182_283150541513180_282951551214180_293048521315180_303149531412180_023334631917181_033435601618181_003235611719181_013233621816181_364345512321181_374046482022181_384147492123181_394244502220181_020937572725183_031038582426183_001139592527183_010836562624183_081213583129180_091314592830180_101415562931180_111215573028180_181951533533180_161948543234180_161749553335180_171850523432180_040720273937184_040521243638184_050622253739184_060723263836184_112155614341181_082252624042181_092353634143181_102054604240181_102355624745181_112052634446181_082153604547181_092254614644181_071421335149181_041522344850181_051223354951181_061320325048181_143541455553180_153242465254180_123343475355180_133440445452180_022730615957181_032431625658181_002528635759181_012629605856181_174346596361182_184047566062182_194144576163182_164245586260182
    5808 (by decide +kernel)

private lemma witness65 :
    ∃ G : SimpleGraph (Fin 65), Chemical G ∧ wiener G ≤ 6030 := by
  exact packed_graph
    142840540901184_152941550002184_162042560103184_172143570204184_182244580305184_192345590406184_102446500507184_112547510608184_122648520709184_132749530800184_063657601911185_073758611012185_083859621113185_093950631214185_003051641315185_013152601416185_023253611517185_033354621618185_043455631719185_053556641810185_022129502921184_032022512022184_042123522123184_052224532224184_062325542325184_072426552426184_082527562527184_092628572628184_002729582729184_012028592820184_144148533931187_154249543032187_164043553133187_174144563234187_184245573335187_194346583436187_104447593537187_114548503638187_124649513739187_134047523830187_003239454941188_013033464042188_023134474143188_033235484244188_043336494345188_053437404446188_063538414547188_073639424648188_083037434749188_093138444840188_061320375951185_071421385052185_081522395153185_091623305254185_001724315355185_011825325456185_021926335557185_031027345658185_041128355759185_051229365850185_101561646461186_111660626062186_121761636163186_131862646264186_141960636360186
    6030 (by decide +kernel)

private lemma witness66 :
    ∃ G : SimpleGraph (Fin 66), Chemical G ∧ wiener G ≤ 6234 := by
  exact packed_graph
    91224250301190_101325260002190_111426270103190_081524270200190_123851520705189_133948530406189_143649540507189_153750550604189_033348541109191_003449550810191_013550520911191_023251531008191_000429581513189_010530591214189_020631561315189_030728571412189_384447541917188_394445551618188_364546521719188_374647531816188_253244622321188_263345632022188_273446602123188_243547612220188_000323432725189_000120402426189_010221412527189_020322422624189_153840633129188_123941602830188_133642612931188_143743623028188_112057653533189_082158653234189_092259653335189_102356653432189_061830573937188_071931583638188_041628593739188_051729563836188_252846564341189_262947574042189_273044584143189_243145594240189_161720424745188_171821434446188_181922404547188_161923414644188_050852625149190_060953634850190_071054604951190_041155615048190_041018485553190_051119495254190_060816505355190_070917515452190_143539405957189_153236415658189_123337425759189_133438435856189_222950646361188_233051646062188_203148646163188_212849646260188_606162636464188_323334356565188
    6234 (by decide +kernel)

private lemma witness67 :
    ∃ G : SimpleGraph (Fin 67), Chemical G ∧ wiener G ≤ 6516 := by
  exact packed_graph
    62943570301195_073040580002195_043141590103195_052842560200195_020920480705194_031021490406194_001122500507194_010823510604194_072541521109195_042642530810195_052743540911195_062440551008195_222845521513194_232946531214194_203047541315194_213144551412194_203437551917193_213538521618193_223239531719193_233336541816193_041416662321195_051517662022195_061218662123195_071319662220195_115660652725196_085761642426196_095862652527196_105963642624196_031237463129193_001338472830193_011439442931193_021536453028193_183436493533193_193537503234193_163238513335193_173339483432193_193132573937193_162833583638193_172934593739193_183035563836193_011142594341197_020843564042197_030940574143197_001041584240197_153046624745194_123147634446194_132844604547194_142945614644194_043560615149194_053261624850194_063362634951194_073460635048194_081217655553194_091318645254194_101419655355194_111516645452194_032439415957197_002536425658197_012637435759197_022738405856197_244648516361195_254748496062195_264449506163195_274550516260195_252753556565194_242652546464194_202122236666196
    6516 (by decide +kernel)

private lemma witness68 :
    ∃ G : SimpleGraph (Fin 68), Chemical G ∧ wiener G ≤ 6709 := by
  exact packed_graph
    192646530501196_202747480002196_212842490103196_222943500204196_232444510305196_182545520400196_122945461107197_132446470608197_142542470709197_152642430810197_162743440911197_172844451006197_063042611713198_073143621214198_083244631315198_093345641416198_103446651517198_113547601612198_052741592319196_002836541820196_012937551921196_022438562022196_032539572123196_042640582218196_040721572925196_050822582426196_000923592527196_011018542628196_021119552729196_030620562824196_125462663531199_135563673032199_145664663133199_155765673234199_165860663335199_175961673430199_195051644137197_205152653638197_215253603739197_224853613840197_234849623941197_184950634036197_020809124743197_030910134244197_041011144345197_050611154446197_000607164547197_010708174642197_013940645349197_024041654850197_033641604951197_043637615052197_053738625153197_003839635248197_192730575955197_202831585456197_212932595557197_222433545658197_232534555759197_182635565854197_173438506561198_123539516062198_133040526163198_143141536264198_153236486365198_163337496460198_303234676767205_313335666666205
    6709 (by decide +kernel)

private lemma witness69 :
    ∃ G : SimpleGraph (Fin 69), Chemical G ∧ wiener G ≤ 6957 := by
  exact packed_graph
    132830630501200_142931640002200_152432650103200_162533600204200_172634610305200_122735620400200_285160651107200_295260610608200_245361620709200_254862630810200_264963640911200_275064651006200_053944671713204_004045681214204_014146661315204_023647671416204_033742681517204_043843661612204_192330362319203_182031371820203_192132381921203_202233392022203_212334402123203_182235412218203_020845552925200_030946562426200_041047572527200_051142582628200_000643592729200_010744542824200_001861673531202_011962683032202_022063663133202_032164673234202_042265683335202_052360663430202_151848584137202_161949593638202_172050543739202_122151553840202_132252563941202_142353574036202_162745574743203_172846584244203_122947594345203_132442544446203_142543554547203_152644564642203_093651545349201_103752554850201_113853564951201_063948575052201_074049585153201_084150595248201_293845485955201_243946495456201_254047505557201_264142515658201_273643525759201_283744535854201_030607356561200_040708306062200_050809316163200_000910326264200_011011336365200_020611346460200_141732356867206_121530336668206_131631346766206
    6957 (by decide +kernel)

private lemma witness70 :
    ∃ G : SimpleGraph (Fin 70), Chemical G ∧ wiener G ≤ 7205 := by
  exact packed_graph
    121325560401205_131426570002205_101427580103205_101128590204205_111229550300205_273031690906206_283132650507206_293233660608206_253334670709206_263034680805206_020321611411205_030422621012205_000423631113205_000124641214205_010220601310205_363853591916207_373954551517207_353850561618207_363951571719207_353752581815207_143544652421207_103640662022207_113741672123207_123842682224207_133943692320207_000836652926206_010937662527206_020538672628206_030639682729206_040735692825206_050941513431206_050642523032206_060743533133206_070844543234206_080940503330206_171920293936207_151821253537207_161922263638207_151723273739207_161824283835207_213452554441207_223053564042207_233154574143207_243250584244207_203351594340207_464964674946206_454760684547206_464861694648206_474962654749206_454863664845206_173443625451205_183044635052205_193140645153205_153241605254205_163342615350205_041640605956206_001741615557206_011842625658206_021943635759206_031544645855206_144653556461204_104754566062204_114850576163204_124951586264204_134552596360204_062025486966205_072126496567205_082227456668205_092328466769205_052429476865205
    7205 (by decide +kernel)

private lemma witness71 :
    ∃ G : SimpleGraph (Fin 71), Chemical G ∧ wiener G ≤ 7441 := by
  exact packed_graph
    31346480501209_041447490002209_051542500103209_001643510204209_011744520305209_021245530400209_142939561107209_152440570608209_162541580709209_172636590810209_122737540911209_132838551006209_051031431713209_001132441214209_010633451315209_020734461416209_030835471517209_040930421612209_243337512319210_253438521820210_263539531921210_273040482022210_283141492123210_293236502218210_071858622925209_081959632426209_092054642527209_102155652628209_112256602729209_062357612824209_172141673531210_122236663032210_132337673133210_141838663234210_151939673335210_162040663430210_092331624137210_101832633638210_111933643739210_062034653840210_072135603941210_082230614036210_021751564743209_031252574244209_041353584345209_051448594446209_001549544547209_011650554642209_002145615349212_012246624850212_022347634951212_031842645052212_041943655153212_052044605248212_102646695955208_112747685456208_062842695557208_072943685658208_082444695759208_092545685854208_284053636561212_294148646062212_243649656163212_253750606264212_263851616365212_273952626460212_313335706767208_303234706666208_555759706969208_545658706868208_666768697070208
    7441 (by decide +kernel)

private lemma witness72 :
    ∃ G : SimpleGraph (Fin 72), Chemical G ∧ wiener G ≤ 7638 := by
  exact packed_graph
    212635640501212_222730650002212_232831600103212_182932610204212_192433620305212_202534630400212_193848651107212_203949600608212_214050610709212_224151620810212_233652630911212_183753641006212_183952651713212_194053601214212_204148611315212_213649621416212_223750631517212_233851641612212_031112662319212_040613671820212_050714681921212_000815692022212_010916702123212_021017712218212_043159682925212_053254692426212_003355702527212_013456712628212_023557662729212_033058672824212_012944683531212_022445693032212_032546703133212_042647713234212_052742663335212_002843673430212_101544534137212_111645483638212_061746493739212_071247503840212_081342513941212_091443524036212_344055594743213_354154564244213_303655574345213_313756584446213_323857594547213_333954584642213_061437555349212_071538564850212_081639574951212_091740585052212_101241595153212_111336545248212_254347535955213_264244485456213_274345495557213_284446505658213_294547515759213_244246525854213_020713706561212_030814716062212_040915666163212_051016676264212_001117686365212_010612696460212_182834627167212_192935636668212_202430646769212_212531656870212_222632606971212_232733617066212
    7638 (by decide +kernel)

private lemma witness73 :
    ∃ G : SimpleGraph (Fin 73), Chemical G ∧ wiener G ≤ 7976 := by
  exact packed_graph
    122843580301218_132940590002218_143041560103218_153142570200218_192246510705219_162347480406219_172044490507219_182145500604219_102546521109219_112647530810219_082744540911219_092445551008219_002064671513218_012164651214218_022265661315218_032366671412218_053439551917220_063536521618220_073237531719220_043338541816220_061234562321216_071335572022216_041432582123216_051533592220216_113152702725216_082853712426216_092954682527216_103055692624216_002538423129218_012639432830218_022736402931218_032437413028218_182249593533217_192350563234217_162051573335217_172148583432217_173060723937219_183161723638219_192862723739219_162963723836219_013051714341219_023148684042219_032849694143219_002950704240219_061062664745220_071163674446220_040860644547220_050961654644220_053541715149219_063242684850219_073343694951219_043440705048219_081724595553219_091825565254219_101926575355219_111627585452219_022033535957217_032134545658217_002235555759217_012332525856217_364667686361221_374764696062221_384465706163221_394566716260221_121346616765220_131447626466220_141544636567220_121545606664220_264149607169219_274250616870219_244351626971219_254048637068219_363738397272216
    7976 (by decide +kernel)

private lemma witness74 :
    ∃ G : SimpleGraph (Fin 74), Chemical G ∧ wiener G ≤ 8167 := by
  exact packed_graph
    335159620501221_345254630002221_355355640103221_304856650204221_314957600305221_325058610400221_192545701107221_202646710608221_212747660709221_222842670810221_232943680911221_182444691006221_284461721713222_294562731214222_244663721315222_254764731416222_264265721517222_274360731612222_113649542319220_063750551820220_073851561921220_083952572022220_094053582123220_104148592218220_111439402925221_061540412426221_071636412527221_081736372628221_091237382729221_101338392824221_034452623531221_044553633032221_054648643133221_004749653234221_014250603335221_024351613430221_182627584137220_192728593638220_202829543739220_212429553840220_222425563941220_232526574036220_091634694743221_101735704244221_111230714345221_061331664446221_071432674547221_081533684642221_032332665349220_041833674850220_051934684951220_002035695052220_012130705153220_022231715248220_011838645955220_021939655456220_032040605557220_042141615658220_052236625759220_002337635854220_041734566561221_051235576062221_001330586163221_011431596264221_021532546365221_031633556460221_084548697167220_094649706668220_104750716769220_114251666870220_064352676971220_074453687066220_121416737373223_131517727272223
    8167 (by decide +kernel)

private lemma witness75 :
    ∃ G : SimpleGraph (Fin 75), Chemical G ∧ wiener G ≤ 8400 := by
  exact packed_graph
    214550551101224_224651560002224_234752570103224_123653580204224_133754590305224_143848550406224_153949560507224_164050570608224_174151580709224_184252590810224_194348530911224_204449541000224_034447602313224_043645611214224_053746621315224_063847631416224_073639641517224_083740651618224_093841661719224_103942671820224_114043681921224_004144692022224_014245702123224_024346712212224_253550663525224_242651672426224_252752682527224_262853692628224_272954702729224_283055712830224_293156602931224_303257613032224_313358623133224_323459633234224_333548643335224_243449653424224_031316714737224_041417603638224_051518613739224_061619623840224_071720633941224_081821644042224_091922654143224_102023664244224_111221674345224_001322684446224_011423694547224_021215704636224_051034725949224_061135734850224_000724744951224_010825725052224_020926735153224_031027745254224_041128725355224_000529735456224_010630745557224_020731725658224_030832735759224_040933745848224_123037667161224_133138676062224_143239686163224_153340696264224_163441706365224_173542716466224_182443606567224_192544616668224_202645626769224_212746636870224_222847646971224_232936657060224_485154577473224_495255587274224_505356597372224
    8400 (by decide +kernel)

private lemma witness76 :
    ∃ G : SimpleGraph (Fin 76), Chemical G ∧ wiener G ≤ 8758 := by
  exact packed_graph
    194045750301231_164146720002231_174247730103231_184344740200231_093359730705234_103456740406234_113557750507234_083258720604234_071741751109232_041842720810232_051943730911232_061640741008232_233263651513230_203360661214230_213461671315230_223562641412230_011152691917230_020853701618230_030954711719230_001055681816230_135059652321232_145156662022232_154857672123232_124958642220232_293336372725230_303437382426230_313538392527230_283236392624230_275052613129230_245153622830230_254854632931230_264955603028230_071227713533231_041324683234231_051425693335231_061526703432231_242743483937230_242540493638230_252641503739230_262742513836230_001137424341230_010838434042230_020939404143230_031036414240230_034959614745230_005056624446230_015157634547230_024858604644230_223036475149230_233137444850230_202838454951230_212939465048230_162864735553228_172965745254228_183066755355228_193167725452228_052145585957233_062246595658233_072347565759233_042044575856233_133147696361229_142844706062229_152945716163229_123046686260229_152352666765229_122053676466229_132154646567229_142255656664229_193363707169229_163460716870229_173561686971229_183262697068229_010709557573231_020410527274231_030511537375231_000608547472231
    8758 (by decide +kernel)

private lemma witness77 :
    ∃ G : SimpleGraph (Fin 77), Chemical G ∧ wiener G ≤ 9107 := by
  exact packed_graph
    112025350601239_121426360002239_131527370103239_071621380204239_081722390305239_091823400406239_101924410500239_031542571308236_041643580709236_051744590810236_061845600911236_001946611012236_012047621113236_021448561207236_011321532015235_020722541416235_030823551517235_040924491618235_051025501719235_061126511820235_001227521914235_031465692722237_041563662123237_051664672224237_061765682325237_001866692426237_011963672527237_022064682621237_374054583429235_384155592830235_353949602931235_364050613032235_374151623133235_353852563234235_363953573328235_003033734136237_013134743537237_022832753638237_032933763739237_043034703840237_052831713941237_062932724035237_074961694843236_085062634244236_095156644345236_105257654446236_115358664547236_125459674648236_135560684742236_173042625550235_183143564951235_193244575052235_203345585153235_143446595254235_152847605355235_162948615449235_133344506257234_073445515658234_082846525759234_092947535860234_103048545961234_113142556062234_123243496156234_222643766964238_232744706365238_212445716466238_222546726567238_232647736668238_242748746769238_212542756863238_396472757671240_406573767072240_416670747173240_356771757274240_366872767375240_376970737476240_386371747570240
    9107 (by decide +kernel)

private lemma witness78 :
    ∃ G : SimpleGraph (Fin 78), Chemical G ∧ wiener G ≤ 9378 := by
  exact packed_graph
    154552760501239_164653770002239_174748720103239_124249730204239_134350740305239_144451750400239_255156731107240_265257740608240_275358750709240_284859760810240_294954770911240_245055721006240_033338701713239_043439711214239_053540661315239_003041671416239_013136681517239_023237691612239_242934402319242_242535411820242_252630361921242_262731372022242_272832382123242_282933392218242_111819682925239_061920692426239_072021702527239_082122712628239_092223662729239_101823672824239_152063663531241_162164673032241_172265683133241_122360693234241_131861703335241_141962713430241_162039544137244_172140553638244_122241563739244_132336573840244_141837583941244_151938594036244_035053664743242_044851674244242_054952684345242_005053694446242_014851704547242_024952714642242_020943465349242_031044474850242_041142454951242_050643465052242_000744475153242_010842455248242_103661635955243_113762645456243_063863655557243_073960645658243_084061655759243_094160625854243_335759756561241_345458766062241_355559776163241_305456726264241_315557736365241_325658746460241_142830427167237_152931436668237_162432446769237_172533456870237_122634466971237_132735477066237_021163757773237_030664767274237_040765777375237_050860727476237_000961737577237_011062747672237
    9378 (by decide +kernel)

private lemma witness79 :
    ∃ G : SimpleGraph (Fin 79), Chemical G ∧ wiener G ≤ 9588 := by
  exact packed_graph
    273031750301244_242831720002244_252829730103244_262930740200244_155468760705241_125569770406241_135270760507241_145371770604241_616970751109242_627071720810242_636871730911242_606869741008242_053135361513242_062832371214242_072933381315242_043034391412242_384149671917242_394250641618242_364351651719242_374048661816242_354151702321242_324248712022242_334349682123242_344050692220242_014754622725244_024455632426244_034552602527244_004653612624244_010213643129242_020314652830242_000315662931242_000112673028242_132174783533243_142275783234243_152372783335243_122073783432243_121845483937244_131946493638244_141647503739244_151744513836244_192359734341242_162056744042242_172157754143242_182258724240242_253949624745242_263650634446242_273751604547242_243848614644242_192136475149243_162237444850243_172338454951243_182039465048243_062657665553244_072758675254244_042459645355244_052556655452244_415557595957246_425256585658246_435357595759246_405456585856246_112646626361244_082747636062244_092444606163244_102545616260244_172854776765243_182955766466243_193052776567243_163153766664243_041011227169240_050811236870240_060809206971240_070910217068240_010934437573243_021035407274243_031132417375243_000833427472243_040665677777240_050764667676240_323334357878244
    9588 (by decide +kernel)

private lemma witness80 :
    ∃ G : SimpleGraph (Fin 80), Chemical G ∧ wiener G ≤ 9848 := by
  exact packed_graph
    162851670701247_172952680002247_183053690103247_193154700204247_202455710305247_212548640406247_222649650507247_232750660600247_214761751509248_224062760810248_234163770911248_164256781012248_174357791113248_184458721214248_194559731315248_204660741408248_001130682317247_011231691618247_021324701719247_031425711820247_041526641921247_050827652022247_060928662123247_071029672216247_041876793125244_051972772426244_062073782527244_072174792628244_002272752729244_012373762830244_021674772931244_031775783024244_404768713933245_404164693234245_414265703335245_424366713436245_434464673537245_444565683638245_454666693739245_464767703832245_093233504741247_103334514042247_113435524143247_123536534244247_133637544345247_143738554446247_153839484547247_083239494640247_054661765549248_064762774850248_074063784951248_004156795052248_014257725153248_024358735254248_034459745355248_044560755448248_115159616357247_125260625658247_135361635759247_145456625860247_155557635961247_084856586062247_094957596163247_105058606256247_052033367165245_062134376466245_072235386567245_002336396668245_011632376769245_021733386870245_031834396971245_041932357064245_132528527973244_142629537274244_152730547375244_082831557476244_092429487577244_102530497678244_112631507779244_122427517872244
    9848 (by decide +kernel)

private lemma witness81 :
    ∃ G : SimpleGraph (Fin 81), Chemical G ∧ wiener G ≤ 10137 := by
  exact packed_graph
    404446680201255_414247660002255_394345670100255_083059620504249_063157600305249_073258610403249_043864740807251_053665720608251_033763730706251_172324661110248_152125670911248_162226681009248_182122651413250_192223631214250_202123641312250_105156791716249_115254801517249_095355781615249_123442462019251_133543471820251_143344451918251_101214312322250_111213322123250_091314302221250_093852752625248_103653762426248_113751772524248_435059652928250_444857632729250_424958642827250_032360793231249_042161803032249_052262783130249_206871723534252_186669733335252_196770743433252_072552603837248_082653613638248_062451623736248_025457784140253_005558793941253_015659804039253_011829774443251_021927754244251_002028764342251_022055774746251_001856754547251_011954764645251_285165705049248_295263714850248_275364694948248_152638485352248_162436495153248_172537505251248_163947695655252_174045705456252_154146715554252_042839735958253_052940745759253_032741725857253_043036776261248_053137756062248_033238766160248_081328496564251_061429506365251_071227486463251_010934726867253_021035736668253_001133746766253_345054797170250_354855806971250_334956787069250_073359667473253_083457677274253_063558687372253_244346617776248_254447627577248_264245607675248_173239718079249_153040697880249_163141707978249
    10137 (by decide +kernel)

private lemma witness82 :
    ∃ G : SimpleGraph (Fin 82), Chemical G ∧ wiener G ≤ 10537 := by
  exact packed_graph
    30530340701259_040631350002259_050724360103259_000625370204259_010726380305259_000227390406259_010328320507259_020429330600259_313647541509253_243740550810253_253841480911253_263942491012253_273243501113253_283344511214253_293445521315253_303546531408253_192128402317255_202229411618255_212330421719255_162231431820255_172324441921255_161825452022255_171926462123255_182027472216255_020920753125256_031021762426256_041122772527256_051223782628256_061316792729256_071417722830256_001518732931256_010819743024256_061270803933255_071371813234255_001464803335255_011565813436255_020866803537255_030967813638255_041068803739255_051169813832255_091653644741256_101754654042256_111855664143256_121948674244256_132049684345256_142150694446256_152251704547256_082352714640256_104358635549258_114456594850258_124557604951258_134658615052258_144759625153258_154060635254258_084156615355258_094257625448258_495467736357259_505568745658259_485169755759259_495270765860259_505371775961259_515464786062259_525565796163259_485366726256259_344061777165256_354162786466256_364263796567256_374356726668256_384457736769256_394558746870256_324659756971256_334760767064256_296367767973263_305668777274263_315769787375263_245870797476263_255971727577263_266064737678263_276165747779263_286266757872263_323436388181257_333537398080257
    10537 (by decide +kernel)

private lemma witness83 :
    ∃ G : SimpleGraph (Fin 83), Chemical G ∧ wiener G ≤ 10712 := by
  exact packed_graph
    344350810301258_354051800002258_324148810103258_334249800200258_303653600705257_313754610406257_283855620507257_293952630604257_202327711109258_202124680810258_212225690911258_222326701008258_163447601513260_173544611214260_183245621315260_193346631412260_122737631917257_132438601618257_142539611719257_152636621816257_080936652321257_091037662022257_101138672123257_081139642220257_091758732725257_101859742426257_111956752527257_081657722624257_067174763129257_076875772830257_046972782931257_057073793028257_021460753533260_031561723234260_001262733335260_011363743432260_041920793937256_051621763638256_061722773739256_071823783836256_014554574341257_024655584042257_034752594143257_004453564240257_134352654745260_144053664446260_154154674547260_124255644644260_026670715149259_036768714850259_006468694951259_016569705048259_074244665553259_044345675254259_054046645355259_064147655452259_264376825957258_274077825658258_244178825759258_254279825856258_041217326361259_051318336062259_061419346163259_071516356260259_234750546765258_204451556466258_214548526567258_224649536664258_092949507169259_103050516870259_113148516971259_082848497068259_273033817573258_243134807274258_252835817375258_262932807472258_283756787977258_293857797678258_303958767779258_313659777876258_010373758181258_000272748080258_565758598282260
    10712 (by decide +kernel)

private lemma witness84 :
    ∃ G : SimpleGraph (Fin 84), Chemical G ∧ wiener G ≤ 11004 := by
  exact packed_graph
    252667740601261_262768750002261_212769760103261_212263700204261_222364710305261_232465720406261_242566730500261_346776811308261_286870820709261_296971830810261_306372770911261_316473781012261_326574791113261_336675801207261_294049732015261_304150741416261_313551751517261_323652761618261_333753701719261_343854711820261_283955721914261_020347512722261_030448522123261_040542532224261_050643542325261_000644552426261_000145492527261_010246502621261_082035573429263_091436582830263_101537592931263_111638603032263_121739613133263_131840623234263_071941563328263_162867834136263_172968773537263_183069783638263_193163793739263_203264803840263_143365813941263_153466824035263_234960804843263_245061814244263_255162824345263_265256834446263_275357774547263_215458784648263_225559794742263_142642635550262_152743644951262_162144655052262_172245665153262_182346675254262_192447685355262_202548695449262_344572786257263_284673795658263_294774805759263_304875815860263_314276825961263_324370836062263_334471776156263_031038496964262_041139506365262_051240516466262_061341526567262_000735536668262_010836546769262_020937556863262_030818617671261_040919627072261_051020567173261_061114577274261_001215587375261_011316597476261_020717607570261_103646628378263_113747567779263_123848577880263_133942587981263_074043598082263_084144608183263_093545618277263
    11004 (by decide +kernel)

private lemma witness85 :
    ∃ G : SimpleGraph (Fin 85), Chemical G ∧ wiener G ≤ 11300 := by
  exact packed_graph
    113237520401267_123338530002267_133439540103267_143035500204267_103136510300267_070832710906266_080933720507266_050934730608266_050630740709266_060731700805266_042023711411265_002124721012265_012022731113265_022123741214265_032224701310265_273152601916265_283253611517265_293354621618265_253450631719265_263051641815265_101237792421264_111338752022264_121439762123264_101335772224264_111436782320264_183748682926267_193849692527267_153945652628267_163546662729267_173647672825267_030819823431264_040915833032264_000516843133264_010617803234264_020718813330264_032328573936267_042429583537267_002025593638267_012126553739267_022227563835267_475672794441265_485773754042265_495874764143265_455970774244265_465571784340265_274367754946267_284468764547267_294069774648267_254165784749267_264266794845267_031860675451267_041961685052267_001562695153267_011663655254267_021764665350267_384463835956266_394064845557266_354160805658266_364261815759266_374362825855266_155057796461267_165158756062267_175259766163267_185355776264267_195456786360267_274853746966267_284954706567267_294550716668267_254651726769267_264752736865267_091443667471265_051044677072265_061140687173265_071241697274265_081342657370265_214145617976265_224246627577265_234347637678265_244448647779265_204049607875265_335781848481266_345880828082266_305981838183266_315582848284266_325680838380266
    11300 (by decide +kernel)

private lemma witness86 :
    ∃ G : SimpleGraph (Fin 86), Chemical G ∧ wiener G ≤ 11750 := by
  exact packed_graph
    92936580701273_103037590002273_113138600103273_122439610204273_132532620305273_142633630406273_152734560507273_082835570600273_071113651509275_001214660810275_011315670911275_020814681012275_030915691113275_040810701214275_050911711315275_061012641408275_607075832317273_617176801618273_626477811719273_636578821820273_566679831921273_576772802022273_586873812123273_596974822216273_033545773125271_043646782426271_053747792527271_063840722628271_073941732729271_003242742830271_013343752931271_023444763024271_042951723933272_053052733234272_063153743335272_072454753436272_002555763537272_012648773638272_022749783739272_032850793832272_274458754741272_284559764042272_294660774143272_304761784244272_314062794345272_244163724446272_254256734547272_264357744640272_375865715549273_385964664850273_396065674951273_326166685052273_336267695153273_346368705254273_355669715355273_365764705448273_062046546357269_072147555658269_002240485759269_012341495860269_021642505961269_031743516062269_041844526163269_051945536256269_151849557165275_081948506466275_092049516567275_102150526668275_112251536769275_122352546870275_131653556971275_141748547064275_212732457973268_222833467274268_232934477375268_163035407476268_173136417577268_182437427678268_192538437779268_202639447872268_172184858381290_182284858082290_192384858183290_162084858280290_808182838484286_808182838585286
    11750 (by decide +kernel)

private lemma witness87 :
    ∃ G : SimpleGraph (Fin 87), Chemical G ∧ wiener G ≤ 11904 := by
  exact packed_graph
    285256841101273_295357850002273_305458860103273_315559840204273_324856850305273_334957860406273_345058840507273_355159850608273_244852860709273_254953840810273_265054850911273_275155861000273_446871752313274_456069761214274_466170771315274_476271781416274_366063791517274_376164801618274_386265811719274_396366821820274_406467831921274_416568722022274_426669732123274_436770742212274_085368733525274_095469742426274_105570752527274_115671762628274_005760772729274_015861782830274_025962792931274_034863803032274_044964813133274_055065823234274_065166833335274_075267723424274_165165804737274_175266813638274_185367823739274_195468833840274_205569723941274_215670734042274_225771744143274_235860754244274_125961764345274_134862774446274_144963784547274_155064794636274_040831455949273_050932464850273_061033474951273_071134365052273_000835375153273_010924385254273_021025395355273_031126405456273_000427415557273_010528425658273_020629435759273_030730445848273_131628437161274_141729446062274_151830456163274_161931466264274_172032476365274_182133366466274_192234376567274_202335386668274_122124396769274_132225406870274_142326416971274_121527427060274_213540788373274_222441797274274_232542807375274_122643817476274_132744827577274_142845837678274_152946727779274_163047737880274_173136747981274_183237758082274_193338768183274_203439778272274_000306098685272_010407108486272_020508118584272
    11904 (by decide +kernel)

private lemma witness88 :
    ∃ G : SimpleGraph (Fin 88), Chemical G ∧ wiener G ≤ 12243 := by
  exact packed_graph
    313673861001278_323774870002278_223875770103278_233976780204278_244066790305278_254167800406278_264268810507278_274369820608278_283370830709278_293471840810278_303572850900278_234152602112278_244253611113278_254354621214278_263344631315278_273445641416278_283546651517278_293647551618278_303748561719278_313849571820278_323950581921278_224051592011278_022144643223279_031145652224279_041246552325279_051347562426279_061448572527279_071549582628279_081650592729279_091751602830279_101852612931279_001953623032279_012054633122279_081452694334278_091553703335278_101654713436278_001744723537278_011845733638278_021946743739278_032047753840278_042148763941278_051149664042278_061250674143278_071351684233278_142236655445277_152337554446277_162438564547277_172539574648277_182640584749277_192741594850277_202842604951277_212943615052277_113033625153277_123134635254277_133235645344277_172445686556279_182546695557279_192647705658279_202748715759279_212849725860279_112950735961279_123051746062279_133152756163279_143253766264279_152254666365279_162344676455279_044164817667279_054265826668279_064355836769279_073356846870279_083457856971279_093558867072279_103659877173279_003760777274279_013861787375279_023962797476279_034063807566279_027381848778278_037482857779278_047583867880278_057684877981278_066677858082278_076778868183278_086879878284278_096977808385278_107078818486278_007179828587278_017280838677278
    12243 (by decide +kernel)

private lemma witness89 :
    ∃ G : SimpleGraph (Fin 89), Chemical G ∧ wiener G ≤ 12604 := by
  exact packed_graph
    62242771101284_072343780002284_081244790103284_091345800204284_101446810305284_111547820406284_001636830507284_011737720608284_021838730709284_031939740810284_042040750911284_052141761000284_021323522313283_031214531214283_041315541315283_051416551416283_061517561517283_071618571618283_081719581719283_091820591820283_101921481921283_112022492022283_002123502123283_011222512212283_425164803525284_435265812426284_445366822527284_455467832628284_465568722729284_475669732830284_365770742931284_375871753032284_385960763133284_394861773234284_404962783335284_415063793424284_063052854737284_073153863638284_083254873739284_093355843840284_103456853941284_113557864042284_002458874143284_012559844244284_022648854345284_032749864446284_042850874547284_052951844636284_203344645949283_213445654850283_223546664951283_232447675052283_122536685153283_132637695254283_142738705355283_152839715456283_162940605557283_173041615658283_183142625759283_193243635848283_325679807161283_335780816062283_345881826163283_355982836264283_244872836365283_254972736466283_265073746567283_275174756668283_285275766769283_295376776870283_305477786971283_315578797060283_072864658373282_082965667274282_093066677375282_103167687476282_113268697577282_003369707678282_013470717779282_023560717880282_032460617981282_042561628082282_052662638183282_062763648272282_394347888785283_364044888486283_374145888587283_384246888684283_848586878888280
    12604 (by decide +kernel)

private lemma witness90 :
    ∃ G : SimpleGraph (Fin 90), Chemical G ∧ wiener G ≤ 12879 := by
  exact packed_graph
    223460670801285_233561680002285_242762690103285_252854700204285_262955710305285_183056630406285_193157640507285_203258650608285_213359660700285_233658871710285_243759880911285_253860891012285_263961811113285_184062821214285_194154831315285_204255841416285_214356851517285_224457861609285_051350682619286_061451691820286_071552701921286_081653712022286_001745632123286_010946642224286_021047652325286_031148662426286_041249672518286_023946633528286_034047642729286_044148652830286_054249662931286_064350673032286_074451683133286_083652693234286_003753703335286_013845713427286_093340414437286_103441423638286_113542433739286_122743443840286_132836443941286_142936374042286_153037384143286_163138394244286_173239404336286_223569765346285_232770774547285_242871784648285_252963794749285_263064804850285_183165724951285_193266735052285_203367745153285_213468755245285_031472856255286_041573865456286_051674875557286_061775885658286_070976895759286_081077815860286_001178825961286_011279836062286_021380846154286_052227487164287_062328496365287_072429506466287_082530516567287_002631526668287_011832536769287_021933456870287_032034466971287_042135477063287_505481868073288_515582877274288_525683887375288_535784897476288_455881857577288_465982867678288_476083877779288_486184887880288_496285897972288_125972768982288_136073778183288_146174788284288_156275798385288_165476808486288_175572778587288_095673788688288_105774798789288_115875808881288
    12879 (by decide +kernel)

private lemma witness91 :
    ∃ G : SimpleGraph (Fin 91), Chemical G ∧ wiener G ≤ 13286 := by
  exact packed_graph
    243474871201290_253575880002290_133676890103290_143777900204290_153865780305290_162666790406290_172767800507290_182868810608290_192969820709290_203070830810290_213171840911290_223272851012290_233373861100290_022841502514294_032942511315294_043039431416294_053140441517294_063241451618294_073342461719294_083443471820294_093544481921294_103645492022294_113746502123294_123847512224294_002639482325294_012740492413294_052453803827291_062554812628291_071355822729291_081456832830291_091557842931291_101658853032291_111759863133291_121860873234291_001961883335291_012062893436291_022163903537291_032264783638291_042352793726291_152472775140294_162565733941294_131766744042294_141867754143294_151968764244294_162069774345294_172165704446294_182266714547294_192367724648294_202468734749294_212569744850294_132270754951294_142371765039294_385562876453290_265663885254290_275764895355290_285258905456290_295359785557290_305460795658290_315561805759290_325662815860290_335763825961290_345864836062290_355259846163290_365360856264290_375461866352290_044045827766293_054146836567293_064247846668293_074348856769293_084449866870293_094550876971293_104651887072293_113947897173293_124048907274293_004149787375293_014250797476293_024351807577293_033944817665293_043756749079292_053857757880292_062658767981292_072759778082292_082860658183292_092961668284292_103062678385292_113163688486292_123264698587292_003352708688292_013453718789292_023554728890292_033655738978292
    13286 (by decide +kernel)

private lemma witness92 :
    ∃ G : SimpleGraph (Fin 92), Chemical G ∧ wiener G ≤ 13616 := by
  exact packed_graph
    65564870301297_075265840002297_045366850103297_055467860200297_023476770705297_033577780406297_003278790507297_013376790604297_122124301109298_132225310810298_142326280911298_152027291008298_083369731513299_093470741214299_103571751315299_113268721412299_314571801917294_284668811618294_294769821719294_304470831816294_113686912321293_083787882022293_093884892123293_103985902220293_086366842725298_096067852426298_106164862527298_116265872624298_101765783129295_111866792830295_081967762931295_091664773028295_061557893533299_071258903234299_041359913335299_051456883432299_205156853937296_214857863638296_224958873739296_235059843836296_457479884341294_467576894042294_477277904143294_447378914240294_194350534745296_164051544446296_174148554547296_184249524644296_374652605149296_384753614850296_394454624951296_364555635048296_014748805553297_024449815254297_034550825355297_004651835452297_353682895957297_323783905658297_333880915759297_343981885856297_254873746361297_264974756062297_275072756163297_245172736260297_002631696765294_012728706466294_022429716567294_032530686664294_151767807169294_121864816870294_131965826971294_141666837068294_154262637573297_124360637274297_134060617375297_144161627472297_040730417977293_040531427678293_050628437779293_060729407876293_165258688381296_175359698082296_185456708183296_195557718280296_012224398785295_022325368486295_032026378587295_002127388684295_213540599189296_223241568890296_233342578991296_203443589088296
    13616 (by decide +kernel)

private lemma witness93 :
    ∃ G : SimpleGraph (Fin 93), Chemical G ∧ wiener G ≤ 13920 := by
  exact packed_graph
    121848590201301_131949570002301_142050580100301_354145620504298_333946600305298_344047610403298_293559900807300_273357910608300_283458920706300_475976821110298_455777830911298_465875811009298_002861831413299_012962811214299_022760821312299_195371751716299_205169761517299_185270771615299_001771842019303_011569851820303_021670861918303_343842702322298_353643712123298_333744692221298_364266732625300_374367742426300_384468722524300_071451672928301_081252682729301_061353662827301_448084873231300_427885883032300_437986893130300_040723893534299_050821873335299_030622883433299_222461803837297_232562783638297_212660793736297_044961854140298_055062863941298_034860844039298_212431654443298_222532634244298_232630644342298_031055584746298_041156594547298_050954574645298_004169735049302_013970744850302_024071724948302_162780885352298_172878895153298_152979875251298_477475845655299_457276855456299_467377865554299_010710475958301_020811455759301_000609465857301_041438416261298_051236396062298_031337406160298_436876916564297_446677926365297_426775906463297_242964826867299_252765836668299_262863816766299_161923487170300_172021496971300_151822507069300_265055907473301_244856917274301_254954927372301_111554657776298_091655637577298_101756647675298_313752828079301_323853837880301_303651817978301_111368808382299_091466788183299_101267798281299_183041548685303_193139558486303_203240568584303_303453918988298_313551928789298_323352908887298_066572899291299_076373879092299_086474889190299
    13920 (by decide +kernel)

private lemma witness94 :
    ∃ G : SimpleGraph (Fin 94), Chemical G ∧ wiener G ≤ 14218 := by
  exact packed_graph
    435968730701301_446069740002301_456170750103301_466271760204301_476364770305301_405665780406301_415766790507301_425867720600301_256780901509302_266881910810302_276982900911302_287083911012302_297184901113302_306485911214302_316586901315302_246687911408302_363783922317304_373884931618304_383985921719304_323986931820304_323387921921304_333480932022304_343581922123304_353682932216304_153865723125304_083966732426304_093267742527304_103368752628304_113469762729304_123570772830304_133671782931304_143764793024304_192026633933305_202127563234305_212228573335305_222329583436305_162330593537305_161731603638305_171824613739305_181925623832305_055358854741303_065459864042303_075560874143303_004861804244303_014962814345303_025063824446303_035156834547303_045257844640303_437187885549302_446480894850302_456581884951302_466682895052302_476783885153302_406884895254302_416985885355302_427086895448302_053346776357301_063447785658301_073540795759301_003641725860301_013742735961301_023843746062301_033944756163301_043245766256301_041331497165300_051424506466300_061525516567300_070826526668300_000927536769300_011028546870300_021129556971300_031230487064300_072459767973303_002560777274303_012661787375303_022762797476303_032863727577303_042956737678303_053057747779303_063158757872303_082143498781302_092244508082302_102345518183302_111646528284302_121747538385302_131840548486302_141941558587302_152042488680302_485052548989302_495153558888302_081012149191302_091113159090302_161820229393306_171921239292306
    14218 (by decide +kernel)

private lemma witness95 :
    ∃ G : SimpleGraph (Fin 95), Chemical G ∧ wiener G ≤ 14560 := by
  exact packed_graph
    465470790401307_475071750002307_485172760103307_495273770204307_455374780300307_215779840906306_225875800507306_235976810608306_245577820709306_205678830805306_162339551411307_172435561012307_182036571113307_192137581214307_152238591310307_147484861916307_107080871517307_117181881618307_127282891719307_137383851815307_091276872421306_051377882022306_061478892123306_071079852224306_081175862320306_457290942926304_467390912527304_477491922628304_487092932729304_497193942825304_526067763431307_536168773032307_546269783133307_506365793234307_516466753330307_114060693936307_124161653537307_134262663638307_144363673739307_104464683835307_356684874441306_366780884042306_376881894143306_386982854244306_396583864340306_042560654946306_002661664547306_012762674648306_022863684749306_032964694845306_013373875451308_023474885052308_033070895153308_043171855254308_003272865350308_081062945956307_091163905557307_051264915658307_061360925759307_071461935855307_303545586461307_313646596062307_323747556163307_333848566264307_343949576360307_333644456966307_343740466567307_303841476668307_313942486769307_323543496865307_001628527471309_011729537072309_021825547173309_031926507274309_041527517370309_010624347976307_020720307577307_030821317678307_040922327779307_000523337875307_061641908481307_071742918082307_081843928183307_091944938284307_051540948380307_192343538986305_152444548587305_162040508688305_172141518789305_182242528885305_252656809491304_262757819092304_272858829193304_282959839294304_252955849390304
    14560 (by decide +kernel)

private lemma witness96 :
    ∃ G : SimpleGraph (Fin 96), Chemical G ∧ wiener G ≤ 14880 := by
  exact packed_graph
    163047791101313_173136800002313_183237810103313_193338820204313_203439830305313_213540720406313_222441730507313_232542740608313_122643750709313_132744760810313_142845770911313_152946781000313_083040892313309_093141901214309_103242911315309_113343921416309_003444931517309_013545941618309_022446951719309_032547841820309_042636851921309_052737862022309_062838872123309_072939882212309_061856753525310_071957762426310_082058772527310_092159782628310_102248792729310_112349802830310_001250812931310_011351823032310_021452833133310_031553723234310_041654733335310_051755743424310_012048784737312_022149793638312_032250803739312_042351813840312_051252823941312_061353834042312_071454724143312_081555734244312_091656744345312_101757754446312_111858764547312_001959774636312_283661895949308_293762904850308_303863914951308_313964925052308_324065935153308_334166945254308_344267955355308_354368845456308_244469855557308_254570865658308_264671875759308_274760885848308_596567877161308_486668886062308_496769896163308_506870906264308_516971916365308_526070926466308_536171936567308_546062946668308_556163956769308_566264846870308_576365856971308_586466867060308_053342858373311_063443867274311_073544877375311_082445887476311_092546897577311_102647907678311_112736917779311_002837927880311_012938937981311_023039948082311_033140958183311_043241848272311_195569839585309_205670728486309_215771738587309_225860748688309_235961758789309_124862768890309_134963778991309_145064789092309_155165799193309_165266809294309_175367819395309_185468829484309
    14880 (by decide +kernel)

private lemma witness97 :
    ∃ G : SimpleGraph (Fin 97), Chemical G ∧ wiener G ≤ 15344 := by
  exact packed_graph
    193539570301316_163236580002316_173337590103316_183438560200316_133336740705314_143437750406314_153538720507314_123239730604314_496373821109318_506074830810318_516175800911318_486272811008318_072229471513316_042330441214316_052031451315316_062128461412316_012762831917315_022463801618315_032560811719315_002661821816315_143265762321315_153366772022315_123467782123315_133564792220315_174062762725315_184163772426315_194260782527315_164361792624315_154968963129317_125069962830317_135170962931317_144871963028317_010720383533314_020421393234314_030522363335314_000623373432314_010434493937315_020535503638315_030632513739315_000733483836315_245152784341318_254853794042318_264954764143318_275055774240318_137187894745314_146884904446314_156985914547314_127086884644314_113139415149318_082836424850318_092937434951318_103038405048318_405758845553317_415859855254317_425659865355317_435657875452317_035455695957316_005255705658316_015253715759316_025354685856316_091826716361314_101927686062314_111624696163314_081725706260314_237890926765316_207991936466316_217688946567316_227789956664316_284559617169316_294656626870316_304757636971316_314458607068316_061189937573319_070890947274319_040991957375319_051088927472319_202442667977316_212543677678316_222640647779316_232741657876316_101785898381319_111886908082319_081987918183319_091684888280319_455283958785317_465380928486317_475481938587317_445582948684317_476675839189316_446772808890316_456473818991316_466574829088316_647585949593321_657286959294321_667387929395321_677484939492321_282930319696320
    15344 (by decide +kernel)

private lemma witness98 :
    ∃ G : SimpleGraph (Fin 98), Chemical G ∧ wiener G ≤ 15565 := by
  exact packed_graph
    385070890701317_395171900002317_325264910103317_335365920204317_345466930305317_355567940406317_364868950507317_374969880600317_293986881509319_303287890810319_313380900911319_243481911012319_253582921113319_263683931214319_273784941315319_283885951408319_375874902317319_385975911618319_396076921719319_326177931820319_336278941921319_346379952022319_355672882123319_365773892216319_115383843125318_125484852426318_135585862527318_144886872628318_154980872729318_085080812830318_095181822931318_105282833024318_020919453933317_031020463234317_041121473335317_051222403436317_061323413537317_071416423638317_001517433739317_010818443832317_354147704741319_364042714042319_374143644143319_384244654244319_394345664345319_324446674446319_334547684547319_344046694640319_062765965549318_072866974850318_002967964951318_013068975052318_023169965153318_032470975254318_042571965355318_052664975448318_226078876357317_236179805658317_166272815759317_176373825860317_185674835961317_195775846062317_205876856163317_215977866256317_024255797165316_034348726466316_044449736567316_054550746668316_064651756769316_074752766870316_004053776971316_014154787064316_225865937973317_235966947274317_166067957375317_176168887476317_186269897577317_196370907678317_205671917779317_215764927872317_102829578781318_112930588082318_123031598183318_132431608284318_142425618385318_152526628486318_082627638587318_092728568680318_070822759589317_000923768890317_011016778991317_021117789092317_031218799193317_041319729294317_051420739395317_061521749488317_485052549797317_495153559696317
    15565 (by decide +kernel)

private lemma witness99 :
    ∃ G : SimpleGraph (Fin 99), Chemical G ∧ wiener G ≤ 15936 := by
  exact packed_graph
    124959670501320_135054680002320_145155690103320_155256700204320_165357710305320_174858660400320_335158731107322_345259740608322_355354750709322_304855760810322_314956770911322_325057721006322_005195961713320_015290971214320_025391981315320_034892961416320_044993971517320_055094981612320_192344542319321_182045551820321_192146561921321_202247572022321_212342582123321_182243592218321_495483892925322_505578842426322_515679852527322_525780862628322_535881872729322_485982882824322_093739973531325_103840983032325_113941963133325_063640973234325_073741983335325_083638963430325_333547744137321_303442753638321_313543763739321_303244773840321_313345723941321_323446734036321_223762954743321_233863904244321_183964914345321_194065924446321_204160934547321_213661944642321_050915295349323_001016244850323_011117254951323_020612265052323_030713275153323_040814285248323_010818245955322_020919255456322_031020265557322_041121275658322_050622285759322_000723295854322_467688916561323_477789926062323_427284936163323_437385946264323_447486956365323_457587906460323_056986937167322_007087946668322_017188956769322_026689906870322_036784916971322_046885927066322_114062827773323_064163837274323_073664787375323_083765797476323_093860807577323_103961817672323_257481858379321_267582867880321_277683877981321_287778888082321_297279898183321_247380848278321_256270838985324_266371788486324_276466798587324_286567808688324_296068818789324_246169828884324_134365699591322_144460709092322_154561719193322_164662669294322_174763679395322_124264689490322_121532359897320_131630339698320_141731349796320
    15936 (by decide +kernel)

private lemma witness100 :
    ∃ G : SimpleGraph (Fin 100), Chemical G ∧ wiener G ≤ 16355 := by
  exact packed_graph
    346172810901328_356273820002328_366374830103328_376475840204328_386576850305328_396677860406328_306778870507328_316879880608328_326970890709328_336071800800328_243366891911325_253467801012325_263568811113325_273669821214325_283760831315325_293861841416325_203962851517325_213063861618325_223164871719325_233265881810325_165378952921325_175479962022325_185570972123325_195671982224325_105772992325325_115873902426325_125974912527325_135075922628325_145176932729325_155277942820325_061740713931327_071841723032327_081942733133327_091043743234327_001144753335327_011245763436327_021346773537327_031447783638327_041548793739327_051649703830327_306190974941328_316291984042328_326392994143328_336490934244328_346591944345328_356692954446328_366793964547328_376894974648328_386995984749328_396096994840328_276871855951326_286972865052326_296073875153326_206174885254326_216275895355326_226376805456326_236477815557326_246578825658326_256679835759326_266770845850326_091449526961328_001540536062328_011641546163328_021742556264328_031843566365328_041944576466328_051045586567328_061146596668328_071247506769328_081348516860328_082239597971329_092330507072329_002431517173329_012532527274329_022633537375329_032734547476329_042835557577329_052936567678329_062037577779329_072138587870329_091155958981327_001256968082327_011357978183327_021458988284327_031559998385327_041650908486327_051751918587327_061852928688327_071953938789327_081054948880327_254043859991328_264144869092328_274245879193328_284346889294328_294447899395328_204548809496328_214649819597328_224047829698328_234148839799328_244249849890328
    16355 (by decide +kernel)

private lemma small_comparisons (n : ℕ) (lo : 5 ≤ n) (hi : n ≤ 48) :
    ∃ W : ℕ, (∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H ≤ W) ∧
      (2 * W + 6 * n < 2 * (n * n) + 4 ∨ 2 * W + 23 * n < 3 * (n * n) + 24 ∨
      (3 * W + 4 * n + 133 < 4 * (n * n) ∧ 3 * W + 234 < 4 * (n * n) ∧
        5 * W + 12 * n + 637 < 7 * (n * n))) := by
  interval_cases n
  · exact ⟨_, witness5, by decide⟩
  · exact ⟨_, witness6, by decide⟩
  · exact ⟨_, witness7, by decide⟩
  · exact ⟨_, witness8, by decide⟩
  · exact ⟨_, witness9, by decide⟩
  · exact ⟨_, witness10, by decide⟩
  · exact ⟨_, witness11, by decide⟩
  · exact ⟨_, witness12, by decide⟩
  · exact ⟨_, witness13, by decide⟩
  · exact ⟨_, witness14, by decide⟩
  · exact ⟨_, witness15, by decide⟩
  · exact ⟨_, witness16, by decide⟩
  · exact ⟨_, witness17, by decide⟩
  · exact ⟨_, witness18, by decide⟩
  · exact ⟨_, witness19, by decide⟩
  · exact ⟨_, witness20, by decide⟩
  · exact ⟨_, witness21, by decide⟩
  · exact ⟨_, witness22, by decide⟩
  · exact ⟨_, witness23, by decide⟩
  · exact ⟨_, witness24, by decide⟩
  · exact ⟨_, witness25, by decide⟩
  · exact ⟨_, witness26, by decide⟩
  · exact ⟨_, witness27, by decide⟩
  · exact ⟨_, witness28, by decide⟩
  · exact ⟨_, witness29, by decide⟩
  · exact ⟨_, witness30, by decide⟩
  · exact ⟨_, witness31, by decide⟩
  · exact ⟨_, witness32, by decide⟩
  · exact ⟨_, witness33, by decide⟩
  · exact ⟨_, witness34, by decide⟩
  · exact ⟨_, witness35, by decide⟩
  · exact ⟨_, witness36, by decide⟩
  · exact ⟨_, witness37, by decide⟩
  · exact ⟨_, witness38, by decide⟩
  · exact ⟨_, witness39, by decide⟩
  · exact ⟨_, witness40, by decide⟩
  · exact ⟨_, witness41, by decide⟩
  · exact ⟨_, witness42, by decide⟩
  · exact ⟨_, witness43, by decide⟩
  · exact ⟨_, witness44, by decide⟩
  · exact ⟨_, witness45, by decide⟩
  · exact ⟨_, witness46, by decide⟩
  · exact ⟨_, witness47, by decide⟩
  · exact ⟨_, witness48, by decide⟩

private lemma comparisons (n : ℕ) (lo : 49 ≤ n) (hi : n ≤ 100) :
    ∃ W : ℕ, (∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H ≤ W) ∧
      (17 * W + 70 * n + 7101 < 29 * (n * n) ∨
        5 * W + 22 * n + 5633 < 9 * (n * n)) ∧
      (19 * W + 140 * n + 14847 < 33 * (n * n) ∨
      19 * W + 14847 < 28 * (n * n) + 135 * n ∨
      (19 * W + 60 * n + 10279 < 33 * (n * n) ∧
        27 * W + 180 * n + 28951 < 49 * (n * n))) := by
  interval_cases n
  · exact ⟨_, witness49, by decide⟩
  · exact ⟨_, witness50, by decide⟩
  · exact ⟨_, witness51, by decide⟩
  · exact ⟨_, witness52, by decide⟩
  · exact ⟨_, witness53, by decide⟩
  · exact ⟨_, witness54, by decide⟩
  · exact ⟨_, witness55, by decide⟩
  · exact ⟨_, witness56, by decide⟩
  · exact ⟨_, witness57, by decide⟩
  · exact ⟨_, witness58, by decide⟩
  · exact ⟨_, witness59, by decide⟩
  · exact ⟨_, witness60, by decide⟩
  · exact ⟨_, witness61, by decide⟩
  · exact ⟨_, witness62, by decide⟩
  · exact ⟨_, witness63, by decide⟩
  · exact ⟨_, witness64, by decide⟩
  · exact ⟨_, witness65, by decide⟩
  · exact ⟨_, witness66, by decide⟩
  · exact ⟨_, witness67, by decide⟩
  · exact ⟨_, witness68, by decide⟩
  · exact ⟨_, witness69, by decide⟩
  · exact ⟨_, witness70, by decide⟩
  · exact ⟨_, witness71, by decide⟩
  · exact ⟨_, witness72, by decide⟩
  · exact ⟨_, witness73, by decide⟩
  · exact ⟨_, witness74, by decide⟩
  · exact ⟨_, witness75, by decide⟩
  · exact ⟨_, witness76, by decide⟩
  · exact ⟨_, witness77, by decide⟩
  · exact ⟨_, witness78, by decide⟩
  · exact ⟨_, witness79, by decide⟩
  · exact ⟨_, witness80, by decide⟩
  · exact ⟨_, witness81, by decide⟩
  · exact ⟨_, witness82, by decide⟩
  · exact ⟨_, witness83, by decide⟩
  · exact ⟨_, witness84, by decide⟩
  · exact ⟨_, witness85, by decide⟩
  · exact ⟨_, witness86, by decide⟩
  · exact ⟨_, witness87, by decide⟩
  · exact ⟨_, witness88, by decide⟩
  · exact ⟨_, witness89, by decide⟩
  · exact ⟨_, witness90, by decide⟩
  · exact ⟨_, witness91, by decide⟩
  · exact ⟨_, witness92, by decide⟩
  · exact ⟨_, witness93, by decide⟩
  · exact ⟨_, witness94, by decide⟩
  · exact ⟨_, witness95, by decide⟩
  · exact ⟨_, witness96, by decide⟩
  · exact ⟨_, witness97, by decide⟩
  · exact ⟨_, witness98, by decide⟩
  · exact ⟨_, witness99, by decide⟩
  · exact ⟨_, witness100, by decide⟩

/-- No minimum under the deficit-four clique hypotheses has order at
most 100. All comparisons below 53 are included for completeness. -/
private lemma excluded_interval (hn : 5 ≤ n) (hc : Chemical G) (hu : G.degree u ≤ 2)
    (hcl : ∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b)
    (hdef : (∑ z, (4 - G.degree z)) = 4)
    (hm : ∀ H : SimpleGraph (Fin n), Chemical H → wiener G ≤ wiener H) :
    100 < n := by
  by_contra! h
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hd := hc.1.preconnected.degree_pos_of_nontrivial u
  rcases le_or_gt n 48 with hs | hs
  · obtain ⟨w, ⟨H, hH, hw⟩, hb⟩ := small_comparisons n hn hs
    have := (hm H hH).trans hw
    have hshort := short_bound hc hu hd hcl hdef hm
    have hedge := edge_floor hc hdef
    omega
  obtain ⟨w, ⟨H, hH, hw⟩, h1, h2⟩ := comparisons n hs h
  have := (hm H hH).trans hw
  have hnear := near_moore hc hu hcl hdef hm
  have hdeg : G.degree u = 1 ∨ G.degree u = 2 := by omega
  rcases hdeg with he | he
  · have := hnear.1 he
    omega
  · have hb := hnear.2 he
    have hp := paired_bound hc he hcl hdef hm
    omega

/-- A vertex of degree at most two with no regular neighbor. -/
def H1 : Prop := ∀ n : ℕ, 100 < n → ∀ G : SimpleGraph (Fin n), Chemical G →
    (∀ x y, G.degree x < 4 → G.degree y < 4 → x ≠ y → G.Adj x y) →
    (∑ x, (4 - G.degree x)) = 4 →
    (∃ u, G.degree u ≤ 2 ∧ ∀ v, G.Adj u v → G.degree v < 4) →
    (∀ u, G.degree u ≤ 2 →
      let f := fun (d : G.Dart) z => min (G.dist u z) (1 + min (G.dist d.fst z) (G.dist d.snd z))
      let gain := fun d => ∑ s, ∑ t, (G.dist s t - (f d s + f d t))
      (∀ d : G.Dart, gain d ≤ ∑ s, ∑ t, if
        (¬ ∃ p : (G.deleteEdges {d.edge}).Walk s t, p.length = G.dist s t) ∧
          G.dist s t < f d s + f d t then 1 else 0) ∧
      (∑ d, gain d) + 4 * (∑ t, G.dist u t) ≤ 4 * wiener G ∧
      (4 * n + 6) * (∑ t, G.dist u t) + n * (6 - G.degree u) + G.degree u ≤
        10 * wiener G + 3 * (n * n) + 3 ∧
      (∑ s, ∑ t, ∑ x ∈ univ.erase t, (G.dist s t - (G.dist u s + G.dist x t))) +
        (∑ t, G.dist u t) ≤ wiener G ∧
      (G.degree u = 1 → 9 * (n * n) ≤ 5 * wiener G + 22 * n + 5633) ∧
      (G.degree u = 2 →
        33 * (n * n) ≤ 19 * wiener G + 60 * n + 10279 ∨
        49 * (n * n) ≤ 27 * wiener G + 180 * n + 28951)) →
    ∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H < wiener G

/-- Two adjacent vertices of degree two. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → ∀ G : SimpleGraph (Fin n), Chemical G →
    (∀ x y, G.degree x < 4 → G.degree y < 4 → x ≠ y → G.Adj x y) →
    (∑ x, (4 - G.degree x)) = 4 →
    (∃ u v, G.Adj u v ∧ G.degree u = 2 ∧ G.degree v = 2) →
    (∀ u, G.degree u ≤ 2 →
      let f := fun (d : G.Dart) z => min (G.dist u z) (1 + min (G.dist d.fst z) (G.dist d.snd z))
      let gain := fun d => ∑ s, ∑ t, (G.dist s t - (f d s + f d t))
      (∀ d : G.Dart, gain d ≤ ∑ s, ∑ t, if
        (¬ ∃ p : (G.deleteEdges {d.edge}).Walk s t, p.length = G.dist s t) ∧
          G.dist s t < f d s + f d t then 1 else 0) ∧
      (∑ d, gain d) + 4 * (∑ t, G.dist u t) ≤ 4 * wiener G ∧
      (4 * n + 6) * (∑ t, G.dist u t) + n * (6 - G.degree u) + G.degree u ≤
        10 * wiener G + 3 * (n * n) + 3 ∧
      (∑ s, ∑ t, ∑ x ∈ univ.erase t, (G.dist s t - (G.dist u s + G.dist x t))) +
        (∑ t, G.dist u t) ≤ wiener G ∧
      (G.degree u = 1 → 9 * (n * n) ≤ 5 * wiener G + 22 * n + 5633) ∧
      (G.degree u = 2 →
        33 * (n * n) ≤ 19 * wiener G + 60 * n + 10279 ∨
        49 * (n * n) ≤ 27 * wiener G + 180 * n + 28951)) →
    ∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H < wiener G

theorem main : H1 → H2 → OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1.H2 := by
  intro h1 h2 n hn G hc hcl hdef
  by_contra! hm
  have bounds : ∀ u, G.degree u ≤ 2 →
      let f := fun (d : G.Dart) z => min (G.dist u z) (1 + min (G.dist d.fst z) (G.dist d.snd z))
      let gain := fun d => ∑ s, ∑ t, (G.dist s t - (f d s + f d t))
      (∀ d : G.Dart, gain d ≤ ∑ s, ∑ t, if
        (¬ ∃ p : (G.deleteEdges {d.edge}).Walk s t, p.length = G.dist s t) ∧
          G.dist s t < f d s + f d t then 1 else 0) ∧
      (∑ d, gain d) + 4 * (∑ t, G.dist u t) ≤ 4 * wiener G ∧
      (4 * n + 6) * (∑ t, G.dist u t) + n * (6 - G.degree u) + G.degree u ≤
        10 * wiener G + 3 * (n * n) + 3 ∧
      (∑ s, ∑ t, ∑ x ∈ univ.erase t, (G.dist s t - (G.dist u s + G.dist x t))) +
        (∑ t, G.dist u t) ≤ wiener G ∧
      (G.degree u = 1 → 9 * (n * n) ≤ 5 * wiener G + 22 * n + 5633) ∧
      (G.degree u = 2 →
        33 * (n * n) ≤ 19 * wiener G + 60 * n + 10279 ∨
        49 * (n * n) ≤ 27 * wiener G + 180 * n + 28951) := by
    intro u hu f gain
    have hnear := near_moore hc hu hcl hdef hm
    refine ⟨minimal_gain hc hu hm, ?_, ?_, radial_gain hc hu hm, fun h => (hnear.1 h).2,
      fun h => paired_bound hc h hcl hdef hm⟩
    · have hg := sum_gain hc hu hm
      rw [← twice_wiener G, ← mul_assoc] at hg
      exact hg
    · have ht := transmission hc hu hcl hdef hm
      rw [← twice_wiener G, ← mul_assoc] at ht
      exact ht
  obtain ⟨u, hu⟩ := low_vertex hn hc hcl hdef
  have hr := excluded_interval hn hc hu hcl hdef hm
  have improve : ∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H < wiener G := by
    by_cases h : ∀ v, G.Adj u v → G.degree v < 4
    · exact h1 n hr G hc hcl hdef ⟨u, hu, h⟩ bounds
    push Not at h
    obtain ⟨y, huy, hy⟩ := h
    obtain ⟨v, huv, hv⟩ := another_low hcl hdef (by omega : G.degree u < 4) huy hy
    have hd : (4 - G.degree u) + (4 - G.degree v) ≤ 4 := by
      have hs := sum_le_sum_of_subset_of_nonneg (subset_univ ({u, v} : Finset (Fin n)))
        (f := fun z => 4 - G.degree z) (fun _ _ _ => Nat.zero_le _)
      simpa [huv] using hs.trans_eq hdef
    exact h2 n hr G hc hcl hdef ⟨u, v, hcl u v (by omega) (by omega) huv, by omega, by omega⟩ bounds
  obtain ⟨H, hH, hW⟩ := improve
  exact (hm H hH).not_gt hW

end OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H2_R2
