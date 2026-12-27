import OMAReductions.R_minimum_wiener_cubic_diameter_plus_one_R2

-- Step minimum-wiener-cubic-diameter-plus-one.R2.H1
-- Credit: @drdedge
-- Source: https://arxiv.org/abs/2612.04745, Question 7.1 at degree three.
-- Source: https://github.com/bigdog69-lab/open-math-agents/blob/8ede9e1b6b8698614200f8037f4e22609429ccd8/research/chemistry/cubic/proof.md
-- Source: https://github.com/the-omega-institute/trureturing/blob/2cb53e71c82a3c708e4c739a09ba210ec474998e/Problems/prizmic-2026-question-7-1-cubic-order-40.md
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8b3d92da9d61338779d4f415990a5d311ef5d7a9/reductions/minimum-wiener-cubic-diameter-plus-one.R1.H2.R1.lean

/- A pair at distance at least seven forces a penalty in the sum of
ordered distances. Count the short paths from both neighbourhoods,
then charge the remaining pairs for their excess over distance four. -/

open OMA.S_minimum_wiener_cubic_diameter_plus_one SimpleGraph Finset
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

private lemma predecessor (h : G.Connected) (v x : Fin n) {k : ℕ}
    (hx : G.dist v x = k + 1) : ∃ y, G.Adj x y ∧ G.dist v y = k := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist x v
  rw [SimpleGraph.dist_comm, hx] at hp
  cases p with
  | nil => simp at hp
  | @cons x y v e q =>
    refine ⟨y, e, ?_⟩
    rw [Walk.length_cons] at hp
    have hl := dist_le q
    rw [SimpleGraph.dist_comm] at hl
    have hu := h.dist_triangle (u := v) (v := y) (w := x)
    rw [dist_eq_one_iff_adj.mpr e.symm] at hu
    omega

/-- After the first step each vertex has at most two forward neighbours.
Summing two successive shell bounds controls the growth of a closed ball. -/
private lemma ball_step (h : ConnCubic G) (v : Fin n) (r : ℕ) :
    #{w | G.dist v w ≤ r+1} + 2 ≤ 2 * (#{w | G.dist v w ≤ r} + 2) := by
  classical
  let B := fun i => univ.filter fun w => G.dist v w ≤ i
  let S := fun i => univ.filter fun w => G.dist v w = i
  have decomp (i : ℕ) : #(B i) + #(S (i+1)) = #(B (i+1)) := by
    have he := card_filter_add_card_filter_not (s := B (i+1)) (fun w => G.dist v w ≤ i)
    have h₁ : (B (i+1)).filter (fun w => G.dist v w ≤ i) = B i := by
      ext w
      simp only [B, mem_filter, mem_univ, true_and]
      omega
    have h₂ : (B (i+1)).filter (fun w => ¬G.dist v w ≤ i) = S (i+1) := by
      ext w
      simp only [B, S, mem_filter, mem_univ, true_and]
      omega
    rw [h₁, h₂] at he
    exact he
  have grow (k : ℕ) : #(S (k+1+1)) ≤ 2 * #(S (k+1)) := by
    let F := fun x => (G.neighborFinset x).filter fun y => G.dist v y = k+1+1
    have sub : S (k+1+1) ⊆ (S (k+1)).biUnion F := by
      intro y hy
      have dy := (mem_filter.mp hy).2
      obtain ⟨x, e, hx⟩ := predecessor h.1 v y dy
      exact mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩,
        mem_filter.mpr ⟨(G.mem_neighborFinset x y).mpr e.symm, dy⟩⟩
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _x ∈ S (k+1), 2 := by
        apply sum_le_sum
        intro x hx
        obtain ⟨z, e, hz⟩ := predecessor h.1 v x (mem_filter.mp hx).2
        have strict : F x ⊂ G.neighborFinset x := by
          refine (ssubset_iff_of_subset (filter_subset _ _)).mpr
            ⟨z, (G.mem_neighborFinset x z).mpr e, ?_⟩
          intro hmem
          have := (mem_filter.mp hmem).2
          omega
        have ht := card_lt_card strict
        rw [card_neighborFinset_eq_degree, h.2] at ht
        exact Nat.le_of_lt_succ ht
      _ = _ := by simp [Nat.mul_comm]
  have step (i : ℕ) : #(B (i+1+1)) + 2 * #(B i) ≤ 3 * #(B (i+1)) := by
    have h₁ := decomp i
    have h₂ := decomp (i+1)
    have h₃ := grow i
    omega
  change #(B (r+1)) + 2 ≤ 2 * (#(B r) + 2)
  induction r with
  | zero =>
    have hb : B 0 = {v} := by ext w; simp [B, h.1.dist_eq_zero_iff, eq_comm]
    have hs : S 1 = G.neighborFinset v := by ext w; simp [S, dist_eq_one_iff_adj]
    rw [← decomp, hb, hs, card_neighborFinset_eq_degree, h.2, card_singleton]
  | succ r ih =>
    have := step r
    omega

private lemma ball_cap (h : ConnCubic G) (v : Fin n) (r : ℕ) :
    #{w | G.dist v w ≤ r} + 2 ≤ 3 * 2^r := by
  induction r with
  | zero =>
    have he : (univ.filter fun w => G.dist v w ≤ 0) = {v} := by
      ext w
      simp [h.1.dist_eq_zero_iff, eq_comm]
    rw [he, card_singleton]
    exact le_rfl
  | succ r ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    exact (ball_step h v r).trans (by omega)

/-- Reverse the direction of summation across a cut. The two sets
need not be disjoint, so this also counts edges within a shell. -/
private lemma reverse_edges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S T : Finset (Fin n)) (w : Fin n → ℕ) :
    (∑ u ∈ S, ∑ v ∈ T ∩ G.neighborFinset u, w v) =
      ∑ v ∈ T, #(S ∩ G.neighborFinset v) * w v := by
  have eq (U : Finset (Fin n)) (x : Fin n) :
      U ∩ G.neighborFinset x = U.filter (fun y => G.Adj x y) := by
    ext y
    simp
  simp_rw [eq, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  have eq' (u : Fin n) : (if G.Adj u v then w v else 0) =
      if G.Adj v u then w v else 0 := if_congr (G.adj_comm u v) rfl rfl
  simp_rw [eq', ← sum_filter]
  simp

private lemma covered_by {α : Type*} [DecidableEq α] (T : Finset α)
    (S : Finset (Fin n)) (F : Fin n → Finset α)
    (h : ∀ a ∈ T, ∃ i ∈ S, a ∈ F i) : #T ≤ ∑ u ∈ S, #(F u) := by
  have sub : T ⊆ S.biUnion F := fun _ ha => mem_biUnion.mpr (h _ ha)
  exact (card_le_card sub).trans card_biUnion_le

/-- The values p, h and f count edges to the preceding, current and next shell.
T is the sum of the parents' potentials. -/
private lemma forward_step (p h f m T : ℕ) (hp : 1 ≤ p) (hd : p+h+f=3)
    (hT : p ≤ T) (hm : m ≤ T) :
    f * (T + 2*(p-1)) + h*m ≤ 2*T := by
  have extra : f * (2*(p-1)) ≤ (p-1)*T := by
    by_cases he : p = 1
    · simp [he]
    rw [← Nat.mul_assoc, Nat.mul_comm _ (p-1)]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add]
  refine (Nat.add_le_add (Nat.add_le_add_left extra _) (Nat.mul_le_mul_left h hm)).trans ?_
  rw [← Nat.add_mul, ← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

/-- In one shell, a path from a neighbour of the root can either be
shortest or use one lateral edge. The potential charges two extra units
for every additional possible start of a shortest path. -/
private lemma propagate [DecidableRel G.Adj] (P C F : Finset (Fin n))
    (m b M B : Fin n → ℕ)
    (prior : ∀ v ∈ P, 1 ≤ m v ∧ m v ≤ b v)
    (split : ∀ u ∈ C, 1 ≤ #(P ∩ G.neighborFinset u) ∧
      #(P ∩ G.neighborFinset u) + #(C ∩ G.neighborFinset u) +
        #(F ∩ G.neighborFinset u) = 3)
    (short : ∀ u ∈ C, 1 ≤ M u ∧ M u ≤ ∑ v ∈ P ∩ G.neighborFinset u, m v)
    (near : ∀ u ∈ C, B u ≤ (∑ v ∈ P ∩ G.neighborFinset u, b v) +
      ∑ v ∈ C ∩ G.neighborFinset u, M v) :
    (∑ u ∈ C, #(F ∩ G.neighborFinset u) * (B u + 2*(M u-1))) ≤
    2 * ∑ v ∈ P, #(C ∩ G.neighborFinset v) * (b v + 2*(m v-1)) := by
  let L := fun v => b v + 2*(m v-1)
  let T := fun u => ∑ v ∈ P ∩ G.neighborFinset u, L v
  let E := fun u => ∑ v ∈ C ∩ G.neighborFinset u, M v
  let h := fun u => #(C ∩ G.neighborFinset u)
  let f := fun u => #(F ∩ G.neighborFinset u)
  have point (u : Fin n) (hu : u ∈ C) :
      f u * (B u + 2*(M u-1)) + h u * M u ≤ 2 * T u + E u := by
    obtain ⟨hp,hd⟩ := split u hu
    let s := P ∩ G.neighborFinset u
    have hmv : #s ≤ ∑ v ∈ s, m v := by
      simpa using (sum_le_sum (s := s) (f := fun _ => 1)
        (g := m) fun v hv => (prior v (mem_inter.mp hv).1).1)
    have hml : (∑ v ∈ s, m v) ≤ T u :=
      sum_le_sum fun v hv => (prior v (mem_inter.mp hv).1).2.trans (Nat.le_add_right _ _)
    have heq : T u + 2 * #s = (∑ v ∈ s, b v) + 2 * ∑ v ∈ s, m v := by
      have hs : (∑ _v ∈ s, (2:ℕ)) = 2 * #s := by simp [Nat.mul_comm]
      change (∑ v ∈ s, L v) + _ = _
      rw [← hs, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun v hv => ?_
      have := (prior v (mem_inter.mp hv).1).1
      unfold L
      omega
    have hx := short u hu
    have hb := near u hu
    have hk := forward_step #s (h u) (f u) (M u) (T u) hp hd (hmv.trans hml) (hx.2.trans hml)
    have hcost : B u + 2*(M u-1) ≤ T u + 2*(#s-1) + E u := by
      change B u ≤ (∑ v ∈ s, b v) + E u at hb
      change 1 ≤ M u ∧ M u ≤ ∑ v ∈ s, m v at hx
      change 1 ≤ #s at hp
      omega
    have extra : f u * E u ≤ E u := by
      by_cases empty : C ∩ G.neighborFinset u = ∅
      · simp [E, empty]
      · have := card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
        exact (Nat.mul_le_mul_right (E u) (show f u ≤ 1 by unfold f; omega)).trans_eq (one_mul _)
    have bound := Nat.mul_le_mul_left (f u) hcost
    rw [Nat.mul_add _ _ (E u)] at bound
    clear * - hk bound extra
    omega
  have ht : (∑ u ∈ C, T u) = ∑ v ∈ P, #(C ∩ G.neighborFinset v) * L v :=
    reverse_edges G C P L
  have hs : (∑ u ∈ C, E u) = ∑ v ∈ C, h v * M v := reverse_edges G C C M
  have hsum := sum_le_sum point
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ht, hs] at hsum
  exact Nat.le_of_add_le_add_right hsum

/-- Count all starts that can reach the last layer in at most r steps,
and all starts that can reach the next layer in exactly r steps. -/
private lemma last_step [DecidableRel G.Adj] (P C F : Finset (Fin n))
    (m b M B W : Fin n → ℕ)
    (prior : ∀ v ∈ P, 1 ≤ m v ∧ m v ≤ b v)
    (split : ∀ u ∈ C, 1 ≤ #(P ∩ G.neighborFinset u) ∧
      #(P ∩ G.neighborFinset u) + #(C ∩ G.neighborFinset u) +
        #(F ∩ G.neighborFinset u) = 3)
    (short : ∀ u ∈ C, 1 ≤ M u ∧ M u ≤ ∑ v ∈ P ∩ G.neighborFinset u, m v)
    (near : ∀ u ∈ C, B u ≤ (∑ v ∈ P ∩ G.neighborFinset u, b v) +
      ∑ v ∈ C ∩ G.neighborFinset u, M v)
    (far : ∀ z ∈ F, 1 ≤ W z ∧ W z ≤ ∑ v ∈ C ∩ G.neighborFinset z, M v) :
    (∑ u ∈ C, B u) + (∑ z ∈ F, W z) ≤ 2 * #C +
      ∑ v ∈ P, #(C ∩ G.neighborFinset v) * (b v + 2*(m v-1)) := by
  let L := fun v => b v + 2*(m v-1)
  let E := fun u => ∑ v ∈ C ∩ G.neighborFinset u, M v
  let h := fun u => #(C ∩ G.neighborFinset u)
  let f := fun u => #(F ∩ G.neighborFinset u)
  have point (u : Fin n) (hu : u ∈ C) :
      B u + f u * M u + h u * M u ≤ 2 + (∑ v ∈ P ∩ G.neighborFinset u, L v) + E u := by
    obtain ⟨hp,hd⟩ := split u hu
    let s := P ∩ G.neighborFinset u
    change 1 ≤ #s at hp
    change #s + h u + f u = 3 at hd
    have heq : (∑ v ∈ s, L v) + 2 * #s = (∑ v ∈ s, b v) + 2 * ∑ v ∈ s, m v := by
      have hs : (∑ _v ∈ s, (2:ℕ)) = 2 * #s := by simp [Nat.mul_comm]
      rw [← hs, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun v hv => ?_
      have := (prior v (mem_inter.mp hv).1).1
      unfold L
      omega
    have hmv : #s ≤ ∑ v ∈ s, m v := by
      simpa using (sum_le_sum (s := s) (f := fun _ => 1)
        (g := m) fun v hv => (prior v (mem_inter.mp hv).1).1)
    have hb : B u ≤ (∑ v ∈ s, b v) + E u := near u hu
    have hm : M u ≤ ∑ v ∈ s, m v := (short u hu).2
    change _ ≤ 2 + (∑ v ∈ s, L v) + E u
    rw [Nat.add_assoc (B u), ← Nat.add_mul, show f u + h u = 3 - #s by omega]
    have : #s = 1 ∨ #s = 2 ∨ #s = 3 := by omega
    rcases this with e | e | e <;> rw [e] <;> omega
  have hf : (∑ z ∈ F, W z) ≤ ∑ u ∈ C, f u * M u :=
    (sum_le_sum fun z hz => (far z hz).2).trans_eq (reverse_edges G F C M)
  have hsum := sum_le_sum point
  have hs : (∑ u ∈ C, E u) = ∑ v ∈ C, h v * M v := reverse_edges G C C M
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sum_const, smul_eq_mul, Nat.mul_comm _ 2, reverse_edges G C P L, hs] at hsum
  exact (Nat.add_le_add_left hf _).trans (Nat.le_of_add_le_add_right hsum)

/-- Every edge joins consecutive levels or stays within a level. -/
private lemma adjacent_levels (hc : G.Connected) (x : Fin n) {u v : Fin n} (e : G.Adj u v) :
    G.dist x v ≤ G.dist x u + 1 ∧ G.dist x u ≤ G.dist x v + 1 := by
  constructor
  · simpa only [dist_eq_one_iff_adj.mpr e] using hc.dist_triangle (u := x) (v := u) (w := v)
  · simpa only [dist_eq_one_iff_adj.mpr e.symm] using hc.dist_triangle (u := x) (v := v) (w := u)

/-- Split the three neighbours into parents, peers and successors. -/
private lemma count_shells (hg : ConnCubic G) (x u : Fin n)
    (S : ℕ → Finset (Fin n)) (hs : ∀ i v, v ∈ S i ↔ G.dist x v = i)
    (i : ℕ) (hu : u ∈ S (i+1)) :
    1 ≤ #(S i ∩ G.neighborFinset u) ∧
      #(S i ∩ G.neighborFinset u) + #(S (i+1) ∩ G.neighborFinset u) +
        #(S (i+1+1) ∩ G.neighborFinset u) = 3 := by
  have hx := (hs _ _).mp hu
  obtain ⟨a,e,ha⟩ := predecessor hg.1 x u hx
  refine ⟨card_pos.mpr ⟨a, mem_inter.mpr ⟨(hs _ _).mpr ha, (G.mem_neighborFinset _ _).mpr e⟩⟩, ?_⟩
  let T := fun k => S k ∩ G.neighborFinset u
  have mem (j : ℕ) (v : Fin n) : v ∈ T j ↔ G.dist x v = j ∧ G.Adj u v := by
    simp only [T, mem_inter, hs, mem_neighborFinset]
  have h₁ : Disjoint (T i) (T (i+1)) := by
    rw [Finset.disjoint_left]
    intro v h h'
    rw [mem] at h h'
    omega
  have h₂ : Disjoint (T i ∪ T (i+1)) (T (i+1+1)) := by
    rw [Finset.disjoint_left]
    intro v h h'
    simp only [mem_union, mem] at h h'
    omega
  have eq : T i ∪ T (i+1) ∪ T (i+1+1) = G.neighborFinset u := by
    ext v
    simp only [mem_union, mem, mem_neighborFinset]
    by_cases e : G.Adj u v
    · simp only [e, and_true, iff_true]
      have := adjacent_levels hg.1 x e
      omega
    · simp [e]
  have hcard := congrArg card eq
  rw [card_union_of_disjoint h₂, card_union_of_disjoint h₁,
    card_neighborFinset_eq_degree, hg.2] at hcard
  exact hcard

/-- For a vertex at distance i+2, reach it from a neighbour a of x
using the last step on a shortest a-to-u path. This step must enter
from the preceding shell, unless there is one spare step. -/
private lemma reach_bounds (hc : G.Connected) (x : Fin n)
    (S : ℕ → Finset (Fin n)) (hs : ∀ i v, v ∈ S i ↔ G.dist x v = i)
    (R : ℕ → Fin n → Finset (Fin n))
    (hr : ∀ t u a, a ∈ R t u ↔ G.Adj x a ∧ G.dist a u ≤ t)
    (i : ℕ) (u : Fin n) (hu : u ∈ S (i+1+1)) :
    (#(R (i+1) u) ≤ ∑ v ∈ S (i+1) ∩ G.neighborFinset u, #(R i v)) ∧
    (#(R (i+1+1) u) ≤ (∑ v ∈ S (i+1) ∩ G.neighborFinset u, #(R (i+1) v)) +
      ∑ v ∈ S (i+1+1) ∩ G.neighborFinset u, #(R (i+1) v)) := by
  have dx := (hs _ _).mp hu
  have last (a : Fin n) (ha : G.Adj x a) :
      ∃ v, G.Adj u v ∧ G.dist a v + 1 = G.dist a u ∧
        i+1 ≤ G.dist x v ∧ G.dist x v ≤ 1 + G.dist a v := by
    have hx := hc.dist_triangle (u := x) (v := a) (w := u)
    rw [dist_eq_one_iff_adj.mpr ha] at hx
    obtain ⟨v,e,hv⟩ := predecessor hc a u
      (show G.dist a u = G.dist a u - 1 + 1 by omega)
    have he := (adjacent_levels hc x e).2
    have hq := hc.dist_triangle (u := x) (v := a) (w := v)
    rw [dist_eq_one_iff_adj.mpr ha] at hq
    exact ⟨v,e,by omega,by omega,hq⟩
  constructor
  · refine covered_by _ _ _ fun a ha => ?_
    obtain ⟨ea,da⟩ := (hr _ _ _).mp ha
    obtain ⟨v,e,hv,l,r⟩ := last a ea
    exact ⟨v, mem_inter.mpr ⟨(hs _ _).mpr (by omega), (G.mem_neighborFinset _ _).mpr e⟩,
      (hr _ _ _).mpr ⟨ea,by omega⟩⟩
  · let P := S (i+1) ∩ G.neighborFinset u
    let C := S (i+1+1) ∩ G.neighborFinset u
    have hdis : Disjoint P C := by
      rw [Finset.disjoint_left]
      intro v hv hw
      have h := (hs _ _).mp (mem_inter.mp hv).1
      have g := (hs _ _).mp (mem_inter.mp hw).1
      omega
    rw [← sum_union hdis]
    refine covered_by _ _ _ fun a ha => ?_
    obtain ⟨ea,da⟩ := (hr _ _ _).mp ha
    obtain ⟨v,e,hv,l,r⟩ := last a ea
    refine ⟨v, ?_, (hr _ _ _).mpr ⟨ea,by omega⟩⟩
    simp only [P, C, mem_union, mem_inter, hs, mem_neighborFinset, e, and_true]
    omega

private lemma shell_starts (hg : ConnCubic G) (x : Fin n)
    (S : ℕ → Finset (Fin n)) (hs : ∀ i v, v ∈ S i ↔ G.dist x v = i)
    (R : ℕ → Fin n → Finset (Fin n))
    (hr : ∀ t u a, a ∈ R t u ↔ G.Adj x a ∧ G.dist a u ≤ t)
    (k : ℕ) :
    (∑ u ∈ S (k+1+1), #(R (k+1+1) u)) +
        (∑ u ∈ S (k+1+1+1), #(R (k+1+1) u)) ≤
      2 * #(S (k+1+1)) + 3 * 2^(k+1) := by
  let m := fun i u => #(R i u)
  have prior (i : ℕ) (v : Fin n) (hv : v ∈ S (i+1)) :
      1 ≤ m i v ∧ m i v ≤ m (i+1) v := by
    have dv := (hs _ _).mp hv
    obtain ⟨a,e,ha⟩ := predecessor hg.1 v x (G.dist_comm.trans dv)
    refine ⟨card_pos.mpr ⟨a, (hr _ _ _).mpr ⟨e, (G.dist_comm.trans ha).le⟩⟩,
      card_le_card fun a h => ?_⟩
    obtain ⟨ea,da⟩ := (hr _ _ _).mp h
    exact (hr _ _ _).mpr ⟨ea, Nat.le_succ_of_le da⟩
  have short (i : ℕ) (u : Fin n) (hu : u ∈ S (i+1+1)) :
      1 ≤ m (i+1) u ∧ m (i+1) u ≤ ∑ v ∈ S (i+1) ∩ G.neighborFinset u, m i v :=
    ⟨(prior _ _ hu).1, (reach_bounds hg.1 x S hs R hr i u hu).1⟩
  have near (i : ℕ) (u : Fin n) (hu : u ∈ S (i+1+1)) :
      m (i+1+1) u ≤ (∑ v ∈ S (i+1) ∩ G.neighborFinset u, m (i+1) v) +
        ∑ v ∈ S (i+1+1) ∩ G.neighborFinset u, m (i+1) v :=
    (reach_bounds hg.1 x S hs R hr i u hu).2
  have split (i : ℕ) := fun u => count_shells hg x u S hs i
  refine (last_step (G := G) (S (k+1)) (S (k+1+1)) (S (k+1+1+1))
    (m k) (m (k+1)) (m (k+1)) (m (k+1+1)) (m (k+1+1))
    (prior k) (split (k+1)) (short k) (near k) (short (k+1))).trans ?_
  apply Nat.add_le_add_left
  induction k with
  | succ k ih =>
    refine (propagate (G := G) (S (k+1)) (S (k+1+1)) (S (k+1+1+1))
      (m k) (m (k+1)) (m (k+1)) (m (k+1+1)) (prior k) (split (k+1))
      (short k) (near k)).trans ?_
    rw [pow_succ _ (k+1), ← Nat.mul_assoc]
    omega
  | zero =>
    have one : S 1 = G.neighborFinset x := by ext u; simp [hs, dist_eq_one_iff_adj]
    calc
      _ ≤ ∑ _u ∈ S 1, 2 := by
        refine sum_le_sum fun u hu => ?_
        have e := dist_eq_one_iff_adj.mp ((hs _ _).mp hu)
        have h₀ : R 0 u = {u} := by
          ext v
          simp only [hr, Nat.le_zero, hg.1.dist_eq_zero_iff, mem_singleton]
          exact and_iff_right_of_imp fun hv => hv.symm ▸ e
        have h₁ : R 1 u = insert u (S 1 ∩ G.neighborFinset u) := by
          ext v
          simp only [hr, mem_insert, mem_inter, mem_neighborFinset, hs, dist_eq_one_iff_adj]
          by_cases he : v = u
          · simp [he, e]
          · have hpos := hg.1.pos_dist_of_ne he
            have heq : G.dist v u ≤ 1 ↔ G.dist v u = 1 := by omega
            rw [heq, dist_eq_one_iff_adj]
            simp [he, G.adj_comm u v]
        obtain ⟨hp, hd⟩ := split 0 u hu
        change #(S 0 ∩ G.neighborFinset u) + #(S 1 ∩ G.neighborFinset u) +
          #(S 2 ∩ G.neighborFinset u) = 3 at hd
        change #(S 2 ∩ G.neighborFinset u) * (#(R 1 u) + 2*(#(R 0 u)-1)) ≤ 2
        rw [h₀, h₁, card_insert_of_notMem (by simp), card_singleton]
        have hcases : #(S 1 ∩ G.neighborFinset u) = 0 ∨
            #(S 1 ∩ G.neighborFinset u) = 1 ∨ #(S 1 ∩ G.neighborFinset u) = 2 := by omega
        rcases hcases with h | h | h <;> rw [h] <;> omega
      _ = _ := by rw [sum_const, one, card_neighborFinset_eq_degree, hg.2]; rfl

/-- A cubic graph cannot have a small ball at x without a corresponding
loss at its neighbours. This bound allows arbitrary short cycles. -/
private lemma neighbour_balls (hg : ConnCubic G) (x : Fin n) (k : ℕ) :
    (∑ a ∈ G.neighborFinset x, #{u | G.dist a u ≤ k+1+1}) ≤
      #{u | G.dist x u ≤ k+1} + 2*#{u | G.dist x u ≤ k+1+1} + 3*2^(k+1) := by
  let S := fun i => univ.filter fun v => G.dist x v = i
  let B := fun i => univ.filter fun v => G.dist x v ≤ i
  let R := fun t u => (G.neighborFinset x).filter fun a => G.dist a u ≤ t
  have hs (i) (v) : v ∈ S i ↔ G.dist x v = i := by simp [S]
  have hr (t u a) : a ∈ R t u ↔ G.Adj x a ∧ G.dist a u ≤ t := by simp [R]
  have ht := shell_starts hg x S hs R hr k
  have count : (∑ a ∈ G.neighborFinset x, #{u | G.dist a u ≤ k+1+1}) =
      ∑ u, #(R (k+1+1) u) := by
    have cf (s : Finset (Fin n)) (p : Fin n → Prop) [DecidablePred p] :
        #(s.filter p) = ∑ u ∈ s, if p u then 1 else 0 := by simp
    simp only [R, cf]
    rw [sum_comm]
  let r := k+1+1
  have point (u : Fin n) :
      #(R r u) = (if G.dist x u ≤ k+1 then 3 else 0) +
        (if G.dist x u = r then #(R r u) else 0) +
        (if G.dist x u = r+1 then #(R r u) else 0) := by
    by_cases h : G.dist x u ≤ k+1
    · have eq : R r u = G.neighborFinset x := by
        ext a
        rw [hr, mem_neighborFinset]
        refine and_iff_left_of_imp fun ha => ?_
        have hy := hg.1.dist_triangle (u := a) (v := x) (w := u)
        rw [dist_eq_one_iff_adj.mpr ha.symm] at hy
        unfold r
        omega
      rw [eq, card_neighborFinset_eq_degree, hg.2]
      unfold r
      split_ifs <;> omega
    by_cases h' : r + 1 < G.dist x u
    · have empty : R r u = ∅ := by
        apply eq_empty_of_forall_notMem
        intro a ha
        obtain ⟨e,d⟩ := (hr _ _ _).mp ha
        have := hg.1.dist_triangle (u := x) (v := a) (w := u)
        rw [dist_eq_one_iff_adj.mpr e] at this
        omega
      simp [empty, h]
    unfold r at h' ⊢
    split_ifs <;> omega
  have split : #(B (k+1)) + #(S r) = #(B r) := by
    have eq : B (k+1) ∪ S r = B r := by
      ext v
      simp only [B, mem_union, mem_filter, mem_univ, hs, true_and, r]
      omega
    rw [← eq, card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro v h m
    have := (mem_filter.mp h).2
    have hu := (hs _ _).mp m
    unfold r at hu
    omega
  have tot := sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun v _ => point v)
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter,
    ← sum_filter, sum_const, smul_eq_mul] at tot
  change (∑ u, #(R r u)) = #(B (k+1)) * 3 +
    (∑ u ∈ S r, #(R r u)) + ∑ u ∈ S (r+1), #(R r u) at tot
  rw [count]
  change (∑ u, #(R r u)) ≤ #(B (k+1)) + 2*#(B r) + 3*2^(k+1)
  change (∑ u ∈ S r, #(R r u)) + (∑ u ∈ S (r+1), #(R r u)) ≤
    2*#(S r) + 3*2^(k+1) at ht
  omega

private lemma distant_balls (h : G.Connected) (x y : Fin n) (r s : ℕ)
    (hd : r+s < G.dist x y) :
    #{v | G.dist x v ≤ r} + #{v | G.dist y v ≤ s} ≤ n := by
  have hdis : Disjoint (univ.filter fun v => G.dist x v ≤ r)
      (univ.filter fun v => G.dist y v ≤ s) := by
    rw [Finset.disjoint_left]
    intro v h₁ h₂
    have hu := (mem_filter.mp h₁).2
    have hv := (mem_filter.mp h₂).2
    have ht := h.dist_triangle (u := x) (v := v) (w := y)
    rw [SimpleGraph.dist_comm (u := v) (v := y)] at ht
    omega
  rw [← card_union_of_disjoint hdis]
  exact (card_le_univ _).trans_eq (Fintype.card_fin n)

/-- Row i has at least one unit of excess for every vertex outside its
radius-four ball and the opposite pole's closed neighbourhood. -/
private lemma outside_row (U V : Finset (Fin n)) (i : Fin n)
    (hu : ∀ j ∈ U, G.dist i j ≤ 4) :
    n ≤ #{v | G.dist i v ≤ 4} + #V + ∑ j ∈ (U ∪ V)ᶜ, (G.dist i j - 4) := by
  have point (j : Fin n) :
      1 ≤ ((if G.dist i j ≤ 4 then 1 else 0) + (if j ∈ V then 1 else 0)) +
        (if j ∈ (U ∪ V)ᶜ then G.dist i j - 4 else 0) := by
    simp only [mem_compl, mem_union]
    by_cases e : j ∈ U
    · have := hu j e
      split_ifs <;> omega
    · simp only [e, false_or]
      split_ifs <;> omega
  have t := sum_le_sum (s := univ) fun j _ => point j
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, ← sum_filter] at t
  have eq (s : Finset (Fin n)) : (univ.filter fun j => j ∈ s) = s := by ext j; simp
  rw [eq V, eq (U ∪ V)ᶜ] at t
  simpa using t

private lemma outer_excess (h : ConnCubic G) (x y : Fin n) (d : 7 ≤ G.dist x y) :
    let U := insert x (G.neighborFinset x)
    let V := insert y (G.neighborFinset y)
    n + 2 * (10 - #{z | G.dist x z ≤ 2}) ≤
      (∑ i ∈ U, ∑ j ∈ (U ∪ V)ᶜ, (G.dist i j - 4)) +
        32 + 3 * (10 - #{z | G.dist y z ≤ 2}) := by
  intro U V
  have near (i : Fin n) (hi : i ∈ U) : G.dist x i ≤ 1 := by
    rcases mem_insert.mp hi with rfl | e
    · simp
    · exact (dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp e)).le
  have row (i : Fin n) (hi : i ∈ U) :
      n ≤ #{z | G.dist i z ≤ 4} + #V + ∑ j ∈ (U ∪ V)ᶜ, (G.dist i j - 4) := by
    apply outside_row
    intro j hj
    have := h.1.dist_triangle (u := i) (v := x) (w := j)
    rw [SimpleGraph.dist_comm (u := i) (v := x)] at this
    have a := near i hi
    have b := near j hj
    omega
  have cu : #U = 4 := by
    unfold U
    rw [card_insert_of_notMem (by simp), card_neighborFinset_eq_degree, h.2]
  have cv : #V = 4 := by
    unfold V
    rw [card_insert_of_notMem (by simp), card_neighborFinset_eq_degree, h.2]
  have hs := sum_le_sum row
  rw [sum_const, smul_eq_mul, sum_add_distrib, sum_add_distrib, sum_const,
    smul_eq_mul, cu, cv] at hs
  have split : (∑ i ∈ U, #{z | G.dist i z ≤ 4}) =
      #{z | G.dist x z ≤ 4} + ∑ i ∈ G.neighborFinset x, #{z | G.dist i z ≤ 4} := by
    unfold U
    rw [sum_insert (by simp)]
  rw [split] at hs
  have nb := neighbour_balls h x 2
  have hb := distant_balls h.1 x y 4 2 d
  have step := ball_step h x 2
  have cap := ball_cap h x 2
  norm_num at nb step cap
  omega

/-- Truncate distances at r. A pair contributes to the ball count once
for each unused step below r, and to the final term for each step above r. -/
private lemma layers (G : SimpleGraph (Fin n)) (r : ℕ) :
    (∑ u, ∑ v, G.dist u v) +
      (∑ u, ∑ k ∈ range r, #{v | G.dist u v ≤ k}) =
    n * (n * r) + ∑ u, ∑ v, (G.dist u v - r) := by
  have point (d : ℕ) : d + (∑ k ∈ range r, if d ≤ k then 1 else 0) = r + (d - r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ]
      split <;> omega
  have row (u : Fin n) : (∑ v, G.dist u v) + (∑ k ∈ range r, #{v | G.dist u v ≤ k}) =
      n * r + ∑ v, (G.dist u v - r) := by
    have card (k : ℕ) : #{v | G.dist u v ≤ k} =
        ∑ v, if G.dist u v ≤ k then 1 else 0 := by simp
    simp_rw [card]
    rw [sum_comm (s := range r), ← sum_add_distrib]
    simp_rw [point]
    simp [sum_add_distrib]
  rw [← sum_add_distrib]
  simp_rw [row]
  simp [sum_add_distrib]

/-- Count the rectangle between two disjoint sets and their rectangles
to the exterior, in both orientations. -/
private lemma rectangles (f : Fin n → Fin n → ℕ) (sym : ∀ i j, f i j = f j i)
    (U V : Finset (Fin n)) (h : Disjoint U V) :
    let Z := (U ∪ V)ᶜ
    2 * (∑ i ∈ U, ∑ j ∈ V, f i j) +
      2 * ((∑ i ∈ U, ∑ j ∈ Z, f i j) + (∑ i ∈ V, ∑ j ∈ Z, f i j)) ≤
      ∑ i, ∑ j, f i j := by
  intro Z
  have rev (A B : Finset (Fin n)) :
      (∑ i ∈ A, ∑ j ∈ B, f i j) = ∑ i ∈ B, ∑ j ∈ A, f i j := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sym _ _
  have part (A B C : Finset (Fin n)) (hd : Disjoint B C) :
      (∑ i ∈ A, ∑ j ∈ B, f i j) + (∑ i ∈ A, ∑ j ∈ C, f i j) ≤
        ∑ i ∈ A, ∑ j, f i j := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_union hd]
    exact sum_le_sum_of_subset (subset_univ _)
  have h₁ := part U V Z (disjoint_compl_right.mono_left subset_union_right)
  have h₂ := part V U Z (disjoint_compl_right.mono_left subset_union_left)
  have h₃ := part Z U V h
  rw [rev V U] at h₂
  rw [rev Z U, rev Z V] at h₃
  have total : (∑ i ∈ U, ∑ j, f i j) + (∑ i ∈ V, ∑ j, f i j) +
      (∑ i ∈ Z, ∑ j, f i j) = ∑ i, ∑ j, f i j := by
    rw [← sum_union h]
    exact sum_add_sum_compl _ _
  omega

/-- Across the two closed one-step neighbourhoods of distant poles,
the poles themselves have one extra step of separation. Counting both
orientations gives an ordered-distance penalty of 16 + 32b. -/
private lemma pole_penalty (h : ConnCubic G) (r b : ℕ) (hr : 1 ≤ r)
    (u v : Fin n) (huv : r + 2 + b ≤ G.dist u v) :
    let B := fun x => insert x (G.neighborFinset x)
    let Z := (B u ∪ B v)ᶜ
    16 + 32*b + 2 * ((∑ i ∈ B u, ∑ j ∈ Z, (G.dist i j-r)) +
      ∑ i ∈ B v, ∑ j ∈ Z, (G.dist i j-r)) ≤
      ∑ i, ∑ j, (G.dist i j - r) := by
  intro B Z
  have self (x : Fin n) : x ∈ B x := mem_insert_self _ _
  have card (x : Fin n) : #(B x) = 4 := by
    rw [show B x = insert x (G.neighborFinset x) from rfl,
      card_insert_of_notMem (by simp), card_neighborFinset_eq_degree, h.2]
  have near (x i : Fin n) (hi : i ∈ B x) :
      G.dist x i + (if i = x then 1 else 0) = 1 := by
    rcases mem_insert.mp hi with rfl | he
    · simp
    · have he' := (G.mem_neighborFinset x i).mp he
      rw [dist_eq_one_iff_adj.mpr he', if_neg he'.ne.symm]
  have cross (x y : Fin n) (hxy : G.dist x y = G.dist u v) :
      8 + 16 * b ≤ ∑ i ∈ B x, ∑ j ∈ B y, (G.dist i j - r) := by
    calc
      _ = ∑ i ∈ B x, ∑ j ∈ B y,
          (b + (if i = x then 1 else 0) + (if j = y then 1 else 0)) := by
        simp [sum_add_distrib, card, self, mul_add]
        omega
      _ ≤ _ := by
        refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
        have ht := h.1.dist_triangle (u := x) (v := i) (w := y)
        have hs := h.1.dist_triangle (u := i) (v := j) (w := y)
        rw [SimpleGraph.dist_comm (u := j) (v := y)] at hs
        have hx := near x i hi
        have hy := near y j hj
        omega
  have disj : Disjoint (B u) (B v) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have ht := h.1.dist_triangle (u := u) (v := i) (w := v)
    rw [SimpleGraph.dist_comm (u := i) (v := v)] at ht
    have hu := near u i hi
    have hv := near v i hj
    omega
  have total := rectangles (fun i j => G.dist i j - r)
    (fun i j => by rw [SimpleGraph.dist_comm]) (B u) (B v) disj
  refine le_trans (Nat.add_le_add_right ?_ _) total
  have := cross u v rfl
  omega

/-- The first two shortfalls of an individual second ball are paid for
by that ball and the forced shortfall in the next ball. -/
private lemma prefix_four (h : ConnCubic G) (x : Fin n) :
    (∑ k ∈ range 4, #{v | G.dist x v ≤ k}) +
      2 * (10 - #{v | G.dist x v ≤ 2}) ≤ 37 := by
  have a := ball_cap h x 0
  have b := ball_cap h x 1
  have c := ball_cap h x 2
  have d := ball_step h x 2
  norm_num [sum_range_succ] at a b c d ⊢
  omega

private lemma two_terms (s : Fin n → ℕ) {x y : Fin n} (h : x ≠ y) :
    s x + s y ≤ ∑ v, s v := by
  have sub : ({x,y} : Finset (Fin n)) ⊆ univ := subset_univ _
  have t := sum_le_sum_of_subset (f := s) sub
  simpa [h] using t

/-- Uniform lower bound for graphs of diameter at least seven. Each
neighbourhood of a pole contributes terms both to the opposite pole's
neighbourhood and to the exterior. -/
private lemma diameter_seven (h : ConnCubic G) (d : 7 ≤ G.diam) :
    4*n*n + 4*n ≤ (∑ i, ∑ j, G.dist i j) + 37*n + 80 := by
  have : Nonempty (Fin n) := h.1.nonempty
  obtain ⟨x,y,hd⟩ := G.exists_dist_eq_diam
  have dxy : 7 ≤ G.dist x y := d.trans_eq hd.symm
  have dyx : 7 ≤ G.dist y x := dxy.trans_eq G.dist_comm
  have ne : x ≠ y := by rintro rfl; simp at dxy
  have hx := outer_excess h x y dxy
  have hy := outer_excess h y x dyx
  dsimp only at hx hy
  rw [union_comm] at hy
  have tail := pole_penalty h 4 1 (by decide) x y dxy
  dsimp only at tail
  let w := fun u => 2 * (10 - #{z | G.dist u z ≤ 2})
  have hw := two_terms w ne
  have cap := sum_le_sum (s := univ) fun u _ => prefix_four h u
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at cap
  have mass := layers G 4
  rw [Nat.mul_comm n 4, ← Nat.mul_assoc, Nat.mul_comm n 4] at mass
  rw [Nat.mul_comm 37 n]
  unfold w at hw
  omega

/-- The ordered sum gives an extra 4n − 80, at least 80 from order
40 and at least 96 from order 44. Both margins allow rounding. -/
theorem OMA.solution : OMA.R_minimum_wiener_cubic_diameter_plus_one_R2.H1 := by
  intro n hn G hg hd
  have bound := diameter_seven hg hd
  unfold wiener
  split <;> omega
