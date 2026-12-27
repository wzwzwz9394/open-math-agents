import OMAReductions.R_minimum_wiener_cubic_diameter_plus_one_R1_H2_R1

-- Reduction minimum-wiener-cubic-diameter-plus-one.R1.H2.R1.H2.R2 of step minimum-wiener-cubic-diameter-plus-one.R1.H2.R1.H2
-- Credit: @drdedge

namespace OMA.R_minimum_wiener_cubic_diameter_plus_one_R1_H2_R1_H2_R2

-- Source: https://arxiv.org/abs/2612.04745, Question 7.1 at degree three.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/375624
-- The preceding reduction supplies the ball growth, neighborhood
-- propagation, layer formula, pole penalty and packed witness method.
-- Related comparison graphs: https://github.com/lefttosolve2/open-math-agents/pull/382057

open OMA.S_minimum_wiener_cubic_diameter_plus_one SimpleGraph Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The shortfall in balls around two distant vertices forces an
ordered distance penalty. This is independent of the comparison graphs. -/
def H1 : Prop :=
  ∀ n : ℕ, (n = 46 ∨ 48 ≤ n) → ∀ G : SimpleGraph (Fin n), ConnCubic G →
    7 ≤ G.diam → n*(n*5) + 800 ≤
      (∑ x, ∑ y, G.dist x y) + n*97 + (if n = 46 then 12 else 0)

/-- At 56 only the perfect radius-four profile needs a separate proof. -/
def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 56), ConnCubic G → (∀ x, 46 ≤ #{y | G.dist x y ≤ 4}) →
    ∀ x y, 7 ≤ G.dist x y → False

/-- The remaining comparisons start at 64. -/
def H3 : Prop :=
  ∀ n : ℕ, Even n → 64 ≤ n → n ≠ 70 →
    ∀ H : SimpleGraph (Fin n), ConnCubic H → 5 ≤ H.diam →
    ∀ G : SimpleGraph (Fin n), ConnCubic G → H.diam + 1 < G.diam →
      ∃ C : SimpleGraph (Fin n), ConnCubic C ∧ C.diam ≤ H.diam + 1 ∧ wiener C ≤ wiener G

lemma predecessor (h : G.Connected) (v x : Fin n) {k : ℕ}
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
lemma ball_growth (h : ConnCubic G) (v : Fin n) (r : ℕ) :
    #{w | G.dist v w ≤ r+1} + 2 ≤ 2 * (#{w | G.dist v w ≤ r} + 2) ∧
    #{w | G.dist v w ≤ r+1+1} + 2 * #{w | G.dist v w ≤ r} ≤
      3 * #{w | G.dist v w ≤ r+1} := by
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
  refine ⟨?_, step r⟩
  change #(B (r+1)) + 2 ≤ 2 * (#(B r) + 2)
  induction r with
  | zero =>
    have hb : B 0 = {v} := by ext w; simp [B, h.1.dist_eq_zero_iff, eq_comm]
    have hs : S 1 = G.neighborFinset v := by ext w; simp [S, dist_eq_one_iff_adj]
    rw [← decomp, hb, hs, card_neighborFinset_eq_degree, h.2, card_singleton]
  | succ r ih =>
    have := step r
    omega

lemma ball_step (h : ConnCubic G) (v : Fin n) (r : ℕ) :
    #{w | G.dist v w ≤ r+1} + 2 ≤ 2 * (#{w | G.dist v w ≤ r} + 2) :=
  (ball_growth h v r).1

lemma ball_cap (h : ConnCubic G) (v : Fin n) (r : ℕ) :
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
lemma reverse_edges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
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

lemma covered_by {α : Type*} [DecidableEq α] (T : Finset α)
    (S : Finset (Fin n)) (F : Fin n → Finset α)
    (h : ∀ a ∈ T, ∃ i ∈ S, a ∈ F i) : #T ≤ ∑ u ∈ S, #(F u) := by
  have sub : T ⊆ S.biUnion F := fun _ ha => mem_biUnion.mpr (h _ ha)
  exact (card_le_card sub).trans card_biUnion_le

/-- p,h,f count edges to the preceding, current and next shell.
T is the sum of the parents' potentials. -/
lemma forward_step (p h f m T : ℕ) (hp : 1 ≤ p) (hd : p+h+f=3)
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
lemma propagate [DecidableRel G.Adj] (P C F : Finset (Fin n))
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
lemma last_step [DecidableRel G.Adj] (P C F : Finset (Fin n))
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
lemma adjacent_levels (hc : G.Connected) (x : Fin n) {u v : Fin n} (e : G.Adj u v) :
    G.dist x v ≤ G.dist x u + 1 ∧ G.dist x u ≤ G.dist x v + 1 := by
  constructor
  · simpa only [dist_eq_one_iff_adj.mpr e] using hc.dist_triangle (u := x) (v := u) (w := v)
  · simpa only [dist_eq_one_iff_adj.mpr e.symm] using hc.dist_triangle (u := x) (v := v) (w := u)

/-- Split the three neighbours into parents, peers and successors. -/
lemma count_shells (hg : ConnCubic G) (x u : Fin n)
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
lemma reach_bounds (hc : G.Connected) (x : Fin n)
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

lemma shell_starts (hg : ConnCubic G) (x : Fin n)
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
lemma neighbour_balls (hg : ConnCubic G) (x : Fin n) (k : ℕ) :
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
/-- Truncate distances at r. A pair contributes to the ball count once
for each unused step below r, and to the final term for each step above r. -/
lemma layers (G : SimpleGraph (Fin n)) (r : ℕ) :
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


/-- Across the two closed one-step neighbourhoods of distant poles,
the poles themselves have one extra step of separation. Counting both
orientations gives an ordered-distance penalty of 16 + 32b. -/
lemma distant_penalty (h : ConnCubic G) (r b : ℕ) (hr : 1 ≤ r)
    (hd : r + 2 + b ≤ G.diam) :
    16 + 32 * b ≤ ∑ i, ∑ j, (G.dist i j - r) := by
  classical
  have : Nonempty (Fin n) := h.1.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  let B := fun x => insert x (G.neighborFinset x)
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
  have cross (x y : Fin n) (hxy : G.dist x y = G.diam) :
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
  have block (x y : Fin n) (hxy : G.dist x y = G.diam) :
      8 + 16 * b ≤ ∑ i ∈ B x, ∑ j, (G.dist i j - r) :=
    (cross x y hxy).trans (sum_le_sum fun _ _ => sum_le_sum_of_subset (subset_univ _))
  calc
    _ = (8 + 16 * b) + (8 + 16 * b) := by omega
    _ ≤ _ := Nat.add_le_add (block u v huv) (block v u (G.dist_comm.trans huv))
    _ ≤ _ := by
      rw [← sum_union disj]
      exact sum_le_sum_of_subset (subset_univ _)

lemma distant_balls (h : G.Connected) (x y : Fin n) (r s : ℕ)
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

lemma twice_dist (G : SimpleGraph (Fin n)) :
    (∑ x, ∑ y, G.dist x y) = 2 * wiener G := by
  let f := fun x y => if x < y then G.dist x y else 0
  have eq (x y) : G.dist x y = f x y + f y x := by
    unfold f
    rcases lt_trichotomy x y with h|h|h
    · simp [h,h.not_gt]
    · subst y; simp
    · simp [h,h.not_gt,SimpleGraph.dist_comm]
  have a := sum_congr (s₁ := (univ : Finset (Fin n))) rfl
    (fun x _ => sum_congr (s₁ := univ) rfl (fun y _ => eq x y))
  simp only [sum_add_distrib] at a
  rw [sum_comm (f := fun x y => f y x)] at a
  unfold wiener
  rw [a, ← two_mul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

lemma deficit_budget (h : ConnCubic G) (hd : 7 ≤ G.diam) :
    n * (n * 5) + 16 +
      (∑ x, ((10 - #{z | G.dist x z ≤ 2}) + (22 - #{z | G.dist x z ≤ 3}) +
        (46 - #{z | G.dist x z ≤ 4}))) ≤ 2*wiener G + n * 83 := by
  have row (i : Fin n) : (∑ k ∈ range 5, #{v | G.dist i v ≤ k}) +
      ((10 - #{z | G.dist i z ≤ 2}) + (22 - #{z | G.dist i z ≤ 3}) +
        (46 - #{z | G.dist i z ≤ 4})) ≤ 83 := by
    have a := ball_cap h i 0
    have b := ball_cap h i 1
    have c := ball_cap h i 2
    have d := ball_cap h i 3
    have e := ball_cap h i 4
    norm_num [sum_range_succ] at a b c d e ⊢
    omega
  have eq := sum_le_sum (s := univ) fun i _ => row i
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at eq
  have ht := distant_penalty h 5 0 (by decide) (by omega)
  have hl := layers G 5
  rw [twice_dist] at hl
  omega

lemma deficit_spread (h : ConnCubic G) (x : Fin n) :
    2*(46 - #{z | G.dist x z ≤ 4}) + (22 - #{z | G.dist x z ≤ 3}) ≤
      ∑ y ∈ G.neighborFinset x, (46 - #{z | G.dist y z ≤ 4}) := by
  have hl := neighbour_balls h x 2
  have a := ball_cap h x 3
  have b := ball_cap h x 4
  have eq := sum_congr (s₁ := G.neighborFinset x) rfl fun y _ =>
    Nat.sub_add_cancel (show #{z | G.dist y z ≤ 4} ≤ 46 from
      Nat.le_sub_of_add_le (ball_cap h y 4))
  rw [sum_add_distrib, sum_const,card_neighborFinset_eq_degree,h.2,smul_eq_mul] at eq
  norm_num at a b hl
  omega

lemma sparse_ball (h : ConnCubic G) (S : Finset (Fin n))
    (small : #S ≤ 4) (dense : ∀ x ∈ S, 2 ≤ #(G.neighborFinset x ∩ S))
    (x : Fin n) (hx : x ∈ S) : #{z | G.dist x z ≤ 2} ≤ 9 := by
  let N := G.neighborFinset x
  let T := fun y => insert y (G.neighborFinset y) \ S
  have sub : (univ.filter fun z => G.dist x z ≤ 2) ⊆ S ∪ N.biUnion T := by
    intro z hz
    apply mem_union.mpr
    by_cases hs : z ∈ S
    · exact Or.inl hs
    right
    have l := (mem_filter.mp hz).2
    have ne : x ≠ z := fun e => hs (e ▸ hx)
    have p : G.dist x z ≠ 0 := fun e => ne (h.1.dist_eq_zero_iff.mp e)
    by_cases a : G.dist x z = 1
    · exact mem_biUnion.mpr ⟨z,(G.mem_neighborFinset x z).mpr (dist_eq_one_iff_adj.mp a),
        mem_sdiff.mpr ⟨mem_insert_self _ _,hs⟩⟩
    obtain ⟨y,hy,dy⟩ := predecessor h.1 x z (show G.dist x z = 1+1 by omega)
    exact mem_biUnion.mpr ⟨y,(G.mem_neighborFinset x y).mpr (dist_eq_one_iff_adj.mp dy),
      mem_sdiff.mpr ⟨mem_insert_of_mem ((G.mem_neighborFinset y z).mpr hy.symm),hs⟩⟩
  have size (y : Fin n) (hy : y ∈ N) : #(T y) + (if y ∈ S then 2 else 0) ≤ 3 := by
    have deg := G.card_neighborFinset_eq_degree y
    rw [h.2] at deg
    have c := card_sdiff_add_card_inter (G.neighborFinset y) S
    by_cases a : y ∈ S
    · have b := dense y a
      have t : T y = G.neighborFinset y \ S := by ext; simp [T]; grind
      rw [t,if_pos a]; omega
    have p : 0 < #(G.neighborFinset y ∩ S) :=
      card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset y x).mpr
        ((G.mem_neighborFinset x y).mp hy).symm,hx⟩⟩
    have t : T y ⊆ insert y (G.neighborFinset y \ S) := by
      intro z hz
      simp only [T,mem_sdiff,mem_insert] at hz ⊢
      tauto
    have b := (card_le_card t).trans (card_insert_le _ _)
    rw [if_neg a]; omega
  have d := sum_le_sum size
  have f : N.filter (fun y => y ∈ S) = N ∩ S := by ext; simp
  rw [sum_add_distrib,← sum_filter, f,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at d
  have c : #N = 3 := (G.card_neighborFinset_eq_degree x).trans (h.2 x)
  have a : 2 ≤ #(N ∩ S) := dense x hx
  have e := (card_le_card sub).trans (card_union_le _ _)
  have l : #(N.biUnion T) ≤ ∑ y ∈ N, #(T y) := card_biUnion_le
  omega

lemma small_loss (h : ConnCubic G)
    (budget : (∑ x, (46 - #{z | G.dist x z ≤ 4})) ≤ 4) :
    ∀ x, 46 ≤ #{z | G.dist x z ≤ 4} := by
  let E := fun x => 46 - #{z | G.dist x z ≤ 4}
  let S := univ.filter fun x => 0 < E x
  have spread (x : Fin n) : 2*E x ≤ ∑ y ∈ G.neighborFinset x, E y :=
    (Nat.le_add_right _ _).trans (deficit_spread h x)
  have one (x : Fin n) : E x ≤ 1 := by
    have a : ∑ y ∈ insert x (G.neighborFinset x), E y ≤ 4 :=
      (sum_le_sum_of_subset (subset_univ _)).trans budget
    rw [sum_insert (by simp)] at a
    have := spread x
    omega
  have dense (x : Fin n) (hx : x ∈ S) : 2 ≤ #(G.neighborFinset x ∩ S) := by
    have a : 0 < E x := (mem_filter.mp hx).2
    have eq (y : Fin n) : E y = if y ∈ S then 1 else 0 := by
      have := one y
      simp only [S,mem_filter,mem_univ,true_and]
      split <;> omega
    have b := spread x
    have c : (G.neighborFinset x).filter (fun y => y ∈ S) = G.neighborFinset x ∩ S :=
      by ext; simp
    conv_rhs at b => arg 2; ext y; rw [eq y]
    rw [← sum_filter,c,sum_const,smul_eq_mul,mul_one] at b
    omega
  have few : #S ≤ 4 := by
    have m : ∑ x ∈ S, 1 ≤ ∑ x ∈ S, E x :=
      sum_le_sum fun x hx => (mem_filter.mp hx).2
    rw [sum_const, smul_eq_mul, mul_one] at m
    exact m.trans ((sum_le_sum_of_subset (subset_univ _)).trans budget)
  intro x
  by_contra! low
  have bad := sparse_ball h S few dense x (mem_filter.mpr ⟨mem_univ _,Nat.sub_pos_of_lt low⟩)
  have a := ball_step h x 2
  have b := ball_step h x 3
  have c := one x
  unfold E at c
  norm_num at a b
  omega

lemma full56 {G : SimpleGraph (Fin 56)} (h : ConnCubic G) (hd : 7 ≤ G.diam)
    (hw : wiener G < 5527) : ∀ x, 46 ≤ #{z | G.dist x z ≤ 4} := by
  apply small_loss h
  have q := deficit_budget h hd
  rw [sum_add_distrib] at q
  omega

/-- A reachable vertex j is marked by the bit at position 6j.
Modulo 63 each mark contributes one since 2^6 = 64. Thus the remainder
is a certified lower bound for the size of the marked set. -/
lemma count_marks (m : ℕ) (s : Finset (Fin n))
    (h : ∀ i, m.testBit i → ∃ v ∈ s, 6 * v.val = i) : m % 63 ≤ #s := by
  have sub : m.bitIndices.toFinset ⊆ s.image (fun v => 6 * v.val) := by
    intro i hi
    exact mem_image.mpr (h i (Nat.mem_bitIndices.mp (List.mem_toFinset.mp hi)))
  have hm : (∑ i ∈ m.bitIndices.toFinset, 2 ^ i) ≡
      (∑ _i ∈ m.bitIndices.toFinset, 1) [MOD 63] := by
    apply Nat.ModEq.sum
    intro i hi
    obtain ⟨v, _, rfl⟩ := mem_image.mp (sub hi)
    rw [pow_mul]
    simpa only [one_pow] using (show (2 : ℕ)^6 ≡ 1 [MOD 63] by decide).pow v.val
  rw [List.sum_toFinset _ Nat.bitIndices_nodup, Nat.sum_map_two_pow_bitIndices] at hm
  simp only [sum_const, smul_eq_mul, mul_one] at hm
  exact le_trans (le_of_eq hm) ((Nat.mod_le _ _).trans ((card_le_card sub).trans card_image_le))

/-- Starting at a vertex, mark its ball by taking the union of the
three neighbouring balls of the previous radius and the vertex itself.
Checking all marks at the final radius certifies connectivity. The sums
of earlier marks bound the total distance by the layer formula. -/
lemma marked_cubic [NeZero n] (a b c : Fin n → Fin n) (r W : ℕ)
    (rows : ∀ i, a i < b i ∧ b i < c i ∧ i ≠ a i ∧ i ≠ b i ∧ i ≠ c i ∧
      (i = a (a i) ∨ i = b (a i) ∨ i = c (a i)) ∧
      (i = a (b i) ∨ i = b (b i) ∨ i = c (b i)) ∧
      (i = a (c i) ∨ i = b (c i) ∨ i = c (c i)))
    (check :
    let mark : ℕ → Fin n → ℕ := Nat.rec (motive := fun _ => Fin n → ℕ)
      (fun v => 2 ^ (6 * v.val))
      (fun _ prev v => 2 ^ (6 * v.val) ||| prev (a v) ||| prev (b v) ||| prev (c v))
    (∀ u, n ≤ mark r u % 63) ∧
    n * (n * r) ≤ W + ∑ u, ∑ k ∈ range r, mark k u % 63) :
    ∃ G : SimpleGraph (Fin n), ConnCubic G ∧ G.diam ≤ r ∧ (∑ i, ∑ j, G.dist i j) ≤ W := by
  classical
  let K : SimpleGraph (Fin n) := {
    Adj i j := j = a i ∨ j = b i ∨ j = c i
    symm := ⟨by
      intro i j hij
      obtain ⟨_, _, _, _, _, ha, hb, hc⟩ := rows i
      rcases hij with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc⟩
    loopless := ⟨by
      intro i h
      obtain ⟨_, _, ha, hb, hc, _⟩ := rows i
      exact h.elim ha (Or.rec hb hc)⟩ }
  let mark : ℕ → Fin n → ℕ := Nat.rec (motive := fun _ => Fin n → ℕ)
    (fun v => 2 ^ (6 * v.val))
    (fun _ prev v => 2 ^ (6 * v.val) ||| prev (a v) ||| prev (b v) ||| prev (c v))
  have seen (k : ℕ) (i : Fin n) (l : ℕ) (hl : (mark k i).testBit l) :
      ∃ j : Fin n, (K.Reachable i j ∧ K.dist i j ≤ k) ∧ 6 * j.val = l := by
    induction k generalizing i with
    | zero =>
      change (2 ^ (6 * i.val)).testBit l at hl
      rw [Nat.testBit_two_pow] at hl
      exact ⟨i, ⟨.refl i, (SimpleGraph.dist_self).le⟩, of_decide_eq_true hl⟩
    | succ k ih =>
      have via (t : Fin n) (e : K.Adj i t) (ht : (mark k t).testBit l) :
          ∃ j : Fin n, (K.Reachable i j ∧ K.dist i j ≤ k+1) ∧ 6 * j.val = l := by
        obtain ⟨j, ⟨p, h⟩, eq⟩ := ih t ht
        refine ⟨j, ⟨e.reachable.trans p, ?_⟩, eq⟩
        exact (e.reachable.dist_triangle_left j).trans (by rw [dist_eq_one_iff_adj.mpr e]; omega)
      change (2 ^ (6 * i.val) ||| mark k (a i) ||| mark k (b i) ||| mark k (c i)).testBit l at hl
      simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hl
      rcases hl with ((eq | ha) | hb) | hc
      · exact ⟨i, ⟨.refl i, by simp⟩, eq⟩
      · exact via _ (.inl rfl) ha
      · exact via _ (.inr (.inl rfl)) hb
      · exact via _ (.inr (.inr rfl)) hc
  have cover (i j : Fin n) : K.Reachable i j ∧ K.dist i j ≤ r := by
    let s := univ.filter fun v => K.Reachable i v ∧ K.dist i v ≤ r
    have sub : n ≤ #s := by
      refine (check.1 i).trans (count_marks _ _ ?_)
      intro l hl
      obtain ⟨v, hv, eq⟩ := seen r i l hl
      exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩, eq⟩
    have full : s = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by simpa using sub)
    exact (mem_filter.mp (show j ∈ s from full.symm ▸ mem_univ j)).2
  refine ⟨K, ⟨⟨fun i j => (cover i j).1⟩, ?_⟩, ?_, ?_⟩
  · intro i
    obtain ⟨hab, hbc, _⟩ := rows i
    rw [← card_neighborFinset_eq_degree]
    trans #({a i, b i, c i} : Finset (Fin n))
    · congr 1
      ext j
      simp only [mem_neighborFinset, mem_insert, mem_singleton]
      rfl
    · simp [hab.ne, hbc.ne, (hab.trans hbc).ne]
  · obtain ⟨x,y,he⟩ := K.exists_dist_eq_diam
    exact he ▸ (cover x y).2
  · have bound : (∑ i, ∑ k ∈ range r, mark k i % 63) ≤
        ∑ i, ∑ k ∈ range r, #{j | K.dist i j ≤ k} := by
      refine sum_le_sum fun i _ => sum_le_sum fun k _ => count_marks _ _ ?_
      intro l hl
      obtain ⟨v, hv, eq⟩ := seen k i l hl
      exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv.2⟩, eq⟩
    have zero : (∑ i, ∑ j, (K.dist i j - r)) = 0 :=
      sum_eq_zero fun i _ => sum_eq_zero fun j _ => Nat.sub_eq_zero_of_le (cover i j).2
    have eq := layers K r
    rw [zero, add_zero] at eq
    exact Nat.le_of_add_le_add_right (eq.trans_le (check.2.trans (Nat.add_le_add_left bound W)))
/-- In base 100, the three successive digits for vertex i are the
labels of its neighbours in increasing order. Read from left to right
starting at vertex zero. The underscores separate vertices. -/
lemma table [NeZero n] (r W data : ℕ) (valid :
    let row := fun i : Fin n => data / 1_000_000 ^ (n - 1 - i.val) % 1_000_000
    let a := fun i => Fin.ofNat n (row i / 10_000)
    let b := fun i => Fin.ofNat n (row i / 100 % 100)
    let c := fun i => Fin.ofNat n (row i % 100)
    (∀ i, a i < b i ∧ b i < c i ∧ i ≠ a i ∧ i ≠ b i ∧ i ≠ c i ∧
      (i = a (a i) ∨ i = b (a i) ∨ i = c (a i)) ∧
      (i = a (b i) ∨ i = b (b i) ∨ i = c (b i)) ∧
      (i = a (c i) ∨ i = b (c i) ∨ i = c (c i))) ∧
    (let mark : ℕ → Fin n → ℕ := Nat.rec (motive := fun _ => Fin n → ℕ)
      (fun v => 2 ^ (6 * v.val))
      (fun _ prev v => 2 ^ (6 * v.val) ||| prev (a v) ||| prev (b v) ||| prev (c v))
    (∀ u, n ≤ mark r u % 63) ∧
    n * (n * r) ≤ W + ∑ u, ∑ k ∈ range r, mark k u % 63)) :
    ∃ G : SimpleGraph (Fin n), ConnCubic G ∧ G.diam ≤ r ∧ (∑ i, ∑ j, G.dist i j) ≤ W := by
  let row := fun i : Fin n => data / 1_000_000 ^ (n - 1 - i.val) % 1_000_000
  let a := fun i => Fin.ofNat n (row i / 10_000)
  let b := fun i => Fin.ofNat n (row i / 100 % 100)
  let c := fun i => Fin.ofNat n (row i % 100)
  exact marked_cubic a b c r W valid.1 valid.2


lemma witness46 :
    ∃ G : SimpleGraph (Fin 46), ConnCubic G ∧ G.diam ≤ 5 ∧ (∑ i, ∑ j, G.dist i j) ≤ 6906 := by
  exact table 5 6906
    (((092834_171932_243344_172331_373943_061025_051118_102342_153134_001044_050709_061438 * 1_000_000^12 +
      364041_242635_112841_082240_222445_010333_063039_013541_343539_262738_151625_030743) * 1_000_000^12 +
      021316_052232_132142_213237_001445_304042_182933_030838_012527_021730_000820_131920) * 1_000_000^10 +
      123744_042736_112131_041820_121529_121419_072629_042345_020936_162843)
    (by decide +kernel)

lemma witness48 :
    ∃ G : SimpleGraph (Fin 48), ConnCubic G ∧ G.diam ≤ 5 ∧ (∑ i, ∑ j, G.dist i j) ≤ 7626 := by
  exact table 5 7626
    (((010546_001642_102134_253346_151743_002329_081733_243543_061439_264147_024344_121542 * 1_000_000^12 +
      112036_242845_082030_041126_013839_040629_273233_202327_121419_022331_324047_051921) * 1_000_000^12 +
      071337_033436_091531_181937_133139_051740_143547_212628_182244_030618_022541_073046) * 1_000_000^12 +
      122545_242738_163741_081628_222945_093438_011144_040710_103242_133640_000335_092230)
    (by decide +kernel)

lemma witness52 :
    ∃ G : SimpleGraph (Fin 52), ConnCubic G ∧ G.diam ≤ 5 ∧ (∑ i, ∑ j, G.dist i j) ≤ 9256 := by
  exact table 5 9256
    ((((020813_404245_002843_124449_171832_091728_303436_232526_001234_053742_143346_314448 * 1_000_000^12 +
      030851_002646_102338_202536_193335_040525_042140_162043_151947_183438_244043_071449) * 1_000_000^12 +
      223949_071517_071327_262932_020548_273950_063739_113645_042735_101637_060821_163244) * 1_000_000^12 +
      061531_093033_142141_242930_011822_384850_010951_021922_031135_013146_101345_205051) * 1_000_000^4 +
      112841_032324_294147_124247)
    (by decide +kernel)

lemma witness54 :
    ∃ G : SimpleGraph (Fin 54), ConnCubic G ∧ G.diam ≤ 5 ∧ (∑ i, ∑ j, G.dist i j) ≤ 10136 := by
  exact table 5 10136
    ((((021120_092341_003146_050749_454652_031236_212938_031653_172233_012852_151631_002441 * 1_000_000^12 +
      054448_153338_242638_101344_071032_083050_222753_252628_003748_063237_081846_012729) * 1_000_000^12 +
      111434_194047_141953_182339_091950_062351_173436_021047_162145_081343_243035_344245) * 1_000_000^12 +
      053051_202150_061314_274248_254243_011149_353940_334049_121552_043235_020422_253151) * 1_000_000^6 +
      122039_034143_172837_293647_040944_071826)
    (by decide +kernel)

lemma witness56 :
    ∃ G : SimpleGraph (Fin 56), ConnCubic G ∧ G.diam ≤ 6 ∧ (∑ i, ∑ j, G.dist i j) ≤ 11054 := by
  exact table 6 11054
    ((((114152_214951_313355_223054_234651_293149_202633_373850_134355_284452_262834_004048 * 1_000_000^12 +
      182627_081727_164346_324850_143841_133947_123648_232433_062141_012025_033642_041947) * 1_000_000^12 +
      193032_213954_061012_121345_091037_053845_032445_020540_152435_020619_104653_324344) * 1_000_000^12 +
      182251_072842_071629_172550_113153_001620_223755_081435_093549_272930_041434_172352) * 1_000_000^8 +
      111518_010544_071539_010436_000947_344054_032553_020842)
    (by decide +kernel)


theorem main : H1 → H2 → H3 → OMA.R_minimum_wiener_cubic_diameter_plus_one_R1_H2_R1.H2 := by
  intro bound special large n he lo a b c d e H hh hd G hg high
  by_cases big : 64 ≤ n
  · exact large n he big e H hh hd G hg high
  have far : 7 ≤ G.diam := by omega
  obtain ⟨k,hk⟩ := he
  have sizes : n = 46 ∨ n = 48 ∨ n = 52 ∨ n = 54 ∨ n = 56 := by omega
  rcases sizes with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨C,hc,dc,wc⟩ := witness46
    refine ⟨C,hc,by omega,?_⟩
    rw [twice_dist C] at wc
    have f := bound 46 (by decide) G hg far
    rw [twice_dist G, if_pos rfl] at f
    omega
  · obtain ⟨C,hc,dc,wc⟩ := witness48
    refine ⟨C,hc,by omega,?_⟩
    rw [twice_dist C] at wc
    have f := bound 48 (by decide) G hg far
    rw [twice_dist G, if_neg (by decide)] at f
    omega
  · obtain ⟨C,hc,dc,wc⟩ := witness52
    refine ⟨C,hc,by omega,?_⟩
    rw [twice_dist C] at wc
    have f := bound 52 (by decide) G hg far
    rw [twice_dist G, if_neg (by decide)] at f
    omega
  · obtain ⟨C,hc,dc,wc⟩ := witness54
    refine ⟨C,hc,by omega,?_⟩
    rw [twice_dist C] at wc
    have f := bound 54 (by decide) G hg far
    rw [twice_dist G, if_neg (by decide)] at f
    omega
  · obtain ⟨C,hc,dc,wc⟩ := witness56
    refine ⟨C,hc,by omega,?_⟩
    rw [twice_dist C] at wc
    by_contra! h
    obtain ⟨x,y,eq⟩ := G.exists_dist_eq_diam
    exact special G hg (full56 hg far (by omega)) x y (far.trans_eq eq.symm)

end OMA.R_minimum_wiener_cubic_diameter_plus_one_R1_H2_R1_H2_R2

