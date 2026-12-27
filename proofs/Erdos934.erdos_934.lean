import FormalConjectures.ErdosProblems.«934»

/-!
用布尔矩阵的有限和计算阈值。先用一条边的两个端点覆盖所有非孤立点，
把任意大小的图缩至固定阶，再从边数分布的编码中读出阈值。
-/

open SimpleGraph

namespace EdgeCensus

/-- 在最大度数为 d 的图中，从一点出发走少于 k 步能到达的顶点数上界。 -/
def volume (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => d * volume d k + 1

abbrev Code (n : ℕ) := Fin n → Fin n → Bool

def radix (n : ℕ) := Fintype.card (Code n) + 1

variable {V W : Type}

def reach [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℕ → V → Finset V
  | 0, _ => ∅
  | k + 1, u => insert u ((G.neighborFinset u).biUnion (reach G k))

/-- 逐点检查行和，逐对检查两条边的四种端点组合。 -/
def weight [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t d b : ℕ) : ℕ :=
  if (∀ u, (G.neighborFinset u).card ≤ d) ∧
      (∀ u v w x, G.Adj u v → G.Adj w x →
        w ∈ reach G t u ∨ x ∈ reach G t u ∨ w ∈ reach G t v ∨ x ∈ reach G t v)
  then b ^ (G.edgeFinset.card + 1) else 0

def census (n t d : ℕ) : ℕ :=
  ∑ A : Code n, weight (fromRel fun u v => A u v = true) t d (radix n)

end EdgeCensus

open EdgeCensus

/-- 用大于全部布尔矩阵个数的进制编码边数分布，各位之间不会进位。 -/
def OMA.answer (t d : ℕ) : ℕ :=
  let n := 2 * volume d (t + 1)
  Nat.log (radix n) (census n t d)

namespace EdgeCensus

variable {V W : Type} {G : SimpleGraph V} {t d : ℕ}

lemma step (G : SimpleGraph V) (u v : V) (k : ℕ) :
    G.edist u v < ((k + 1 : ℕ) : ℕ∞) ↔
      u = v ∨ ∃ w, G.Adj u w ∧ G.edist w v < (k : ℕ∞) := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_of_lt (h.trans_le le_top))
    rw [← hp, ENat.natCast_lt_natCast] at h
    cases p with
    | nil => exact Or.inl rfl
    | cons ha q =>
      refine Or.inr ⟨_, ha, q.edist_le.trans_lt ?_⟩
      rw [ENat.natCast_lt_natCast]
      simpa using h
  · rintro (rfl | ⟨w, ha, hw⟩)
    · simp
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_of_lt (hw.trans_le le_top))
    rw [← hp, ENat.natCast_lt_natCast] at hw
    refine (Walk.cons ha p).edist_le.trans_lt ?_
    simpa only [Walk.length_cons, ENat.natCast_lt_natCast] using Nat.succ_lt_succ hw

lemma mem_reach [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (u v : V) : v ∈ reach G k u ↔ G.edist u v < (k : ℕ∞) := by
  induction k generalizing u with
  | zero => simp [reach]
  | succ k ih =>
    rw [step]
    simp only [reach, Finset.mem_insert, Finset.mem_biUnion, mem_neighborFinset, ih, eq_comm]

lemma reach_bound [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, (G.neighborSet v).ncard ≤ d) (k : ℕ) (u : V) :
    (reach G k u).card ≤ volume d k := by
  induction k generalizing u with
  | zero => simp [reach, volume]
  | succ k ih =>
    rw [reach, volume]
    apply (Finset.card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply (Finset.card_biUnion_le_card_mul _ _ (volume d k) (fun v _ => ih v)).trans
    apply Nat.mul_le_mul_right
    simpa only [Set.ncard_eq_toFinset_card', neighborFinset] using hd u

def Close (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∀ u v w x, G.Adj u v → G.Adj w x →
    G.edist u w < t ∨ G.edist u x < t ∨ G.edist v w < t ∨ G.edist v x < t

lemma close_iff (G : SimpleGraph V) (t : ℕ) :
    Close G t ↔ ¬ Erdos934.HasFarEdges G t := by
  unfold Close Erdos934.HasFarEdges
  simp only [Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq, not_exists]
  refine forall_congr' fun u => forall_congr' fun v =>
    forall_congr' fun w => forall_congr' fun x => ?_
  simp only [← not_le]
  tauto

lemma weight_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t d b : ℕ) :
    weight G t d b = (by
      classical
      exact if (∀ v, (G.neighborSet v).ncard ≤ d) ∧ Close G t then
        b ^ (G.edgeSet.ncard + 1) else 0 : ℕ) := by
  classical
  unfold weight
  simp only [Set.ncard_eq_toFinset_card', edgeFinset, neighborFinset, Close, mem_reach]

/-- 一条边的两端分别作为根。另一条边有一个端点在 t 步以内，
因而它的两个端点都能用至多 t 步到达。 -/
lemma support_bound [Fintype V] (hd : ∀ v, (G.neighborSet v).ncard ≤ d)
    (hc : Close G t) : G.support.ncard ≤ 2 * volume d (t + 1) := by
  classical
  rcases G.support.eq_empty_or_nonempty with he | ⟨u, hu⟩
  · simp [he]
  obtain ⟨v, huv⟩ := G.mem_support.mp hu
  have cover : G.support ⊆
      (reach G (t + 1) u : Set V) ∪ (reach G (t + 1) v : Set V) := by
    intro w hw
    obtain ⟨x, hwx⟩ := G.mem_support.mp hw
    have aux (a : V) (h : G.edist w a < t ∨ G.edist x a < t) :
        w ∈ reach G (t + 1) a := by
      rw [mem_reach, edist_comm]
      rcases h with h | h
      · exact h.trans (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self t))
      · exact (step G w a t).mpr (.inr ⟨x, hwx, h⟩)
    rcases hc w x u v hwx huv with h | h | h | h
    · exact Or.inl (aux u (.inl h))
    · exact Or.inr (aux v (.inl h))
    · exact Or.inl (aux u (.inr h))
    · exact Or.inr (aux v (.inr h))
  apply (Set.ncard_le_ncard cover).trans
  apply (Set.ncard_union_le _ _).trans
  rw [Set.ncard_coe_finset, Set.ncard_coe_finset, two_mul]
  exact Nat.add_le_add (reach_bound G hd _ _) (reach_bound G hd _ _)

lemma short_map (G : SimpleGraph V) (f : V ↪ W) (k : ℕ) (u v : V) :
    (G.map f).edist (f u) (f v) < k ↔ G.edist u v < k := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [step, step, f.injective.eq_iff]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨z, hz, h⟩
      obtain ⟨a, b, hab, ha, rfl⟩ := (map_adj f G _ _).mp hz
      obtain rfl := f.injective ha
      exact ⟨b, hab, (ih b).mp h⟩
    · rintro ⟨z, hz, h⟩
      exact ⟨f z, map_adj_apply.mpr hz, (ih z).mpr h⟩

lemma close_map (G : SimpleGraph V) (f : V ↪ W) :
    Close (G.map f) t ↔ Close G t := by
  constructor
  · intro hc u v w x huv hwx
    simpa only [short_map] using hc (f u) (f v) (f w) (f x)
      (map_adj_apply.mpr huv) (map_adj_apply.mpr hwx)
  · intro hc u v w x huv hwx
    obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj f G _ _).mp huv
    obtain ⟨c, e, hce, rfl, rfl⟩ := (map_adj f G _ _).mp hwx
    simpa only [short_map] using hc a b c e hab hce

lemma degree_map_iff (G : SimpleGraph V) (f : V ↪ W) :
    (∀ v, ((G.map f).neighborSet v).ncard ≤ d) ↔
      ∀ u, (G.neighborSet u).ncard ≤ d := by
  constructor
  · intro hd u
    simpa only [neighborSet_map, Set.ncard_image_of_injective _ f.injective] using hd (f u)
  · intro hd v
    by_cases hv : ∃ u, f u = v
    · obtain ⟨u, rfl⟩ := hv
      rw [neighborSet_map, Set.ncard_image_of_injective _ f.injective]
      exact hd u
    · have he : (G.map f).neighborSet v = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro w hw
        obtain ⟨u, _, _, hu, _⟩ := (map_adj f G v w).mp hw
        exact hv ⟨u, hu⟩
      simp [he]

lemma edges_map (G : SimpleGraph V) (f : V ↪ W) :
    (G.map f).edgeSet.ncard = G.edgeSet.ncard := by
  rw [edgeSet_map, Set.ncard_image_of_injective _ f.sym2Map.injective]

/-- 删去孤立点，再补足至固定阶。 -/
lemma resize [Fintype V] (hd : ∀ v, (G.neighborSet v).ncard ≤ d) (hc : Close G t) :
    ∃ H : SimpleGraph (Fin (2 * volume d (t + 1))),
      (∀ v, (H.neighborSet v).ncard ≤ d) ∧ Close H t ∧
      H.edgeSet.ncard = G.edgeSet.ncard := by
  classical
  let K := G.induce G.support
  let i : G.support ↪ V := Function.Embedding.subtype _
  have hi : K.map i = G := G.spanningCoe_induce_support
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := G.support) (β := Fin (2 * volume d (t + 1))) (by
      rw [Fintype.card_fin, Set.fintypeCard_eq_ncard]
      exact support_bound hd hc)
  refine ⟨K.map f, (degree_map_iff K f).mpr ?_, (close_map K f).mpr ?_, ?_⟩
  · apply (degree_map_iff K i).mp
    rwa [hi]
  · apply (close_map K i).mp
    rwa [hi]
  · exact (edges_map K f).trans ((edges_map K i).symm.trans (by rw [hi]))

lemma one_lt_radix (n : ℕ) : 1 < radix n :=
  Nat.succ_lt_succ Fintype.card_pos

/-- 每个符合条件的图至少贡献一次相应的幂。 -/
lemma census_lower {n : ℕ} (H : SimpleGraph (Fin n))
    (hd : ∀ v, (H.neighborSet v).ncard ≤ d) (hc : Close H t) :
    H.edgeSet.ncard + 1 ≤ Nat.log (radix n) (census n t d) := by
  classical
  let A : Code n := fun u v => decide (H.Adj u v)
  have he : (fromRel fun u v => A u v = true) = H := by
    ext u v
    simp only [fromRel_adj, A, decide_eq_true_eq]
    exact ⟨fun h => h.2.elim id (fun a => a.symm), fun h => ⟨h.ne, Or.inl h⟩⟩
  apply Nat.le_log_of_pow_le (one_lt_radix n)
  unfold census
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ A))
  rw [weight_eq, he, if_pos ⟨hd, hc⟩]

/-- 若 m 已保证出现远边，则每个非零项至多为 b^m，总和严格小于 b^(m+1)。 -/
lemma census_upper (n t d m : ℕ)
    (hm : ∀ G : SimpleGraph (Fin n), (∀ v, (G.neighborSet v).ncard ≤ d) →
      m ≤ G.edgeSet.ncard → Erdos934.HasFarEdges G t) :
    Nat.log (radix n) (census n t d) ≤ m := by
  classical
  apply Nat.le_of_lt_succ
  apply Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero _)
  unfold census
  refine lt_of_le_of_lt (Finset.sum_le_card_nsmul _ _ (radix n ^ m) ?_) ?_
  · intro A _
    rw [weight_eq]
    split
    · next h =>
        apply Nat.pow_le_pow_right (Nat.zero_lt_of_lt (one_lt_radix n))
        exact Nat.lt_of_not_ge fun he => (close_iff _ _).mp h.2 (hm _ h.1 he)
    · exact Nat.zero_le _
  · rw [Finset.card_univ, smul_eq_mul, pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos (Nat.succ_pos _) _)

end EdgeCensus

theorem OMA.solution : Erdos934.erdos_934.answer = OMA.answer → type_of% @Erdos934.erdos_934 := by
  intro h
  rw [h]
  intro t d _
  have good : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ v, (G.neighborSet v).ncard ≤ d) → OMA.answer t d ≤ G.edgeSet.ncard →
        Erdos934.HasFarEdges G t := by
    intro n G hd he
    by_contra hf
    obtain ⟨H, hD, hC, hE⟩ := resize hd ((close_iff G t).mpr hf)
    have hlt : H.edgeSet.ncard < OMA.answer t d := census_lower H hD hC
    rw [hE] at hlt
    exact (not_lt_of_ge he) hlt
  refine le_antisymm (Erdos934.h_le good) ?_
  unfold Erdos934.h
  refine le_csInf ⟨_, good⟩ fun m hm => ?_
  exact census_upper (2 * volume d (t + 1)) t d m (hm _)
