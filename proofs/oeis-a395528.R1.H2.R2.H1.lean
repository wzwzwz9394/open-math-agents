import OMAReductions.R_oeis_a395528_R1_H2_R2

open OMA.S_oeis_a395528 OMA.R_oeis_a395528_R1_H2_R2 SimpleGraph Finset

namespace OMA.P_oeis_a395528_R1_H2_R2_H1

open scoped Classical

section TreeHelpers

private lemma degree_pos_of_connected {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj]
    (hc : T.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) : 1 ≤ T.degree v := by
  have ⟨w, hw⟩ : ∃ w : V, w ≠ v := by
    by_contra! hall
    have hle : Fintype.card V ≤ 1 := by
      rw [Fintype.card_le_one_iff]
      intro a b
      rw [hall a, hall b]
    omega
  obtain ⟨p⟩ := hc v w
  cases p with
  | nil => exact (hw rfl).elim
  | @cons _ u _ hadj _ =>
    exact Finset.card_pos.mpr ⟨u, (T.mem_neighborFinset v u).mpr hadj⟩

private lemma exists_leaf {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) : ∃ w : V, T.degree w = 1 := by
  by_contra! hno
  have hsum := T.sum_degrees_eq_twice_card_edges
  have hedges : T.edgeFinset.card + 1 = Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using hT.card_edgeFinset
  have hlb : 2 * Fintype.card V ≤ ∑ v : V, T.degree v := by
    calc 2 * Fintype.card V = ∑ _v : V, 2 := by simp [mul_comm]
      _ ≤ ∑ v : V, T.degree v := Finset.sum_le_sum fun v _ => by
        have hp := degree_pos_of_connected hT.connected hcard v
        have hne := hno v
        omega
  omega

private lemma two_mul_internal_le {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hno2 : ∀ v : V, T.degree v ≠ 2) (hcard : 2 ≤ Fintype.card V) :
    2 * (Finset.univ.filter (fun v : V => 2 ≤ T.degree v)).card ≤ Fintype.card V - 2 := by
  have hsum := T.sum_degrees_eq_twice_card_edges
  have hedges : T.edgeFinset.card + 1 = Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using hT.card_edgeFinset
  have hlb : (Finset.univ : Finset V).card +
      2 * (Finset.univ.filter (fun v : V => 2 ≤ T.degree v)).card ≤ ∑ v : V, T.degree v := by
    have h1 : ∀ v : V, (if 2 ≤ T.degree v then 3 else 1) ≤ T.degree v := by
      intro v
      split_ifs with h
      · have hne := hno2 v
        omega
      · exact degree_pos_of_connected hT.connected hcard v
    calc (Finset.univ : Finset V).card +
          2 * (Finset.univ.filter (fun v : V => 2 ≤ T.degree v)).card
        = ∑ v : V, (if 2 ≤ T.degree v then 3 else 1) := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
          have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
            (p := fun v : V => 2 ≤ T.degree v)
          omega
      _ ≤ ∑ v : V, T.degree v := Finset.sum_le_sum (fun v _ => h1 v)
  rw [Finset.card_univ] at hlb
  omega

private lemma exists_path_length_eq_dist {V : Type} {T : SimpleGraph V}
    (hc : T.Connected) (x y : V) :
    ∃ p : T.Walk x y, p.length = T.dist x y ∧ p.IsPath := by
  obtain ⟨q, hq⟩ := hc.exists_walk_length_eq_dist x y
  refine ⟨q.bypass, ?_, q.bypass_isPath⟩
  have h1 : q.bypass.length ≤ q.length := Walk.length_bypass_le_length q
  have h2 : T.dist x y ≤ q.bypass.length := T.dist_le q.bypass
  omega

private lemma getVert_eq_support {V : Type} {T : SimpleGraph V} {x y : V}
    (p : T.Walk x y) : ∀ k (hk : k ≤ p.length),
    p.getVert k = p.support[k]'(by rw [p.length_support]; omega) := by
  induction p with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    rfl
  | cons h q ih =>
    intro k hk
    cases k with
    | zero => rfl
    | succ k =>
      simp only [Walk.getVert_cons_succ, Walk.support_cons, List.getElem_cons_succ]
      exact ih k (by simpa using hk)

private lemma dist_le_internal_add_one {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (x y : V) :
    T.dist x y ≤ (Finset.univ.filter (fun v : V => 2 ≤ T.degree v)).card + 1 := by
  obtain ⟨p, hp, hpath⟩ := exists_path_length_eq_dist hT.connected x y
  rw [← hp]
  by_cases hlen : p.length ≤ 1
  · omega
  · have hnodup : p.support.Nodup := hpath.support_nodup
    have hsup_len : p.support.length = p.length + 1 := p.length_support
    let f : Fin (p.length - 1) → V := fun i => p.getVert (i.val + 1)
    have hf_inj : Function.Injective f := by
      intro i j hij
      have h1 : p.support[i.val + 1]'(by omega) = p.support[j.val + 1]'(by omega) := by
        rw [← getVert_eq_support p (i.val + 1) (by omega),
            ← getVert_eq_support p (j.val + 1) (by omega)]
        exact hij
      have hidx := List.nodup_iff_injective_getElem.mp hnodup
        (a₁ := ⟨i.val + 1, by omega⟩) (a₂ := ⟨j.val + 1, by omega⟩) h1
      ext
      have hval := congrArg Fin.val hidx
      dsimp only at hval
      omega
    have hf_mem : ∀ i : Fin (p.length - 1),
        f i ∈ Finset.univ.filter (fun v : V => 2 ≤ T.degree v) := by
      intro i
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 : T.Adj (p.getVert i.val) (p.getVert (i.val + 1)) :=
        p.adj_getVert_succ (by omega)
      have h2 : T.Adj (p.getVert (i.val + 1)) (p.getVert (i.val + 2)) :=
        p.adj_getVert_succ (by omega)
      have hne : p.getVert i.val ≠ p.getVert (i.val + 2) := by
        intro heq
        have hs : p.support[i.val]'(by omega) = p.support[i.val + 2]'(by omega) := by
          rw [← getVert_eq_support p i.val (by omega),
              ← getVert_eq_support p (i.val + 2) (by omega)]
          exact heq
        have hidx := List.nodup_iff_injective_getElem.mp hnodup
          (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨i.val + 2, by omega⟩) hs
        have hval := congrArg Fin.val hidx
        dsimp only at hval
        omega
      have hsub : ({p.getVert i.val, p.getVert (i.val + 2)} : Finset V) ⊆
          T.neighborFinset (f i) := by
        intro z hz
        rw [T.mem_neighborFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact h1.symm
        · exact h2
      have hcard2 := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at hcard2
      exact hcard2
    have hcard := Fintype.card_le_of_injective (fun i => (⟨f i, hf_mem i⟩ :
      {v : V // v ∈ Finset.univ.filter (fun v : V => 2 ≤ T.degree v)}))
      (fun i j h => hf_inj (congrArg Subtype.val h))
    simp only [Fintype.card_fin, Fintype.card_coe] at hcard
    omega

private lemma dist_le_of_no_deg2_small {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hno2 : ∀ v : V, T.degree v ≠ 2) {k : ℕ} (hk : 1 ≤ k)
    (hcard : Fintype.card V ≤ 2 * k - 1) (x y : V) :
    T.dist x y ≤ k - 1 := by
  by_cases h1 : Fintype.card V ≤ 1
  · have hxy : x = y := Fintype.card_le_one_iff.mp h1 x y
    subst hxy
    simp
  · have h2 := two_mul_internal_le hT hno2 (by omega)
    have h3 := dist_le_internal_add_one hT x y
    omega

private noncomputable def side {V : Type} [Fintype V] (T : SimpleGraph V) (u v : V) : Finset V :=
  Finset.univ.filter (fun x => T.dist x u < T.dist x v)

private lemma dist_adj_eq_add_or_sub {V : Type} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : T.Adj u v) (x : V) :
    T.dist x v = T.dist x u + 1 ∨ T.dist x u = T.dist x v + 1 := by
  have h1 : T.dist x v ≤ T.dist x u + 1 := by
    calc T.dist x v ≤ T.dist x u + T.dist u v := hT.connected.dist_triangle
      _ = T.dist x u + 1 := by rw [dist_eq_one_iff_adj.mpr huv]
  have h2 : T.dist x u ≤ T.dist x v + 1 := by
    calc T.dist x u ≤ T.dist x v + T.dist v u := hT.connected.dist_triangle
      _ = T.dist x v + 1 := by rw [dist_eq_one_iff_adj.mpr huv.symm]
  have hne : T.dist x u ≠ T.dist x v := by
    intro heq
    obtain ⟨pu, hpu, hpu_path⟩ := exists_path_length_eq_dist hT.connected x u
    obtain ⟨pv, hpv, hpv_path⟩ := exists_path_length_eq_dist hT.connected x v
    by_cases hv : v ∈ pu.support
    · have hlen_eq : (pu.takeUntil v hv).length + (pu.dropUntil v hv).length = pu.length := by
        rw [← Walk.length_append, Walk.take_spec]
      have hdrop_pos : 0 < (pu.dropUntil v hv).length := by
        by_contra h0
        have heq_len : (pu.dropUntil v hv).length = 0 := by omega
        exact huv.ne (Walk.eq_of_length_eq_zero heq_len).symm
      have := T.dist_le (pu.takeUntil v hv)
      omega
    · have hcp : (pu.concat huv).IsPath := hpu_path.concat hv huv
      have huniq : pu.concat huv = pv := (hT.existsUnique_path x v).unique hcp hpv_path
      have hlen := congrArg Walk.length huniq
      simp [hpu, hpv] at hlen
      omega
  omega

private lemma mem_side_iff_dist_eq {V : Type} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : T.Adj u v) (x : V) :
    x ∈ side T u v ↔ T.dist x v = T.dist x u + 1 := by
  simp only [side, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases dist_adj_eq_add_or_sub hT huv x with h | h <;> omega

private lemma mem_side_or_mem_side {V : Type} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : T.Adj u v) (x : V) :
    x ∈ side T u v ∨ x ∈ side T v u := by
  rcases dist_adj_eq_add_or_sub hT huv x with h | h
  · exact Or.inl ((mem_side_iff_dist_eq hT huv x).mpr h)
  · exact Or.inr ((mem_side_iff_dist_eq hT huv.symm x).mpr h)

private lemma side_disjoint {V : Type} [Fintype V] {T : SimpleGraph V} (u v : V) :
    Disjoint (side T u v) (side T v u) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [side, Finset.mem_filter] at hx1 hx2
  omega

private lemma card_side_add_card_side {V : Type} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : T.Adj u v) :
    (side T u v).card + (side T v u).card = Fintype.card V := by
  have hunion : side T u v ∪ side T v u = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    exact mem_side_or_mem_side hT huv x
  rw [← Finset.card_union_of_disjoint (side_disjoint u v), hunion, Finset.card_univ]

private lemma self_mem_side {V : Type} [Fintype V] {T : SimpleGraph V}
    {u v : V} (huv : T.Adj u v) : u ∈ side T u v := by
  simp [side, dist_eq_one_iff_adj.mpr huv]

private lemma other_not_mem_side {V : Type} [Fintype V] {T : SimpleGraph V}
    {u v : V} (huv : T.Adj u v) : v ∉ side T u v := by
  simp [side, dist_eq_one_iff_adj.mpr huv.symm]

private lemma crossing_edge_eq {V : Type} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v a c : V} (huv : T.Adj u v) (hac : T.Adj a c)
    (ha : a ∈ side T u v) (hc : c ∈ side T v u) : a = u ∧ c = v := by
  have hdu := (mem_side_iff_dist_eq hT huv a).mp ha
  have hdc := (mem_side_iff_dist_eq hT huv.symm c).mp hc
  have hda_c : T.dist a v ≤ 1 + T.dist c v := by
    calc T.dist a v ≤ T.dist a c + T.dist c v := hT.connected.dist_triangle
      _ = 1 + T.dist c v := by rw [dist_eq_one_iff_adj.mpr hac]
  have hdc_a : T.dist c u ≤ 1 + T.dist a u := by
    calc T.dist c u ≤ T.dist c a + T.dist a u := hT.connected.dist_triangle
      _ = 1 + T.dist a u := by rw [dist_eq_one_iff_adj.mpr hac.symm]
  have hsame : T.dist a u = T.dist c v := by omega
  have hd0 : T.dist a u = 0 := by
    by_contra hdpos
    obtain ⟨pa, hpa, hpa_path⟩ := exists_path_length_eq_dist hT.connected u a
    obtain ⟨pc, hpc, hpc_path⟩ := exists_path_length_eq_dist hT.connected c v
    have hpa_side : ∀ z ∈ pa.support, z ∈ side T u v := by
      intro z hz
      have hlen : T.dist u z + T.dist z a = T.dist u a := by
        have h1 := T.dist_le (pa.takeUntil z hz)
        have h2 := T.dist_le (pa.dropUntil z hz)
        have h3 : (pa.takeUntil z hz).length + (pa.dropUntil z hz).length = pa.length := by
          rw [← Walk.length_append, Walk.take_spec]
        have h4 := hT.connected.dist_triangle (u := u) (v := z) (w := a)
        omega
      have htri : T.dist a v ≤ T.dist a z + T.dist z v := hT.connected.dist_triangle
      rw [SimpleGraph.dist_comm (u := a) (v := z)] at htri
      rw [SimpleGraph.dist_comm (u := u) (v := a), SimpleGraph.dist_comm (u := u) (v := z)] at hlen
      rcases dist_adj_eq_add_or_sub hT huv z with h | h
      · exact (mem_side_iff_dist_eq hT huv z).mpr h
      · omega
    have hpc_side : ∀ z ∈ pc.support, z ∈ side T v u := by
      intro z hz
      have hlen : T.dist c z + T.dist z v = T.dist c v := by
        have h1 := T.dist_le (pc.takeUntil z hz)
        have h2 := T.dist_le (pc.dropUntil z hz)
        have h3 : (pc.takeUntil z hz).length + (pc.dropUntil z hz).length = pc.length := by
          rw [← Walk.length_append, Walk.take_spec]
        have h4 := hT.connected.dist_triangle (u := c) (v := z) (w := v)
        omega
      have htri : T.dist c u ≤ T.dist c z + T.dist z u := hT.connected.dist_triangle
      rcases dist_adj_eq_add_or_sub hT huv.symm z with h | h
      · exact (mem_side_iff_dist_eq hT huv.symm z).mpr h
      · omega
    let big : T.Walk u v := pa.append (Walk.cons hac pc)
    have hbig_path : big.IsPath := by
      rw [Walk.isPath_def]
      have hsup : big.support = pa.support ++ pc.support := by
        simp [big, Walk.support_append]
      rw [hsup, List.nodup_append]
      refine ⟨hpa_path.support_nodup, hpc_path.support_nodup, ?_⟩
      intro z hz1 z' hz2 heq
      subst heq
      exact Finset.disjoint_left.mp (side_disjoint u v) (hpa_side z hz1) (hpc_side z hz2)
    have huniq : big = Walk.cons huv Walk.nil :=
      (hT.existsUnique_path u v).unique hbig_path (Walk.IsPath.cons Walk.IsPath.nil (by simp [huv.ne]))
    have hlen_big := congrArg Walk.length huniq
    simp only [big, Walk.length_append, Walk.length_cons, Walk.length_nil] at hlen_big
    rw [hpa, SimpleGraph.dist_comm (u := u) (v := a)] at hlen_big
    omega
  exact ⟨hT.connected.dist_eq_zero_iff.mp hd0, hT.connected.dist_eq_zero_iff.mp (by omega)⟩

private lemma dist_across_edge {V : Type} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : T.Adj u v) {x y : V} (hx : x ∈ side T u v) (hy : y ∈ side T v u) :
    T.dist x y = T.dist x u + 1 + T.dist v y := by
  have hle : T.dist x y ≤ T.dist x u + 1 + T.dist v y := by
    calc T.dist x y ≤ T.dist x u + T.dist u y := hT.connected.dist_triangle
      _ ≤ T.dist x u + (T.dist u v + T.dist v y) := by
        linarith [hT.connected.dist_triangle (u := u) (v := v) (w := y)]
      _ = T.dist x u + 1 + T.dist v y := by rw [dist_eq_one_iff_adj.mpr huv]; ring
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist x y
  have hcross : ∀ {a b : V} (q : T.Walk a b), a ∈ side T u v → b ∈ side T v u →
      T.dist a u + 1 + T.dist v b ≤ q.length := by
    intro a b q
    induction q with
    | nil =>
      intro ha hb
      exact (Finset.disjoint_left.mp (side_disjoint u v) ha hb).elim
    | @cons a c b hac q ih =>
      intro ha hb
      by_cases hc : c ∈ side T u v
      · have hih := ih hc hb
        have htri : T.dist a u ≤ 1 + T.dist c u := by
          calc T.dist a u ≤ T.dist a c + T.dist c u := hT.connected.dist_triangle
            _ = 1 + T.dist c u := by rw [dist_eq_one_iff_adj.mpr hac]
        simp only [Walk.length_cons]
        omega
      · have hcv : c ∈ side T v u := (mem_side_or_mem_side hT huv c).resolve_left hc
        obtain ⟨rfl, rfl⟩ := crossing_edge_eq hT huv hac ha hcv
        simp only [dist_self, zero_add, Walk.length_cons]
        have := T.dist_le q
        omega
  have := hcross p hx hy
  omega

private lemma side_subset_of_adj_ne {V : Type} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v w : V} (huv : T.Adj u v) (hvw : T.Adj v w) (huw : u ≠ w) :
    side T u v ⊆ side T v w := by
  intro x hx
  have h2 : v ∈ side T v w := self_mem_side hvw
  have hu_side : u ∈ side T v w := by
    by_contra hnu
    have huw' : u ∈ side T w v := (mem_side_or_mem_side hT hvw u).resolve_left hnu
    obtain ⟨_, hEq⟩ := crossing_edge_eq hT hvw huv.symm h2 huw'
    exact huw hEq
  by_contra hnx
  have hxw : x ∈ side T w v := (mem_side_or_mem_side hT hvw x).resolve_left hnx
  have hdu := dist_across_edge hT hvw hu_side hxw
  have hxv := (mem_side_iff_dist_eq hT hvw.symm x).mp hxw
  have hdx := (mem_side_iff_dist_eq hT huv x).mp hx
  rw [SimpleGraph.dist_comm (u := u) (v := x), SimpleGraph.dist_comm (u := w) (v := x)] at hdu
  have huv1 : T.dist u v = 1 := dist_eq_one_iff_adj.mpr huv
  omega

private lemma side_ssubset_of_adj_ne {V : Type} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v w : V} (huv : T.Adj u v) (hvw : T.Adj v w) (huw : u ≠ w) :
    side T u v ⊂ side T v w := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨side_subset_of_adj_ne hT huv hvw huw, ?_⟩
  intro heq
  have hv1 : v ∈ side T v w := self_mem_side hvw
  have hv2 : v ∉ side T u v := other_not_mem_side huv
  rw [heq] at hv2
  exact hv2 hv1

private lemma side_disjoint_of_adj_ne {V : Type} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {v u₁ u₂ : V} (h1 : T.Adj v u₁) (h2 : T.Adj v u₂) (hne : u₁ ≠ u₂) :
    Disjoint (side T u₁ v) (side T u₂ v) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  have hsub := side_subset_of_adj_ne hT h1.symm h2 hne
  exact Finset.disjoint_left.mp (side_disjoint v u₂) (hsub hx1) hx2

private lemma side_convex {V : Type} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : T.Adj u v) {x y : V} (hx : x ∈ side T u v) (hy : y ∈ side T u v)
    (p : T.Walk x y) (hp : p.length = T.dist x y) :
    ∀ z ∈ p.support, z ∈ side T u v := by
  intro z hz
  by_contra hnz
  have hzv : z ∈ side T v u := (mem_side_or_mem_side hT huv z).resolve_left hnz
  have h1 := dist_across_edge hT huv hx hzv
  have h2 := dist_across_edge hT huv hy hzv
  rw [SimpleGraph.dist_comm (u := y) (v := z)] at h2
  have hlen : T.dist x z + T.dist z y = T.dist x y := by
    have ha := T.dist_le (p.takeUntil z hz)
    have hb := T.dist_le (p.dropUntil z hz)
    have hc : (p.takeUntil z hz).length + (p.dropUntil z hz).length = p.length := by
      rw [← Walk.length_append, Walk.take_spec]
    have hd := hT.connected.dist_triangle (u := x) (v := z) (w := y)
    omega
  have htri := hT.connected.dist_triangle (u := x) (v := u) (w := y)
  rw [SimpleGraph.dist_comm (u := u) (v := y)] at htri
  omega

private lemma induce_side_isTree {V : Type} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : T.Adj u v) :
    (T.induce (side T u v : Set V)).IsTree := by
  have : Nonempty {w : V // w ∈ (side T u v : Set V)} := ⟨⟨u, self_mem_side huv⟩⟩
  refine ⟨?_, ?_⟩
  · refine ⟨fun x y => ?_⟩
    obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist x.val y.val
    have hsub := side_convex hT huv x.property y.property p hp
    exact ⟨p.induce (side T u v : Set V) (fun z hz => hsub z hz)⟩
  · intro x p hp
    exact hT.isAcyclic (p.map (Embedding.induce (G := T) (side T u v : Set V)).toHom)
      (hp.map (Embedding.induce (G := T) (side T u v : Set V)).injective)

private lemma induce_side_insert_isTree {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {u v : V} (huv : T.Adj u v) :
    (T.induce ((insert v (side T u v) : Finset V) : Set V)).IsTree := by
  let S : Finset V := insert v (side T u v)
  let G := T.induce (S : Set V)
  have hu : u ∈ S := Finset.mem_insert_of_mem (self_mem_side huv)
  have : Nonempty {w : V // w ∈ (S : Set V)} := ⟨⟨u, hu⟩⟩
  have hts := induce_side_isTree hT huv
  let inc : (T.induce (side T u v : Set V)) →g G :=
    { toFun := fun w => ⟨w.val, Finset.mem_insert_of_mem w.property⟩
      map_rel' := fun h => h }
  have hconn : G.Connected := by
    refine ⟨fun x y => ?_⟩
    have hreach_u : ∀ z : {w : V // w ∈ (S : Set V)}, G.Reachable z ⟨u, hu⟩ := by
      intro z
      by_cases hzv : z.val = v
      · have hadj : G.Adj z ⟨u, hu⟩ := by
          change T.Adj z.val u
          rw [hzv]
          exact huv.symm
        exact hadj.reachable
      · have hzs : z.val ∈ side T u v := (Finset.mem_insert.mp z.property).resolve_left hzv
        obtain ⟨p⟩ := hts.connected ⟨z.val, hzs⟩ ⟨u, self_mem_side huv⟩
        exact ⟨p.map inc⟩
    exact (hreach_u x).trans (hreach_u y).symm
  refine ⟨hconn, fun x p hp => ?_⟩
  exact hT.isAcyclic (p.map (Embedding.induce (G := T) (S : Set V)).toHom)
    (hp.map (Embedding.induce (G := T) (S : Set V)).injective)

private lemma exists_split_vertex {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {p : ℕ} (hp1 : 1 ≤ p) (hpn : p + 1 < Fintype.card V) :
    ∃ v u : V, T.Adj v u ∧ p < (side T v u).card ∧
      ∀ w : V, T.Adj v w → w ≠ u → (side T w v).card ≤ p := by
  have hrec : ∀ m : ℕ, ∀ v u : V, T.Adj v u → p < (side T v u).card →
      (side T v u).card ≤ m →
      ∃ v' u' : V, T.Adj v' u' ∧ p < (side T v' u').card ∧
        ∀ w : V, T.Adj v' w → w ≠ u' → (side T w v').card ≤ p := by
    intro m
    induction m with
    | zero =>
      intro v u _ hlt hle
      omega
    | succ m ih =>
      intro v u hvu hlt hle
      by_cases hall : ∀ w : V, T.Adj v w → w ≠ u → (side T w v).card ≤ p
      · exact ⟨v, u, hvu, hlt, hall⟩
      · push Not at hall
        obtain ⟨w, hvw, hwu, hwlt⟩ := hall
        have hss := side_ssubset_of_adj_ne hT hvw.symm hvu hwu
        have hcard_lt := Finset.card_lt_card hss
        exact ih w v hvw.symm hwlt (by omega)
  obtain ⟨l, hl⟩ := exists_leaf hT (by omega)
  have hne : (T.neighborFinset l).Nonempty := Finset.card_pos.mp (by rw [T.card_neighborFinset_eq_degree, hl]; omega)
  obtain ⟨v, hv⟩ := hne
  have hlv : T.Adj l v := (T.mem_neighborFinset l v).mp hv
  have hsl : side T l v = {l} := by
    ext x
    simp only [Finset.mem_singleton]
    constructor
    · intro hx
      by_contra hxl
      obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist l x
      cases q with
      | nil => exact hxl rfl
      | @cons _ w _ hlw q' =>
        have hwn : w ∈ T.neighborFinset l := (T.mem_neighborFinset l w).mpr hlw
        have hcard1 : (T.neighborFinset l).card = 1 := by rwa [T.card_neighborFinset_eq_degree]
        have hweq : w = v := by
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
          have h1 : w = a := Finset.mem_singleton.mp (ha ▸ hwn)
          have h2 : v = a := Finset.mem_singleton.mp (ha ▸ hv)
          exact h1.trans h2.symm
        subst hweq
        have hdx : T.dist l x = 1 + q'.length := by rw [← hq, Walk.length_cons]; omega
        have hle := T.dist_le q'
        have hmem := (mem_side_iff_dist_eq hT hlv x).mp hx
        rw [SimpleGraph.dist_comm (u := l) (v := x)] at hdx
        rw [SimpleGraph.dist_comm (u := w) (v := x)] at hle
        omega
    · rintro rfl
      exact self_mem_side hlv
  have hcard_svl : (side T v l).card = Fintype.card V - 1 := by
    have hadd := card_side_add_card_side hT hlv
    rw [hsl, Finset.card_singleton] at hadd
    omega
  exact hrec (Fintype.card V) v l hlv.symm (by omega) (by omega)

private lemma exists_branch_of_mem_side {V : Type} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {v u x : V} (hvu : T.Adj v u) (hx : x ∈ side T v u) (hxv : x ≠ v) :
    ∃ w : V, T.Adj v w ∧ w ≠ u ∧ x ∈ side T w v := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist v x
  cases p with
  | nil => exact (hxv rfl).elim
  | @cons _ w _ hvw q =>
    have hdx : T.dist v x = 1 + q.length := by rw [← hp, Walk.length_cons]; omega
    have hqle := T.dist_le q
    have hxw : x ∈ side T w v := by
      rw [mem_side_iff_dist_eq hT hvw.symm]
      rw [SimpleGraph.dist_comm (u := x) (v := v), SimpleGraph.dist_comm (u := x) (v := w)]
      have htri := hT.connected.dist_triangle (u := v) (v := w) (w := x)
      rw [dist_eq_one_iff_adj.mpr hvw] at htri
      omega
    have hwu : w ≠ u := by
      rintro rfl
      exact Finset.disjoint_left.mp (side_disjoint v w) hx hxw
    exact ⟨w, hvw, hwu, hxw⟩

private lemma side_insert_no_deg2 {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    (hno2 : ∀ x : V, T.degree x ≠ 2) {u v : V} (huv : T.Adj u v) :
    ∀ x : {w : V // w ∈ ((insert v (side T u v) : Finset V) : Set V)},
      (T.induce ((insert v (side T u v) : Finset V) : Set V)).degree x ≠ 2 := by
  intro x
  let S : Finset V := insert v (side T u v)
  let G := T.induce (S : Set V)
  by_cases hxv : x.val = v
  · have hnb : G.neighborFinset x = {⟨u, Finset.mem_insert_of_mem (self_mem_side huv)⟩} := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, Subtype.ext_iff]
      constructor
      · intro hxy
        have hadj : T.Adj v y.val := by simpa [G, hxv] using hxy
        have hyne : y.val ≠ v := hadj.ne.symm
        have hys : y.val ∈ side T u v := (Finset.mem_insert.mp y.property).resolve_left hyne
        have hvside : v ∈ side T v u := self_mem_side huv.symm
        exact (crossing_edge_eq hT huv hadj.symm hys hvside).1
      · intro hyu
        change T.Adj x.val y.val
        rw [hxv, hyu]
        exact huv.symm
    have hdeg : G.degree x = 1 := by
      rw [← G.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
    change G.degree x ≠ 2
    omega
  · have hxs : x.val ∈ side T u v := (Finset.mem_insert.mp x.property).resolve_left hxv
    have hcard_eq : (G.neighborFinset x).card = (T.neighborFinset x.val).card := by
      refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
      · intro y hy
        exact (T.mem_neighborFinset x.val y.val).mpr ((G.mem_neighborFinset x y).mp hy)
      · intro y₁ _ y₂ _ h
        exact Subtype.ext h
      · intro y hy
        have hxy : T.Adj x.val y := (T.mem_neighborFinset x.val y).mp hy
        have hyS : y ∈ S := by
          by_cases hyv : y = v
          · exact hyv ▸ Finset.mem_insert_self v _
          · apply Finset.mem_insert_of_mem
            by_contra hny
            have hyv' : y ∈ side T v u := (mem_side_or_mem_side hT huv y).resolve_left hny
            exact hyv (crossing_edge_eq hT huv hxy hxs hyv').2
        exact ⟨⟨y, hyS⟩, (G.mem_neighborFinset x ⟨y, hyS⟩).mpr hxy, rfl⟩
    change G.degree x ≠ 2
    rw [← G.card_neighborFinset_eq_degree, hcard_eq, T.card_neighborFinset_eq_degree]
    exact hno2 x.val

end TreeHelpers

section Smoothing

private lemma smooth_side_exists {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    (hno2 : ∀ x : V, T.degree x ≠ 2) {v u : V} (hvu : T.Adj v u)
    (hS : 2 ≤ (side T u v).card) :
    ∃ (V' : Finset V) (T' : SimpleGraph {x : V // x ∈ V'}),
      T'.IsTree ∧
      (∀ x, T'.degree x ≠ 2) ∧
      V' ⊆ (side T u v).erase u ∧
      (∀ x ∈ side T u v, x ≠ u → x ∉ V' → T.Adj u x) ∧
      (∀ (x y : {w : V // w ∈ V'}),
        T.dist x.val y.val ≤ T'.dist x y ∨
        ∃ z : V, T.Adj u z ∧ z ≠ v ∧ 1 + T.dist z y.val ≤ T'.dist x y) := by
  let N : Finset V := (T.neighborFinset u).erase v
  have hN_card : 2 ≤ N.card := by
    have hvN : v ∈ T.neighborFinset u := (T.mem_neighborFinset u v).mpr hvu.symm
    have hdeg_ge2 : 2 ≤ T.degree u := by
      have ⟨x, hxS, hxu⟩ : ∃ x ∈ side T u v, x ≠ u := by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (side T u v).card)
        by_cases hau : a = u
        · exact ⟨b, hb, fun hbu => hab (hau.trans hbu.symm)⟩
        · exact ⟨a, ha, hau⟩
      obtain ⟨w, huw, hwv, _⟩ := exists_branch_of_mem_side hT hvu.symm hxS hxu
      have hsub : ({v, w} : Finset V) ⊆ T.neighborFinset u := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hzv | hzw
        · exact hzv ▸ hvN
        · exact hzw ▸ (T.mem_neighborFinset u w).mpr huw
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hwv.symm, T.card_neighborFinset_eq_degree] at this
      exact this
    have hne2 := hno2 u
    rw [Finset.card_erase_of_mem hvN, T.card_neighborFinset_eq_degree]
    omega
  let L : Finset V := N.filter (fun w => T.degree w = 1)
  let M : Finset V := N.filter (fun w => T.degree w ≠ 1)
  have hLM_disj : Disjoint L M := by
    rw [Finset.disjoint_left]
    intro x hxL hxM
    exact (Finset.mem_filter.mp hxM).2 (Finset.mem_filter.mp hxL).2
  have hLM_union : L ∪ M = N := Finset.filter_union_filter_not_eq _ _
  let zs : List V :=
    match L.toList with
    | [] => M.toList
    | [l₁] => l₁ :: M.toList
    | l₁ :: l₂ :: _ => l₁ :: (M.toList ++ [l₂])
  have hzs_nodup : zs.Nodup := by
    dsimp only [zs]
    cases hL : L.toList with
    | nil => exact M.nodup_toList
    | cons l₁ tl =>
      cases tl with
      | nil =>
        rw [List.nodup_cons]
        refine ⟨?_, M.nodup_toList⟩
        intro hmem
        have hl₁L : l₁ ∈ L := L.mem_toList.mp (hL ▸ List.mem_cons_self)
        exact Finset.disjoint_left.mp hLM_disj hl₁L (M.mem_toList.mp hmem)
      | cons l₂ tl' =>
        have hLnd := L.nodup_toList
        rw [hL, List.nodup_cons] at hLnd
        have hl₁ne₂ : l₁ ≠ l₂ := fun h => hLnd.1 (h ▸ List.mem_cons_self)
        have hl₁L : l₁ ∈ L := L.mem_toList.mp (hL ▸ List.mem_cons_self)
        have hl₂L : l₂ ∈ L := L.mem_toList.mp (hL ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        rw [List.nodup_cons, List.nodup_append]
        refine ⟨?_, M.nodup_toList, List.nodup_singleton l₂, ?_⟩
        · simp only [List.mem_append, List.mem_singleton, not_or]
          exact ⟨fun hm => Finset.disjoint_left.mp hLM_disj hl₁L (M.mem_toList.mp hm), hl₁ne₂⟩
        · intro a ha b hb hab
          rw [List.mem_singleton] at hb
          subst hb; subst hab
          exact Finset.disjoint_left.mp hLM_disj hl₂L (M.mem_toList.mp ha)
  have hzs_len : 2 ≤ zs.length := by
    have hcard_sum : L.toList.length + M.toList.length = N.card := by
      rw [Finset.length_toList, Finset.length_toList, ← Finset.card_union_of_disjoint hLM_disj, hLM_union]
    dsimp only [zs]
    cases hL : L.toList with
    | nil =>
      rw [hL] at hcard_sum
      simp only [List.length_nil, zero_add] at hcard_sum
      dsimp only
      omega
    | cons l₁ tl =>
      cases tl with
      | nil =>
        rw [hL] at hcard_sum
        simp only [List.length_cons, List.length_nil] at hcard_sum ⊢
        omega
      | cons l₂ tl' =>
        simp
  have hzs_sub_N : ∀ z ∈ zs, z ∈ N := by
    intro z hz
    dsimp only [zs] at hz
    cases hL : L.toList with
    | nil =>
      rw [hL] at hz
      exact (Finset.mem_filter.mp (M.mem_toList.mp hz)).1
    | cons l₁ tl =>
      cases tl with
      | nil =>
        rw [hL] at hz
        rcases List.mem_cons.mp hz with rfl | hm
        · exact (Finset.mem_filter.mp (L.mem_toList.mp (hL ▸ List.mem_cons_self))).1
        · exact (Finset.mem_filter.mp (M.mem_toList.mp hm)).1
      | cons l₂ tl' =>
        rw [hL] at hz
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
        rcases hz with h1 | hm | h2
        · subst h1; exact (Finset.mem_filter.mp (L.mem_toList.mp (hL ▸ List.mem_cons_self))).1
        · exact (Finset.mem_filter.mp (M.mem_toList.mp hm)).1
        · subst h2; exact (Finset.mem_filter.mp (L.mem_toList.mp (hL ▸ List.mem_cons_of_mem _ List.mem_cons_self))).1
  have hM_sub_zs : ∀ z ∈ M, z ∈ zs := by
    intro z hz
    have hzm : z ∈ M.toList := M.mem_toList.mpr hz
    dsimp only [zs]
    cases L.toList with
    | nil => exact hzm
    | cons l₁ tl =>
      cases tl with
      | nil => exact List.mem_cons_of_mem _ hzm
      | cons l₂ tl' => exact List.mem_cons_of_mem _ (List.mem_append_left _ hzm)
  have hzs_mid_M : ∀ (i : ℕ) (hi : i < zs.length), 0 < i → i + 1 < zs.length → zs[i] ∈ M := by
    intro i hi hi0 hi1
    let mkZs (ls : List V) : List V := match ls with
      | [] => M.toList
      | [l₁] => l₁ :: M.toList
      | l₁ :: l₂ :: _ => l₁ :: (M.toList ++ [l₂])
    have haux : ∀ (ls : List V) (hi' : i < (mkZs ls).length),
        0 < i → i + 1 < (mkZs ls).length → (mkZs ls)[i]'hi' ∈ M := by
      intro ls
      cases ls with
      | nil =>
        intro hi' _ _
        exact M.mem_toList.mp (List.getElem_mem hi')
      | cons l₁ tl =>
        cases tl with
        | nil =>
          intro hi' h0 _
          cases i with
          | zero => omega
          | succ j =>
            exact M.mem_toList.mp (List.getElem_mem (by simpa [mkZs] using hi'))
        | cons l₂ tl' =>
          intro hi' h0 h1
          cases i with
          | zero => omega
          | succ j =>
            have hj : j < M.toList.length := by
              simp only [mkZs, List.length_cons, List.length_append, List.length_nil] at h1
              omega
            change (l₁ :: (M.toList ++ [l₂]))[j + 1]'hi' ∈ M
            rw [List.getElem_cons_succ, List.getElem_append_left hj]
            exact M.mem_toList.mp (List.getElem_mem hj)
    exact haux L.toList hi hi0 hi1
  have hN_adj : ∀ z ∈ N, T.Adj u z ∧ z ≠ v := fun z hz =>
    ⟨(T.mem_neighborFinset u z).mp (Finset.mem_of_mem_erase hz), Finset.ne_of_mem_erase hz⟩
  let V' : Finset V := zs.toFinset.biUnion (fun z => side T z u)
  let pathEdge (x y : V) : Prop :=
    ∃ (i : ℕ) (hi : i + 1 < zs.length),
      (x = zs[i] ∧ y = zs[i + 1]) ∨ (x = zs[i + 1] ∧ y = zs[i])
  let T' : SimpleGraph {x : V // x ∈ V'} := {
    Adj := fun x y => T.Adj x.val y.val ∨ pathEdge x.val y.val
    symm := ⟨fun x y h => by
      rcases h with h | ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨i, hi, Or.inr ⟨h2, h1⟩⟩
      · exact Or.inr ⟨i, hi, Or.inl ⟨h2, h1⟩⟩⟩
    loopless := ⟨fun x h => by
      rcases h with h | ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact T.ne_of_adj h rfl
      · have heq : zs[i]'(by omega) = zs[i + 1]'hi := h1.symm.trans h2
        have hidx := List.nodup_iff_injective_getElem.mp hzs_nodup
          (a₁ := ⟨i, by omega⟩) (a₂ := ⟨i + 1, hi⟩) heq
        have := congrArg Fin.val hidx; dsimp only at this; omega
      · have heq : zs[i + 1]'hi = zs[i]'(by omega) := h1.symm.trans h2
        have hidx := List.nodup_iff_injective_getElem.mp hzs_nodup
          (a₁ := ⟨i + 1, hi⟩) (a₂ := ⟨i, by omega⟩) heq
        have := congrArg Fin.val hidx; dsimp only at this; omega⟩
  }
  have hV'_sub : V' ⊆ (side T u v).erase u := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := Finset.mem_biUnion.mp hx
    have hzN := hzs_sub_N z (List.mem_toFinset.mp hz)
    obtain ⟨huz, hzv⟩ := hN_adj z hzN
    rw [Finset.mem_erase]
    refine ⟨?_, side_subset_of_adj_ne hT huz.symm hvu.symm hzv hxz⟩
    rintro rfl
    exact other_not_mem_side huz.symm hxz
  have hzs_mem_V' : ∀ z ∈ zs, z ∈ V' := by
    intro z hz
    have hzN := hzs_sub_N z hz
    exact Finset.mem_biUnion.mpr ⟨z, List.mem_toFinset.mpr hz, self_mem_side (hN_adj z hzN).1.symm⟩
  have h0mem : zs[0]'(by omega) ∈ V' := hzs_mem_V' _ (List.getElem_mem (by omega))
  have : Nonempty {x : V // x ∈ V'} := ⟨⟨zs[0]'(by omega), h0mem⟩⟩
  have hT'_conn : T'.Connected := by
    let z0 : {x : V // x ∈ V'} := ⟨zs[0]'(by omega), h0mem⟩
    have hreach_z : ∀ (i : ℕ) (hi : i < zs.length),
        T'.Reachable z0 ⟨zs[i]'hi, hzs_mem_V' _ (List.getElem_mem hi)⟩ := by
      intro i
      induction i with
      | zero => intro _; exact Reachable.refl _
      | succ i ih =>
        intro hi
        have hprev := ih (by omega)
        have hadj : T'.Adj ⟨zs[i]'(by omega), hzs_mem_V' _ (List.getElem_mem (by omega))⟩
            ⟨zs[i + 1]'hi, hzs_mem_V' _ (List.getElem_mem hi)⟩ :=
          Or.inr ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩
        exact hprev.trans hadj.reachable
    have hreach_all : ∀ x : {w : V // w ∈ V'}, T'.Reachable z0 x := by
      intro x
      obtain ⟨z, hz, hxz⟩ := Finset.mem_biUnion.mp x.property
      have hz_mem : z ∈ zs := List.mem_toFinset.mp hz
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz_mem
      have hzN := hzs_sub_N _ hz_mem
      have hts := induce_side_isTree hT (hN_adj _ hzN).1.symm
      obtain ⟨p⟩ := hts.connected ⟨zs[i]'hi, self_mem_side (hN_adj _ hzN).1.symm⟩ ⟨x.val, hxz⟩
      let inc : (T.induce (side T (zs[i]'hi) u : Set V)) →g T' :=
        { toFun := fun w => ⟨w.val, Finset.mem_biUnion.mpr ⟨zs[i]'hi, hz, w.property⟩⟩
          map_rel' := fun h => Or.inl h }
      have hp' : T'.Reachable ⟨zs[i]'hi, hzs_mem_V' _ hz_mem⟩ x := ⟨p.map inc⟩
      exact (hreach_z i hi).trans hp'
    exact ⟨fun x y => (hreach_all x).symm.trans (hreach_all y)⟩
  have hno_T_between_zs : ∀ z₁ ∈ zs, ∀ z₂ ∈ zs, ¬ T.Adj z₁ z₂ := by
    intro z₁ hz₁ z₂ hz₂ hadj
    have h1 := (hN_adj z₁ (hzs_sub_N z₁ hz₁)).1
    have h2 := (hN_adj z₂ (hzs_sub_N z₂ hz₂)).1
    have hne : z₁ ≠ z₂ := hadj.ne
    have hsub := side_subset_of_adj_ne hT h1.symm h2 hne
    have hcr := crossing_edge_eq hT h2 hadj (hsub (self_mem_side h1.symm)) (self_mem_side h2.symm)
    exact h1.ne hcr.1.symm
  have hT'_edges : T'.edgeFinset.card + 1 = Fintype.card {x : V // x ∈ V'} := by
    let E_path : Finset (Sym2 {x : V // x ∈ V'}) :=
      (Finset.range (zs.length - 1)).image (fun i =>
        if hi : i + 1 < zs.length then
          s(⟨zs[i]'(by omega), hzs_mem_V' _ (List.getElem_mem (by omega))⟩,
            ⟨zs[i + 1]'hi, hzs_mem_V' _ (List.getElem_mem hi)⟩)
        else s(⟨zs[0]'(by omega), hzs_mem_V' _ (List.getElem_mem (by omega))⟩,
               ⟨zs[0]'(by omega), hzs_mem_V' _ (List.getElem_mem (by omega))⟩))
    let E_comp (z : V) (hz : z ∈ zs.toFinset) : Finset (Sym2 {x : V // x ∈ V'}) :=
      ((T.induce (side T z u : Set V)).edgeFinset).image
        (Sym2.map (fun w => ⟨w.val, Finset.mem_biUnion.mpr ⟨z, hz, w.property⟩⟩))
    let E_all_comp : Finset (Sym2 {x : V // x ∈ V'}) :=
      zs.toFinset.attach.biUnion (fun ⟨z, hz⟩ => E_comp z hz)
    have hE_eq : T'.edgeFinset = E_all_comp ∪ E_path := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union]
        constructor
        · rintro (hTadj | ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
          · left
            obtain ⟨z, hz, hxz⟩ := Finset.mem_biUnion.mp x.property
            have hzN := hzs_sub_N z (List.mem_toFinset.mp hz)
            have huz := (hN_adj z hzN).1
            have hyz : y.val ∈ side T z u := by
              by_contra hny
              have hyu : y.val ∈ side T u z := (mem_side_or_mem_side hT huz.symm y.val).resolve_left hny
              have hy_eq := (crossing_edge_eq hT huz.symm hTadj hxz hyu).2
              have hy_mem := hV'_sub y.property
              rw [hy_eq] at hy_mem
              exact (Finset.mem_erase.mp hy_mem).1 rfl
            rw [Finset.mem_biUnion]
            refine ⟨⟨z, hz⟩, Finset.mem_attach _ _, Finset.mem_image.mpr ?_⟩
            refine ⟨s(⟨x.val, hxz⟩, ⟨y.val, hyz⟩), ?_, ?_⟩
            · simp [SimpleGraph.mem_edgeFinset, hTadj]
            · simp
          · right
            rw [Finset.mem_image]
            refine ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
            simp only [hi, ↓reduceDIte]
            congr 1
            · exact Subtype.ext h1.symm
            · exact Subtype.ext h2.symm
          · right
            rw [Finset.mem_image]
            refine ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
            simp only [hi, ↓reduceDIte]
            rw [Sym2.eq_swap]
            congr 1
            · exact Subtype.ext h1.symm
            · exact Subtype.ext h2.symm
        · rintro (hc | hp)
          · obtain ⟨⟨z, hz⟩, _, he⟩ := Finset.mem_biUnion.mp hc
            obtain ⟨e', he', hmap⟩ := Finset.mem_image.mp he
            induction e' using Sym2.ind with
            | _ a b =>
              simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
                Prod.swap_prod_mk] at hmap
              have hab : T.Adj a.val b.val := SimpleGraph.mem_edgeFinset.mp he'
              rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl (by rw [← congrArg Subtype.val h1, ← congrArg Subtype.val h2]; exact hab)
              · exact Or.inl (by rw [← congrArg Subtype.val h1, ← congrArg Subtype.val h2]; exact hab.symm)
          · obtain ⟨i, hi_rng, hmap⟩ := Finset.mem_image.mp hp
            have hi : i + 1 < zs.length := by rw [Finset.mem_range] at hi_rng; omega
            simp only [hi, ↓reduceDIte, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hmap
            rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr ⟨i, hi, Or.inl ⟨(congrArg Subtype.val h1).symm, (congrArg Subtype.val h2).symm⟩⟩
            · exact Or.inr ⟨i, hi, Or.inr ⟨(congrArg Subtype.val h2).symm, (congrArg Subtype.val h1).symm⟩⟩
    have hdisj_cp : Disjoint E_all_comp E_path := by
      rw [Finset.disjoint_left]
      intro e hec hep
      obtain ⟨⟨z, hz⟩, _, he⟩ := Finset.mem_biUnion.mp hec
      obtain ⟨e', he', hmap⟩ := Finset.mem_image.mp he
      obtain ⟨i, hi_rng, hpmap⟩ := Finset.mem_image.mp hep
      have hi : i + 1 < zs.length := by rw [Finset.mem_range] at hi_rng; omega
      simp only [hi, ↓reduceDIte] at hpmap
      induction e' using Sym2.ind with
      | _ a b =>
        have hab : T.Adj a.val b.val := SimpleGraph.mem_edgeFinset.mp he'
        have hEq := hmap.trans hpmap.symm
        simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
        rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hv1 : a.val = zs[i]'(by omega) := congrArg Subtype.val h1
          have hv2 : b.val = zs[i + 1]'hi := congrArg Subtype.val h2
          exact hno_T_between_zs _ (List.getElem_mem (by omega)) _ (List.getElem_mem hi) (hv1 ▸ hv2 ▸ hab)
        · have hv1 : a.val = zs[i + 1]'hi := congrArg Subtype.val h1
          have hv2 : b.val = zs[i]'(by omega) := congrArg Subtype.val h2
          exact hno_T_between_zs _ (List.getElem_mem (by omega)) _ (List.getElem_mem hi) (hv2 ▸ hv1 ▸ hab.symm)
    have hcard_path : E_path.card = zs.length - 1 := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj heq
      have hi' : i + 1 < zs.length := by rw [Finset.mem_coe, Finset.mem_range] at hi; omega
      have hj' : j + 1 < zs.length := by rw [Finset.mem_coe, Finset.mem_range] at hj; omega
      simp only [hi', hj', ↓reduceDIte, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have hv1 := congrArg Subtype.val h1
        have hidx := List.nodup_iff_injective_getElem.mp hzs_nodup
          (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) hv1
        have := congrArg Fin.val hidx; dsimp only at this; omega
      · have hv1 := congrArg Subtype.val h1
        have hv2 := congrArg Subtype.val h2
        have hidx1 := List.nodup_iff_injective_getElem.mp hzs_nodup
          (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j + 1, hj'⟩) hv1
        have hidx2 := List.nodup_iff_injective_getElem.mp hzs_nodup
          (a₁ := ⟨i + 1, hi'⟩) (a₂ := ⟨j, by omega⟩) hv2
        have h1' := congrArg Fin.val hidx1; have h2' := congrArg Fin.val hidx2
        dsimp only at h1' h2'; omega
    have hpair_comp : (zs.toFinset.attach : Set {z // z ∈ zs.toFinset}).PairwiseDisjoint
        (fun x => E_comp x.1 x.2) := by
      intro x₁ _ x₂ _ hne
      rcases x₁ with ⟨z₁, hz₁⟩; rcases x₂ with ⟨z₂, hz₂⟩
      change Disjoint (E_comp z₁ hz₁) (E_comp z₂ hz₂)
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨e1, _, hm1⟩ := Finset.mem_image.mp he1
      obtain ⟨e2, _, hm2⟩ := Finset.mem_image.mp he2
      induction e1 using Sym2.ind with
      | _ a1 b1 =>
        induction e2 using Sym2.ind with
        | _ a2 b2 =>
          have hEq := hm1.trans hm2.symm
          simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
          have hne_val : z₁ ≠ z₂ := fun h => hne (Subtype.ext h)
          have hdisj := side_disjoint_of_adj_ne hT
            (hN_adj z₁ (hzs_sub_N z₁ (List.mem_toFinset.mp hz₁))).1
            (hN_adj z₂ (hzs_sub_N z₂ (List.mem_toFinset.mp hz₂))).1 hne_val
          rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Finset.disjoint_left.mp hdisj a1.property ((congrArg Subtype.val h1) ▸ a2.property)
          · exact Finset.disjoint_left.mp hdisj a1.property ((congrArg Subtype.val h1) ▸ b2.property)
    have hcard_each : ∀ z (hz : z ∈ zs.toFinset),
        (E_comp z hz).card + 1 = (side T z u).card := by
      intro z hz
      let f : {w : V // w ∈ (side T z u : Set V)} → {w : V // w ∈ V'} :=
        fun w => ⟨w.val, Finset.mem_biUnion.mpr ⟨z, hz, w.property⟩⟩
      have hinj : Function.Injective (Sym2.map f) :=
        Sym2.map.injective (fun a b h => Subtype.ext (by simpa [f] using congrArg Subtype.val h))
      change ((T.induce (side T z u : Set V)).edgeFinset.image (Sym2.map f)).card + 1 = _
      rw [Finset.card_image_of_injective _ hinj]
      have hts := induce_side_isTree hT (hN_adj z (hzs_sub_N z (List.mem_toFinset.mp hz))).1.symm
      simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using hts.card_edgeFinset
    have hV'_card : V'.card = ∑ z ∈ zs.toFinset, (side T z u).card := by
      apply Finset.card_biUnion
      intro z₁ hz₁ z₂ hz₂ hne
      exact side_disjoint_of_adj_ne hT
        (hN_adj z₁ (hzs_sub_N z₁ (List.mem_toFinset.mp hz₁))).1
        (hN_adj z₂ (hzs_sub_N z₂ (List.mem_toFinset.mp hz₂))).1 hne
    have hsum_comp : E_all_comp.card + zs.length = V'.card := by
      have hbi : E_all_comp.card = ∑ x ∈ zs.toFinset.attach, (E_comp x.1 x.2).card :=
        Finset.card_biUnion hpair_comp
      rw [hbi, hV'_card]
      have hlen_eq : zs.length = ∑ _x ∈ zs.toFinset.attach, (1 : ℕ) := by
        rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_attach, List.toFinset_card_of_nodup hzs_nodup]
      rw [hlen_eq, ← Finset.sum_add_distrib]
      conv_rhs => rw [← Finset.sum_attach zs.toFinset]
      exact Finset.sum_congr rfl (fun ⟨z, hz⟩ _ => hcard_each z hz)
    rw [hE_eq, Finset.card_union_of_disjoint hdisj_cp, hcard_path, Fintype.card_coe]
    omega
  have hT'_tree : T'.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hT'_conn, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hce : Fintype.card T'.edgeSet = T'.edgeFinset.card := by
      rw [← Set.toFinset_card]; rfl
    rw [hce]
    exact hT'_edges
  have hT'_no2 : ∀ x : {w : V // w ∈ V'}, T'.degree x ≠ 2 := by
    intro x
    obtain ⟨z, hz, hxz⟩ := Finset.mem_biUnion.mp x.property
    have hz_mem : z ∈ zs := List.mem_toFinset.mp hz
    have huz := (hN_adj z (hzs_sub_N z hz_mem)).1
    by_cases hxeqz : x.val = z
    · obtain ⟨i, hi, hzi⟩ := List.getElem_of_mem hz_mem
      have hxi : x.val = zs[i]'hi := hxeqz.trans hzi.symm
      let A : Finset {w : V // w ∈ V'} := (T'.neighborFinset x).filter (fun y => T.Adj x.val y.val)
      let B : Finset {w : V // w ∈ V'} := (T'.neighborFinset x).filter (fun y => ¬ T.Adj x.val y.val)
      have hdeg_split : T'.degree x = A.card + B.card := by
        rw [← T'.card_neighborFinset_eq_degree, ← Finset.card_filter_add_card_filter_not (p := fun y => T.Adj x.val y.val)]
      have hA_card : A.card = T.degree x.val - 1 := by
        have hbij : A.card = ((T.neighborFinset x.val).erase u).card := by
          refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
          · intro y hy
            have hTxy : T.Adj x.val y.val := (Finset.mem_filter.mp hy).2
            rw [Finset.mem_erase]
            refine ⟨fun hyu => (Finset.mem_erase.mp (hV'_sub y.property)).1 hyu,
              (T.mem_neighborFinset x.val y.val).mpr hTxy⟩
          · intro y₁ _ y₂ _ h; exact Subtype.ext h
          · intro y hy
            have hyu : y ≠ u := (Finset.mem_erase.mp hy).1
            have hTxy : T.Adj x.val y := (T.mem_neighborFinset x.val y).mp (Finset.mem_erase.mp hy).2
            have hyz : y ∈ side T z u := by
              by_contra hny
              have hyu' : y ∈ side T u z := (mem_side_or_mem_side hT huz.symm y).resolve_left hny
              exact hyu (crossing_edge_eq hT huz.symm hTxy hxz hyu').2
            have hyV' : y ∈ V' := Finset.mem_biUnion.mpr ⟨z, hz, hyz⟩
            exact ⟨⟨y, hyV'⟩, Finset.mem_filter.mpr ⟨(T'.mem_neighborFinset x ⟨y, hyV'⟩).mpr (Or.inl hTxy), hTxy⟩, rfl⟩
        have hu_nb : u ∈ T.neighborFinset x.val := (T.mem_neighborFinset x.val u).mpr (hxeqz ▸ huz.symm)
        rw [hbij, Finset.card_erase_of_mem hu_nb, T.card_neighborFinset_eq_degree]
      have hB_mem : ∀ y : {w : V // w ∈ V'}, y ∈ B ↔ pathEdge x.val y.val := by
        intro y
        simp only [B, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨(h1 | h2), hnot⟩
          · exact (hnot h1).elim
          · exact h2
        · intro hp
          refine ⟨Or.inr hp, ?_⟩
          rcases hp with ⟨j, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · rw [h1, h2]; exact hno_T_between_zs _ (List.getElem_mem (by omega)) _ (List.getElem_mem hj)
          · rw [h1, h2]; exact hno_T_between_zs _ (List.getElem_mem hj) _ (List.getElem_mem (by omega))
      have hB_val : ∀ y : {w : V // w ∈ V'}, y ∈ B ↔
          (∃ hi0 : 0 < i, y.val = zs[i - 1]'(by omega)) ∨
          (∃ hi1 : i + 1 < zs.length, y.val = zs[i + 1]'hi1) := by
        intro y
        rw [hB_mem]
        constructor
        · rintro ⟨j, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · have hidx := List.nodup_iff_injective_getElem.mp hzs_nodup
              (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, by omega⟩) (hxi.symm.trans h1)
            have hij : i = j := by simpa using congrArg Fin.val hidx
            subst hij
            exact Or.inr ⟨hj, h2⟩
          · have hidx := List.nodup_iff_injective_getElem.mp hzs_nodup
              (a₁ := ⟨i, hi⟩) (a₂ := ⟨j + 1, hj⟩) (hxi.symm.trans h1)
            have hij : i = j + 1 := by simpa using congrArg Fin.val hidx
            refine Or.inl ⟨by omega, ?_⟩
            convert h2 using 2; omega
        · rintro (⟨hi0, hy⟩ | ⟨hi1, hy⟩)
          · refine ⟨i - 1, by omega, Or.inr ⟨?_, ?_⟩⟩
            · convert hxi using 2; omega
            · exact hy
          · exact ⟨i, hi1, Or.inl ⟨hxi, hy⟩⟩
      by_cases hi0 : i = 0
      · have hi1 : i + 1 < zs.length := by omega
        have hBeq : B = {⟨zs[i + 1]'hi1, hzs_mem_V' _ (List.getElem_mem hi1)⟩} := by
          ext y
          rw [hB_val, Finset.mem_singleton, Subtype.ext_iff]
          constructor
          · rintro (⟨h, _⟩ | ⟨_, hy⟩)
            · omega
            · exact hy
          · intro hy; exact Or.inr ⟨hi1, hy⟩
        rw [hdeg_split, hA_card, hBeq, Finset.card_singleton]
        have hpos := degree_pos_of_connected hT.connected (by
          have := card_side_add_card_side hT hvu; omega) x.val
        have hne2 := hno2 x.val
        omega
      · by_cases hi1 : i + 1 < zs.length
        · have hBeq : B = {⟨zs[i - 1]'(by omega), hzs_mem_V' _ (List.getElem_mem (by omega))⟩,
                           ⟨zs[i + 1]'hi1, hzs_mem_V' _ (List.getElem_mem hi1)⟩} := by
            ext y
            rw [hB_val, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Subtype.ext_iff]
            constructor
            · rintro (⟨_, hy⟩ | ⟨_, hy⟩)
              · exact Or.inl hy
              · exact Or.inr hy
            · rintro (hy | hy)
              · exact Or.inl ⟨by omega, hy⟩
              · exact Or.inr ⟨hi1, hy⟩
          have hne_end : (⟨zs[i - 1]'(by omega), hzs_mem_V' _ (List.getElem_mem (by omega))⟩ : {w // w ∈ V'}) ≠
              ⟨zs[i + 1]'hi1, hzs_mem_V' _ (List.getElem_mem hi1)⟩ := by
            intro heq
            have hidx := List.nodup_iff_injective_getElem.mp hzs_nodup
              (a₁ := ⟨i - 1, by omega⟩) (a₂ := ⟨i + 1, hi1⟩) (congrArg Subtype.val heq)
            have := congrArg Fin.val hidx; dsimp only at this; omega
          rw [hdeg_split, hA_card, hBeq, Finset.card_pair hne_end]
          have hmidM := hzs_mid_M i hi (by omega) hi1
          have hne1 : T.degree x.val ≠ 1 := by rw [hxi]; exact (Finset.mem_filter.mp hmidM).2
          have hpos := degree_pos_of_connected hT.connected (by
            have := card_side_add_card_side hT hvu; omega) x.val
          have hne2 := hno2 x.val
          omega
        · have hBeq : B = {⟨zs[i - 1]'(by omega), hzs_mem_V' _ (List.getElem_mem (by omega))⟩} := by
            ext y
            rw [hB_val, Finset.mem_singleton, Subtype.ext_iff]
            constructor
            · rintro (⟨_, hy⟩ | ⟨h, _⟩)
              · exact hy
              · exact (hi1 h).elim
            · intro hy; exact Or.inl ⟨by omega, hy⟩
          rw [hdeg_split, hA_card, hBeq, Finset.card_singleton]
          have hpos := degree_pos_of_connected hT.connected (by
            have := card_side_add_card_side hT hvu; omega) x.val
          have hne2 := hno2 x.val
          omega
    · have hx_not_zs : x.val ∉ zs := by
        intro hmem
        have hdisj := side_disjoint_of_adj_ne hT huz (hN_adj x.val (hzs_sub_N x.val hmem)).1 (Ne.symm hxeqz)
        exact Finset.disjoint_left.mp hdisj hxz (self_mem_side (hN_adj x.val (hzs_sub_N x.val hmem)).1.symm)
      have hcard_eq : (T'.neighborFinset x).card = (T.neighborFinset x.val).card := by
        refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
        · intro y hy
          rcases (T'.mem_neighborFinset x y).mp hy with hTxy | ⟨j, hj, ⟨h1, _⟩ | ⟨h1, _⟩⟩
          · exact (T.mem_neighborFinset x.val y.val).mpr hTxy
          · exact (hx_not_zs (h1 ▸ List.getElem_mem (by omega))).elim
          · exact (hx_not_zs (h1 ▸ List.getElem_mem hj)).elim
        · intro y₁ _ y₂ _ h; exact Subtype.ext h
        · intro y hy
          have hTxy : T.Adj x.val y := (T.mem_neighborFinset x.val y).mp hy
          have hyz : y ∈ side T z u := by
            by_contra hny
            have hyu : y ∈ side T u z := (mem_side_or_mem_side hT huz.symm y).resolve_left hny
            exact hxeqz (crossing_edge_eq hT huz.symm hTxy hxz hyu).1
          have hyV' : y ∈ V' := Finset.mem_biUnion.mpr ⟨z, hz, hyz⟩
          exact ⟨⟨y, hyV'⟩, (T'.mem_neighborFinset x ⟨y, hyV'⟩).mpr (Or.inl hTxy), rfl⟩
      rw [← T'.card_neighborFinset_eq_degree, hcard_eq, T.card_neighborFinset_eq_degree]
      exact hno2 x.val
  have hdel_adj : ∀ x ∈ side T u v, x ≠ u → x ∉ V' → T.Adj u x := by
    intro x hxS hxu hxV'
    obtain ⟨w, huw, hwv, hxw⟩ := exists_branch_of_mem_side hT hvu.symm hxS hxu
    have hwN : w ∈ N := Finset.mem_erase.mpr ⟨hwv, (T.mem_neighborFinset u w).mpr huw⟩
    have hw_not_zs : w ∉ zs := fun hwz =>
      hxV' (Finset.mem_biUnion.mpr ⟨w, List.mem_toFinset.mpr hwz, hxw⟩)
    have hwL : w ∈ L := by
      have hwLM : w ∈ L ∪ M := hLM_union.symm ▸ hwN
      exact (Finset.mem_union.mp hwLM).resolve_right (fun hm => hw_not_zs (hM_sub_zs w hm))
    have hdeg1 : T.degree w = 1 := (Finset.mem_filter.mp hwL).2
    have hx_eq_w : x = w := by
      by_contra hxw_ne
      obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist w x
      cases q with
      | nil => exact hxw_ne rfl
      | @cons _ a _ hwa q' =>
        have hau : a = u := by
          have ha_nb : a ∈ T.neighborFinset w := (T.mem_neighborFinset w a).mpr hwa
          have hu_nb : u ∈ T.neighborFinset w := (T.mem_neighborFinset w u).mpr huw.symm
          have hcard1 : (T.neighborFinset w).card = 1 := by rwa [T.card_neighborFinset_eq_degree]
          obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard1
          exact (Finset.mem_singleton.mp (hb ▸ ha_nb)).trans (Finset.mem_singleton.mp (hb ▸ hu_nb)).symm
        subst hau
        have hdx : T.dist w x = 1 + q'.length := by rw [← hq, Walk.length_cons]; omega
        have hle := T.dist_le q'
        have hmem := (mem_side_iff_dist_eq hT huw.symm x).mp hxw
        rw [SimpleGraph.dist_comm (u := w) (v := x)] at hdx
        rw [SimpleGraph.dist_comm (u := a) (v := x)] at hle
        omega
    exact hx_eq_w ▸ huw
  have hdist : ∀ (x y : {w : V // w ∈ V'}),
      T.dist x.val y.val ≤ T'.dist x y ∨
      ∃ z : V, T.Adj u z ∧ z ≠ v ∧ 1 + T.dist z y.val ≤ T'.dist x y := by
    intro x y
    obtain ⟨p, hp⟩ := hT'_conn.exists_walk_length_eq_dist x y
    rw [← hp]
    clear hp
    induction p with
    | nil => exact Or.inl (by simp)
    | @cons a b y hab q ih =>
      rcases hab with hTab | ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · rcases ih with hle | ⟨z, huz, hzv, hle⟩
        · left
          have htri : T.dist a.val y.val ≤ 1 + T.dist b.val y.val := by
            calc T.dist a.val y.val ≤ T.dist a.val b.val + T.dist b.val y.val := hT.connected.dist_triangle
              _ = 1 + T.dist b.val y.val := by rw [dist_eq_one_iff_adj.mpr hTab]
          simp only [Walk.length_cons]
          omega
        · right
          exact ⟨z, huz, hzv, by simp only [Walk.length_cons]; omega⟩
      · rcases ih with hle | ⟨z, huz, hzv, hle⟩
        · right
          have hb_mem : b.val ∈ zs := h2 ▸ List.getElem_mem hi
          have hbN := hzs_sub_N b.val hb_mem
          obtain ⟨hub, hbv⟩ := hN_adj b.val hbN
          exact ⟨b.val, hub, hbv, by simp only [Walk.length_cons]; omega⟩
        · right
          exact ⟨z, huz, hzv, by simp only [Walk.length_cons]; omega⟩
      · rcases ih with hle | ⟨z, huz, hzv, hle⟩
        · right
          have hb_mem : b.val ∈ zs := h2 ▸ List.getElem_mem (by omega)
          have hbN := hzs_sub_N b.val hb_mem
          obtain ⟨hub, hbv⟩ := hN_adj b.val hbN
          exact ⟨b.val, hub, hbv, by simp only [Walk.length_cons]; omega⟩
        · right
          exact ⟨z, huz, hzv, by simp only [Walk.length_cons]; omega⟩
  exact ⟨V', T', hT'_tree, fun x => by convert hT'_no2 x, hV'_sub, hdel_adj, hdist⟩

end Smoothing

section MainInduction

private lemma burn_no_deg2 :
    ∀ (k : ℕ), 1 ≤ k →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
      T.IsTree → (∀ v : V, T.degree v ≠ 2) → Fintype.card V ≤ k * k + k - 1 →
      ∃ x : Fin k → V, IsBurningSequence T x := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ V _ _ T _ hT hno2 hcard
    by_cases hsmall : Fintype.card V ≤ 2 * (k + 1) - 1
    · obtain ⟨v0⟩ := hT.connected.nonempty
      refine ⟨fun _ => v0, fun w => ?_⟩
      refine ⟨⟨0, by omega⟩, hT.connected v0 w, ?_⟩
      have hd := dist_le_of_no_deg2_small hT hno2 (by omega : 1 ≤ k + 1) hsmall v0 w
      simp only [add_zero]
      omega
    · have hk1 : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        subst this
        omega
      have hp1 : 1 ≤ 2 * (k + 1) - 2 := by omega
      have hpn : (2 * (k + 1) - 2) + 1 < Fintype.card V := by omega
      obtain ⟨v, u, hvu, hv_big, hbr_small⟩ := exists_split_vertex hT hp1 hpn
      have hS_le : (side T u v).card ≤ (k + 1) * (k + 1) - (k + 1) := by
        have hadd := card_side_add_card_side hT hvu
        omega
      have hv_covers_left : ∀ w ∈ side T v u, T.dist v w ≤ k := by
        intro w hw
        by_cases hwv : w = v
        · subst hwv; simp
        · obtain ⟨z, hvz, hzu, hwz⟩ := exists_branch_of_mem_side hT hvu hw hwv
          let S_z : Finset V := insert v (side T z v)
          let Tz := T.induce (S_z : Set V)
          have hTz_tree := induce_side_insert_isTree hT hvz.symm
          have hTz_no2 := side_insert_no_deg2 hT hno2 hvz.symm
          have hTz_card : Fintype.card {a : V // a ∈ (S_z : Set V)} ≤ 2 * (k + 1) - 1 := by
            simp only [Finset.mem_coe, Fintype.card_coe]
            have hle := hbr_small z hvz hzu
            have hni : v ∉ side T z v := other_not_mem_side hvz.symm
            rw [Finset.card_insert_of_notMem hni]
            omega
          have hd_sub := dist_le_of_no_deg2_small hTz_tree hTz_no2 (by omega : 1 ≤ k + 1) hTz_card
            ⟨v, Finset.mem_insert_self v _⟩ ⟨w, Finset.mem_insert_of_mem hwz⟩
          have hd_le : T.dist v w ≤ Tz.dist ⟨v, Finset.mem_insert_self v _⟩ ⟨w, Finset.mem_insert_of_mem hwz⟩ :=
            shorten hTz_tree.connected hT.connected Subtype.val
              (fun {a b} hab => (dist_eq_one_iff_adj.mpr (show T.Adj a.val b.val from hab)).le)
              ⟨v, Finset.mem_insert_self v _⟩ ⟨w, Finset.mem_insert_of_mem hwz⟩
          exact hd_le.trans hd_sub
      by_cases hS1 : (side T u v).card ≤ 1
      · refine ⟨fun _ => v, fun w => ⟨⟨0, by omega⟩, hT.connected v w, ?_⟩⟩
        simp only [add_zero]
        by_cases hw : w ∈ side T v u
        · have := hv_covers_left w hw; omega
        · have hwu : w ∈ side T u v := (mem_side_or_mem_side hT hvu w).resolve_left hw
          have hweq : w = u := by
            have hu_mem : u ∈ side T u v := self_mem_side hvu.symm
            by_contra hne
            have hsub : ({w, u} : Finset V) ⊆ side T u v := by
              intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with rfl | rfl <;> assumption
            have := Finset.card_le_card hsub
            rw [Finset.card_pair hne] at this
            omega
          subst hweq
          rw [dist_eq_one_iff_adj.mpr hvu]
          omega
      · obtain ⟨V', T', hT'_tree, hT'_no2, hV'_sub, hdel_adj, hdist⟩ :=
          smooth_side_exists hT hno2 hvu (by omega)
        have hV'_card : Fintype.card {a : V // a ∈ V'} ≤ k * k + k - 1 := by
          rw [Fintype.card_coe]
          have h1 := Finset.card_le_card hV'_sub
          rw [Finset.card_erase_of_mem (self_mem_side hvu.symm)] at h1
          have hmul : (k + 1) * (k + 1) - (k + 1) = k * k + k := by
            have : (k + 1) * (k + 1) = k * k + k + (k + 1) := by ring
            omega
          omega
        obtain ⟨s, hs⟩ := ih hk1 T' hT'_tree hT'_no2 hV'_card
        let x : Fin (k + 1) → V := fun i =>
          if h0 : i.val = 0 then v else (s ⟨i.val - 1, by omega⟩).val
        refine ⟨x, fun w => ?_⟩
        by_cases hw_left : w ∈ side T v u
        · refine ⟨⟨0, by omega⟩, hT.connected _ _, ?_⟩
          simp only [x, ↓reduceDIte, add_zero]
          have := hv_covers_left w hw_left
          omega
        · have hwS : w ∈ side T u v := (mem_side_or_mem_side hT hvu w).resolve_left hw_left
          by_cases hwu : w = u
          · subst hwu
            refine ⟨⟨0, by omega⟩, hT.connected _ _, ?_⟩
            simp only [x, ↓reduceDIte, add_zero, dist_eq_one_iff_adj.mpr hvu]
            omega
          · by_cases hwV' : w ∈ V'
            · obtain ⟨j, _, hj⟩ := hs ⟨w, hwV'⟩
              rcases hdist (s j) ⟨w, hwV'⟩ with hle | ⟨z, huz, _, hle⟩
              · refine ⟨⟨j.val + 1, by omega⟩, hT.connected _ _, ?_⟩
                have hx_eq : x ⟨j.val + 1, by omega⟩ = (s j).val := by simp [x]
                rw [hx_eq]
                dsimp only at hle
                change T.dist (s j).val w + (j.val + 1) < k + 1
                omega
              · refine ⟨⟨0, by omega⟩, hT.connected _ _, ?_⟩
                dsimp only at hle
                change T.dist (x ⟨0, by omega⟩) w + 0 < k + 1
                simp only [x, ↓reduceDIte, add_zero]
                have hdvz : T.dist v z ≤ 2 := by
                  calc T.dist v z ≤ T.dist v u + T.dist u z := hT.connected.dist_triangle
                    _ = 1 + 1 := by rw [dist_eq_one_iff_adj.mpr hvu, dist_eq_one_iff_adj.mpr huz]
                    _ = 2 := rfl
                have htri := hT.connected.dist_triangle (u := v) (v := z) (w := w)
                omega
            · have hk2 : 2 ≤ k := by
                have hV'pos : 1 ≤ V'.card := by
                  obtain ⟨a⟩ := hT'_tree.connected.nonempty
                  exact Finset.card_pos.mpr ⟨a.val, a.property⟩
                have hw_er : w ∈ (side T u v).erase u := Finset.mem_erase.mpr ⟨hwu, hwS⟩
                have hss : V' ⊂ (side T u v).erase u :=
                  Finset.ssubset_iff_subset_ne.mpr ⟨hV'_sub, fun heq => hwV' (heq ▸ hw_er)⟩
                have hlt := Finset.card_lt_card hss
                rw [Finset.card_erase_of_mem (self_mem_side hvu.symm)] at hlt
                by_contra hk1'
                have hk_eq : k = 1 := by omega
                subst hk_eq
                omega
              have huw := hdel_adj w hwS hwu hwV'
              refine ⟨⟨0, by omega⟩, hT.connected _ _, ?_⟩
              simp only [x, ↓reduceDIte, add_zero]
              have htri : T.dist v w ≤ 2 := by
                calc T.dist v w ≤ T.dist v u + T.dist u w := hT.connected.dist_triangle
                  _ = 1 + 1 := by rw [dist_eq_one_iff_adj.mpr hvu, dist_eq_one_iff_adj.mpr huw]
                  _ = 2 := rfl
              omega

end MainInduction

section AttachLeaves

lemma burn_of_deg2_lt {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree) {k : ℕ} (hk : 1 ≤ k)
    (hcard : Fintype.card V + (Finset.univ.filter (fun v : V => G.degree v = 2)).card ≤ k * k + k - 1) :
    ∃ x : Fin k → V, IsBurningSequence G x := by
  let D2 : Finset V := Finset.univ.filter (fun v : V => G.degree v = 2)
  let V₁ := V ⊕ {v : V // v ∈ D2}
  let T₁ : SimpleGraph V₁ := {
    Adj := fun a b =>
      match a, b with
      | Sum.inl u, Sum.inl v => G.Adj u v
      | Sum.inl u, Sum.inr v => u = v.val
      | Sum.inr u, Sum.inl v => u.val = v
      | Sum.inr _, Sum.inr _ => False
    symm := ⟨fun a b h => by
      rcases a with u | u <;> rcases b with v | v
      · exact h.symm
      · exact h.symm
      · exact h.symm
      · exact h.elim⟩
    loopless := ⟨fun a h => by
      rcases a with u | u
      · exact G.ne_of_adj h rfl
      · exact h⟩
  }
  let proj : V₁ → V := fun a => match a with | Sum.inl u => u | Sum.inr u => u.val
  have : Nonempty V₁ := ⟨Sum.inl (Classical.choice hG.connected.nonempty)⟩
  have hT₁_conn : T₁.Connected := by
    let emb : G →g T₁ := { toFun := Sum.inl, map_rel' := fun h => h }
    have hinl : ∀ u v : V, T₁.Reachable (Sum.inl u) (Sum.inl v) := fun u v =>
      (hG.connected u v).map emb
    have hstep : ∀ u : {v : V // v ∈ D2}, T₁.Reachable (Sum.inr u) (Sum.inl u.val) := fun u =>
      SimpleGraph.Adj.reachable (G := T₁) rfl
    refine ⟨fun a b => ?_⟩
    rcases a with u | u <;> rcases b with v | v
    · exact hinl u v
    · exact (hinl u v.val).trans (hstep v).symm
    · exact (hstep u).trans (hinl u.val v)
    · exact (hstep u).trans ((hinl u.val v.val).trans (hstep v).symm)
  have hT₁_edges : T₁.edgeFinset.card + 1 = Fintype.card V₁ := by
    let E_old : Finset (Sym2 V₁) := G.edgeFinset.image (Sym2.map Sum.inl)
    let E_new : Finset (Sym2 V₁) := Finset.univ.image (fun v : {v : V // v ∈ D2} => s(Sum.inl v.val, Sum.inr v))
    have hEq : T₁.edgeFinset = E_old ∪ E_new := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union]
        rcases a with u | u <;> rcases b with v | v
        · constructor
          · intro h; left; exact Finset.mem_image.mpr ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr h, rfl⟩
          · rintro (ho | hn)
            · obtain ⟨e', he', hm⟩ := Finset.mem_image.mp ho
              induction e' using Sym2.ind with
              | _ a' b' =>
                simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
                  Prod.swap_prod_mk] at hm
                have hab : G.Adj a' b' := SimpleGraph.mem_edgeFinset.mp he'
                rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact h1 ▸ h2 ▸ hab
                · exact h1 ▸ h2 ▸ hab.symm
            · obtain ⟨w, _, hm⟩ := Finset.mem_image.mp hn
              simp [Sym2.eq, Sym2.rel_iff'] at hm
        · constructor
          · intro h
            change u = v.val at h
            right; exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, by simp [h]⟩
          · rintro (ho | hn)
            · obtain ⟨e', _, hm⟩ := Finset.mem_image.mp ho
              induction e' using Sym2.ind with
              | _ a' b' => simp [Sym2.eq, Sym2.rel_iff'] at hm
            · obtain ⟨w, _, hm⟩ := Finset.mem_image.mp hn
              rw [Sym2.eq_iff] at hm
              rcases hm with ⟨h1, h2⟩ | ⟨h1, _⟩
              · cases h1; cases h2; rfl
              · cases h1
        · constructor
          · intro h
            change u.val = v at h
            right; exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, by rw [Sym2.eq_swap]; simp [h]⟩
          · rintro (ho | hn)
            · obtain ⟨e', _, hm⟩ := Finset.mem_image.mp ho
              induction e' using Sym2.ind with
              | _ a' b' => simp [Sym2.eq, Sym2.rel_iff'] at hm
            · obtain ⟨w, _, hm⟩ := Finset.mem_image.mp hn
              rw [Sym2.eq_iff] at hm
              rcases hm with ⟨h1, _⟩ | ⟨h1, h2⟩
              · cases h1
              · cases h1; cases h2; rfl
        · constructor
          · intro h; exact h.elim
          · rintro (ho | hn)
            · obtain ⟨e', _, hm⟩ := Finset.mem_image.mp ho
              induction e' using Sym2.ind with
              | _ a' b' => simp [Sym2.eq, Sym2.rel_iff'] at hm
            · obtain ⟨w, _, hm⟩ := Finset.mem_image.mp hn
              simp [Sym2.eq, Sym2.rel_iff'] at hm
    have hdisj : Disjoint E_old E_new := by
      rw [Finset.disjoint_left]
      intro e ho hn
      obtain ⟨e', _, hm1⟩ := Finset.mem_image.mp ho
      obtain ⟨w, _, hm2⟩ := Finset.mem_image.mp hn
      induction e' using Sym2.ind with
      | _ a' b' =>
        have := hm1.trans hm2.symm
        simp [Sym2.eq, Sym2.rel_iff'] at this
    have hcold : E_old.card = G.edgeFinset.card :=
      Finset.card_image_of_injective _ (Sym2.map.injective Sum.inl_injective)
    have hcnew : E_new.card = D2.card := by
      rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_coe]
      intro a b h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Sum.inr.inj h2
      · cases h1
    have hGe : G.edgeFinset.card + 1 = Fintype.card V := by
      simpa [Nat.card_eq_fintype_card] using hG.card_edgeFinset
    rw [hEq, Finset.card_union_of_disjoint hdisj, hcold, hcnew]
    simp only [V₁, Fintype.card_sum, Fintype.card_coe]
    omega
  have hT₁_tree : T₁.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hT₁_conn, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hce : Fintype.card T₁.edgeSet = T₁.edgeFinset.card := by
      rw [← Set.toFinset_card]; rfl
    rw [hce]
    exact hT₁_edges
  have hT₁_no2 : ∀ a : V₁, T₁.degree a ≠ 2 := by
    rintro (u | u)
    · let A : Finset V₁ := (T₁.neighborFinset (Sum.inl u)).filter (fun b => b.isLeft)
      let B : Finset V₁ := (T₁.neighborFinset (Sum.inl u)).filter (fun b => ¬ b.isLeft)
      have hsplit : T₁.degree (Sum.inl u) = A.card + B.card := by
        rw [← T₁.card_neighborFinset_eq_degree, ← Finset.card_filter_add_card_filter_not (p := fun b : V₁ => b.isLeft)]
      have hA : A.card = G.degree u := by
        rw [← G.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun b _ => proj b) ?_ ?_ ?_
        · rintro (v | v) hv
          · exact (G.mem_neighborFinset u v).mpr ((T₁.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hv).1)
          · simp [A] at hv
        · rintro (v₁ | v₁) hv₁ (v₂ | v₂) hv₂ h
          · exact congrArg Sum.inl h
          · simp [A] at hv₂
          · simp [A] at hv₁
          · simp [A] at hv₁
        · intro v hv
          exact ⟨Sum.inl v, Finset.mem_filter.mpr ⟨(T₁.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset u v).mp hv), rfl⟩, rfl⟩
      by_cases hu2 : u ∈ D2
      · have hB : B = {Sum.inr ⟨u, hu2⟩} := by
          ext (v | v)
          · simp [B]
          · simp only [B, Finset.mem_filter, SimpleGraph.mem_neighborFinset, Sum.isLeft_inr,
              Bool.false_eq_true, not_false_eq_true, and_true, Finset.mem_singleton, T₁]
            exact ⟨fun h => congrArg Sum.inr (Subtype.ext h.symm), fun h => (congrArg Subtype.val (Sum.inr.inj h)).symm⟩
        have hdeg2 : G.degree u = 2 := (Finset.mem_filter.mp hu2).2
        rw [hsplit, hA, hB, Finset.card_singleton, hdeg2]
        omega
      · have hB : B = ∅ := by
          ext (v | v)
          · simp [B]
          · simp only [B, Finset.mem_filter, SimpleGraph.mem_neighborFinset, Sum.isLeft_inr,
              Bool.false_eq_true, not_false_eq_true, and_true, Finset.notMem_empty, iff_false]
            intro h
            exact hu2 (h ▸ v.property)
        have hne2 : G.degree u ≠ 2 := fun h => hu2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
        rw [hsplit, hA, hB, Finset.card_empty, add_zero]
        exact hne2
    · have hnb : T₁.neighborFinset (Sum.inr u) = {Sum.inl u.val} := by
        ext (v | v)
        · simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, T₁]
          exact ⟨fun h => congrArg Sum.inl h.symm, fun h => (Sum.inl.inj h).symm⟩
        · simp [SimpleGraph.mem_neighborFinset, T₁]
      rw [← T₁.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
      omega
  have hV₁_card : Fintype.card V₁ ≤ k * k + k - 1 := by
    simpa [V₁, Fintype.card_sum, Fintype.card_coe] using hcard
  obtain ⟨x₁, hx₁⟩ := burn_no_deg2 k hk T₁ hT₁_tree hT₁_no2 hV₁_card
  refine ⟨fun i => proj (x₁ i), fun v => ?_⟩
  obtain ⟨i, _, hi⟩ := hx₁ (Sum.inl v)
  have hshort : G.dist (proj (x₁ i)) (proj (Sum.inl v)) ≤ T₁.dist (x₁ i) (Sum.inl v) :=
    shorten hT₁_tree.connected hG.connected proj (fun {a b} hab => by
      rcases a with a | a <;> rcases b with b | b
      · exact (dist_eq_one_iff_adj.mpr (show G.Adj a b from hab)).le
      · change G.dist a b.val ≤ 1; rw [show a = b.val from hab, SimpleGraph.dist_self]; omega
      · change G.dist a.val b ≤ 1; rw [show a.val = b from hab, SimpleGraph.dist_self]; omega
      · exact hab.elim) (x₁ i) (Sum.inl v)
  exact ⟨i, hG.connected _ _, lt_of_le_of_lt (Nat.add_le_add_right hshort _) hi⟩

end AttachLeaves

end OMA.P_oeis_a395528_R1_H2_R2_H1

theorem OMA.solution : OMA.R_oeis_a395528_R1_H2_R2.H1 := by
  classical
  intro k hk G hdeg2
  apply OMA.P_oeis_a395528_R1_H2_R2_H1.burn_of_deg2_lt G.1 G.2 hk
  have hcard_eq : (Finset.univ.filter (fun v : Fin (k * k) => G.1.degree v = 2)).card =
      Nat.card {v : Fin (k * k) // Nat.card (G.1.neighborSet v) = 2} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
  rw [Fintype.card_fin, hcard_eq]
  omega


