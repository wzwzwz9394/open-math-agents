import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H2_R1

/-!
# Proof of `Erdos556.erdos_556.R1.H3.R1.H1.R1.H4.R1.H2.R1.H2`

Self-contained kernel-verified proof of Bipartite Voss-Zuluaga / Jackson Theorem 1:
every 2-connected bipartite graph on `(a, b)` with `5 <= m <= a, b` and `delta(G) >= (m + 3) / 2`
contains a cycle `C_{2k}` for some `k >= m`.
-/

section
open SimpleGraph Finset
open scoped Classical

namespace Erdos556EvenH4H2VZ


theorem fin_val_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 := by
  have hi := i.isLt
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i.val + 1 = n := by omega
    rw [this, Nat.mod_self]

theorem fin_mk_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) {a : ℕ} (ha : a + 1 < n) :
    (⟨a, by omega⟩ : Fin n) + 1 = ⟨a + 1, ha⟩ := by
  apply Fin.ext
  rw [fin_val_add_one hn]
  simp [ha]

/-- A simple path of length `L` between `u` and `v` in `G`. -/
def HasPath {V : Type*} (G : SimpleGraph V) (u v : V) (L : ℕ) : Prop :=
  ∃ p : G.Walk u v, p.IsPath ∧ p.length = L

/-- An injective map `f : Fin L -> V` with cyclic adjacency gives `cycleGraph L ⊑ G` for `L >= 3`. -/
theorem cycleGraph_of_fin_adj {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (f : Fin L → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin L, G.Adj (f i) (f (i + 1))) :
    cycleGraph L ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro a b hab
  have hcases : (a - b).val = 1 ∨ (b - a).val = 1 := SimpleGraph.cycleGraph_adj'.mp hab
  have hstep : ∀ x y : Fin L, (y - x).val = 1 → G.Adj (f x) (f y) := by
    intro x y hxy
    have hy : y = x + 1 := by
      have h1 : y - x = 1 := by
        apply Fin.ext
        rw [hxy]
        simp [Nat.mod_eq_of_lt (by omega : 1 < L)]
      exact eq_add_of_sub_eq' h1
    rw [hy]
    exact hadj x
  rcases hcases with h | h
  · exact (hstep b a h).symm
  · exact hstep a b h

/-- Conversely, `cycleGraph L ⊑ G` for `L >= 3` yields an injective cyclic map `Fin L -> V`. -/
theorem exists_fin_adj_of_cycleGraph {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) (hc : cycleGraph L ⊑ G) :
    ∃ f : Fin L → V, Function.Injective f ∧ ∀ i : Fin L, G.Adj (f i) (f (i + 1)) := by
  obtain ⟨c⟩ := hc
  refine ⟨c.toHom, c.injective, ?_⟩
  intro i
  apply c.toHom.map_rel
  rw [SimpleGraph.cycleGraph_adj']
  right
  have hsub : i + 1 - i = (1 : Fin L) := add_sub_cancel_left i 1
  rw [hsub]
  simp [Nat.mod_eq_of_lt (by omega : 1 < L)]

/-- A walk built from a function `f : Fin (L + 1) -> V` with consecutive adjacency. -/
def walkOfFin {V : Type*} {G : SimpleGraph V} :
    ∀ {L : ℕ} (f : Fin (L + 1) → V),
      (∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ)) →
      G.Walk (f 0) (f (Fin.last L))
  | 0, _, _ => Walk.nil
  | _ + 1, f, hadj =>
      Walk.cons (hadj 0)
        (walkOfFin (fun j => f j.succ) (fun i => hadj i.succ))

theorem walkOfFin_length {V : Type*} {G : SimpleGraph V} :
    ∀ {L : ℕ} (f : Fin (L + 1) → V) (hadj : ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ)),
      (walkOfFin f hadj).length = L
  | 0, _, _ => rfl
  | L + 1, f, hadj => by
      change (Walk.cons (hadj 0) (walkOfFin (fun j => f j.succ) (fun i => hadj i.succ))).length = L + 1
      rw [Walk.length_cons, walkOfFin_length]

theorem walkOfFin_support {V : Type*} {G : SimpleGraph V} :
    ∀ {L : ℕ} (f : Fin (L + 1) → V) (hadj : ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ)),
      (walkOfFin f hadj).support = List.ofFn f
  | 0, f, _ => by
      simp [walkOfFin, List.ofFn_succ]
  | _ + 1, f, hadj => by
      change (Walk.cons (hadj 0) (walkOfFin (fun j => f j.succ) (fun i => hadj i.succ))).support =
        List.ofFn f
      rw [Walk.support_cons, walkOfFin_support, Fin.castSucc_zero]; symm; exact List.ofFn_succ

theorem hasPath_of_fin_adj {V : Type*} {G : SimpleGraph V} {L : ℕ}
    (f : Fin (L + 1) → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ)) :
    HasPath G (f 0) (f (Fin.last L)) L := by
  refine ⟨walkOfFin f hadj, ?_, walkOfFin_length f hadj⟩
  rw [Walk.isPath_def, walkOfFin_support]
  exact List.nodup_ofFn.mpr hinj

/-- Extract a `Fin (L + 1) -> V` representation from `HasPath G u v L`. -/
theorem exists_fin_of_hasPath {V : Type*} {G : SimpleGraph V} {u v : V} {L : ℕ}
    (hp : HasPath G u v L) :
    ∃ f : Fin (L + 1) → V, Function.Injective f ∧ f 0 = u ∧ f (Fin.last L) = v ∧
      ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ) := by
  obtain ⟨p, hpath, hlen⟩ := hp
  let f : Fin (L + 1) → V := fun i => p.getVert i.val
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hi_lt := i.isLt
    have hj_lt := j.isLt
    have hsup_len : p.support.length = L + 1 := by rw [Walk.length_support, hlen]
    have hnd := hpath.support_nodup
    have hget : p.support[i.val]'(by omega) = p.support[j.val]'(by omega) := by
      rw [Walk.support_getElem_eq_getVert, Walk.support_getElem_eq_getVert]
      exact hij
    have h1 := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i.val, by omega⟩)
      (a₂ := ⟨j.val, by omega⟩) hget
    exact Fin.ext (Fin.mk.inj h1)
  · simp [f]
  · simp [f, Fin.last, ← hlen]
  · intro i
    have hi_lt := i.isLt
    exact p.adj_getVert_succ (by simp [Fin.castSucc]; omega)

/-- Helper: adding a single edge `u ~ v` to `G`. -/
def addEdge {V : Type*} (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}

theorem le_addEdge {V : Type*} (G : SimpleGraph V) (u v : V) : G ≤ addEdge G u v :=
  le_sup_left

theorem adj_addEdge {V : Type*} (G : SimpleGraph V) (u v x y : V) :
    (addEdge G u v).Adj x y ↔ G.Adj x y ∨ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧ x ≠ y := by
  simp only [addEdge, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]

theorem card_edgeFinset_addEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (hne : u ≠ v) (hnuv : ¬ G.Adj u v) :
    letI : DecidableRel (addEdge G u v).Adj := Classical.decRel _
    (addEdge G u v).edgeFinset.card = G.edgeFinset.card + 1 := by
  classical
  have hsub : (addEdge G u v).edgeFinset = insert s(u, v) G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_insert, adj_addEdge, Sym2.eq_iff]
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact Or.inr h
        · exact Or.inl h
      · rintro (h | h)
        · right
          refine ⟨h, ?_⟩
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne
          · exact hne.symm
        · exact Or.inl h
  rw [hsub, Finset.card_insert_of_notMem]
  simpa [mem_edgeFinset, mem_edgeSet] using hnuv


def IsTwoConnected {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ ∀ v : V, (G.induce {u : V | u ≠ v}).Connected


theorem exists_split_or_twoConn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) :
    (∃ A B : Finset V, A ∪ B = Finset.univ ∧ A ∩ B = ∅ ∧
      1 ≤ A.card ∧ A.card < Fintype.card V ∧ 1 ≤ B.card ∧ B.card < Fintype.card V ∧
      ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) ∨
    (∃ (A B : Finset V) (c : V), A ∪ B = Finset.univ ∧ A ∩ B = {c} ∧
      2 ≤ A.card ∧ A.card < Fintype.card V ∧ 2 ≤ B.card ∧ B.card < Fintype.card V ∧
      ∀ x ∈ A, ∀ y ∈ B, x ≠ c → y ≠ c → ¬ G.Adj x y) ∨
    (Fintype.card V = 2 ∧ ∀ u v : V, u ≠ v → G.Adj u v) ∨
    IsTwoConnected G := by
  classical
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_cases hconn : G.Connected
  · by_cases hn2 : Fintype.card V = 2
    · right; right; left
      refine ⟨hn2, ?_⟩
      intro u v huv
      obtain ⟨p⟩ := hconn.preconnected u v
      -- A shortest path in a 2-vertex graph between u ≠ v has length 1!
      let q := p.toPath
      have hnd := q.2.support_nodup
      have hlen : q.1.support.length ≤ 2 := by
        have := List.Nodup.length_le_card hnd
        omega
      have hpos : 0 < q.1.length := by
        by_contra h0
        have : q.1.length = 0 := by omega
        exact huv (Walk.eq_of_length_eq_zero this)
      have hlen1 : q.1.length = 1 := by
        have := q.1.length_support; omega
      exact Walk.adj_of_length_eq_one hlen1
    · by_cases h2conn : ∀ v : V, (G.induce {u : V | u ≠ v}).Connected
      · right; right; right; exact ⟨by omega, h2conn⟩
      · push Not at h2conn
        obtain ⟨c, hc⟩ := h2conn
        -- G - c is nonempty (since |V| >= 3) and not connected, so not preconnected!
        have hne_c : Nonempty {u : V // u ≠ c} := by
          have : 1 < (Finset.univ : Finset V).card := by simp; omega
          obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp this
          by_cases hac : a = c
          · exact ⟨⟨b, fun h => hab (hac.trans h.symm)⟩⟩
          · exact ⟨⟨a, hac⟩⟩
        have : Nonempty ↑{u : V | u ≠ c} := hne_c
        have hnotpre : ¬ (G.induce {u : V | u ≠ c}).Preconnected := fun hp => hc (SimpleGraph.Connected.mk hp)
        unfold SimpleGraph.Preconnected at hnotpre
        push Not at hnotpre
        obtain ⟨x0, y0, hxy0⟩ := hnotpre
        let Gc := G.induce {u : V | u ≠ c}
        let C : Finset V := Finset.univ.filter (fun u => ∃ hu : u ≠ c, Gc.Reachable x0 ⟨u, hu⟩)
        let A : Finset V := insert c C
        let B : Finset V := Finset.univ \ C
        have hcnotC : c ∉ C := by
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]; rintro ⟨h, _⟩; exact h rfl
        have hx0C : x0.val ∈ C :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, x0.2, Reachable.refl x0⟩
        have hy0notC : y0.val ∉ C := by
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
          rintro ⟨hy, hr⟩
          exact hxy0 hr
        have hAB_union : A ∪ B = Finset.univ := by
          ext u; simp only [A, B, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff,
            Finset.mem_univ, true_and]; tauto
        have hAB_inter : A ∩ B = {c} := by
          ext u; simp only [A, B, Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff,
            Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | huC, hunotC⟩
            · rfl
            · exact absurd huC hunotC
          · rintro rfl; exact ⟨Or.inl rfl, hcnotC⟩
        have hCpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨x0.val, hx0C⟩
        have hAcard : A.card = C.card + 1 := Finset.card_insert_of_notMem hcnotC
        have hBcard : B.card = Fintype.card V - C.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
        have hA_lt : A.card < Fintype.card V := by
          have : y0.val ∈ Finset.univ \ A := by
            rw [Finset.mem_sdiff, Finset.mem_insert]
            exact ⟨Finset.mem_univ _, fun h => h.elim y0.2 hy0notC⟩
          have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ A, fun h => by rw [h] at this; exact (Finset.mem_sdiff.mp this).2 (Finset.mem_univ _)⟩)
          simpa using hlt
        have hB_ge2 : 2 ≤ B.card := by
          have hsub : ({c, y0.val} : Finset V) ⊆ B := by
            intro z hz; rw [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcnotC⟩
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy0notC⟩
          have hc2 := Finset.card_le_card hsub
          rw [Finset.card_pair y0.2.symm] at hc2
          exact hc2
        right; left
        refine ⟨A, B, c, hAB_union, hAB_inter, by omega, hA_lt, hB_ge2, by omega, ?_⟩
        intro x hxA y hyB hxc hyc hadj
        have hxC : x ∈ C := (Finset.mem_insert.mp hxA).resolve_left hxc
        have hynotC : y ∉ C := (Finset.mem_sdiff.mp hyB).2
        obtain ⟨hx', hrx⟩ := (Finset.mem_filter.mp hxC).2
        have hxy_reach : Gc.Reachable ⟨x, hx'⟩ ⟨y, hyc⟩ := Adj.reachable hadj
        exact hynotC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyc, hrx.trans hxy_reach⟩)
  · -- Disconnected case!
    have : Nonempty V := hneV
    have hnotpre : ¬ G.Preconnected := fun hp => hconn (SimpleGraph.Connected.mk hp)
    unfold SimpleGraph.Preconnected at hnotpre
    push Not at hnotpre
    obtain ⟨x0, y0, hxy0⟩ := hnotpre
    let A : Finset V := Finset.univ.filter (fun u => G.Reachable x0 u)
    let B : Finset V := Finset.univ \ A
    have hx0A : x0 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl x0⟩
    have hy0B : y0 ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun h => hxy0 (Finset.mem_filter.mp h).2⟩
    left
    refine ⟨A, B, ?_, ?_, Finset.card_pos.mpr ⟨x0, hx0A⟩, ?_,
      Finset.card_pos.mpr ⟨y0, hy0B⟩, ?_, ?_⟩
    · ext u; simp only [B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    · ext u; simp only [B, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]; tauto
    · have hBpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨y0, hy0B⟩
      have hsum : B.card = Fintype.card V - A.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      omega
    · have hApos : 1 ≤ A.card := Finset.card_pos.mpr ⟨x0, hx0A⟩
      have hsum : B.card = Fintype.card V - A.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      omega
    · intro x hxA y hyB hadj
      have hrx := (Finset.mem_filter.mp hxA).2
      have hynotA := (Finset.mem_sdiff.mp hyB).2
      exact hynotA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrx.trans hadj.reachable⟩)


theorem cycleGraph_of_path_chord {V : Type*} {G : SimpleGraph V} {L : ℕ}
    (f : Fin (L + 1) → V) (hfinj : Function.Injective f)
    (hfadj : ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ))
    {a b : ℕ} (hab : a + 2 ≤ b) (hb : b ≤ L)
    (hchord : G.Adj (f ⟨a, by omega⟩) (f ⟨b, by omega⟩)) :
    cycleGraph (b - a + 1) ⊑ G := by
  have : NeZero (b - a + 1) := ⟨by omega⟩
  let q : Fin (b - a + 1) → V := fun t => f ⟨a + t.val, by omega⟩
  apply cycleGraph_of_fin_adj (by omega : 3 ≤ b - a + 1) q
  · intro x y hxy
    have h1 := Fin.mk.inj (hfinj hxy)
    exact Fin.ext (by omega)
  · intro t
    have ht := t.isLt
    have hmod := fin_val_add_one (by omega : 2 ≤ b - a + 1) t
    dsimp only [q]
    by_cases hlt : t.val + 1 < b - a + 1
    · have ht1 : (t + 1).val = t.val + 1 := by rw [hmod, if_pos hlt]
      have heq1 : (⟨a + t.val, by omega⟩ : Fin (L + 1)) = (⟨a + t.val, by omega⟩ : Fin L).castSucc :=
        Fin.ext rfl
      have heq2 : (⟨a + (t + 1).val, by omega⟩ : Fin (L + 1)) = (⟨a + t.val, by omega⟩ : Fin L).succ :=
        Fin.ext (by simp [ht1]; omega)
      rw [heq1, heq2]; exact hfadj ⟨a + t.val, by omega⟩
    · have htl : t.val = b - a := by omega
      have ht1 : (t + 1).val = 0 := by rw [hmod, if_neg hlt]
      have heq1 : (⟨a + t.val, by omega⟩ : Fin (L + 1)) = ⟨b, by omega⟩ := Fin.ext (by dsimp; omega)
      have heq2 : (⟨a + (t + 1).val, by omega⟩ : Fin (L + 1)) = ⟨a, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq1, heq2]; exact hchord.symm

/-- Given a path `f : Fin (L + 1) -> V` and crossing chords `f 0 ~ f i` and `f L ~ f j`
with `j < i` (`0 <= j < i <= L`, `L >= 2`, `L + 2 - (i - j) >= 3`),
we obtain `cycleGraph (L + 2 - (i - j)) ⊑ G`. -/
theorem cycleGraph_of_crossing_chords {V : Type*} {G : SimpleGraph V} {L : ℕ}
    (f : Fin (L + 1) → V) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin L, G.Adj (f t.castSucc) (f t.succ))
    {i j : ℕ} (hj : j < i) (hi : i ≤ L) (h3 : 3 ≤ L + 2 - (i - j))
    (h0i : G.Adj (f ⟨0, by omega⟩) (f ⟨i, by omega⟩))
    (hLj : G.Adj (f ⟨L, by omega⟩) (f ⟨j, by omega⟩)) :
    cycleGraph (L + 2 - (i - j)) ⊑ G := by
  set C := L + 2 - (i - j)
  have : NeZero C := ⟨by omega⟩
  -- Cycle order: f 0, f 1, ..., f j, f L, f (L - 1), ..., f i (total j + 1 + L - i + 1 = C)
  let q : Fin C → V := fun t =>
    if h1 : t.val ≤ j then f ⟨t.val, by omega⟩
    else f ⟨L + j + 1 - t.val, by omega⟩
  apply cycleGraph_of_fin_adj h3 q
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp only [q] at hab
    split_ifs at hab with ha1 hb1 hb1'
    · exact Fin.ext (Fin.mk.inj (hfinj hab))
    · have := Fin.mk.inj (hfinj hab); omega
    · have := Fin.mk.inj (hfinj hab); omega
    · have := Fin.mk.inj (hfinj hab); exact Fin.ext (by omega)
  · intro t
    have ht := t.isLt
    have hmod := fin_val_add_one (by omega : 2 ≤ C) t
    dsimp only [q]
    by_cases h1 : t.val < j
    · have ht1 : (t + 1).val = t.val + 1 := by rw [hmod, if_pos (by omega)]
      rw [dif_pos (by omega), dif_pos (by omega)]
      have heq1 : (⟨t.val, by omega⟩ : Fin (L + 1)) = (⟨t.val, by omega⟩ : Fin L).castSucc := rfl
      have heq2 : (⟨(t + 1).val, by omega⟩ : Fin (L + 1)) = (⟨t.val, by omega⟩ : Fin L).succ :=
        Fin.ext (by simp [ht1])
      rw [heq1, heq2]; exact hfadj ⟨t.val, by omega⟩
    · by_cases h2 : t.val = j
      · have ht1 : (t + 1).val = j + 1 := by rw [hmod, if_pos (by omega)]; omega
        rw [dif_pos (by omega), dif_neg (by omega)]
        have heq1 : (⟨t.val, by omega⟩ : Fin (L + 1)) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
        have heq2 : (⟨L + j + 1 - (t + 1).val, by omega⟩ : Fin (L + 1)) = ⟨L, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq1, heq2]; exact hLj.symm
      · by_cases h3' : t.val + 1 < C
        · have ht1 : (t + 1).val = t.val + 1 := by rw [hmod, if_pos h3']
          rw [dif_neg (by omega), dif_neg (by omega)]
          set p := L + j + 1 - (t.val + 1)
          have hp : p < L := by omega
          have heq1 : (⟨L + j + 1 - t.val, by omega⟩ : Fin (L + 1)) = (⟨p, hp⟩ : Fin L).succ :=
            Fin.ext (by simp [p]; omega)
          have heq2 : (⟨L + j + 1 - (t + 1).val, by omega⟩ : Fin (L + 1)) = (⟨p, hp⟩ : Fin L).castSucc :=
            Fin.ext (by simp [p, ht1])
          rw [heq1, heq2]; exact (hfadj ⟨p, hp⟩).symm
        · have htl : t.val = C - 1 := by omega
          have ht1 : (t + 1).val = 0 := by rw [hmod, if_neg h3']
          rw [dif_neg (by omega), dif_pos (by omega)]
          have heq1 : (⟨L + j + 1 - t.val, by omega⟩ : Fin (L + 1)) = ⟨i, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have heq2 : (⟨(t + 1).val, by omega⟩ : Fin (L + 1)) = ⟨0, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq1, heq2]; exact h0i.symm


theorem cycleGraph_of_two_disjoint_paths {V : Type*} {G : SimpleGraph V} {l1 l2 : ℕ}
    (hl : 3 ≤ l1 + l2)
    (p1 : Fin (l1 + 1) → V) (hp1inj : Function.Injective p1)
    (hp1adj : ∀ i : Fin l1, G.Adj (p1 i.castSucc) (p1 i.succ))
    (p2 : Fin (l2 + 1) → V) (hp2inj : Function.Injective p2)
    (hp2adj : ∀ i : Fin l2, G.Adj (p2 i.castSucc) (p2 i.succ))
    (h0 : p1 0 = p2 0) (hlast : p1 (Fin.last l1) = p2 (Fin.last l2))
    (hint : ∀ a : Fin (l1 + 1), ∀ b : Fin (l2 + 1),
      0 < a.val → a.val < l1 → p1 a ≠ p2 b)
    (hl1_pos : 1 ≤ l1) (hl2_pos : 1 ≤ l2) :
    cycleGraph (l1 + l2) ⊑ G := by
  have : NeZero (l1 + l2) := ⟨by omega⟩
  -- Cyclic order: p1 0, p1 1, ..., p1 (l1 - 1), p2 l2 (= p1 l1), p2 (l2 - 1), ..., p2 1
  let q : Fin (l1 + l2) → V := fun t =>
    if h : t.val < l1 then p1 ⟨t.val, by omega⟩
    else p2 ⟨l1 + l2 - t.val, by omega⟩
  apply cycleGraph_of_fin_adj hl q
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp only [q] at hab
    split_ifs at hab with ha1 hb1 hb1'
    · exact Fin.ext (Fin.mk.inj (hp1inj hab))
    · by_cases ha0 : a.val = 0
      · have hpa : p1 ⟨a.val, by omega⟩ = p2 0 := by
          have : (⟨a.val, by omega⟩ : Fin (l1 + 1)) = 0 := Fin.ext ha0
          rw [this, h0]
        rw [hpa] at hab
        have h0val : (0 : Fin (l2 + 1)).val = l1 + l2 - b.val := congrArg Fin.val (hp2inj hab)
        simp at h0val; omega
      · exact absurd hab (hint ⟨a.val, by omega⟩ ⟨l1 + l2 - b.val, by omega⟩ (by dsimp; omega) ha1)
    · by_cases hb0 : b.val = 0
      · have hpb : p1 ⟨b.val, by omega⟩ = p2 0 := by
          have : (⟨b.val, by omega⟩ : Fin (l1 + 1)) = 0 := Fin.ext hb0
          rw [this, h0]
        rw [hpb] at hab
        have h0val : l1 + l2 - a.val = (0 : Fin (l2 + 1)).val := congrArg Fin.val (hp2inj hab)
        simp at h0val; omega
      · exact absurd hab.symm (hint ⟨b.val, by omega⟩ ⟨l1 + l2 - a.val, by omega⟩ (by dsimp; omega) hb1')
    · have := Fin.mk.inj (hp2inj hab); exact Fin.ext (by omega)
  · intro t
    have ht := t.isLt
    have hmod := fin_val_add_one (by omega : 2 ≤ l1 + l2) t
    dsimp only [q]
    by_cases h1 : t.val + 1 < l1
    · have ht1 : (t + 1).val = t.val + 1 := by rw [hmod, if_pos (by omega)]
      rw [dif_pos (by omega), dif_pos (by omega)]
      have heq1 : (⟨t.val, by omega⟩ : Fin (l1 + 1)) = (⟨t.val, by omega⟩ : Fin l1).castSucc := rfl
      have heq2 : (⟨(t + 1).val, by omega⟩ : Fin (l1 + 1)) = (⟨t.val, by omega⟩ : Fin l1).succ :=
        Fin.ext (by simp [ht1])
      rw [heq1, heq2]; exact hp1adj ⟨t.val, by omega⟩
    · by_cases h2 : t.val + 1 = l1
      · have ht1 : (t + 1).val = l1 := by rw [hmod, if_pos (by omega)]; omega
        rw [dif_pos (by omega), dif_neg (by omega)]
        have heq2 : p2 ⟨l1 + l2 - (t + 1).val, by omega⟩ = p1 (Fin.last l1) := by
          have : (⟨l1 + l2 - (t + 1).val, by omega⟩ : Fin (l2 + 1)) = Fin.last l2 :=
            Fin.ext (by simp [Fin.last, ht1])
          rw [this, ← hlast]
        rw [heq2]
        have heq1 : (⟨t.val, by omega⟩ : Fin (l1 + 1)) = (⟨t.val, by omega⟩ : Fin l1).castSucc := rfl
        have heql : Fin.last l1 = (⟨t.val, by omega⟩ : Fin l1).succ :=
          Fin.ext (by simp [Fin.last]; omega)
        rw [heq1, heql]; exact hp1adj ⟨t.val, by omega⟩
      · by_cases h3 : t.val + 1 < l1 + l2
        · have ht1 : (t + 1).val = t.val + 1 := by rw [hmod, if_pos h3]
          rw [dif_neg (by omega), dif_neg (by omega)]
          set p := l1 + l2 - (t.val + 1)
          have hp : p < l2 := by omega
          have heq1 : (⟨l1 + l2 - t.val, by omega⟩ : Fin (l2 + 1)) = (⟨p, hp⟩ : Fin l2).succ :=
            Fin.ext (by simp [p]; omega)
          have heq2 : (⟨l1 + l2 - (t + 1).val, by omega⟩ : Fin (l2 + 1)) = (⟨p, hp⟩ : Fin l2).castSucc :=
            Fin.ext (by simp [p, ht1])
          rw [heq1, heq2]; exact (hp2adj ⟨p, hp⟩).symm
        · have htl : t.val = l1 + l2 - 1 := by omega
          have ht1 : (t + 1).val = 0 := by rw [hmod, if_neg h3]
          rw [dif_neg (by omega), dif_pos (by omega)]
          have heq1 : (⟨l1 + l2 - t.val, by omega⟩ : Fin (l2 + 1)) = (⟨0, by omega⟩ : Fin l2).succ :=
            Fin.ext (by simp; omega)
          have heq2 : p1 ⟨(t + 1).val, by omega⟩ = p2 (⟨0, by omega⟩ : Fin l2).castSucc := by
            have h1' : (⟨(t + 1).val, by omega⟩ : Fin (l1 + 1)) = 0 := Fin.ext ht1
            rw [h1', h0]; rfl
          rw [heq1, heq2]; exact (hp2adj ⟨0, by omega⟩).symm

/-- A bridge over a path `f : Fin (L + 1) -> V`: a simple path of length `len >= 1`
starting at `f s`, ending at `f t` (`s < t <= L`), with all internal vertices outside `Im(f)`. -/
structure PathBridge {V : Type*} (G : SimpleGraph V) {L : ℕ} (f : Fin (L + 1) → V) where
  s : ℕ
  t : ℕ
  hs : s < t
  ht : t ≤ L
  len : ℕ
  hlen : 1 ≤ len
  pts : Fin (len + 1) → V
  hinj : Function.Injective pts
  h0 : pts 0 = f ⟨s, by omega⟩
  hlast : pts (Fin.last len) = f ⟨t, by omega⟩
  hadj : ∀ i : Fin len, G.Adj (pts i.castSucc) (pts i.succ)
  hint : ∀ i : Fin (len + 1), 0 < i.val → i.val < len → ∀ j : Fin (L + 1), pts i ≠ f j

/-- Given a 2-connected graph `G`, a path `f : Fin (L + 1) -> V`, and any cut index `0 < m < L`,
there exists a `PathBridge G f` jumping strictly across `m` (`b.s < m < b.t`). -/
theorem exists_bridge_across {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h2c : IsTwoConnected G)
    {L : ℕ} (f : Fin (L + 1) → V) (hfinj : Function.Injective f)
    (m : ℕ) (hm0 : 0 < m) (hmL : m < L) :
    ∃ b : PathBridge G f, b.s < m ∧ m < b.t := by
  classical
  have hconn := h2c.2 (f ⟨m, by omega⟩)
  have h0ne : f ⟨0, by omega⟩ ≠ f ⟨m, by omega⟩ := fun h => by
    have := Fin.mk.inj (hfinj h); omega
  have hLne : f ⟨L, by omega⟩ ≠ f ⟨m, by omega⟩ := fun h => by
    have := Fin.mk.inj (hfinj h); omega
  -- Consider all simple paths in G - f m from {f i | i < m} to {f j | j > m}; pick one of minimal length!
  let Good : ℕ → Prop := fun len =>
    ∃ (s t : ℕ) (hs : s < m) (ht : m < t) (htL : t ≤ L) (q : Fin (len + 1) → V),
      Function.Injective q ∧ q 0 = f ⟨s, by omega⟩ ∧ q (Fin.last len) = f ⟨t, by omega⟩ ∧
      (∀ i : Fin len, G.Adj (q i.castSucc) (q i.succ)) ∧
      (∀ i : Fin (len + 1), q i ≠ f ⟨m, by omega⟩)
  have hex : ∃ len, Good len := by
    obtain ⟨w⟩ := hconn.preconnected ⟨f ⟨0, by omega⟩, h0ne⟩ ⟨f ⟨L, by omega⟩, hLne⟩
    let p := w.toPath
    obtain ⟨q, hqinj, hq0, hqlast, hqadj⟩ := exists_fin_of_hasPath ⟨p.1, p.2, rfl⟩
    refine ⟨p.1.length, 0, L, hm0, hmL, le_rfl, fun i => (q i).val,
      Subtype.val_injective.comp hqinj, congrArg Subtype.val hq0, congrArg Subtype.val hqlast,
      hqadj, fun i => (q i).2⟩
  let len := Nat.find hex
  have hspec := Nat.find_spec hex
  have hmin : ∀ l < len, ¬ Good l := fun l hl => Nat.find_min hex hl
  obtain ⟨s, t, hs, ht, htL, q, hqinj, hq0, hqlast, hqadj, hqnom⟩ := hspec
  have hlen_pos : 1 ≤ len := by
    by_contra h0
    have hl0 : len = 0 := by omega
    have heq : f ⟨s, by omega⟩ = f ⟨t, by omega⟩ := by
      rw [← hq0, ← hqlast]
      congr 1; exact Fin.ext (by dsimp [Fin.last]; exact hl0.symm)
    have := Fin.mk.inj (hfinj heq); omega
  -- By minimality of len, no internal vertex q i (0 < i < len) lies on f!
  have hint : ∀ i : Fin (len + 1), 0 < i.val → i.val < len → ∀ j : Fin (L + 1), q i ≠ f j := by
    intro i hi0 hilen j heq
    have hj_ne_m : j.val ≠ m := by
      intro hjm; apply hqnom i; rw [heq]; congr 1; exact Fin.ext hjm
    by_cases hjm : j.val < m
    · -- Suffix from i to len is a strictly shorter Good path!
      apply hmin (len - i.val) (by omega)
      refine ⟨j.val, t, hjm, ht, htL, fun r => q ⟨i.val + r.val, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro a b hab; have := Fin.mk.inj (hqinj hab); exact Fin.ext (by omega)
      · dsimp only
        have : (⟨i.val + (0 : Fin (len - i.val + 1)).val, by omega⟩ : Fin (len + 1)) = i :=
          Fin.ext (by simp)
        rw [this, heq]
      · dsimp only
        have : (⟨i.val + (Fin.last (len - i.val)).val, by omega⟩ : Fin (len + 1)) = Fin.last len :=
          Fin.ext (by simp [Fin.last]; omega)
        rw [this, hqlast]
      · intro r; dsimp only
        have heq1 : (⟨i.val + r.castSucc.val, by omega⟩ : Fin (len + 1)) =
            (⟨i.val + r.val, by omega⟩ : Fin len).castSucc := Fin.ext (by simp)
        have heq2 : (⟨i.val + r.succ.val, by omega⟩ : Fin (len + 1)) =
            (⟨i.val + r.val, by omega⟩ : Fin len).succ := Fin.ext (by simp; omega)
        rw [heq1, heq2]; exact hqadj ⟨i.val + r.val, by omega⟩
      · intro r; exact hqnom _
    · -- Prefix from 0 to i is a strictly shorter Good path!
      apply hmin i.val hilen
      refine ⟨s, j.val, hs, by omega, by omega, fun r => q ⟨r.val, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro a b hab; exact Fin.ext (Fin.mk.inj (hqinj hab))
      · exact hq0
      · dsimp only
        have : (⟨(Fin.last i.val).val, by omega⟩ : Fin (len + 1)) = i := Fin.ext (by simp [Fin.last])
        rw [this, heq]
      · intro r; dsimp only
        have heq1 : (⟨r.castSucc.val, by omega⟩ : Fin (len + 1)) = (⟨r.val, by omega⟩ : Fin len).castSucc := rfl
        have heq2 : (⟨r.succ.val, by omega⟩ : Fin (len + 1)) = (⟨r.val, by omega⟩ : Fin len).succ := rfl
        rw [heq1, heq2]; exact hqadj ⟨r.val, by omega⟩
      · intro r; exact hqnom _
  exact ⟨⟨s, t, by omega, htL, len, hlen_pos, q, hqinj, hq0, hqlast, hqadj, hint⟩, hs, ht⟩

/-- Helper: concatenate two paths `p1 : a -> b` (len l1) and `p2 : b -> c` (len l2) that share ONLY `b`. -/
theorem concat_disjoint_paths {V : Type*} {G : SimpleGraph V} {l1 l2 : ℕ}
    (p1 : Fin (l1 + 1) → V) (hp1inj : Function.Injective p1)
    (hp1adj : ∀ i : Fin l1, G.Adj (p1 i.castSucc) (p1 i.succ))
    (p2 : Fin (l2 + 1) → V) (hp2inj : Function.Injective p2)
    (hp2adj : ∀ i : Fin l2, G.Adj (p2 i.castSucc) (p2 i.succ))
    (hjoin : p1 (Fin.last l1) = p2 0)
    (hdisj : ∀ (a : Fin (l1 + 1)) (b : Fin (l2 + 1)), a.val < l1 → 0 < b.val → p1 a ≠ p2 b) :
    ∃ p : Fin (l1 + l2 + 1) → V,
      Function.Injective p ∧
      p 0 = p1 0 ∧
      p (Fin.last (l1 + l2)) = p2 (Fin.last l2) ∧
      (∀ i : Fin (l1 + l2), G.Adj (p i.castSucc) (p i.succ)) ∧
      (∀ i : Fin (l1 + l2 + 1), (∃ a : Fin (l1 + 1), p i = p1 a) ∨ (∃ b : Fin (l2 + 1), p i = p2 b)) := by
  let p : Fin (l1 + l2 + 1) → V := fun t =>
    if h : t.val ≤ l1 then p1 ⟨t.val, by omega⟩
    else p2 ⟨t.val - l1, by omega⟩
  refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp only [p] at hab
    split_ifs at hab with ha1 hb1 hb1'
    · exact Fin.ext (Fin.mk.inj (hp1inj hab))
    · by_cases hal : a.val = l1
      · have : p1 ⟨a.val, by omega⟩ = p2 0 := by
          have : (⟨a.val, by omega⟩ : Fin (l1 + 1)) = Fin.last l1 := Fin.ext (by simp [Fin.last, hal])
          rw [this, hjoin]
        rw [this] at hab
        have h0val : (0 : Fin (l2 + 1)).val = b.val - l1 := congrArg Fin.val (hp2inj hab)
        simp at h0val; omega
      · exact absurd hab (hdisj ⟨a.val, by omega⟩ ⟨b.val - l1, by omega⟩ (by dsimp; omega) (by dsimp; omega))
    · by_cases hbl : b.val = l1
      · have : p1 ⟨b.val, by omega⟩ = p2 0 := by
          have : (⟨b.val, by omega⟩ : Fin (l1 + 1)) = Fin.last l1 := Fin.ext (by simp [Fin.last, hbl])
          rw [this, hjoin]
        rw [this] at hab
        have h0val : a.val - l1 = (0 : Fin (l2 + 1)).val := congrArg Fin.val (hp2inj hab)
        simp at h0val; omega
      · exact absurd hab.symm (hdisj ⟨b.val, by omega⟩ ⟨a.val - l1, by omega⟩ (by dsimp; omega) (by dsimp; omega))
    · have := Fin.mk.inj (hp2inj hab); exact Fin.ext (by omega)
  · dsimp only [p]; rw [dif_pos (by simp)]; rfl
  · dsimp only [p]
    by_cases hl2 : l2 = 0
    · subst hl2; rw [dif_pos (by simp [Fin.last])]
      have : (⟨(Fin.last (l1 + 0)).val, by omega⟩ : Fin (l1 + 1)) = Fin.last l1 :=
        Fin.ext (by simp [Fin.last])
      rw [this, hjoin]; rfl
    · rw [dif_neg (by simp [Fin.last]; omega)]
      congr 1; apply Fin.ext; simp [Fin.last]
  · intro i
    have hi := i.isLt
    dsimp only [p]
    by_cases h1 : i.val + 1 ≤ l1
    · rw [dif_pos (by simp; omega), dif_pos (by simp [Fin.succ]; omega)]
      have heq1 : (⟨i.castSucc.val, by simp; omega⟩ : Fin (l1 + 1)) = (⟨i.val, by omega⟩ : Fin l1).castSucc := rfl
      have heq2 : (⟨i.succ.val, by simp; omega⟩ : Fin (l1 + 1)) = (⟨i.val, by omega⟩ : Fin l1).succ := rfl
      rw [heq1, heq2]; exact hp1adj ⟨i.val, by omega⟩
    · by_cases h2 : i.val = l1
      · rw [dif_pos (by simp [h2]), dif_neg (by simp [Fin.succ]; omega)]
        have heq1 : p1 ⟨i.castSucc.val, by simp; omega⟩ = p2 (⟨0, by omega⟩ : Fin l2).castSucc := by
          have : (⟨i.castSucc.val, by simp; omega⟩ : Fin (l1 + 1)) = Fin.last l1 :=
            Fin.ext (by simp [Fin.last, h2])
          rw [this, hjoin]; rfl
        have heq2 : (⟨i.succ.val - l1, by omega⟩ : Fin (l2 + 1)) = (⟨0, by omega⟩ : Fin l2).succ :=
          Fin.ext (by simp [Fin.succ, h2])
        rw [heq1, heq2]; exact hp2adj ⟨0, by omega⟩
      · rw [dif_neg (by simp; omega), dif_neg (by simp [Fin.succ]; omega)]
        have heq1 : (⟨i.castSucc.val - l1, by omega⟩ : Fin (l2 + 1)) =
            (⟨i.val - l1, by omega⟩ : Fin l2).castSucc := Fin.ext (by simp)
        have heq2 : (⟨i.succ.val - l1, by omega⟩ : Fin (l2 + 1)) =
            (⟨i.val - l1, by omega⟩ : Fin l2).succ := Fin.ext (by simp [Fin.succ]; omega)
        rw [heq1, heq2]; exact hp2adj ⟨i.val - l1, by omega⟩
  · intro i; dsimp only [p]; split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩

/-- A valid vine of length `m >= 1` from `a` to `b` (`a <= b`) over a path `f : Fin (L + 1) -> V`:
a list of `m` `PathBridge G f` with `s_0 < a < t_0`, `s_{r+1} < t_r < t_{r+1}`, and `b < t_{m-1}`. -/
def IsVine {V : Type*} {G : SimpleGraph V} {L : ℕ} {f : Fin (L + 1) → V}
    (a b : ℕ) (vs : List (PathBridge G f)) : Prop :=
  vs ≠ [] ∧
  (∀ h : vs ≠ [], (vs.head h).s < a ∧ a < (vs.head h).t) ∧
  (∀ h : vs ≠ [], b < (vs.getLast h).t) ∧
  (∀ r (hr : r + 1 < vs.length),
    vs[r + 1].s < vs[r].t ∧ vs[r].t < vs[r + 1].t)

/-- Existence of a vine from `a` to `b` (`0 < a <= b < L`) in any 2-connected graph! -/
theorem exists_vine {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h2c : IsTwoConnected G)
    {L : ℕ} (f : Fin (L + 1) → V) (hfinj : Function.Injective f)
    (a b : ℕ) (ha0 : 0 < a) (hab : a ≤ b) (hbL : b < L) :
    ∃ vs : List (PathBridge G f), IsVine a b vs := by
  -- Strong induction on `b - t_last`, starting from a single bridge across `a`!
  obtain ⟨b0, hb0s, hb0t⟩ := exists_bridge_across G h2c f hfinj a ha0 (by omega)
  suffices h : ∀ d : ℕ, ∀ vs : List (PathBridge G f),
      (hne : vs ≠ []) →
      (vs.head hne).s < a ∧ a < (vs.head hne).t →
      (∀ r (hr : r + 1 < vs.length), vs[r + 1].s < vs[r].t ∧ vs[r].t < vs[r + 1].t) →
      L - (vs.getLast hne).t ≤ d →
      ∃ vs' : List (PathBridge G f), IsVine a b vs' by
    exact h (L - b0.t) [b0] (by simp) ⟨hb0s, hb0t⟩ (by intro r hr; simp at hr) le_rfl
  intro d
  induction d with
  | zero =>
    intro vs hne hhead hstep hdist
    refine ⟨vs, hne, fun _ => hhead, fun _ => ?_, hstep⟩
    have := (vs.getLast hne).ht; omega
  | succ d ih =>
    intro vs hne hhead hstep hdist
    by_cases hdone : b < (vs.getLast hne).t
    · exact ⟨vs, hne, fun _ => hhead, fun _ => hdone, hstep⟩
    -- Otherwise t_last <= b < L, so pick a bridge across t_last and append!
    set tl := (vs.getLast hne).t
    have htl_pos : 0 < tl := by
      have : 0 < (vs.head hne).t := by omega
      -- Actually tl >= a > 0 (by monotonicity of t along vs!)
      have hmono : ∀ r (hr : r < vs.length), a < vs[r].t := by
        intro r
        induction r with
        | zero => intro _; simpa [List.head_eq_getElem_zero] using hhead.2
        | succ r ihr =>
          intro hr
          have h1 := ihr (by omega)
          have h2 := (hstep r hr).2
          omega
      have hlen_pos : 0 < vs.length := List.length_pos_iff.mpr hne
      have hlast_eq : vs.getLast hne = vs[vs.length - 1]'(by omega) :=
        List.getLast_eq_getElem hne
      have := hmono (vs.length - 1) (by omega)
      rw [← hlast_eq] at this; omega
    obtain ⟨bnew, hbns, hbnt⟩ := exists_bridge_across G h2c f hfinj tl htl_pos (by omega)
    let vs1 := vs ++ [bnew]
    have hne1 : vs1 ≠ [] := by simp [vs1]
    have hhead1 : (vs1.head hne1).s < a ∧ a < (vs1.head hne1).t := by
      simpa [vs1, List.head_append_of_ne_nil hne] using hhead
    have hlast1 : vs1.getLast hne1 = bnew := by simp [vs1]
    have hstep1 : ∀ r (hr : r + 1 < vs1.length), vs1[r + 1].s < vs1[r].t ∧ vs1[r].t < vs1[r + 1].t := by
      intro r hr
      simp only [vs1, List.length_append, List.length_singleton] at hr
      by_cases hr1 : r + 1 < vs.length
      · simp only [vs1, List.getElem_append_left (by omega : r < vs.length),
          List.getElem_append_left hr1]
        exact hstep r hr1
      · have hreq : r = vs.length - 1 := by omega
        have hlen_pos : 0 < vs.length := List.length_pos_iff.mpr hne
        simp only [vs1, List.getElem_append_left (by omega : r < vs.length),
          List.getElem_append_right (by omega : vs.length ≤ r + 1)]
        have hlast_eq : vs[r]'(by omega) = vs.getLast hne := by
          rw [List.getLast_eq_getElem hne]; congr 1
        have hidx0 : r + 1 - vs.length = 0 := by omega
        simp only [hidx0, List.getElem_singleton, hlast_eq]
        exact ⟨hbns, hbnt⟩
    exact ih vs1 hne1 hhead1 hstep1 (by rw [hlast1]; omega)

/-- Minimal vine properties: taking a vine `vs` minimizing `vs.length` automatically guarantees:
1. `vs[1].s >= a` (if `vs.length >= 2`),
2. `vs[vs.length - 2].t <= b` (if `vs.length >= 2`),
3. `vs[r].t <= vs[r + 2].s` (for all `r + 2 < vs.length`), and
4. Any two bridges `vs[r1]` and `vs[r2]` (`r1 < r2`) have **disjoint interiors**! -/
theorem exists_minimal_vine {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h2c : IsTwoConnected G)
    {L : ℕ} (f : Fin (L + 1) → V) (hfinj : Function.Injective f)
    (a b : ℕ) (ha0 : 0 < a) (hab : a ≤ b) (hbL : b < L) :
    ∃ vs : List (PathBridge G f),
      IsVine a b vs ∧
      (∀ h : 1 < vs.length, a ≤ vs[1].s) ∧
      (∀ h : 1 < vs.length, (vs[vs.length - 2]'(by omega)).t ≤ b) ∧
      (∀ r (hr : r + 2 < vs.length), (vs[r]'(by omega)).t ≤ vs[r + 2].s) ∧
      (∀ r1 r2 (hr1 : r1 < vs.length) (hr2 : r2 < vs.length), r1 < r2 →
        ∀ (i1 : Fin (vs[r1].len + 1)) (i2 : Fin (vs[r2].len + 1)),
          0 < i1.val → i1.val < vs[r1].len → 0 < i2.val → i2.val < vs[r2].len →
          vs[r1].pts i1 ≠ vs[r2].pts i2) := by
  classical
  let HasLen : ℕ → Prop := fun m => ∃ vs : List (PathBridge G f), vs.length = m ∧ IsVine a b vs
  have hex : ∃ m, HasLen m := by
    obtain ⟨vs, hvs⟩ := exists_vine G h2c f hfinj a b ha0 hab hbL
    exact ⟨vs.length, vs, rfl, hvs⟩
  let m := Nat.find hex
  obtain ⟨vs, hlen, hvine⟩ := Nat.find_spec hex
  have hmin : ∀ k < m, ¬ HasLen k := fun k hk => Nat.find_min hex hk
  obtain ⟨hne, hhead, hlast, hstep⟩ := hvine
  refine ⟨vs, ⟨hne, hhead, hlast, hstep⟩, ?_, ?_, ?_, ?_⟩
  · -- (1) vs[1].s >= a (else drop vs[0]!)
    intro h1
    by_contra hlt
    apply hmin (m - 1) (by omega)
    let vs' := vs.tail
    have hlen' : vs'.length = m - 1 := by rw [List.length_tail, hlen]
    have hne' : vs' ≠ [] := List.ne_nil_of_length_pos (by omega)
    refine ⟨vs', hlen', hne', ?_, ?_, ?_⟩
    · intro _
      have hhd : vs'.head hne' = vs[1] := by
        cases vs with
        | nil => simp at h1
        | cons x xs =>
          cases xs with
          | nil => simp at h1
          | cons y ys => rfl
      rw [hhd]
      have ht1 : a < vs[1].t := by
        have h0 := (hhead hne).2
        rw [List.head_eq_getElem_zero] at h0
        have h01 : vs[0].t < vs[1].t := (hstep 0 h1).2; omega
      exact ⟨by omega, ht1⟩
    · intro _
      have hgl : vs'.getLast hne' = vs.getLast hne := by
        cases vs with
        | nil => simp at h1
        | cons x xs =>
          cases xs with
          | nil => simp at h1
          | cons y ys => rfl
      rw [hgl]; exact hlast hne
    · intro r hr
      have hr' : r + 1 + 1 < vs.length := by simp [vs'] at hr; omega
      have hget : ∀ k (hk : k < vs'.length), vs'[k] = vs[k + 1]'(by simp [vs'] at hk; omega) := by
        intro k hk; cases vs with
        | nil => simp at h1
        | cons x xs => rfl
      rw [hget r (by omega), hget (r + 1) hr]
      exact hstep (r + 1) hr'
  · -- (2) vs[m - 2].t <= b (else drop last element!)
    intro h1
    by_contra hgt
    apply hmin (m - 1) (by omega)
    let vs' := vs.dropLast
    have hlen' : vs'.length = m - 1 := by rw [List.length_dropLast, hlen]
    have hne' : vs' ≠ [] := List.ne_nil_of_length_pos (by omega)
    refine ⟨vs', hlen', hne', ?_, ?_, ?_⟩
    · intro _
      have hhd : vs'.head hne' = vs.head hne := by
        rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
        exact List.getElem_dropLast (by rw [List.length_dropLast]; omega)
      rw [hhd]; exact hhead hne
    · intro _
      have hgl : vs'.getLast hne' = vs[vs.length - 2]'(by omega) := by
        rw [List.getLast_eq_getElem hne']
        have hlen_dl : vs.dropLast.length = vs.length - 1 := List.length_dropLast
        have hdl : vs'[vs'.length - 1]'(by dsimp only [vs']; omega) = vs[vs'.length - 1]'(by dsimp only [vs']; omega) :=
          List.getElem_dropLast (by dsimp only [vs']; omega)
        rw [hdl]; congr 1; dsimp only [vs']; omega
      rw [hgl]; omega
    · intro r hr
      have hlen_dl : vs.dropLast.length = vs.length - 1 := List.length_dropLast
      have h1' : vs'[r]'(by dsimp only [vs'] at hr ⊢; omega) = vs[r]'(by dsimp only [vs'] at hr; omega) :=
        List.getElem_dropLast (by dsimp only [vs'] at hr ⊢; omega)
      have h2' : vs'[r + 1]'hr = vs[r + 1]'(by dsimp only [vs'] at hr; omega) := List.getElem_dropLast hr
      rw [h1', h2']
      exact hstep r (by dsimp only [vs'] at hr; omega)
  · -- (3) vs[r].t <= vs[r + 2].s (else drop vs[r + 1]!)
    intro r hr
    by_contra hlt
    apply hmin (m - 1) (by omega)
    let vs' := vs.eraseIdx (r + 1)
    have hlen' : vs'.length = m - 1 := by rw [List.length_eraseIdx_of_lt (by omega), hlen]
    have hne' : vs' ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlen_er : (vs.eraseIdx (r + 1)).length = vs.length - 1 := List.length_eraseIdx_of_lt (by omega)
    have hget_lt : ∀ k (hk : k ≤ r), vs'[k]'(by dsimp only [vs']; omega) =
        vs[k]'(by omega) := fun k hk => List.getElem_eraseIdx_of_lt (by omega) (by omega)
    have hget_ge : ∀ k (hk : r + 1 ≤ k) (hk2 : k < vs'.length),
        vs'[k] = vs[k + 1]'(by rw [List.length_eraseIdx_of_lt (by omega)] at hk2; omega) :=
      fun k hk hk2 => List.getElem_eraseIdx_of_ge (by omega) hk
    refine ⟨vs', hlen', hne', ?_, ?_, ?_⟩
    · intro _
      rw [List.head_eq_getElem_zero, hget_lt 0 (Nat.zero_le r), ← List.head_eq_getElem_zero hne]
      exact hhead hne
    · intro _
      rw [List.getLast_eq_getElem hne', hget_ge (vs'.length - 1) (by omega) (by omega)]
      have hlast_eq : vs[vs'.length - 1 + 1]'(by omega) = vs.getLast hne := by
        rw [List.getLast_eq_getElem hne]; congr 1; omega
      rw [hlast_eq]; exact hlast hne
    · intro k hk
      by_cases hk1 : k < r
      · rw [hget_lt k (by omega), hget_lt (k + 1) (by omega)]; exact hstep k (by omega)
      · by_cases hk2 : k = r
        · subst hk2
          rw [hget_lt k le_rfl, hget_ge (k + 1) le_rfl hk]
          have h1 := (hstep k (by omega)).2
          have h2 := (hstep (k + 1) (by omega)).2
          have hlt' : vs[k + 1 + 1].s < vs[k].t := by
            change vs[k + 2].s < vs[k].t; omega
          exact ⟨hlt', lt_trans h1 h2⟩
        · rw [hget_ge k (by omega) (by omega), hget_ge (k + 1) (by omega) hk]
          exact hstep (k + 1) (by omega)
  · -- (4) Disjoint interiors: if vs[r1] and vs[r2] (r1 < r2) share an internal vertex,
    -- shortcut vs[r1..r2] into ONE bridge, strictly decreasing vine length!
    intro r1 r2 hr1 hr2 hr12 i1 i2 hi1_0 hi1_l hi2_0 hi2_l hsame
    have ht_mono : ∀ a1 a2 (ha1 : a1 < vs.length) (ha2 : a2 < vs.length), a1 < a2 → vs[a1].t < vs[a2].t := by
      intro a1 a2
      induction a2 with
      | zero => intro _ _ h; omega
      | succ k ih =>
        intro ha1 ha2 hlt
        by_cases heq : a1 = k
        · subst heq; exact (hstep a1 ha2).2
        · have h1 := ih ha1 (by omega) (by omega)
          have h2 := (hstep k ha2).2
          omega
    let b1 := vs[r1]
    let b2 := vs[r2]
    have hb12_t : b1.t < b2.t := ht_mono r1 r2 hr1 hr2 hr12
    have hb1s_lt_b2t : b1.s < b2.t := lt_trans b1.hs hb12_t
    have hb1_ht : b1.t ≤ L := b1.ht
    have hb2_ht : b2.t ≤ L := b2.ht
    have hb1_hs : b1.s < b1.t := b1.hs
    have hb1_len : b1.len = vs[r1].len := rfl
    have hb2_len : b2.len = vs[r2].len := rfl
    let q1 : Fin (i1.val + 1) → V := fun j => b1.pts ⟨j.val, by omega⟩
    have hq1_0 : q1 0 = f ⟨b1.s, by omega⟩ := b1.h0
    have hq1_l : q1 (Fin.last i1.val) = b1.pts i1 := by
      dsimp only [q1]; rfl
    let w1_raw : G.Walk (q1 0) (q1 (Fin.last i1.val)) :=
      walkOfFin q1 (fun j => b1.hadj ⟨j.val, by omega⟩)
    let w1 : G.Walk (f ⟨b1.s, by omega⟩) (b1.pts i1) := w1_raw.copy hq1_0 hq1_l
    let q2 : Fin (b2.len - i2.val + 1) → V := fun j => b2.pts ⟨i2.val + j.val, by omega⟩
    have hq2_0 : q2 0 = b1.pts i1 := by
      dsimp only [q2]; rw [hsame]; congr 1
    have hq2_l : q2 (Fin.last (b2.len - i2.val)) = f ⟨b2.t, by omega⟩ := by
      dsimp only [q2]
      have : (⟨i2.val + (Fin.last (b2.len - i2.val)).val, by omega⟩ : Fin (b2.len + 1)) =
          Fin.last b2.len := Fin.ext (by simp [Fin.last]; omega)
      rw [this, b2.hlast]
    let w2_raw : G.Walk (q2 0) (q2 (Fin.last (b2.len - i2.val))) :=
      walkOfFin q2 (fun j => by
        dsimp only [q2]
        have heq1 : (⟨i2.val + j.castSucc.val, by omega⟩ : Fin (b2.len + 1)) =
            (⟨i2.val + j.val, by omega⟩ : Fin b2.len).castSucc := Fin.ext (by simp)
        have heq2 : (⟨i2.val + j.succ.val, by omega⟩ : Fin (b2.len + 1)) =
            (⟨i2.val + j.val, by omega⟩ : Fin b2.len).succ := Fin.ext (by simp [Fin.succ]; omega)
        rw [heq1, heq2]; exact b2.hadj ⟨i2.val + j.val, by omega⟩)
    let w2 : G.Walk (b1.pts i1) (f ⟨b2.t, by omega⟩) := w2_raw.copy hq2_0 hq2_l
    let p_raw := (w1.append w2).toPath
    let plen := p_raw.1.length
    let q : Fin (plen + 1) → V := fun j => p_raw.1.getVert j.val
    have hq_inj : Function.Injective q := by
      intro x y hxy
      have hnd := p_raw.2.support_nodup
      have hx : x.val < p_raw.1.support.length := by rw [Walk.length_support]; exact x.isLt
      have hy : y.val < p_raw.1.support.length := by rw [Walk.length_support]; exact y.isLt
      have heq_get : p_raw.1.support[x.val] = p_raw.1.support[y.val] := by
        rw [Walk.support_getElem_eq_getVert, Walk.support_getElem_eq_getVert]; exact hxy
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq_get)
    have hq_0 : q 0 = f ⟨b1.s, by omega⟩ := Walk.getVert_zero p_raw.1
    have hq_last : q (Fin.last plen) = f ⟨b2.t, by omega⟩ := Walk.getVert_length p_raw.1
    have hq_adj : ∀ j : Fin plen, G.Adj (q j.castSucc) (q j.succ) := fun j =>
      Walk.adj_getVert_succ p_raw.1 j.isLt
    have hplen_pos : 1 ≤ plen := by
      by_contra h0
      have hp0 : plen = 0 := by omega
      have hsame_end : f ⟨b1.s, by omega⟩ = f ⟨b2.t, by omega⟩ := by
        rw [← hq_0, ← hq_last]
        congr 1; exact Fin.ext (by simp [Fin.last, hp0])
      have := Fin.mk.inj (hfinj hsame_end); omega
    have hq_int : ∀ j : Fin (plen + 1), 0 < j.val → j.val < plen → ∀ k : Fin (L + 1), q j ≠ f k := by
      intro j hj0 hjl k hjk
      have hmem : q j ∈ (w1.append w2).support :=
        Walk.support_toPath_subset_support (w1.append w2) (Walk.getVert_mem_support p_raw.1 j.val)
      rw [Walk.mem_support_append_iff] at hmem
      have hne0 : q j ≠ f ⟨b1.s, by omega⟩ := by
        rw [← hq_0]; intro h
        have h0v : j.val = (0 : Fin (plen + 1)).val := congrArg Fin.val (hq_inj h)
        rw [Fin.val_zero] at h0v; omega
      have hnel : q j ≠ f ⟨b2.t, by omega⟩ := by
        rw [← hq_last]; intro h
        have hlv : j.val = (Fin.last plen).val := congrArg Fin.val (hq_inj h)
        simp [Fin.last] at hlv; omega
      rcases hmem with h1 | h2
      · rw [Walk.support_copy, walkOfFin_support] at h1
        rw [List.mem_ofFn] at h1
        obtain ⟨u, hu⟩ := h1
        dsimp only [q1] at hu
        by_cases hu0 : u.val = 0
        · apply hne0; rw [← hu]
          have : (⟨u.val, by omega⟩ : Fin (b1.len + 1)) = 0 := Fin.ext hu0
          rw [this, b1.h0]
        · have hu_lt := u.isLt
          exact b1.hint ⟨u.val, by omega⟩ (by dsimp; omega) (by dsimp; omega) k (hu.trans hjk)
      · rw [Walk.support_copy, walkOfFin_support] at h2
        rw [List.mem_ofFn] at h2
        obtain ⟨u, hu⟩ := h2
        dsimp only [q2] at hu
        by_cases hul : u.val = b2.len - i2.val
        · apply hnel; rw [← hu]
          have : (⟨i2.val + u.val, by omega⟩ : Fin (b2.len + 1)) = Fin.last b2.len :=
            Fin.ext (by simp [Fin.last]; omega)
          rw [this, b2.hlast]
        · have hu_lt := u.isLt
          exact b2.hint ⟨i2.val + u.val, by omega⟩ (by dsimp; omega) (by dsimp; omega) k (hu.trans hjk)
    let bnew : PathBridge G f :=
      ⟨b1.s, b2.t, hb1s_lt_b2t, b2.ht, plen, hplen_pos, q, hq_inj, hq_0, hq_last, hq_adj, hq_int⟩
    let vs' : List (PathBridge G f) := vs.take r1 ++ [bnew] ++ vs.drop (r2 + 1)
    have hlen' : vs'.length = r1 + 1 + (vs.length - (r2 + 1)) := by
      simp [vs', List.length_take, List.length_drop]; omega
    have hlen'_lt : vs'.length < m := by omega
    have hne' : vs' ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hget_lt : ∀ k (hk : k < r1), vs'[k]'(by omega) = vs[k]'(by omega) := by
      intro k hk
      have h1 : k < (vs.take r1 ++ [bnew]).length := by simp [List.length_take]; omega
      have h2 : k < (vs.take r1).length := by simp [List.length_take]; omega
      simp only [vs', List.getElem_append_left h1, List.getElem_append_left h2, List.getElem_take]
    have hget_eq : vs'[r1]'(by omega) = bnew := by
      have h1 : r1 < (vs.take r1 ++ [bnew]).length := by simp [List.length_take]; omega
      have h2 : (vs.take r1).length ≤ r1 := by simp [List.length_take]
      have hlen_t : (vs.take r1).length = r1 := by simp [List.length_take]; omega
      simp only [vs', List.getElem_append_left h1, List.getElem_append_right h2, hlen_t, Nat.sub_self,
        List.getElem_singleton]
    have hget_gt : ∀ k (hk1 : r1 < k) (hk2 : k < vs'.length),
        vs'[k] = vs[k + (r2 - r1)]'(by omega) := by
      intro k hk1 hk2
      have hlen_p : (vs.take r1 ++ [bnew]).length = r1 + 1 := by simp [List.length_take]; omega
      have hge : (vs.take r1 ++ [bnew]).length ≤ k := by omega
      simp only [vs', List.getElem_append_right hge, List.getElem_drop, hlen_p]
      congr 1; omega
    apply hmin vs'.length hlen'_lt
    refine ⟨vs', rfl, hne', ?_, ?_, ?_⟩
    · intro _
      rw [List.head_eq_getElem_zero]
      by_cases hr1_0 : r1 = 0
      · subst hr1_0
        rw [hget_eq]
        have h0 := hhead hne
        rw [List.head_eq_getElem_zero] at h0
        exact ⟨h0.1, lt_trans h0.2 hb12_t⟩
      · rw [hget_lt 0 (by omega), ← List.head_eq_getElem_zero hne]
        exact hhead hne
    · intro _
      rw [List.getLast_eq_getElem hne']
      by_cases hr2_last : r2 + 1 = vs.length
      · have hidx : vs'.length - 1 = r1 := by omega
        have heq_l : vs'[vs'.length - 1] = bnew := by
          simpa [hidx] using hget_eq
        rw [heq_l]
        have hl := hlast hne
        rw [List.getLast_eq_getElem hne] at hl
        have : vs[vs.length - 1]'(by omega) = b2 := by
          dsimp only [b2]; congr 1; omega
        rw [this] at hl; exact hl
      · rw [hget_gt (vs'.length - 1) (by omega) (by omega)]
        have hl := hlast hne
        rw [List.getLast_eq_getElem hne] at hl
        have : vs[vs'.length - 1 + (r2 - r1)]'(by omega) = vs[vs.length - 1]'(by omega) := by
          congr 1; omega
        rw [this]; exact hl
    · intro k hk
      by_cases hk1 : k + 1 < r1
      · rw [hget_lt k (by omega), hget_lt (k + 1) hk1]; exact hstep k (by omega)
      · by_cases hk2 : k + 1 = r1
        · rw [hget_lt k (by omega)]
          have heq1 : vs'[k + 1] = bnew := by simpa [hk2] using hget_eq
          rw [heq1]
          have hs_prev := hstep k (by omega)
          have hk_eq : vs[k + 1]'(by omega) = b1 := by dsimp only [b1]; congr 1
          rw [hk_eq] at hs_prev
          exact ⟨hs_prev.1, lt_trans hs_prev.2 hb12_t⟩
        · by_cases hk3 : k = r1
          · have heq0 : vs'[k] = bnew := by simpa [hk3] using hget_eq
            rw [heq0, hget_gt (k + 1) (by omega) hk]
            have hidx : k + 1 + (r2 - r1) = r2 + 1 := by omega
            have hsr2 := hstep r2 (by omega)
            have : vs[k + 1 + (r2 - r1)]'(by omega) = vs[r2 + 1]'(by omega) := by congr 1
            rw [this]; exact hsr2
          · rw [hget_gt k (by omega) (by omega), hget_gt (k + 1) (by omega) hk]
            have hsr := hstep (k + (r2 - r1)) (by omega)
            have : vs[k + 1 + (r2 - r1)]'(by omega) = vs[k + (r2 - r1) + 1]'(by omega) := by
              congr 1; omega
            rw [this]; exact hsr


/-! ### Section 3: Dirac Vine Cycle Theorem & 2-Connected Long Cycle Theorem -/

/-- Reverse a simple path `p : Fin (l + 1) -> V`. -/
def revPath {V : Type*} {l : ℕ} (p : Fin (l + 1) → V) : Fin (l + 1) → V :=
  fun i => p (Fin.rev i)

theorem revPath_injective {V : Type*} {l : ℕ} {p : Fin (l + 1) → V}
    (hp : Function.Injective p) : Function.Injective (revPath p) :=
  hp.comp Fin.rev_injective

theorem revPath_zero {V : Type*} {l : ℕ} (p : Fin (l + 1) → V) :
    revPath p 0 = p (Fin.last l) := by
  dsimp [revPath]; congr 1

theorem revPath_last {V : Type*} {l : ℕ} (p : Fin (l + 1) → V) :
    revPath p (Fin.last l) = p 0 := by
  dsimp [revPath]; congr 1; exact Fin.ext (by simp [Fin.rev, Fin.last])

theorem revPath_adj {V : Type*} {G : SimpleGraph V} {l : ℕ} {p : Fin (l + 1) → V}
    (hadj : ∀ i : Fin l, G.Adj (p i.castSucc) (p i.succ)) :
    ∀ i : Fin l, G.Adj (revPath p i.castSucc) (revPath p i.succ) := by
  intro i
  have hi := i.isLt
  dsimp only [revPath]
  have heq1 : Fin.rev i.castSucc = (⟨l - 1 - i.val, by omega⟩ : Fin l).succ :=
    Fin.ext (by simp [Fin.rev, Fin.succ]; omega)
  have heq2 : Fin.rev i.succ = (⟨l - 1 - i.val, by omega⟩ : Fin l).castSucc :=
    Fin.ext (by simp [Fin.rev, Fin.succ]; omega)
  rw [heq1, heq2]
  exact (hadj ⟨l - 1 - i.val, by omega⟩).symm

/-- Subpath `f[p .. q]` of `f : Fin (L + 1) -> V` for `p <= q <= L`. -/
def subPath {V : Type*} {L : ℕ} (f : Fin (L + 1) → V) (p q : ℕ) (hpq : p ≤ q) (hq : q ≤ L) :
    Fin (q - p + 1) → V :=
  fun i => f ⟨p + i.val, by have := i.isLt; omega⟩

theorem subPath_injective {V : Type*} {L : ℕ} {f : Fin (L + 1) → V}
    (hfinj : Function.Injective f) (p q : ℕ) (hpq : p ≤ q) (hq : q ≤ L) :
    Function.Injective (subPath f p q hpq hq) := by
  intro a b hab
  have := Fin.mk.inj (hfinj hab)
  exact Fin.ext (by omega)

theorem subPath_zero {V : Type*} {L : ℕ} (f : Fin (L + 1) → V)
    (p q : ℕ) (hpq : p ≤ q) (hq : q ≤ L) :
    subPath f p q hpq hq 0 = f ⟨p, by omega⟩ := by
  dsimp [subPath]

theorem subPath_last {V : Type*} {L : ℕ} (f : Fin (L + 1) → V)
    (p q : ℕ) (hpq : p ≤ q) (hq : q ≤ L) :
    subPath f p q hpq hq (Fin.last (q - p)) = f ⟨q, by omega⟩ := by
  dsimp [subPath]; congr 1; exact Fin.ext (by simp; omega)

theorem subPath_adj {V : Type*} {G : SimpleGraph V} {L : ℕ} {f : Fin (L + 1) → V}
    (hfadj : ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ))
    (p q : ℕ) (hpq : p ≤ q) (hq : q ≤ L) :
    ∀ i : Fin (q - p), G.Adj (subPath f p q hpq hq i.castSucc) (subPath f p q hpq hq i.succ) := by
  intro i
  have hi := i.isLt
  dsimp only [subPath]
  have heq1 : (⟨p + i.castSucc.val, by omega⟩ : Fin (L + 1)) =
      (⟨p + i.val, by omega⟩ : Fin L).castSucc := Fin.ext (by simp)
  have heq2 : (⟨p + i.succ.val, by omega⟩ : Fin (L + 1)) =
      (⟨p + i.val, by omega⟩ : Fin L).succ := Fin.ext (by simp [Fin.succ]; omega)
  rw [heq1, heq2]; exact hfadj ⟨p + i.val, by omega⟩

/-- Left cap `f s0 -> f (s0 - 1) -> ... -> f 0 -> f i` of length `s0 + 1` (for `s0 < i <= L`, `f 0 ~ f i`). -/
def leftCap {V : Type*} {L : ℕ} (f : Fin (L + 1) → V) (s0 i : ℕ)
    (hs0 : s0 < i) (hi : i ≤ L) : Fin (s0 + 1 + 1) → V :=
  fun r => if h : r.val ≤ s0 then f ⟨s0 - r.val, by omega⟩ else f ⟨i, by omega⟩

theorem leftCap_spec {V : Type*} {G : SimpleGraph V} {L : ℕ}
    (f : Fin (L + 1) → V) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin L, G.Adj (f t.castSucc) (f t.succ))
    (s0 i : ℕ) (hs0 : s0 < i) (hi : i ≤ L) (h0i : G.Adj (f ⟨0, by omega⟩) (f ⟨i, by omega⟩)) :
    Function.Injective (leftCap f s0 i hs0 hi) ∧
    leftCap f s0 i hs0 hi 0 = f ⟨s0, by omega⟩ ∧
    leftCap f s0 i hs0 hi (Fin.last (s0 + 1)) = f ⟨i, by omega⟩ ∧
    (∀ r : Fin (s0 + 1), G.Adj (leftCap f s0 i hs0 hi r.castSucc) (leftCap f s0 i hs0 hi r.succ)) ∧
    (∀ r : Fin (s0 + 1 + 1), 0 < r.val → r.val < s0 + 1 →
      ∃ idx : Fin (L + 1), leftCap f s0 i hs0 hi r = f idx ∧ idx.val < s0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp only [leftCap] at hab
    split_ifs at hab with ha1 hb1 hb1'
    · have := Fin.mk.inj (hfinj hab); exact Fin.ext (by omega)
    · have := Fin.mk.inj (hfinj hab); omega
    · have := Fin.mk.inj (hfinj hab); omega
    · exact Fin.ext (by omega)
  · dsimp only [leftCap]; rw [dif_pos (by simp)]; rfl
  · dsimp only [leftCap]; rw [dif_neg (by simp [Fin.last])]
  · intro r
    have hr := r.isLt
    dsimp only [leftCap]
    by_cases h1 : r.val + 1 ≤ s0
    · rw [dif_pos (by simp; omega), dif_pos (by simp [Fin.succ]; omega)]
      set p := s0 - (r.val + 1)
      have heq1 : (⟨s0 - r.castSucc.val, by omega⟩ : Fin (L + 1)) = (⟨p, by omega⟩ : Fin L).succ :=
        Fin.ext (by simp [Fin.succ, p]; omega)
      have heq2 : (⟨s0 - r.succ.val, by omega⟩ : Fin (L + 1)) = (⟨p, by omega⟩ : Fin L).castSucc :=
        Fin.ext (by simp [Fin.succ, p])
      rw [heq1, heq2]; exact (hfadj ⟨p, by omega⟩).symm
    · rw [dif_pos (by simp; omega), dif_neg (by simp [Fin.succ]; omega)]
      have heq1 : (⟨s0 - r.castSucc.val, by omega⟩ : Fin (L + 1)) = ⟨0, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [heq1]; exact h0i
  · intro r hr0 hrl
    dsimp only [leftCap]
    rw [dif_pos (by omega)]
    exact ⟨⟨s0 - r.val, by omega⟩, rfl, by dsimp; omega⟩

/-- Right cap `f j -> f L -> f (L - 1) -> ... -> f tlast` of length `L - tlast + 1`
(for `j < tlast <= L`, `f L ~ f j`). -/
def rightCap {V : Type*} {L : ℕ} (f : Fin (L + 1) → V) (j tlast : ℕ)
    (hjt : j < tlast) (ht : tlast ≤ L) : Fin (L - tlast + 1 + 1) → V :=
  fun r => if h : r.val = 0 then f ⟨j, by omega⟩ else f ⟨L - (r.val - 1), by omega⟩

theorem rightCap_spec {V : Type*} {G : SimpleGraph V} {L : ℕ}
    (f : Fin (L + 1) → V) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin L, G.Adj (f t.castSucc) (f t.succ))
    (j tlast : ℕ) (hjt : j < tlast) (ht : tlast ≤ L)
    (hLj : G.Adj (f ⟨L, by omega⟩) (f ⟨j, by omega⟩)) :
    Function.Injective (rightCap f j tlast hjt ht) ∧
    rightCap f j tlast hjt ht 0 = f ⟨j, by omega⟩ ∧
    rightCap f j tlast hjt ht (Fin.last (L - tlast + 1)) = f ⟨tlast, by omega⟩ ∧
    (∀ r : Fin (L - tlast + 1),
      G.Adj (rightCap f j tlast hjt ht r.castSucc) (rightCap f j tlast hjt ht r.succ)) ∧
    (∀ r : Fin (L - tlast + 1 + 1), 0 < r.val → r.val < L - tlast + 1 →
      ∃ idx : Fin (L + 1), rightCap f j tlast hjt ht r = f idx ∧ tlast < idx.val) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp only [rightCap] at hab
    split_ifs at hab with ha1 hb1 hb1'
    · exact Fin.ext (by omega)
    · have := Fin.mk.inj (hfinj hab); omega
    · have := Fin.mk.inj (hfinj hab); omega
    · have := Fin.mk.inj (hfinj hab); exact Fin.ext (by omega)
  · dsimp only [rightCap]; rw [dif_pos (by simp)]
  · dsimp only [rightCap]; rw [dif_neg (by simp [Fin.last])]; congr 1
    exact Fin.ext (by simp [Fin.last]; omega)
  · intro r
    have hr := r.isLt
    dsimp only [rightCap]
    by_cases h0 : r.val = 0
    · rw [dif_pos (by simp [h0]), dif_neg (by simp [Fin.succ])]
      have heq2 : (⟨L - (r.succ.val - 1), by omega⟩ : Fin (L + 1)) = ⟨L, by omega⟩ :=
        Fin.ext (by simp [Fin.succ, h0])
      rw [heq2]; exact hLj.symm
    · rw [dif_neg (by simp [h0]), dif_neg (by simp [Fin.succ])]
      set p := L - r.val
      have heq1 : (⟨L - (r.castSucc.val - 1), by omega⟩ : Fin (L + 1)) = (⟨p, by omega⟩ : Fin L).succ :=
        Fin.ext (by simp [Fin.succ, p]; omega)
      have heq2 : (⟨L - (r.succ.val - 1), by omega⟩ : Fin (L + 1)) = (⟨p, by omega⟩ : Fin L).castSucc :=
        Fin.ext (by simp [Fin.succ, p])
      rw [heq1, heq2]; exact (hfadj ⟨p, by omega⟩).symm
  · intro r hr0 hrl
    dsimp only [rightCap]
    rw [dif_neg (by omega)]
    exact ⟨⟨L - (r.val - 1), by omega⟩, rfl, by dsimp; omega⟩

/-- Inductive two-disjoint-path backbone along a minimal vine `vs` of length `m >= 2`. -/
theorem vine_two_paths {V : Type*} {G : SimpleGraph V} {L : ℕ}
    (f : Fin (L + 1) → V) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin L, G.Adj (f t.castSucc) (f t.succ))
    (vs : List (PathBridge G f)) (hm2 : 2 ≤ vs.length)
    (hstep : ∀ r (hr : r + 1 < vs.length), vs[r + 1].s < vs[r].t ∧ vs[r].t < vs[r + 1].t)
    (hskip : ∀ r (hr : r + 2 < vs.length), (vs[r]'(by omega)).t ≤ vs[r + 2].s)
    (hdisj_int : ∀ r1 r2 (hr1 : r1 < vs.length) (hr2 : r2 < vs.length), r1 < r2 →
      ∀ (i1 : Fin (vs[r1].len + 1)) (i2 : Fin (vs[r2].len + 1)),
        0 < i1.val → i1.val < vs[r1].len → 0 < i2.val → i2.val < vs[r2].len →
        vs[r1].pts i1 ≠ vs[r2].pts i2)
    (i : ℕ) (hi_gt : vs[0].s < i) (hi_le : i ≤ vs[1].s) :
    ∀ k (hk1 : 1 ≤ k) (hkm : k < vs.length),
      ∃ (lTop lBot : ℕ) (pTop : Fin (lTop + 1) → V) (pBot : Fin (lBot + 1) → V),
        Function.Injective pTop ∧ Function.Injective pBot ∧
        (∀ r : Fin lTop, G.Adj (pTop r.castSucc) (pTop r.succ)) ∧
        (∀ r : Fin lBot, G.Adj (pBot r.castSucc) (pBot r.succ)) ∧
        ((pTop 0 = f ⟨vs[0].s, by have := vs[0].hs; have := vs[0].ht; omega⟩ ∧
          pBot 0 = f ⟨i, by have := vs[1].hs; have := vs[1].ht; omega⟩) ∨
         (pTop 0 = f ⟨i, by have := vs[1].hs; have := vs[1].ht; omega⟩ ∧
          pBot 0 = f ⟨vs[0].s, by have := vs[0].hs; have := vs[0].ht; omega⟩)) ∧
        pTop (Fin.last lTop) = f ⟨(vs[k - 1]'(by omega)).t, by have := (vs[k - 1]'(by omega)).ht; omega⟩ ∧
        pBot (Fin.last lBot) = f ⟨vs[k].t, by have := vs[k].ht; omega⟩ ∧
        (∀ a b, pTop a ≠ pBot b) ∧
        (∀ x, (∃ a, pTop a = x) ∨ (∃ b, pBot b = x) →
          (∃ idx : Fin (L + 1), x = f idx ∧
            (idx.val = vs[0].s ∨ (i ≤ idx.val ∧ idx.val ≤ (vs[k - 1]'(by omega)).t) ∨
              idx.val = vs[k].t)) ∨
          (∃ r, r ≤ k ∧ ∃ hr : r < vs.length, ∃ u : Fin (vs[r].len + 1),
            0 < u.val ∧ u.val < vs[r].len ∧ x = vs[r].pts u)) ∧
        vs[1].s - i + (k + 1) ≤ lTop + lBot := by
  have ht_mono : ∀ a1 a2 (ha1 : a1 < vs.length) (ha2 : a2 < vs.length), a1 < a2 → vs[a1].t < vs[a2].t := by
    intro a1 a2
    induction a2 with
    | zero => intro _ _ h; omega
    | succ r ih =>
      intro ha1 ha2 hlt
      by_cases heq : a1 = r
      · subst heq; exact (hstep a1 ha2).2
      · exact lt_trans (ih ha1 (by omega) (by omega)) (hstep r ha2).2
  have hvs0_ht := vs[0].ht; have hvs0_hs := vs[0].hs
  have hvs1_ht := vs[1].ht; have hvs1_hs := vs[1].hs
  have h01 : vs[1].s < vs[0].t ∧ vs[0].t < vs[1].t := hstep 0 (by omega)
  intro k
  induction k with
  | zero => intro hk1; omega
  | succ k ih =>
    intro hk1 hkm
    by_cases hk0 : k = 0
    · -- Base case: k + 1 = 1 (bridges vs[0] and vs[1])
      subst hk0
      let seg1 := subPath f i vs[1].s hi_le (by omega)
      have hseg1_inj := subPath_injective hfinj i vs[1].s hi_le (by omega)
      have hseg1_adj := subPath_adj hfadj i vs[1].s hi_le (by omega)
      have hseg1_0 := subPath_zero f i vs[1].s hi_le (by omega)
      have hseg1_l := subPath_last f i vs[1].s hi_le (by omega)
      have hjoin1 : seg1 (Fin.last (vs[1].s - i)) = vs[1].pts 0 := by
        dsimp only [seg1]; rw [hseg1_l, vs[1].h0]
      have hdisj1 : ∀ (a : Fin (vs[1].s - i + 1)) (b : Fin (vs[1].len + 1)),
          a.val < vs[1].s - i → 0 < b.val → seg1 a ≠ vs[1].pts b := by
        intro a b ha hb hEq
        have hb_lt := b.isLt
        by_cases hbl : b.val < vs[1].len
        · exact vs[1].hint b hb hbl ⟨i + a.val, by omega⟩ hEq.symm
        · have hbeq : b = Fin.last vs[1].len := Fin.ext (by simp [Fin.last]; omega)
          rw [hbeq, vs[1].hlast] at hEq
          have := Fin.mk.inj (hfinj hEq); omega
      obtain ⟨pBot, hpBinj, hpB0, hpBl, hpBadj, hpBmem⟩ :=
        concat_disjoint_paths seg1 hseg1_inj hseg1_adj vs[1].pts vs[1].hinj vs[1].hadj hjoin1 hdisj1
      refine ⟨vs[0].len, vs[1].s - i + vs[1].len, vs[0].pts, pBot,
        vs[0].hinj, hpBinj, vs[0].hadj, hpBadj, Or.inl ⟨vs[0].h0, hpB0.trans hseg1_0⟩,
        vs[0].hlast, hpBl.trans vs[1].hlast, ?_, ?_, ?_⟩
      · -- Disjointness of vs[0].pts and pBot
        intro a b hab
        have ha_lt := a.isLt
        rcases hpBmem b with ⟨c, hc⟩ | ⟨c, hc⟩
        · rw [hc] at hab
          by_cases ha0 : a.val = 0
          · have : a = 0 := Fin.ext ha0; rw [this, vs[0].h0] at hab
            have := Fin.mk.inj (hfinj hab); omega
          · by_cases hal : a.val = vs[0].len
            · have : a = Fin.last vs[0].len := Fin.ext (by simp [Fin.last, hal])
              rw [this, vs[0].hlast] at hab
              have hc_lt := c.isLt
              have := Fin.mk.inj (hfinj hab); omega
            · exact vs[0].hint a (by omega) (by omega) ⟨i + c.val, by have := c.isLt; omega⟩ hab
        · rw [hc] at hab
          have hc_lt := c.isLt
          by_cases ha0 : a.val = 0
          · have : a = 0 := Fin.ext ha0; rw [this, vs[0].h0] at hab
            by_cases hc0 : c.val = 0
            · have : c = 0 := Fin.ext hc0; rw [this, vs[1].h0] at hab
              have := Fin.mk.inj (hfinj hab); omega
            · by_cases hcl : c.val = vs[1].len
              · have : c = Fin.last vs[1].len := Fin.ext (by simp [Fin.last, hcl])
                rw [this, vs[1].hlast] at hab
                have := Fin.mk.inj (hfinj hab); omega
              · exact vs[1].hint c (by omega) (by omega) ⟨vs[0].s, by omega⟩ hab.symm
          · by_cases hal : a.val = vs[0].len
            · have : a = Fin.last vs[0].len := Fin.ext (by simp [Fin.last, hal])
              rw [this, vs[0].hlast] at hab
              by_cases hc0 : c.val = 0
              · have : c = 0 := Fin.ext hc0; rw [this, vs[1].h0] at hab
                have := Fin.mk.inj (hfinj hab); omega
              · by_cases hcl : c.val = vs[1].len
                · have : c = Fin.last vs[1].len := Fin.ext (by simp [Fin.last, hcl])
                  rw [this, vs[1].hlast] at hab
                  have := Fin.mk.inj (hfinj hab); omega
                · exact vs[1].hint c (by omega) (by omega) ⟨vs[0].t, by omega⟩ hab.symm
            · by_cases hc0 : c.val = 0
              · have : c = 0 := Fin.ext hc0; rw [this, vs[1].h0] at hab
                exact vs[0].hint a (by omega) (by omega) ⟨vs[1].s, by omega⟩ hab
              · by_cases hcl : c.val = vs[1].len
                · have : c = Fin.last vs[1].len := Fin.ext (by simp [Fin.last, hcl])
                  rw [this, vs[1].hlast] at hab
                  exact vs[0].hint a (by omega) (by omega) ⟨vs[1].t, by omega⟩ hab
                · exact hdisj_int 0 1 (by omega) (by omega) (by omega) a c (by omega) (by omega) (by omega) (by omega) hab
      · -- Vertex-set invariant for k + 1 = 1
        intro x hx
        rcases hx with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · have ha_lt := a.isLt
          by_cases ha0 : a.val = 0
          · left; refine ⟨⟨vs[0].s, by omega⟩, ?_, Or.inl rfl⟩
            have : a = 0 := Fin.ext ha0; rw [this, vs[0].h0]
          · by_cases hal : a.val = vs[0].len
            · left; refine ⟨⟨vs[0].t, by omega⟩, ?_, Or.inr (Or.inl ⟨by dsimp; omega, le_rfl⟩)⟩
              have : a = Fin.last vs[0].len := Fin.ext (by simp [Fin.last, hal])
              rw [this, vs[0].hlast]
            · right; exact ⟨0, by omega, by omega, a, by omega, by omega, rfl⟩
        · rcases hpBmem b with ⟨c, hc⟩ | ⟨c, hc⟩
          · left; rw [hc]
            have hc_lt := c.isLt
            exact ⟨⟨i + c.val, by omega⟩, rfl, Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)⟩
          · rw [hc]; have hc_lt := c.isLt
            by_cases hc0 : c.val = 0
            · left; refine ⟨⟨vs[1].s, by omega⟩, ?_, Or.inr (Or.inl ⟨hi_le, by dsimp; change vs[1].s ≤ vs[0].t; omega⟩)⟩
              have : c = 0 := Fin.ext hc0; rw [this, vs[1].h0]
            · by_cases hcl : c.val = vs[1].len
              · left; refine ⟨⟨vs[1].t, by omega⟩, ?_, Or.inr (Or.inr rfl)⟩
                have : c = Fin.last vs[1].len := Fin.ext (by simp [Fin.last, hcl])
                rw [this, vs[1].hlast]
              · right; exact ⟨1, by omega, by omega, c, by omega, by omega, rfl⟩
      · have := vs[0].hlen; have := vs[1].hlen; omega
    · -- Inductive step: k >= 1 -> k + 1 (adding bridge vs[k + 1])
      obtain ⟨lTop, lBot, pTop, pBot, hpTinj, hpBinj, hpTadj, hpBadj, hstarts, hpTl, hpBl,
        hTBdisj, hTBmem, hlen_sum⟩ := ih (by omega) (by omega)
      have htk1_le_sk1 : (vs[k - 1]'(by omega)).t ≤ vs[k + 1].s := by
        have h := hskip (k - 1) (by omega)
        have heq : k - 1 + 2 = k + 1 := by omega
        simpa [heq] using h
      have hstep_k := hstep k hkm
      have hsk1_lt_tk : vs[k + 1].s < vs[k].t := hstep_k.1
      have htk_lt_tk1 : vs[k].t < vs[k + 1].t := hstep_k.2
      have htk1_lt_tk : (vs[k - 1]'(by omega)).t < vs[k].t := ht_mono (k - 1) k (by omega) (by omega) (by omega)
      have htk_ht := vs[k].ht
      have htk1_ht := vs[k + 1].ht
      have hi_le_tk1 : i ≤ (vs[k - 1]'(by omega)).t := by
        by_cases hk1_eq : k - 1 = 0
        · have : vs[k - 1]'(by omega) = vs[0] := by congr 1
          rw [this]; omega
        · have := ht_mono 0 (k - 1) (by omega) (by omega) (by omega); omega
      -- Build segBridge = subPath f vs[k-1].t vs[k+1].s ++ vs[k+1].pts
      let seg := subPath f (vs[k - 1]'(by omega)).t vs[k + 1].s htk1_le_sk1 (by omega)
      have hseg_inj := subPath_injective hfinj (vs[k - 1]'(by omega)).t vs[k + 1].s htk1_le_sk1 (by omega)
      have hseg_adj := subPath_adj hfadj (vs[k - 1]'(by omega)).t vs[k + 1].s htk1_le_sk1 (by omega)
      have hseg_0 := subPath_zero f (vs[k - 1]'(by omega)).t vs[k + 1].s htk1_le_sk1 (by omega)
      have hseg_l := subPath_last f (vs[k - 1]'(by omega)).t vs[k + 1].s htk1_le_sk1 (by omega)
      have hjoin_sb : seg (Fin.last (vs[k + 1].s - (vs[k - 1]'(by omega)).t)) = vs[k + 1].pts 0 := by
        dsimp only [seg]; rw [hseg_l, vs[k + 1].h0]
      have hdisj_sb : ∀ (a : Fin (vs[k + 1].s - (vs[k - 1]'(by omega)).t + 1))
          (b : Fin (vs[k + 1].len + 1)),
          a.val < vs[k + 1].s - (vs[k - 1]'(by omega)).t → 0 < b.val → seg a ≠ vs[k + 1].pts b := by
        intro a b ha hb hEq
        have hb_lt := b.isLt
        by_cases hbl : b.val < vs[k + 1].len
        · exact vs[k + 1].hint b hb hbl ⟨(vs[k - 1]'(by omega)).t + a.val, by omega⟩ hEq.symm
        · have : b = Fin.last vs[k + 1].len := Fin.ext (by simp [Fin.last]; omega)
          rw [this, vs[k + 1].hlast] at hEq
          have := Fin.mk.inj (hfinj hEq); omega
      obtain ⟨sb, hsb_inj, hsb_0, hsb_l, hsb_adj, hsb_mem⟩ :=
        concat_disjoint_paths seg hseg_inj hseg_adj vs[k + 1].pts vs[k + 1].hinj vs[k + 1].hadj
          hjoin_sb hdisj_sb
      -- Any vertex sb b with b.val > 0 is disjoint from ALL vertices of pTop and pBot!
      have hsb_fresh : ∀ (b : Fin (vs[k + 1].s - (vs[k - 1]'(by omega)).t + vs[k + 1].len + 1)),
          0 < b.val → ∀ x, (∃ a, pTop a = x) ∨ (∃ c, pBot c = x) → x ≠ sb b := by
        intro b hb x hx hxeq
        have hb_ne0 : sb b ≠ f ⟨(vs[k - 1]'(by omega)).t, by omega⟩ := by
          have hsb0_eq : sb 0 = f ⟨(vs[k - 1]'(by omega)).t, by omega⟩ := hsb_0.trans hseg_0
          rw [← hsb0_eq]; intro h
          have h0v : b.val = (0 : Fin _).val := congrArg Fin.val (hsb_inj h)
          rw [Fin.val_zero] at h0v; omega
        rcases hTBmem x hx with ⟨idx, hxf, hidx⟩ | ⟨r, hrk, hrv, u, hu0, hul, hxu⟩
        · rcases hsb_mem b with ⟨c, hc⟩ | ⟨c, hc⟩
          · rw [hc] at hxeq
            have hc_lt := c.isLt
            have hidx_eq : idx.val = (vs[k - 1]'(by omega)).t + c.val := Fin.mk.inj (hfinj (hxf.symm.trans hxeq))
            by_cases hc0 : c.val = 0
            · apply hb_ne0; rw [hc]; dsimp only [seg, subPath]; congr 1; exact Fin.ext (by dsimp; omega)
            · omega
          · rw [hc] at hxeq; have hc_lt := c.isLt
            by_cases hc0 : c.val = 0
            · have : c = 0 := Fin.ext hc0; rw [this, vs[k + 1].h0] at hxeq
              have hidx_eq : idx.val = vs[k + 1].s := Fin.mk.inj (hfinj (hxf.symm.trans hxeq))
              by_cases heq_t : vs[k + 1].s = (vs[k - 1]'(by omega)).t
              · apply hb_ne0; rw [hc, this, vs[k + 1].h0]; congr 1; exact Fin.ext heq_t
              · omega
            · by_cases hcl : c.val = vs[k + 1].len
              · have : c = Fin.last vs[k + 1].len := Fin.ext (by simp [Fin.last, hcl])
                rw [this, vs[k + 1].hlast] at hxeq
                have hidx_eq : idx.val = vs[k + 1].t := Fin.mk.inj (hfinj (hxf.symm.trans hxeq))
                omega
              · exact vs[k + 1].hint c (by omega) (by omega) idx (hxeq.symm.trans hxf)
        · rcases hsb_mem b with ⟨c, hc⟩ | ⟨c, hc⟩
          · rw [hc] at hxeq
            exact vs[r].hint u hu0 hul ⟨(vs[k - 1]'(by omega)).t + c.val, by have := c.isLt; omega⟩
              (hxu.symm.trans hxeq)
          · rw [hc] at hxeq; have hc_lt := c.isLt
            by_cases hc0 : c.val = 0
            · have : c = 0 := Fin.ext hc0; rw [this, vs[k + 1].h0] at hxeq
              exact vs[r].hint u hu0 hul ⟨vs[k + 1].s, by omega⟩ (hxu.symm.trans hxeq)
            · by_cases hcl : c.val = vs[k + 1].len
              · have : c = Fin.last vs[k + 1].len := Fin.ext (by simp [Fin.last, hcl])
                rw [this, vs[k + 1].hlast] at hxeq
                exact vs[r].hint u hu0 hul ⟨vs[k + 1].t, by omega⟩ (hxu.symm.trans hxeq)
              · exact hdisj_int r (k + 1) hrv hkm (by omega) u c hu0 hul (by omega) (by omega)
                  (hxu.symm.trans hxeq)
      have hjoin_pb : pTop (Fin.last lTop) = sb 0 := by rw [hpTl, hsb_0]; dsimp only [seg]; rw [hseg_0]
      have hdisj_pb : ∀ (a : Fin (lTop + 1))
          (b : Fin (vs[k + 1].s - (vs[k - 1]'(by omega)).t + vs[k + 1].len + 1)),
          a.val < lTop → 0 < b.val → pTop a ≠ sb b := fun a b _ hb =>
        hsb_fresh b hb (pTop a) (Or.inl ⟨a, rfl⟩)
      obtain ⟨pBot', hpB'inj, hpB'0, hpB'l, hpB'adj, hpB'mem⟩ :=
        concat_disjoint_paths pTop hpTinj hpTadj sb hsb_inj hsb_adj hjoin_pb hdisj_pb
      refine ⟨lBot, lTop + (vs[k + 1].s - (vs[k - 1]'(by omega)).t + vs[k + 1].len),
        pBot, pBot', hpBinj, hpB'inj, hpBadj, hpB'adj, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rcases hstarts with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, hpB'0.trans h1⟩
        · exact Or.inl ⟨h2, hpB'0.trans h1⟩
      · simpa using hpBl
      · exact hpB'l.trans (hsb_l.trans vs[k + 1].hlast)
      · intro a b hab
        rcases hpB'mem b with ⟨c, hc⟩ | ⟨c, hc⟩
        · rw [hc] at hab; exact hTBdisj c a hab.symm
        · rw [hc] at hab
          by_cases hc0 : c.val = 0
          · have : c = 0 := Fin.ext hc0
            rw [this, ← hjoin_pb] at hab
            exact hTBdisj (Fin.last lTop) a hab.symm
          · exact hsb_fresh c (by omega) (pBot a) (Or.inr ⟨a, rfl⟩) hab
      · intro x hx
        have hkm1_eq : (vs[k + 1 - 1]'(by omega)).t = vs[k].t := rfl
        rcases hx with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · rcases hTBmem (pBot a) (Or.inr ⟨a, rfl⟩) with ⟨idx, hxf, hidx⟩ | ⟨r, hrk, hrv, u, hu0, hul, hxu⟩
          · left; refine ⟨idx, hxf, ?_⟩
            rw [hkm1_eq]
            rcases hidx with h1 | ⟨h1, h2⟩ | h1
            · exact Or.inl h1
            · exact Or.inr (Or.inl ⟨h1, by omega⟩)
            · exact Or.inr (Or.inl ⟨by omega, le_of_eq h1⟩)
          · right; exact ⟨r, by omega, hrv, u, hu0, hul, hxu⟩
        · rcases hpB'mem b with ⟨c, hc⟩ | ⟨c, hc⟩
          · rw [hc]
            rcases hTBmem (pTop c) (Or.inl ⟨c, rfl⟩) with ⟨idx, hxf, hidx⟩ | ⟨r, hrk, hrv, u, hu0, hul, hxu⟩
            · left; refine ⟨idx, hxf, ?_⟩
              rw [hkm1_eq]
              rcases hidx with h1 | ⟨h1, h2⟩ | h1
              · exact Or.inl h1
              · exact Or.inr (Or.inl ⟨h1, by omega⟩)
              · exact Or.inr (Or.inl ⟨by omega, le_of_eq h1⟩)
            · right; exact ⟨r, by omega, hrv, u, hu0, hul, hxu⟩
          · rw [hc]
            rcases hsb_mem c with ⟨d, hd⟩ | ⟨d, hd⟩
            · left; rw [hd]; have hd_lt := d.isLt
              refine ⟨⟨(vs[k - 1]'(by omega)).t + d.val, by omega⟩, rfl, ?_⟩
              rw [hkm1_eq]; exact Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)
            · rw [hd]; have hd_lt := d.isLt
              by_cases hd0 : d.val = 0
              · left; refine ⟨⟨vs[k + 1].s, by omega⟩, ?_, ?_⟩
                · have : d = 0 := Fin.ext hd0; rw [this, vs[k + 1].h0]
                · rw [hkm1_eq]; exact Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)
              · by_cases hdl : d.val = vs[k + 1].len
                · left; refine ⟨⟨vs[k + 1].t, by omega⟩, ?_, Or.inr (Or.inr rfl)⟩
                  have : d = Fin.last vs[k + 1].len := Fin.ext (by simp [Fin.last, hdl])
                  rw [this, vs[k + 1].hlast]
                · right; exact ⟨k + 1, le_rfl, hkm, d, by omega, by omega, rfl⟩
      · have := vs[k + 1].hlen; omega


theorem isTwoConnected_mono {V : Type*} [Fintype V] {G G' : SimpleGraph V}
    (hle : G ≤ G') (h2c : IsTwoConnected G) : IsTwoConnected G' := by
  refine ⟨h2c.1, fun v => ?_⟩
  have hconn := h2c.2 v
  have : Nonempty ↑{u : V | u ≠ v} := hconn.nonempty
  refine SimpleGraph.Connected.mk (fun x y => ?_)
  obtain ⟨w⟩ := hconn.preconnected x y
  exact ⟨w.map (⟨id, fun h => hle h⟩ : G.induce {u | u ≠ v} →g G'.induce {u | u ≠ v})⟩

/-- If `G` has no `c`-cycle (`c >= 3`) but `addEdge G u v` (`u != v`, `¬ G.Adj u v`) does,
then `G` contains a simple path of length `c - 1` from `u` to `v`. -/
theorem exists_path_of_addEdge_cycle {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v : V}
    {c : ℕ} (hc3 : 3 ≤ c) (hnoG : ¬ (cycleGraph c ⊑ G))
    (hcyc : cycleGraph c ⊑ addEdge G u v) :
    ∃ f : Fin (c - 1 + 1) → V,
      Function.Injective f ∧ f 0 = u ∧ f (Fin.last (c - 1)) = v ∧
      ∀ i : Fin (c - 1), G.Adj (f i.castSucc) (f i.succ) := by
  have : NeZero c := ⟨by omega⟩
  obtain ⟨g, hginj, hgadj⟩ := exists_fin_adj_of_cycleGraph hc3 hcyc
  -- Not all edges of g lie in G (else cycleGraph c ⊑ G)!
  have hex_bad : ∃ r : Fin c, ¬ G.Adj (g r) (g (r + 1)) := by
    by_contra hall
    push Not at hall
    exact hnoG (cycleGraph_of_fin_adj hc3 g hginj hall)
  obtain ⟨r, hr_bad⟩ := hex_bad
  have hr_add := hgadj r
  rw [adj_addEdge] at hr_add
  have hr_uv : (g r = u ∧ g (r + 1) = v) ∨ (g r = v ∧ g (r + 1) = u) :=
    (hr_add.resolve_left hr_bad).1
  -- Every other edge (g a, g (a + 1)) for a != r lies in G!
  have hother : ∀ a : Fin c, a ≠ r → G.Adj (g a) (g (a + 1)) := by
    intro a ha
    have h1 := hgadj a
    rw [adj_addEdge] at h1
    rcases h1 with hG | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, _⟩
    · exact hG
    · exfalso
      rcases hr_uv with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
      · exact ha (hginj (h1.trans hr1.symm))
      · have heq1 : a = r + 1 := hginj (h1.trans hr2.symm)
        have heq2 : a + 1 = r := hginj (h2.trans hr1.symm)
        have h2steps : r + 1 + 1 = r := by rw [← heq1, heq2]
        have hzero : (1 : Fin c) + 1 = 0 := by
          have := add_left_cancel (a := r) (by simpa [add_assoc] using h2steps)
          exact this
        have hval : ((1 : Fin c) + 1).val = 2 := by
          have h1v : (1 : Fin c).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
          have hmod := fin_val_add_one (by omega : 2 ≤ c) (1 : Fin c)
          rw [hmod, if_pos (by omega), h1v]
        rw [hzero, Fin.val_zero] at hval; omega
    · exfalso
      rcases hr_uv with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
      · have heq1 : a = r + 1 := hginj (h1.trans hr2.symm)
        have heq2 : a + 1 = r := hginj (h2.trans hr1.symm)
        have h2steps : r + 1 + 1 = r := by rw [← heq1, heq2]
        have hzero : (1 : Fin c) + 1 = 0 := by
          have := add_left_cancel (a := r) (by simpa [add_assoc] using h2steps)
          exact this
        have hval : ((1 : Fin c) + 1).val = 2 := by
          have h1v : (1 : Fin c).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
          have hmod := fin_val_add_one (by omega : 2 ≤ c) (1 : Fin c)
          rw [hmod, if_pos (by omega), h1v]
        rw [hzero, Fin.val_zero] at hval; omega
      · exact ha (hginj (h1.trans hr1.symm))
  -- Build the (c - 1)-path from u to v!
  rcases hr_uv with ⟨hru, hrv⟩ | ⟨hrv, hru⟩
  · -- g r = u, g (r + 1) = v: walk backwards r, r - 1, ..., r - (c - 1) = r + 1
    let f : Fin (c - 1 + 1) → V := fun i => g (r - ⟨i.val, by have := i.isLt; omega⟩)
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · intro x y hxy
      have h1 := sub_right_injective (hginj hxy)
      exact Fin.ext (Fin.mk.inj h1)
    · dsimp only [f]
      have h0 : (⟨(0 : Fin (c - 1 + 1)).val, by omega⟩ : Fin c) = 0 := Fin.ext (by simp)
      rw [h0, sub_zero]; exact hru
    · dsimp only [f]
      have hl : r - ⟨(Fin.last (c - 1)).val, by simp [Fin.last]; omega⟩ = r + 1 := by
        rw [sub_eq_iff_eq_add, add_assoc]
        have h1v : (1 : Fin c).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
        have hmod := fin_val_add_one (by omega : 2 ≤ c) (⟨c - 1, by omega⟩ : Fin c)
        have heq : (1 : Fin c) + ⟨(Fin.last (c - 1)).val, by simp [Fin.last]; omega⟩ = 0 := by
          rw [add_comm]
          have : (⟨(Fin.last (c - 1)).val, by simp [Fin.last]; omega⟩ : Fin c) = ⟨c - 1, by omega⟩ :=
            Fin.ext (by simp [Fin.last])
          rw [this]
          apply Fin.ext
          rw [hmod, if_neg (by dsimp; omega), Fin.val_zero]
        rw [heq, add_zero]
      rw [hl]; exact hrv
    · intro i
      have hi := i.isLt
      dsimp only [f]
      set a : Fin c := r - ⟨i.succ.val, by simp [Fin.succ]; omega⟩
      have ha1 : a + 1 = r - ⟨i.castSucc.val, by simp; omega⟩ := by
        dsimp only [a]
        have hstep : (⟨i.succ.val, by simp [Fin.succ]; omega⟩ : Fin c) =
            ⟨i.castSucc.val, by simp; omega⟩ + 1 := by
          have hmod := fin_val_add_one (by omega : 2 ≤ c) (⟨i.castSucc.val, by simp; omega⟩ : Fin c)
          apply Fin.ext; rw [hmod, if_pos (by simp; omega)]; simp [Fin.succ]
        rw [hstep]; abel
      have hane : a ≠ r := by
        intro heq
        have h0 : (⟨i.succ.val, by simp [Fin.succ]; omega⟩ : Fin c) = 0 := by
          have := sub_eq_self.mp heq; exact this
        have h0v : i.succ.val = 0 := by
          have := congrArg Fin.val h0; simp at this
        simp [Fin.succ] at h0v
      rw [← ha1]
      exact (hother a hane).symm
  · -- g r = v, g (r + 1) = u: walk forwards r + 1, r + 2, ..., r + 1 + (c - 1) = r
    let f : Fin (c - 1 + 1) → V := fun i => g ((r + 1) + ⟨i.val, by have := i.isLt; omega⟩)
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · intro x y hxy
      have h1 := add_left_cancel (hginj hxy)
      exact Fin.ext (Fin.mk.inj h1)
    · dsimp only [f]
      have h0 : (⟨(0 : Fin (c - 1 + 1)).val, by omega⟩ : Fin c) = 0 := Fin.ext (by simp)
      rw [h0, add_zero]; exact hru
    · dsimp only [f]
      have hl : r + 1 + ⟨(Fin.last (c - 1)).val, by simp [Fin.last]; omega⟩ = r := by
        rw [add_assoc]
        have hmod := fin_val_add_one (by omega : 2 ≤ c) (⟨c - 1, by omega⟩ : Fin c)
        have heq : (1 : Fin c) + ⟨(Fin.last (c - 1)).val, by simp [Fin.last]; omega⟩ = 0 := by
          rw [add_comm]
          have : (⟨(Fin.last (c - 1)).val, by simp [Fin.last]; omega⟩ : Fin c) = ⟨c - 1, by omega⟩ :=
            Fin.ext (by simp [Fin.last])
          rw [this]
          apply Fin.ext
          rw [hmod, if_neg (by dsimp; omega), Fin.val_zero]
        rw [heq, add_zero]
      rw [hl]; exact hrv
    · intro i
      have hi := i.isLt
      dsimp only [f]
      set a : Fin c := (r + 1) + ⟨i.castSucc.val, by simp; omega⟩
      have ha1 : a + 1 = (r + 1) + ⟨i.succ.val, by simp [Fin.succ]; omega⟩ := by
        dsimp only [a]; rw [add_assoc]; congr 1
        have hmod := fin_val_add_one (by omega : 2 ≤ c) (⟨i.castSucc.val, by simp; omega⟩ : Fin c)
        apply Fin.ext; rw [hmod, if_pos (by simp; omega)]; simp [Fin.succ]
      have hane : a ≠ r := by
        intro heq
        have h1 : (1 : Fin c) + ⟨i.castSucc.val, by simp; omega⟩ = 0 := by
          have := add_left_cancel (a := r) (by simpa [a, add_assoc] using heq)
          exact this
        have hmod := fin_val_add_one (by omega : 2 ≤ c) (⟨i.castSucc.val, by simp; omega⟩ : Fin c)
        have hv : ((⟨i.castSucc.val, by simp; omega⟩ : Fin c) + 1).val = i.val + 1 := by
          rw [hmod, if_pos (by simp; omega)]; simp
        rw [add_comm] at h1
        rw [h1, Fin.val_zero] at hv; omega
      rw [← ha1]
      exact hother a hane




def gEG (m a b : ℕ) : ℕ :=
  if min a b ≤ m - 1 then a * b
  else if min a b ≤ 2 * m - 2 then (m - 1) * max a b + min a b - (m - 1)
  else (m - 1) * (a + b - (2 * m - 3))

lemma gEG_comm (m a b : ℕ) : gEG m a b = gEG m b a := by
  simp only [gEG, min_comm, max_comm, add_comm, mul_comm]

lemma gEG_le_mul {m : ℕ} (hm : 5 ≤ m) (a b : ℕ) : gEG m a b ≤ a * b := by
  simp only [gEG]
  split_ifs with h1 h2
  · exact le_rfl
  · have hprod : a * b = max a b * min a b := by
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab, min_eq_left hab, mul_comm]
      · rw [max_eq_left hba, min_eq_right hba]
    rw [hprod]
    set mx := max a b
    set mn := min a b
    have hmn_le : mn ≤ mx := min_le_max
    have hmn : m ≤ mn := by omega
    have h1' : (m - 1) * mx + mn ≤ mx * mn + (m - 1) := by
      clear h1 h2 hprod
      zify [show 1 ≤ m by omega] at hm hmn_le hmn ⊢
      nlinarith
    omega
  · have ha : 2 * m - 1 ≤ a := by omega
    have hb : 2 * m - 1 ≤ b := by omega
    clear h1 h2
    zify [show 2 * m - 3 ≤ a + b by omega, show 1 ≤ m by omega,
          show 1 ≤ 2 * m by omega, show 3 ≤ 2 * m by omega] at hm ha hb ⊢
    nlinarith

lemma gEG_mono_left {m a1 a2 b : ℕ} (hm : 5 ≤ m) (hle : a1 ≤ a2) :
    gEG m a1 b ≤ gEG m a2 b := by
  simp only [gEG]
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact Nat.mul_le_mul_right b hle
  · have ha1 : a1 ≤ m - 1 := by omega
    have hmul : a1 * b ≤ (m - 1) * b := Nat.mul_le_mul_right b ha1
    have hmul2 : (m - 1) * b ≤ (m - 1) * max a2 b := Nat.mul_le_mul_left (m - 1) (le_max_right a2 b)
    omega
  · have ha1 : a1 ≤ m - 1 := by omega
    have hb : 2 * m - 1 ≤ b := by omega
    have ha2 : 2 * m - 1 ≤ a2 := by omega
    clear h1 h2 h3 hle
    zify [show 2 * m - 3 ≤ a2 + b by omega, show 1 ≤ m by omega,
          show 1 ≤ 2 * m by omega, show 3 ≤ 2 * m by omega] at hm ha1 ha2 hb ⊢
    nlinarith
  · omega
  · have hmin : min a1 b ≤ min a2 b := min_le_min_right b hle
    have hmax : max a1 b ≤ max a2 b := max_le_max_right b hle
    have : (m - 1) * max a1 b + min a1 b ≤ (m - 1) * max a2 b + min a2 b :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hmax) hmin
    omega
  · have ha1 : a1 ≤ 2 * m - 2 := by omega
    have ha2 : 2 * m - 1 ≤ a2 := by omega
    have hb : 2 * m - 1 ≤ b := by omega
    rw [max_eq_right (by omega : a1 ≤ b), min_eq_left (by omega : a1 ≤ b)]
    clear h1 h4 h5 h6 hle
    have hge : m - 1 ≤ (m - 1) * b + a1 := by
      have : (m - 1) * 1 ≤ (m - 1) * b := Nat.mul_le_mul_left _ (by omega)
      omega
    zify [show 2 * m - 3 ≤ a2 + b by omega, hge, show 1 ≤ m by omega,
          show 1 ≤ 2 * m by omega, show 2 ≤ 2 * m by omega, show 3 ≤ 2 * m by omega] at hm ha1 ha2 hb ⊢
    nlinarith
  · omega
  · omega
  · clear h1 h4
    zify [show 2 * m - 3 ≤ a1 + b by omega, show 2 * m - 3 ≤ a2 + b by omega,
          show 1 ≤ m by omega, show 3 ≤ 2 * m by omega] at hm hle ⊢
    nlinarith

lemma gEG_mono {m a1 a2 b1 b2 : ℕ} (hm : 5 ≤ m) (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    gEG m a1 b1 ≤ gEG m a2 b2 := by
  calc gEG m a1 b1 ≤ gEG m a2 b1 := gEG_mono_left hm ha
    _ = gEG m b1 a2 := gEG_comm m a2 b1
    _ ≤ gEG m b2 a2 := gEG_mono_left hm hb
    _ = gEG m a2 b2 := gEG_comm m b2 a2

lemma gEG_eq_branch2 {m x y : ℕ} (hm : 5 ≤ m) (h1 : m ≤ min x y) (h2 : min x y ≤ 2 * m - 2) :
    gEG m x y = (m - 1) * max x y + min x y - (m - 1) := by
  simp only [gEG, if_neg (show ¬ min x y ≤ m - 1 by omega), if_pos h2]

lemma gEG_eq_branch3 {m x y : ℕ} (hm : 5 ≤ m) (h : 2 * m - 1 ≤ min x y) :
    gEG m x y = (m - 1) * (x + y - (2 * m - 3)) := by
  simp only [gEG, if_neg (show ¬ min x y ≤ m - 1 by omega), if_neg (show ¬ min x y ≤ 2 * m - 2 by omega)]

lemma gEG_le_sum_of_ge {m x y : ℕ} (hm : 5 ≤ m) (hx : m ≤ x) (hy : m ≤ y) :
    gEG m x y ≤ (m - 1) * (x + y - (m - 1)) := by
  simp only [gEG, if_neg (show ¬ min x y ≤ m - 1 by omega)]
  split_ifs with h2
  · have hsum : x + y = max x y + min x y := by
      rcases le_total x y with hxy | hyx
      · rw [max_eq_right hxy, min_eq_left hxy]; omega
      · rw [max_eq_left hyx, min_eq_right hyx]
    rw [hsum]
    set mx := max x y
    set mn := min x y
    have hmn : m ≤ mn := by omega
    have hge : m - 1 ≤ (m - 1) * mx + mn := by
      have : (m - 1) * 1 ≤ (m - 1) * mx := Nat.mul_le_mul_left _ (by omega)
      omega
    clear h2 hsum hx hy
    zify [hge, show m - 1 ≤ mx + mn by omega, show 1 ≤ m by omega] at hm hmn ⊢
    nlinarith
  · clear h2
    zify [show 2 * m - 3 ≤ x + y by omega, show m - 1 ≤ x + y by omega,
          show 1 ≤ m by omega, show 3 ≤ 2 * m by omega] at hm hx hy ⊢
    nlinarith

/-! Isolated fast `nlinarith` helpers for `gEG_superadd_cut` -/

private lemma cut_ba_1 {m a1 b1 a2 b2 : ℕ} (hm : 5 ≤ m) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2)
    (hb1 : b1 ≤ m - 1) (hb2 : b2 ≤ m - 1) :
    a1 * b1 + a2 * b2 + (m - 1) ≤ (m - 1) * (a1 + a2 - 1) + (b1 + b2) := by
  zify [show 1 ≤ a1 + a2 by omega, show 1 ≤ m by omega] at hm ha1 ha2 hb1 hb2 ⊢
  nlinarith

private lemma cut_ba_2 {m a1 b1 a2 b2 : ℕ} (hm : 5 ≤ m) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2)
    (hb1 : b1 ≤ m - 1) (ha2' : a2 ≤ m - 1) (hBge : m ≤ b1 + b2)
    (hBle : b1 + b2 ≤ 2 * m - 2) (hBA : b1 + b2 ≤ a1 + a2 - 1) :
    a1 * b1 + a2 * b2 + (m - 1) ≤ (m - 1) * (a1 + a2 - 1) + (b1 + b2) := by
  zify [show 1 ≤ a1 + a2 by omega, show 1 ≤ m by omega, show 2 ≤ 2 * m by omega] at hm ha1 ha2 hb1 ha2' hBge hBle hBA ⊢
  rcases le_total (a2 : ℤ) (a1 : ℤ) with hle | hle <;> nlinarith

private lemma cut_ba_3 {m a1 b1 a2 b2 : ℕ} (hm : 5 ≤ m) (ha1 : 1 ≤ a1)
    (hb1 : b1 ≤ m - 1) (ha2 : m ≤ a2) (hb2 : m ≤ b2)
    (hBle : b1 + b2 ≤ 2 * m - 2) (hBA : b1 + b2 ≤ a1 + a2 - 1) :
    a1 * b1 + ((m - 1) * max a2 b2 + min a2 b2 - (m - 1)) ≤
      (m - 1) * (a1 + a2 - 1) + (b1 + b2) - (m - 1) := by
  have hge1 : m - 1 ≤ (m - 1) * max a2 b2 + min a2 b2 := by
    have : (m - 1) * 1 ≤ (m - 1) * max a2 b2 := Nat.mul_le_mul_left _ (by omega)
    omega
  have hge2 : m - 1 ≤ (m - 1) * (a1 + a2 - 1) + (b1 + b2) := by
    have : (m - 1) * 1 ≤ (m - 1) * (a1 + a2 - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  rcases le_total a2 b2 with hab | hba
  · rw [max_eq_right hab, min_eq_left hab] at hge1 ⊢
    zify [hge1, hge2, show 1 ≤ a1 + a2 by omega, show 1 ≤ m by omega, show 2 ≤ 2 * m by omega] at hm ha1 hb1 ha2 hb2 hBle hBA hab ⊢
    nlinarith
  · rw [max_eq_left hba, min_eq_right hba] at hge1 ⊢
    zify [hge1, hge2, show 1 ≤ a1 + a2 by omega, show 1 ≤ m by omega, show 2 ≤ 2 * m by omega] at hm ha1 hb1 ha2 hb2 hBle hBA hba ⊢
    nlinarith

private lemma cut_ba_5 {m a1 b1 a2 b2 : ℕ} (hm : 5 ≤ m) (ha1 : a1 ≤ m - 1) (ha2 : a2 ≤ m - 1)
    (hBge : m ≤ b1 + b2) (hBA : b1 + b2 ≤ a1 + a2 - 1) :
    a1 * b1 + a2 * b2 + (m - 1) ≤ (m - 1) * (a1 + a2 - 1) + (b1 + b2) := by
  zify [show 1 ≤ a1 + a2 by omega, show 1 ≤ m by omega] at hm ha1 ha2 hBge hBA ⊢
  nlinarith

private lemma cut_ba_6 {m a1 b1 a2 b2 : ℕ} (hm : 5 ≤ m) (ha1 : 1 ≤ a1)
    (ha1' : a1 ≤ m - 1) (ha2 : m ≤ a2) (hb2 : m ≤ b2)
    (hBle : b1 + b2 ≤ 2 * m - 2) (hBA : b1 + b2 ≤ a1 + a2 - 1) :
    a1 * b1 + ((m - 1) * max a2 b2 + min a2 b2 - (m - 1)) ≤
      (m - 1) * (a1 + a2 - 1) + (b1 + b2) - (m - 1) := by
  have hge1 : m - 1 ≤ (m - 1) * max a2 b2 + min a2 b2 := by
    have : (m - 1) * 1 ≤ (m - 1) * max a2 b2 := Nat.mul_le_mul_left _ (by omega)
    omega
  have hge2 : m - 1 ≤ (m - 1) * (a1 + a2 - 1) + (b1 + b2) := by
    have : (m - 1) * 1 ≤ (m - 1) * (a1 + a2 - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  rcases le_total a2 b2 with hab | hba
  · rw [max_eq_right hab, min_eq_left hab] at hge1 ⊢
    zify [hge1, hge2, show 1 ≤ a1 + a2 by omega, show 1 ≤ m by omega, show 2 ≤ 2 * m by omega] at hm ha1 ha1' ha2 hb2 hBle hBA hab ⊢
    nlinarith
  · rw [max_eq_left hba, min_eq_right hba] at hge1 ⊢
    zify [hge1, hge2, show 1 ≤ a1 + a2 by omega, show 1 ≤ m by omega, show 2 ≤ 2 * m by omega] at hm ha1 ha1' ha2 hb2 hBle hBA hba ⊢
    nlinarith

private lemma cut_ab_1 {m a1 b1 a2 b2 : ℕ} (hm : 5 ≤ m) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2)
    (hb1 : b1 ≤ m - 1) (hb2 : b2 ≤ m - 1) (hAB : a1 + a2 - 1 ≤ b1 + b2) :
    a1 * b1 + a2 * b2 + (m - 1) ≤ (m - 1) * (b1 + b2) + (a1 + a2 - 1) := by
  zify [show 1 ≤ a1 + a2 by omega, show 1 ≤ m by omega] at hm ha1 ha2 hb1 hb2 hAB ⊢
  nlinarith

private lemma cut_ab_2 {m a1 b1 a2 b2 : ℕ} (hm : 5 ≤ m) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2)
    (hb1 : b1 ≤ m - 1) (ha2' : a2 ≤ m - 1) (hAge : m ≤ a1 + a2 - 1)
    (hAle : a1 + a2 - 1 ≤ 2 * m - 2) (hAB : a1 + a2 - 1 ≤ b1 + b2) :
    a1 * b1 + a2 * b2 + (m - 1) ≤ (m - 1) * (b1 + b2) + (a1 + a2 - 1) := by
  zify [show 1 ≤ a1 + a2 by omega, show 1 ≤ m by omega, show 2 ≤ 2 * m by omega] at hm ha1 ha2 hb1 ha2' hAge hAle hAB ⊢
  rcases le_total (a1 : ℤ) ((m : ℤ) - 1) with hle | hle <;> nlinarith

private lemma cut_ab_5 {m a1 b1 a2 b2 : ℕ} (hm : 5 ≤ m) (ha1 : a1 ≤ m - 1) (ha2 : a2 ≤ m - 1)
    (hAge : m ≤ a1 + a2 - 1) :
    a1 * b1 + a2 * b2 + (m - 1) ≤ (m - 1) * (b1 + b2) + (a1 + a2 - 1) := by
  zify [show 1 ≤ a1 + a2 by omega, show 1 ≤ m by omega] at hm ha1 ha2 hAge ⊢
  nlinarith

private lemma cut_ab_6 {m a1 b1 a2 b2 : ℕ} (hm : 5 ≤ m) (ha1 : 1 ≤ a1)
    (ha1' : a1 ≤ m - 1) (ha2 : m ≤ a2) (hb2 : m ≤ b2)
    (hAle : a1 + a2 - 1 ≤ 2 * m - 2) (hAB : a1 + a2 - 1 ≤ b1 + b2) :
    a1 * b1 + ((m - 1) * max a2 b2 + min a2 b2 - (m - 1)) ≤
      (m - 1) * (b1 + b2) + (a1 + a2 - 1) - (m - 1) := by
  have hge1 : m - 1 ≤ (m - 1) * max a2 b2 + min a2 b2 := by
    have : (m - 1) * 1 ≤ (m - 1) * max a2 b2 := Nat.mul_le_mul_left _ (by omega)
    omega
  have hge2 : m - 1 ≤ (m - 1) * (b1 + b2) + (a1 + a2 - 1) := by
    have : (m - 1) * 1 ≤ (m - 1) * (b1 + b2) := Nat.mul_le_mul_left _ (by omega)
    omega
  rcases le_total a2 b2 with hab | hba
  · rw [max_eq_right hab, min_eq_left hab] at hge1 ⊢
    zify [hge1, hge2, show 1 ≤ a1 + a2 by omega, show 1 ≤ m by omega, show 2 ≤ 2 * m by omega] at hm ha1 ha1' ha2 hb2 hAle hAB hab ⊢
    nlinarith
  · rw [max_eq_left hba, min_eq_right hba] at hge1 ⊢
    zify [hge1, hge2, show 1 ≤ a1 + a2 by omega, show 1 ≤ m by omega, show 2 ≤ 2 * m by omega] at hm ha1 ha1' ha2 hb2 hAle hAB hba ⊢
    nlinarith

private lemma cut_c3_ba {m a1 b1 a2 b2 : ℕ} (hm : 5 ≤ m) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2)
    (hb1 : b1 ≤ m - 1) (ha2' : a2 ≤ m - 1)
    (hA : 2 * m - 1 ≤ a1 + a2 - 1) (hB : 2 * m - 1 ≤ b1 + b2) :
    a1 * b1 + a2 * b2 ≤ (m - 1) * (a1 + a2 - 1 + (b1 + b2) - (2 * m - 3)) := by
  zify [show 1 ≤ a1 + a2 by omega, show 2 * m - 3 ≤ a1 + a2 - 1 + (b1 + b2) by omega,
        show 1 ≤ m by omega, show 1 ≤ 2 * m by omega, show 3 ≤ 2 * m by omega] at hm ha1 ha2 hb1 ha2' hA hB ⊢
  nlinarith

private lemma cut_c3_mul_b3 {m a1 b1 a2 b2 : ℕ} (hm : 5 ≤ m) (ha1 : 1 ≤ a1)
    (hmin1 : min a1 b1 ≤ m - 1) (hA : 2 * m - 1 ≤ a1 + a2 - 1) (hB : 2 * m - 1 ≤ b1 + b2)
    (h2 : 2 * m - 3 ≤ a2 + b2) :
    a1 * b1 + (m - 1) * (a2 + b2 - (2 * m - 3)) ≤
      (m - 1) * (a1 + a2 - 1 + (b1 + b2) - (2 * m - 3)) := by
  rcases le_total a1 b1 with hab | hba
  · have ha1' : a1 ≤ m - 1 := by omega
    zify [show 1 ≤ a1 + a2 by omega, h2, show 2 * m - 3 ≤ a1 + a2 - 1 + (b1 + b2) by omega,
          show 1 ≤ m by omega, show 1 ≤ 2 * m by omega, show 3 ≤ 2 * m by omega] at hm ha1 ha1' hA hB hab ⊢
    nlinarith
  · have hb1' : b1 ≤ m - 1 := by omega
    zify [show 1 ≤ a1 + a2 by omega, h2, show 2 * m - 3 ≤ a1 + a2 - 1 + (b1 + b2) by omega,
          show 1 ≤ m by omega, show 1 ≤ 2 * m by omega, show 3 ≤ 2 * m by omega] at hm ha1 hb1' hA hB hba ⊢
    nlinarith

private lemma cut_c3_mul_b2 {m a1 b1 a2 b2 : ℕ} (hm : 5 ≤ m) (ha1 : 1 ≤ a1)
    (hmin1 : min a1 b1 ≤ m - 1) (ha2 : m ≤ a2) (hb2 : m ≤ b2)
    (hmin2 : min a2 b2 ≤ 2 * m - 2)
    (hA : 2 * m - 1 ≤ a1 + a2 - 1) (hB : 2 * m - 1 ≤ b1 + b2) :
    a1 * b1 + ((m - 1) * max a2 b2 + min a2 b2 - (m - 1)) ≤
      (m - 1) * (a1 + a2 - 1 + (b1 + b2) - (2 * m - 3)) := by
  have hge1 : m - 1 ≤ (m - 1) * max a2 b2 + min a2 b2 := by
    have : (m - 1) * 1 ≤ (m - 1) * max a2 b2 := Nat.mul_le_mul_left _ (by omega)
    omega
  rcases le_total a2 b2 with hab2 | hba2
  · rw [max_eq_right hab2, min_eq_left hab2] at hge1 ⊢; rw [min_eq_left hab2] at hmin2
    rcases le_total a1 b1 with hab1 | hba1
    · have ha1' : a1 ≤ m - 1 := by omega
      zify [hge1, show 1 ≤ a1 + a2 by omega, show 2 * m - 3 ≤ a1 + a2 - 1 + (b1 + b2) by omega,
            show 1 ≤ m by omega, show 1 ≤ 2 * m by omega, show 2 ≤ 2 * m by omega, show 3 ≤ 2 * m by omega] at hm ha1 ha1' ha2 hb2 hmin2 hA hB hab2 ⊢
      nlinarith
    · have hb1' : b1 ≤ m - 1 := by omega
      zify [hge1, show 1 ≤ a1 + a2 by omega, show 2 * m - 3 ≤ a1 + a2 - 1 + (b1 + b2) by omega,
            show 1 ≤ m by omega, show 1 ≤ 2 * m by omega, show 2 ≤ 2 * m by omega, show 3 ≤ 2 * m by omega] at hm ha1 hb1' ha2 hb2 hmin2 hA hB hab2 ⊢
      rcases eq_or_lt_of_le (Nat.zero_le b1) with hb0 | hbpos
      · have : (b1 : ℤ) = 0 := by omega
        nlinarith
      · have : (1 : ℤ) ≤ b1 := by omega
        nlinarith
  · rw [max_eq_left hba2, min_eq_right hba2] at hge1 ⊢; rw [min_eq_right hba2] at hmin2
    rcases le_total a1 b1 with hab1 | hba1
    · have ha1' : a1 ≤ m - 1 := by omega
      zify [hge1, show 1 ≤ a1 + a2 by omega, show 2 * m - 3 ≤ a1 + a2 - 1 + (b1 + b2) by omega,
            show 1 ≤ m by omega, show 1 ≤ 2 * m by omega, show 2 ≤ 2 * m by omega, show 3 ≤ 2 * m by omega] at hm ha1 ha1' ha2 hb2 hmin2 hA hB hba2 ⊢
      nlinarith
    · have hb1' : b1 ≤ m - 1 := by omega
      zify [hge1, show 1 ≤ a1 + a2 by omega, show 2 * m - 3 ≤ a1 + a2 - 1 + (b1 + b2) by omega,
            show 1 ≤ m by omega, show 1 ≤ 2 * m by omega, show 2 ≤ 2 * m by omega, show 3 ≤ 2 * m by omega] at hm ha1 hb1' ha2 hb2 hmin2 hA hB hba2 ⊢
      nlinarith

private lemma cut_c3_gg {m a1 b1 a2 b2 : ℕ} (hm : 5 ≤ m) (ha1 : m ≤ a1) (hb1 : m ≤ b1)
    (ha2 : m ≤ a2) (hb2 : m ≤ b2) :
    (m - 1) * (a1 + b1 - (m - 1)) + (m - 1) * (a2 + b2 - (m - 1)) ≤
      (m - 1) * (a1 + a2 - 1 + (b1 + b2) - (2 * m - 3)) := by
  zify [show 1 ≤ a1 + a2 by omega, show m - 1 ≤ a1 + b1 by omega, show m - 1 ≤ a2 + b2 by omega,
        show 2 * m - 3 ≤ a1 + a2 - 1 + (b1 + b2) by omega,
        show 1 ≤ m by omega, show 3 ≤ 2 * m by omega] at hm ha1 hb1 ha2 hb2 ⊢
  nlinarith

lemma gEG_superadd_cut {m a1 b1 a2 b2 : ℕ} (hm : 5 ≤ m) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) :
    gEG m a1 b1 + gEG m a2 b2 ≤ gEG m (a1 + a2 - 1) (b1 + b2) := by
  by_cases hAB1 : min (a1 + a2 - 1) (b1 + b2) ≤ m - 1
  · have h1 := gEG_le_mul hm a1 b1
    have h2 := gEG_le_mul hm a2 b2
    rw [show gEG m (a1 + a2 - 1) (b1 + b2) = (a1 + a2 - 1) * (b1 + b2) by simp only [gEG, if_pos hAB1]]
    have hprod : a1 * b1 + a2 * b2 ≤ (a1 + a2 - 1) * (b1 + b2) := by
      zify [show 1 ≤ a1 + a2 by omega] at ha1 ha2 ⊢; nlinarith
    omega
  · have hA_ge : m ≤ a1 + a2 - 1 := by omega
    have hB_ge : m ≤ b1 + b2 := by omega
    by_cases hAB2 : min (a1 + a2 - 1) (b1 + b2) ≤ 2 * m - 2
    · rw [show gEG m (a1 + a2 - 1) (b1 + b2) =
            (m - 1) * max (a1 + a2 - 1) (b1 + b2) + min (a1 + a2 - 1) (b1 + b2) - (m - 1) by
            simp only [gEG, if_neg hAB1, if_pos hAB2]]
      rcases le_total (b1 + b2) (a1 + a2 - 1) with hBA | hAB_le
      · rw [max_eq_left hBA, min_eq_right hBA]
        have hBle : b1 + b2 ≤ 2 * m - 2 := by omega
        by_cases hb1 : b1 ≤ m - 1
        · by_cases hb2 : b2 ≤ m - 1
          · have := cut_ba_1 hm ha1 ha2 hb1 hb2
            have h1 := gEG_le_mul hm a1 b1; have h2 := gEG_le_mul hm a2 b2; omega
          · by_cases ha2' : a2 ≤ m - 1
            · have := cut_ba_2 hm ha1 ha2 hb1 ha2' hB_ge hBle hBA
              have h1 := gEG_le_mul hm a1 b1; have h2 := gEG_le_mul hm a2 b2; omega
            · have h1 := gEG_le_mul hm a1 b1
              have h2 : gEG m a2 b2 = (m - 1) * max a2 b2 + min a2 b2 - (m - 1) :=
                gEG_eq_branch2 hm (by omega) (by omega)
              have h3 := cut_ba_3 (a1 := a1) (b1 := b1) (a2 := a2) (b2 := b2)
                hm ha1 hb1 (by omega) (by omega) hBle hBA
              omega
        · by_cases ha1' : a1 ≤ m - 1
          · by_cases hb2 : b2 ≤ m - 1
            · have h3 := cut_ba_2 (a1 := a2) (b1 := b2) (a2 := a1) (b2 := b1)
                hm ha2 ha1 hb2 ha1' (by omega) (by omega) (by omega)
              rw [show a2 + a1 - 1 = a1 + a2 - 1 by omega, show b2 + b1 = b1 + b2 by omega] at h3
              have h1 := gEG_le_mul hm a1 b1; have h2 := gEG_le_mul hm a2 b2; omega
            · by_cases ha2' : a2 ≤ m - 1
              · have := cut_ba_5 hm ha1' ha2' hB_ge hBA
                have h1 := gEG_le_mul hm a1 b1; have h2 := gEG_le_mul hm a2 b2; omega
              · have h1 := gEG_le_mul hm a1 b1
                have h2 : gEG m a2 b2 = (m - 1) * max a2 b2 + min a2 b2 - (m - 1) :=
                  gEG_eq_branch2 hm (by omega) (by omega)
                have h3 := cut_ba_6 (a1 := a1) (b1 := b1) (a2 := a2) (b2 := b2)
                  hm ha1 ha1' (by omega) (by omega) hBle hBA
                omega
          · have hb2 : b2 ≤ m - 1 := by omega
            have h1 : gEG m a1 b1 = (m - 1) * max a1 b1 + min a1 b1 - (m - 1) :=
              gEG_eq_branch2 hm (by omega) (by omega)
            have h2 := gEG_le_mul hm a2 b2
            have h3 := cut_ba_3 (a1 := a2) (b1 := b2) (a2 := a1) (b2 := b1)
              hm ha2 hb2 (by omega) (by omega) (by omega) (by omega)
            rw [show a2 + a1 - 1 = a1 + a2 - 1 by omega, show b2 + b1 = b1 + b2 by omega] at h3
            omega
      · rw [max_eq_right hAB_le, min_eq_left hAB_le]
        have hAle : a1 + a2 - 1 ≤ 2 * m - 2 := by omega
        by_cases hb1 : b1 ≤ m - 1
        · by_cases hb2 : b2 ≤ m - 1
          · have := cut_ab_1 hm ha1 ha2 hb1 hb2 hAB_le
            have h1 := gEG_le_mul hm a1 b1; have h2 := gEG_le_mul hm a2 b2; omega
          · by_cases ha2' : a2 ≤ m - 1
            · have := cut_ab_2 hm ha1 ha2 hb1 ha2' hA_ge hAle hAB_le
              have h1 := gEG_le_mul hm a1 b1; have h2 := gEG_le_mul hm a2 b2; omega
            · have h1 := gEG_le_mul hm a1 b1
              have h2 : gEG m a2 b2 = (m - 1) * max a2 b2 + min a2 b2 - (m - 1) :=
                gEG_eq_branch2 hm (by omega) (by omega)
              have h3 := cut_ab_6 (a1 := a1) (b1 := b1) (a2 := a2) (b2 := b2)
                hm ha1 (by omega : a1 ≤ m - 1) (by omega) (by omega) hAle hAB_le
              omega
        · by_cases ha1' : a1 ≤ m - 1
          · by_cases hb2 : b2 ≤ m - 1
            · have h3 := cut_ab_2 (a1 := a2) (b1 := b2) (a2 := a1) (b2 := b1)
                hm ha2 ha1 hb2 ha1' (by omega) (by omega) (by omega)
              rw [show a2 + a1 - 1 = a1 + a2 - 1 by omega, show b2 + b1 = b1 + b2 by omega] at h3
              have h1 := gEG_le_mul hm a1 b1; have h2 := gEG_le_mul hm a2 b2; omega
            · by_cases ha2' : a2 ≤ m - 1
              · have := cut_ab_5 (b1 := b1) (b2 := b2) hm ha1' ha2' hA_ge
                have h1 := gEG_le_mul hm a1 b1; have h2 := gEG_le_mul hm a2 b2; omega
              · have h1 := gEG_le_mul hm a1 b1
                have h2 : gEG m a2 b2 = (m - 1) * max a2 b2 + min a2 b2 - (m - 1) :=
                  gEG_eq_branch2 hm (by omega) (by omega)
                have h3 := cut_ab_6 (a1 := a1) (b1 := b1) (a2 := a2) (b2 := b2)
                  hm ha1 ha1' (by omega) (by omega) hAle hAB_le
                omega
          · have h1 : gEG m a1 b1 = (m - 1) * max a1 b1 + min a1 b1 - (m - 1) :=
              gEG_eq_branch2 hm (by omega) (by omega)
            have h2 := gEG_le_mul hm a2 b2
            have h3 := cut_ab_6 (a1 := a2) (b1 := b2) (a2 := a1) (b2 := b1)
              hm ha2 (by omega : a2 ≤ m - 1) (by omega) (by omega) (by omega) (by omega)
            rw [show a2 + a1 - 1 = a1 + a2 - 1 by omega, show b2 + b1 = b1 + b2 by omega] at h3
            omega
    · rw [show gEG m (a1 + a2 - 1) (b1 + b2) = (m - 1) * (a1 + a2 - 1 + (b1 + b2) - (2 * m - 3)) by
            simp only [gEG, if_neg hAB1, if_neg hAB2]]
      have hA2 : 2 * m - 1 ≤ a1 + a2 - 1 := by omega
      have hB2 : 2 * m - 1 ≤ b1 + b2 := by omega
      by_cases h1sm : min a1 b1 ≤ m - 1
      · by_cases h2sm : min a2 b2 ≤ m - 1
        · have h1 := gEG_le_mul hm a1 b1; have h2 := gEG_le_mul hm a2 b2
          by_cases hb1 : b1 ≤ m - 1
          · by_cases hb2 : b2 ≤ m - 1
            · omega
            · have ha2' : a2 ≤ m - 1 := by omega
              have h3 := cut_c3_ba (a1 := a1) (b1 := b1) (a2 := a2) (b2 := b2)
                hm ha1 ha2 hb1 ha2' hA2 hB2; omega
          · have ha1' : a1 ≤ m - 1 := by omega
            by_cases hb2 : b2 ≤ m - 1
            · have h3 := cut_c3_ba (a1 := a2) (b1 := b2) (a2 := a1) (b2 := b1)
                hm ha2 ha1 hb2 ha1' (by omega) (by omega)
              rw [show a2 + a1 - 1 + (b2 + b1) = a1 + a2 - 1 + (b1 + b2) by omega] at h3; omega
            · omega
        · have h1 := gEG_le_mul hm a1 b1
          by_cases h2mid : min a2 b2 ≤ 2 * m - 2
          · have h2 : gEG m a2 b2 = (m - 1) * max a2 b2 + min a2 b2 - (m - 1) :=
              gEG_eq_branch2 hm (by omega) h2mid
            have h3 := cut_c3_mul_b2 (a1 := a1) (b1 := b1) (a2 := a2) (b2 := b2)
              hm ha1 h1sm (by omega) (by omega) h2mid hA2 hB2; omega
          · have h2 : gEG m a2 b2 = (m - 1) * (a2 + b2 - (2 * m - 3)) :=
              gEG_eq_branch3 hm (by omega)
            have h3 := cut_c3_mul_b3 (a1 := a1) (b1 := b1) (a2 := a2) (b2 := b2)
              hm ha1 h1sm hA2 hB2 (by omega); omega
      · by_cases h2sm : min a2 b2 ≤ m - 1
        · have h2 := gEG_le_mul hm a2 b2
          by_cases h1mid : min a1 b1 ≤ 2 * m - 2
          · have h1 : gEG m a1 b1 = (m - 1) * max a1 b1 + min a1 b1 - (m - 1) :=
              gEG_eq_branch2 hm (by omega) h1mid
            have h3 := cut_c3_mul_b2 (a1 := a2) (b1 := b2) (a2 := a1) (b2 := b1)
              hm ha2 h2sm (by omega) (by omega) h1mid (by omega) (by omega)
            rw [show a2 + a1 - 1 + (b2 + b1) = a1 + a2 - 1 + (b1 + b2) by omega] at h3; omega
          · have h1 : gEG m a1 b1 = (m - 1) * (a1 + b1 - (2 * m - 3)) :=
              gEG_eq_branch3 hm (by omega)
            have h3 := cut_c3_mul_b3 (a1 := a2) (b1 := b2) (a2 := a1) (b2 := b1)
              hm ha2 h2sm (by omega) (by omega) (by omega)
            rw [show a2 + a1 - 1 + (b2 + b1) = a1 + a2 - 1 + (b1 + b2) by omega] at h3; omega
        · have h1 := gEG_le_sum_of_ge hm (by omega : m ≤ a1) (by omega : m ≤ b1)
          have h2 := gEG_le_sum_of_ge hm (by omega : m ≤ a2) (by omega : m ≤ b2)
          have h3 := cut_c3_gg (a1 := a1) (b1 := b1) (a2 := a2) (b2 := b2)
            hm (by omega) (by omega) (by omega) (by omega)
          omega

lemma gEG_superadd_disjoint {m a1 b1 a2 b2 : ℕ} (hm : 5 ≤ m) :
    gEG m a1 b1 + gEG m a2 b2 ≤ gEG m (a1 + a2) (b1 + b2) := by
  by_cases ha1 : a1 = 0
  · subst ha1
    have h0 : gEG m 0 b1 = 0 := by simp [gEG]
    rw [h0, zero_add, zero_add]
    exact gEG_mono hm le_rfl (by omega)
  · by_cases ha2 : a2 = 0
    · subst ha2
      have h0 : gEG m 0 b2 = 0 := by simp [gEG]
      rw [h0, add_zero, add_zero]
      exact gEG_mono hm le_rfl (by omega)
    · calc gEG m a1 b1 + gEG m a2 b2
          ≤ gEG m (a1 + a2 - 1) (b1 + b2) := gEG_superadd_cut hm (by omega) (by omega)
        _ ≤ gEG m (a1 + a2) (b1 + b2) := gEG_mono_left hm (by omega)



/-! ### Section A: Bipartite Graph API & Edge Counting -/

def IsBip {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) : Prop :=
  ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)

noncomputable def bipEdges {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) : ℕ :=
  (Finset.univ.filter fun p : Fin a × Fin b => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card

noncomputable def bipEdgesSub {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (SA : Finset (Fin a)) (SY : Finset (Fin b)) : ℕ :=
  ((SA ×ˢ SY).filter fun p : Fin a × Fin b => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card

noncomputable def degA {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) (SY : Finset (Fin b)) (x : Fin a) : ℕ :=
  (SY.filter fun y : Fin b => G.Adj (Sum.inl x) (Sum.inr y)).card

noncomputable def degY {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) (SA : Finset (Fin a)) (y : Fin b) : ℕ :=
  (SA.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y)).card

lemma bipEdgesSub_univ {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) :
    bipEdgesSub G Finset.univ Finset.univ = bipEdges G := by
  simp only [bipEdgesSub, bipEdges, Finset.univ_product_univ]

lemma bipEdges_le_mul {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) :
    bipEdges G ≤ a * b := by
  calc bipEdges G ≤ (Finset.univ : Finset (Fin a × Fin b)).card := Finset.card_filter_le _ _
    _ = a * b := by simp

lemma bipEdgesSub_le_mul {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (SA : Finset (Fin a)) (SY : Finset (Fin b)) :
    bipEdgesSub G SA SY ≤ SA.card * SY.card := by
  calc bipEdgesSub G SA SY ≤ (SA ×ˢ SY).card := Finset.card_filter_le _ _
    _ = SA.card * SY.card := Finset.card_product SA SY

lemma bipEdgesSub_eq_sum_degA {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (SA : Finset (Fin a)) (SY : Finset (Fin b)) :
    bipEdgesSub G SA SY = ∑ x ∈ SA, degA G SY x := by
  unfold bipEdgesSub degA
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact Finset.mem_sigma.mpr ⟨hp.1.1, Finset.mem_filter.mpr ⟨hp.1.2, hp.2⟩⟩
  · intro p1 _ p2 _ heq
    have h1 : p1.1 = p2.1 := congrArg Sigma.fst heq
    have h2 : p1.2 = p2.2 := by simpa using congrArg Sigma.snd heq
    exact Prod.ext h1 h2
  · intro q hq
    rw [Finset.mem_sigma, Finset.mem_filter] at hq
    exact ⟨(q.1, q.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq.1, hq.2.1⟩, hq.2.2⟩, rfl⟩

lemma bipEdgesSub_eq_sum_degY {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (SA : Finset (Fin a)) (SY : Finset (Fin b)) :
    bipEdgesSub G SA SY = ∑ y ∈ SY, degY G SA y := by
  unfold bipEdgesSub degY
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact Finset.mem_sigma.mpr ⟨hp.1.2, Finset.mem_filter.mpr ⟨hp.1.1, hp.2⟩⟩
  · intro p1 _ p2 _ heq
    have h2 : p1.2 = p2.2 := congrArg Sigma.fst heq
    have h1 : p1.1 = p2.1 := by simpa using congrArg Sigma.snd heq
    exact Prod.ext h1 h2
  · intro q hq
    rw [Finset.mem_sigma, Finset.mem_filter] at hq
    exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq.2.1, hq.1⟩, hq.2.2⟩, rfl⟩

lemma bipEdgesSub_eraseA {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (SA : Finset (Fin a)) (SY : Finset (Fin b)) {x : Fin a} (hx : x ∈ SA) :
    bipEdgesSub G SA SY = bipEdgesSub G (SA.erase x) SY + degA G SY x := by
  rw [bipEdgesSub_eq_sum_degA, bipEdgesSub_eq_sum_degA, Finset.sum_erase_add _ _ hx]

lemma bipEdgesSub_eraseY {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (SA : Finset (Fin a)) (SY : Finset (Fin b)) {y : Fin b} (hy : y ∈ SY) :
    bipEdgesSub G SA SY = bipEdgesSub G SA (SY.erase y) + degY G SA y := by
  rw [bipEdgesSub_eq_sum_degY, bipEdgesSub_eq_sum_degY, Finset.sum_erase_add _ _ hy]

/-- Induced bipartite graph on subsets `SA ⊆ Fin a`, `SY ⊆ Fin b` re-indexed to `Fin SA.card ⊕ Fin SY.card`. -/
lemma restrict_bip {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) (hbip : IsBip G)
    (SA : Finset (Fin a)) (SY : Finset (Fin b)) :
    ∃ G' : SimpleGraph (Fin SA.card ⊕ Fin SY.card),
      IsBip G' ∧ (G' ⊑ G) ∧ bipEdges G' = bipEdgesSub G SA SY := by
  let eA : Fin SA.card ≃ {x : Fin a // x ∈ SA} := SA.equivFin.symm
  let eY : Fin SY.card ≃ {y : Fin b // y ∈ SY} := SY.equivFin.symm
  let f : (Fin SA.card ⊕ Fin SY.card) ↪ (Fin a ⊕ Fin b) :=
    { toFun := fun
        | Sum.inl x => Sum.inl (eA x).1
        | Sum.inr y => Sum.inr (eY y).1
      inj' := fun u v huv => by
        cases u <;> cases v
        · injection huv with h; exact congrArg Sum.inl (eA.injective (Subtype.ext h))
        · cases huv
        · cases huv
        · injection huv with h; exact congrArg Sum.inr (eY.injective (Subtype.ext h)) }
  let G' : SimpleGraph (Fin SA.card ⊕ Fin SY.card) :=
    { Adj := fun u v => G.Adj (f u) (f v)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  refine ⟨G', ?_, ⟨⟨⟨f, fun h => h⟩, f.injective⟩⟩, ?_⟩
  · intro u v huv
    have h := hbip (f u) (f v) huv
    cases u <;> cases v <;> exact h
  · unfold bipEdges bipEdgesSub
    refine Finset.card_bij (fun p _ => ((eA p.1).1, (eY p.2).1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(eA p.1).2, (eY p.2).2⟩, hp⟩
    · intro p1 _ p2 _ heq
      exact Prod.ext (eA.injective (Subtype.ext (congrArg Prod.fst heq)))
        (eY.injective (Subtype.ext (congrArg Prod.snd heq)))
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      refine ⟨(eA.symm ⟨q.1, hq.1.1⟩, eY.symm ⟨q.2, hq.1.2⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hx : (eA (eA.symm ⟨q.1, hq.1.1⟩)).1 = q.1 := congrArg Subtype.val (eA.apply_symm_apply _)
        have hy : (eY (eY.symm ⟨q.2, hq.1.2⟩)).1 = q.2 := congrArg Subtype.val (eY.apply_symm_apply _)
        change G.Adj (Sum.inl (eA (eA.symm ⟨q.1, hq.1.1⟩)).1) (Sum.inr (eY (eY.symm ⟨q.2, hq.1.2⟩)).1)
        rw [hx, hy]; exact hq.2
      · exact Prod.ext (congrArg Subtype.val (eA.apply_symm_apply _))
          (congrArg Subtype.val (eY.apply_symm_apply _))

/-- Swap sides `Fin a ⊕ Fin b` to `Fin b ⊕ Fin a`. -/
lemma swap_bip {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) (hbip : IsBip G) :
    ∃ G' : SimpleGraph (Fin b ⊕ Fin a),
      IsBip G' ∧ (G' ⊑ G) ∧ bipEdges G' = bipEdges G ∧
      (∀ u v, G'.Adj u v ↔ G.Adj (Sum.swap u) (Sum.swap v)) := by
  let f : (Fin b ⊕ Fin a) ↪ (Fin a ⊕ Fin b) :=
    { toFun := Sum.swap
      inj' := fun u v h => by cases u <;> cases v <;> simp_all }
  let G' : SimpleGraph (Fin b ⊕ Fin a) :=
    { Adj := fun u v => G.Adj (f u) (f v)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  refine ⟨G', ?_, ⟨⟨⟨f, fun h => h⟩, f.injective⟩⟩, ?_, fun _ _ => Iff.rfl⟩
  · intro u v huv
    have h := hbip u.swap v.swap huv
    cases u <;> cases v <;> simp at h ⊢
  · unfold bipEdges
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp.symm
    · intro p1 _ p2 _ heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.symm⟩, rfl⟩

/-! ### Section B: Bipartite Path & Cycle Parity + Complete Bipartite `K_{m, m}` -/

lemma bip_path_parity {a b L : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)} (hbip : IsBip G)
    (f : Fin (L + 1) → Fin a ⊕ Fin b)
    (hfadj : ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ)) :
    ∀ k (hk : k ≤ L),
      (f ⟨k, by omega⟩).isLeft =
        if k % 2 = 0 then (f ⟨0, by omega⟩).isLeft else !(f ⟨0, by omega⟩).isLeft := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    have hprev := ih (by omega)
    have hadj := hfadj ⟨r, by omega⟩
    have hlr := hbip _ _ hadj
    change (f ⟨r + 1, by omega⟩).isLeft = _
    have hr1 : (f ⟨r, by omega⟩).isLeft ≠ (f ⟨r + 1, by omega⟩).isLeft := by
      cases h1 : f ⟨r, by omega⟩ <;> cases h2 : f ⟨r + 1, by omega⟩ <;> simp_all
    by_cases he : r % 2 = 0
    · rw [if_pos he] at hprev
      rw [if_neg (by omega : (r + 1) % 2 ≠ 0)]
      cases h0 : f ⟨0, by omega⟩ <;> cases hcur : f ⟨r + 1, by omega⟩ <;> simp_all
    · rw [if_neg he] at hprev
      rw [if_pos (by omega : (r + 1) % 2 = 0)]
      cases h0 : f ⟨0, by omega⟩ <;> cases hcur : f ⟨r + 1, by omega⟩ <;> simp_all

lemma even_of_cycleGraph_bip {a b c : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)} (hbip : IsBip G)
    (hc3 : 3 ≤ c) (hcyc : cycleGraph c ⊑ G) : Even c := by
  have : NeZero c := ⟨by omega⟩
  obtain ⟨g, _, hgadj⟩ := exists_fin_adj_of_cycleGraph hc3 hcyc
  have hpar : ∀ k (hk : k < c),
      (g ⟨k, hk⟩).isLeft = if k % 2 = 0 then (g ⟨0, by omega⟩).isLeft else !(g ⟨0, by omega⟩).isLeft := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      have hadj := hgadj ⟨r, by omega⟩
      have hmod := fin_val_add_one (by omega : 2 ≤ c) ⟨r, by omega⟩
      have h1 : (⟨r, by omega⟩ : Fin c) + 1 = ⟨r + 1, hr⟩ := Fin.ext (by rw [hmod, if_pos hr])
      rw [h1] at hadj
      have hlr := hbip _ _ hadj
      have hr1 : (g ⟨r, by omega⟩).isLeft ≠ (g ⟨r + 1, hr⟩).isLeft := by
        cases h2 : g ⟨r, by omega⟩ <;> cases h3 : g ⟨r + 1, hr⟩ <;> simp_all
      by_cases he : r % 2 = 0
      · rw [if_pos he] at hprev; rw [if_neg (by omega)]
        cases h0 : g ⟨0, by omega⟩ <;> cases hcur : g ⟨r + 1, hr⟩ <;> simp_all
      · rw [if_neg he] at hprev; rw [if_pos (by omega)]
        cases h0 : g ⟨0, by omega⟩ <;> cases hcur : g ⟨r + 1, hr⟩ <;> simp_all
  have hlast := hgadj ⟨c - 1, by omega⟩
  have hmod := fin_val_add_one (by omega : 2 ≤ c) ⟨c - 1, by omega⟩
  have h0 : (⟨c - 1, by omega⟩ : Fin c) + 1 = ⟨0, by omega⟩ :=
    Fin.ext (by rw [hmod]; dsimp; rw [if_neg (by omega)])
  rw [h0] at hlast
  have hlr := hbip _ _ hlast
  have hne : (g ⟨c - 1, by omega⟩).isLeft ≠ (g ⟨0, by omega⟩).isLeft := by
    cases h2 : g ⟨c - 1, by omega⟩ <;> cases h3 : g ⟨0, by omega⟩ <;> rw [h2, h3] at hlr <;> simp at hlr ⊢
  have hp := hpar (c - 1) (by omega)
  by_cases hodd : (c - 1) % 2 = 0
  · rw [if_pos hodd] at hp; exact absurd hp hne
  · exact ⟨c / 2, by omega⟩

lemma no_cycle_ge_of_no_even {a b m : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)} (hbip : IsBip G)
    (hm : 2 ≤ m) (hno : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G)) :
    ∀ c : ℕ, 2 * m ≤ c → ¬ (cycleGraph c ⊑ G) := by
  intro c hc hcyc
  obtain ⟨k, hk⟩ := even_of_cycleGraph_bip hbip (by omega) hcyc
  have hk2 : c = 2 * k := by omega
  subst hk2
  exact hno k (by omega) hcyc

/-- If a bipartite graph has a complete bipartite `K_{m, m}` (`SA.card >= m, SY.card >= m`),
then it contains `C_{2m}`. -/
lemma cycleGraph_of_complete_bip {a b m : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)} (hm : 2 ≤ m)
    (SA : Finset (Fin a)) (SY : Finset (Fin b)) (hA : m ≤ SA.card) (hY : m ≤ SY.card)
    (hcomp : ∀ x ∈ SA, ∀ y ∈ SY, G.Adj (Sum.inl x) (Sum.inr y)) :
    cycleGraph (2 * m) ⊑ G := by
  have : NeZero (2 * m) := ⟨by omega⟩
  let eA := SA.equivFin.symm
  let eY := SY.equivFin.symm
  let g : Fin (2 * m) → Fin a ⊕ Fin b := fun i =>
    if i.val % 2 = 0 then Sum.inl (eA ⟨i.val / 2, by have := i.isLt; omega⟩).1
    else Sum.inr (eY ⟨i.val / 2, by have := i.isLt; omega⟩).1
  apply cycleGraph_of_fin_adj (by omega) g
  · intro i j hij
    have hi := i.isLt; have hj := j.isLt
    dsimp only [g] at hij
    by_cases h1 : i.val % 2 = 0 <;> by_cases h2 : j.val % 2 = 0
    · rw [if_pos h1, if_pos h2] at hij
      have h' := Fin.mk.inj (eA.injective (Subtype.ext (Sum.inl.inj hij)))
      exact Fin.ext (by omega)
    · rw [if_pos h1, if_neg h2] at hij; cases hij
    · rw [if_neg h1, if_pos h2] at hij; cases hij
    · rw [if_neg h1, if_neg h2] at hij
      have h' := Fin.mk.inj (eY.injective (Subtype.ext (Sum.inr.inj hij)))
      exact Fin.ext (by omega)
  · intro i
    have hi := i.isLt
    have hmod := fin_val_add_one (by omega : 2 ≤ 2 * m) i
    dsimp only [g]
    by_cases he : i.val % 2 = 0
    · rw [if_pos he]
      have hnext : (i + 1).val % 2 ≠ 0 := by rw [hmod]; split_ifs <;> omega
      rw [if_neg hnext]
      exact hcomp _ (eA _).2 _ (eY _).2
    · rw [if_neg he]
      have hnext : (i + 1).val % 2 = 0 := by rw [hmod]; split_ifs <;> omega
      rw [if_pos hnext]
      exact (hcomp _ (eA _).2 _ (eY _).2).symm

/-! ### Section C: Longest-Path Lemma (`δ >= m -> C_{>= 2m}`) -/

lemma longest_path_bip {a b m : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)} (hbip : IsBip G)
    (hm : 2 ≤ m) (ha : 1 ≤ a)
    (hdegA : ∀ x : Fin a, m ≤ degA G Finset.univ x)
    (hdegY : ∀ y : Fin b, m ≤ degY G Finset.univ y) :
    ∃ c : ℕ, 2 * m ≤ c ∧ cycleGraph c ⊑ G := by
  let HasP : ℕ → Prop := fun L =>
    ∃ f : Fin (L + 1) → Fin a ⊕ Fin b, Function.Injective f ∧
      ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ)
  have hle : ∀ L, HasP L → L < a + b := by
    intro L ⟨f, hfinj, _⟩
    have h := Fintype.card_le_of_injective f hfinj
    simp only [Fintype.card_fin, Fintype.card_sum] at h; omega
  have hex0 : HasP 0 := ⟨fun _ => Sum.inl ⟨0, ha⟩, fun x y _ => Fin.ext (by have := x.isLt; have := y.isLt; omega), fun i => i.elim0⟩
  let SP := (Finset.range (a + b)).filter HasP
  have hSPne : SP.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hle 0 hex0), hex0⟩⟩
  set L := SP.max' hSPne
  have hLmem : HasP L := (Finset.mem_filter.mp (Finset.max'_mem SP hSPne)).2
  have hLmax : ∀ L', HasP L' → L' ≤ L := fun L' hL' =>
    Finset.le_max' SP L' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hle L' hL'), hL'⟩)
  obtain ⟨f, hfinj, hfadj⟩ := hLmem
  -- Every neighbor of `f 0` must lie on `f`!
  have hN0_on : ∀ w, G.Adj (f ⟨0, by omega⟩) w → ∃ i : Fin (L + 1), f i = w := by
    intro w hadj
    by_contra hnot; push Not at hnot
    let f' : Fin (L + 1 + 1) → Fin a ⊕ Fin b := fun j =>
      if h : j.val = 0 then w else f ⟨j.val - 1, by have := j.isLt; omega⟩
    have hf'inj : Function.Injective f' := by
      intro x y hxy; have hx := x.isLt; have hy := y.isLt; dsimp only [f'] at hxy
      split_ifs at hxy with hx0 hy0 hy0'
      · exact Fin.ext (by omega)
      · exact absurd hxy.symm (hnot _)
      · exact absurd hxy (hnot _)
      · exact Fin.ext (by have := Fin.mk.inj (hfinj hxy); omega)
    have hf'adj : ∀ j : Fin (L + 1), G.Adj (f' j.castSucc) (f' j.succ) := by
      intro j; have hj := j.isLt; dsimp only [f']
      by_cases hj0 : j.val = 0
      · rw [dif_pos (by simp [hj0]), dif_neg (by simp [Fin.succ])]
        have : (⟨j.succ.val - 1, by omega⟩ : Fin (L + 1)) = ⟨0, by omega⟩ := Fin.ext (by simp [Fin.succ, hj0])
        rw [this]; exact hadj.symm
      · rw [dif_neg (by simp [hj0]), dif_neg (by simp [Fin.succ])]
        have h1 : (⟨j.castSucc.val - 1, by omega⟩ : Fin (L + 1)) = (⟨j.val - 1, by omega⟩ : Fin L).castSucc := Fin.ext (by simp)
        have h2 : (⟨j.succ.val - 1, by omega⟩ : Fin (L + 1)) = (⟨j.val - 1, by omega⟩ : Fin L).succ := Fin.ext (by simp [Fin.succ]; omega)
        rw [h1, h2]; exact hfadj ⟨j.val - 1, by omega⟩
    have := hLmax (L + 1) ⟨f', hf'inj, hf'adj⟩; omega
  -- Collect indices `S ⊆ Icc 1 L` adjacent to `f 0`; all have ODD index!
  let S := (Finset.Icc 1 L).filter (fun i => ∃ hi : i ≤ L, G.Adj (f ⟨0, by omega⟩) (f ⟨i, by omega⟩))
  have hScard : m ≤ S.card := by
    cases h0 : f ⟨0, by omega⟩ with
    | inl x =>
      have hxdeg := hdegA x
      unfold degA at hxdeg
      have hle' : (Finset.univ.filter fun y : Fin b => G.Adj (Sum.inl x) (Sum.inr y)).card ≤ S.card := by
        refine Finset.card_le_card_of_injOn
          (fun y => if h : G.Adj (f ⟨0, by omega⟩) (Sum.inr y) then (hN0_on (Sum.inr y) h).choose.val else 0) ?_ ?_
        · intro y hy
          rw [Finset.mem_coe, Finset.mem_filter] at hy
          have hadj : G.Adj (f ⟨0, by omega⟩) (Sum.inr y) := by rw [h0]; exact hy.2
          simp only [dif_pos hadj]
          set idx := (hN0_on (Sum.inr y) hadj).choose
          have hidx_eq : f idx = Sum.inr y := (hN0_on (Sum.inr y) hadj).choose_spec
          have hidx_pos : 0 < idx.val := by
            by_contra h0'; have : idx = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [this, h0] at hidx_eq; cases hidx_eq
          have hlt := idx.isLt
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
          have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl
          rw [this, hidx_eq]; exact hadj
        · intro y1 hy1 y2 hy2 heq
          rw [Finset.mem_coe, Finset.mem_filter] at hy1 hy2
          have h1 : G.Adj (f ⟨0, by omega⟩) (Sum.inr y1) := by rw [h0]; exact hy1.2
          have h2 : G.Adj (f ⟨0, by omega⟩) (Sum.inr y2) := by rw [h0]; exact hy2.2
          simp only [dif_pos h1, dif_pos h2] at heq
          have hfeq : f (hN0_on (Sum.inr y1) h1).choose = f (hN0_on (Sum.inr y2) h2).choose := by
            congr 1; exact Fin.ext heq
          rw [(hN0_on (Sum.inr y1) h1).choose_spec, (hN0_on (Sum.inr y2) h2).choose_spec] at hfeq
          injection hfeq
      omega
    | inr y =>
      have hydeg := hdegY y
      unfold degY at hydeg
      have hle' : (Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y)).card ≤ S.card := by
        refine Finset.card_le_card_of_injOn
          (fun x => if h : G.Adj (f ⟨0, by omega⟩) (Sum.inl x) then (hN0_on (Sum.inl x) h).choose.val else 0) ?_ ?_
        · intro x hx
          rw [Finset.mem_coe, Finset.mem_filter] at hx
          have hadj : G.Adj (f ⟨0, by omega⟩) (Sum.inl x) := by rw [h0]; exact hx.2.symm
          simp only [dif_pos hadj]
          set idx := (hN0_on (Sum.inl x) hadj).choose
          have hidx_eq : f idx = Sum.inl x := (hN0_on (Sum.inl x) hadj).choose_spec
          have hidx_pos : 0 < idx.val := by
            by_contra h0'; have : idx = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [this, h0] at hidx_eq; cases hidx_eq
          have hlt := idx.isLt
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
          have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl
          rw [this, hidx_eq]; exact hadj
        · intro x1 hx1 x2 hx2 heq
          rw [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
          have h1 : G.Adj (f ⟨0, by omega⟩) (Sum.inl x1) := by rw [h0]; exact hx1.2.symm
          have h2 : G.Adj (f ⟨0, by omega⟩) (Sum.inl x2) := by rw [h0]; exact hx2.2.symm
          simp only [dif_pos h1, dif_pos h2] at heq
          have hfeq : f (hN0_on (Sum.inl x1) h1).choose = f (hN0_on (Sum.inl x2) h2).choose := by
            congr 1; exact Fin.ext heq
          rw [(hN0_on (Sum.inl x1) h1).choose_spec, (hN0_on (Sum.inl x2) h2).choose_spec] at hfeq
          injection hfeq
      omega
  -- All elements of `S` are ODD, so `max S >= 2 * S.card - 1 >= 2 * m - 1`!
  have hSodd : ∀ i ∈ S, i % 2 = 1 := by
    intro i hi
    obtain ⟨_, hiL, hadj⟩ := Finset.mem_filter.mp hi
    have hpar := bip_path_parity hbip f hfadj i hiL
    have hlr := hbip _ _ hadj
    have hne : (f ⟨0, by omega⟩).isLeft ≠ (f ⟨i, by omega⟩).isLeft := by
      cases h1 : f ⟨0, by omega⟩ <;> cases h2 : f ⟨i, by omega⟩ <;> simp_all
    by_cases he : i % 2 = 0
    · rw [if_pos he] at hpar; exact absurd hpar.symm hne
    · omega
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  set mx := S.max' hSne
  have hmx_mem : mx ∈ S := Finset.max'_mem S hSne
  obtain ⟨_, hmxL, hmx_adj⟩ := Finset.mem_filter.mp hmx_mem
  have hmx_odd : mx % 2 = 1 := hSodd mx hmx_mem
  have hmx_ge : 2 * m - 1 ≤ mx := by
    -- Inject `S` into `Finset.range ((mx + 1) / 2)` via `i ↦ i / 2`!
    have hinj : S.card ≤ (Finset.range ((mx + 1) / 2)).card := by
      refine Finset.card_le_card_of_injOn (fun i => i / 2) ?_ ?_
      · intro i hi
        have hle' := Finset.le_max' S i hi
        exact Finset.mem_range.mpr (by dsimp only; omega)
      · intro i1 hi1 i2 hi2 heq
        have h1 := hSodd i1 hi1; have h2 := hSodd i2 hi2; dsimp only at heq; omega
    simp only [Finset.card_range] at hinj; omega
  refine ⟨mx + 1, by omega, ?_⟩
  have hcyc := cycleGraph_of_path_chord f hfinj hfadj (a := 0) (b := mx) (by omega) hmxL hmx_adj
  simpa using hcyc

/-! ### Section D: Base Case `b = m` (`a >= m`) via Bipartite Ore -/

lemma bip_ore_square {m : ℕ} (hm : 5 ≤ m) (G : SimpleGraph (Fin m ⊕ Fin m)) (hbip : IsBip G)
    (hno : ∀ c : ℕ, 2 * m ≤ c → ¬ (cycleGraph c ⊑ G)) :
    bipEdges G ≤ m * m - m + 1 := by
  -- Pass to edge-maximal `C_{>= 2m}`-free bipartite supergraph by induction on missing edges `m*m - bipEdges G`!
  suffices hmax : ∀ d : ℕ, ∀ G : SimpleGraph (Fin m ⊕ Fin m),
      IsBip G → (∀ c, 2 * m ≤ c → ¬ (cycleGraph c ⊑ G)) →
      m * m - bipEdges G ≤ d → bipEdges G ≤ m * m - m + 1 by
    exact hmax (m * m - bipEdges G) G hbip hno le_rfl
  intro d
  induction d with
  | zero =>
    intro G _ hno hdist
    have hle := bipEdges_le_mul G
    have hfull : bipEdges G = m * m := by omega
    -- Full `K_{m, m}` contains `C_{2m}`!
    exfalso
    apply hno (2 * m) le_rfl
    apply cycleGraph_of_complete_bip (by omega) Finset.univ Finset.univ (by simp) (by simp)
    intro x _ y _
    by_contra hna
    have hlt : bipEdges G < (Finset.univ : Finset (Fin m × Fin m)).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
      intro heq
      have hmem : (x, y) ∈ Finset.univ.filter (fun p : Fin m × Fin m => G.Adj (Sum.inl p.1) (Sum.inr p.2)) := by
        rw [heq]; exact Finset.mem_univ _
      exact hna (Finset.mem_filter.mp hmem).2
    simp at hlt; omega
  | succ d ih =>
    intro G hbip hno hdist
    by_cases hadd : ∃ (u : Fin m) (v : Fin m),
        ¬ G.Adj (Sum.inl u) (Sum.inr v) ∧
        ∀ c, 2 * m ≤ c → ¬ (cycleGraph c ⊑ addEdge G (Sum.inl u) (Sum.inr v))
    · obtain ⟨u, v, hnuv, hno'⟩ := hadd
      let G' := addEdge G (Sum.inl u) (Sum.inr v)
      have hbip' : IsBip G' := by
        intro x y hxy
        rw [adj_addEdge] at hxy
        rcases hxy with h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
        · exact hbip x y h
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      have hcard' : bipEdges G' = bipEdges G + 1 := by
        unfold bipEdges
        have heq : (Finset.univ.filter fun p : Fin m × Fin m => G'.Adj (Sum.inl p.1) (Sum.inr p.2)) =
            insert (u, v) (Finset.univ.filter fun p : Fin m × Fin m => G.Adj (Sum.inl p.1) (Sum.inr p.2)) := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Prod.mk.injEq, G', adj_addEdge]
          constructor
          · rintro (h | ⟨⟨h1, h2⟩ | ⟨h1, _⟩, _⟩)
            · exact Or.inr h
            · injection h1 with hx; injection h2 with hy; exact Or.inl ⟨hx, hy⟩
            · cases h1
          · rintro (⟨rfl, rfl⟩ | h)
            · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, by simp⟩
            · exact Or.inl h
        rw [heq, Finset.card_insert_of_notMem]
        simp [hnuv]
      have hih := ih G' hbip' hno' (by omega)
      omega
    · push Not at hadd
      -- Suppose `bipEdges G >= m*m - m + 2`, find non-edge `(u, v)` (exists since not full `K_{m,m}`)
      by_contra hgt
      have hge : m * m - m + 2 ≤ bipEdges G := by omega
      have hex_non : ∃ (u : Fin m) (v : Fin m), ¬ G.Adj (Sum.inl u) (Sum.inr v) := by
        by_contra hall; push Not at hall
        exact hno (2 * m) le_rfl
          (cycleGraph_of_complete_bip (by omega) Finset.univ Finset.univ (by simp) (by simp) (fun x _ y _ => hall x y))
      obtain ⟨u, v, hnuv⟩ := hex_non
      obtain ⟨c, hc2m, hcyc⟩ := hadd u v hnuv
      -- `addEdge G (inl u) (inr v)` is bipartite on `2m` vertices, so `c <= 2m`, hence `c = 2m`!
      have hc_le : c ≤ 2 * m := by
        have : NeZero c := ⟨by omega⟩
        obtain ⟨g, hginj, _⟩ := exists_fin_adj_of_cycleGraph (by omega) hcyc
        have h := Fintype.card_le_of_injective g hginj
        simp only [Fintype.card_fin, Fintype.card_sum] at h; omega
      have hceq : c = 2 * m := by omega
      subst hceq
      -- Extract Hamiltonian path `f : Fin (2*m) -> Fin m ⊕ Fin m` from `inl u` to `inr v`!
      obtain ⟨f, hfinj, hf0, hfl, hfadj⟩ := exists_path_of_addEdge_cycle (by omega) (hno (2 * m) le_rfl) hcyc
      -- Missing edges count: `(m - degA u) + (m - degY v) - 1 <= m*m - bipEdges G <= m - 2`, so `degA u + degY v >= m + 1`!
      have hdeg_sum : m + 1 ≤ degA G Finset.univ u + degY G Finset.univ v := by
        let M := Finset.univ.filter fun p : Fin m × Fin m => ¬ G.Adj (Sum.inl p.1) (Sum.inr p.2)
        have hMcard : M.card = m * m - bipEdges G := by
          have hcomp : M = (Finset.univ.filter fun p : Fin m × Fin m => G.Adj (Sum.inl p.1) (Sum.inr p.2))ᶜ := by
            ext p; simp [M]
          rw [hcomp, Finset.card_compl]; simp [bipEdges]
        let Mu := (Finset.univ.filter fun y : Fin m => ¬ G.Adj (Sum.inl u) (Sum.inr y)).image (fun y => (u, y))
        let Mv := (Finset.univ.filter fun x : Fin m => ¬ G.Adj (Sum.inl x) (Sum.inr v)).image (fun x => (x, v))
        have hsub : Mu ∪ Mv ⊆ M := by
          intro p hp
          rcases Finset.mem_union.mp hp with h | h
          · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
        have hinter : (Mu ∩ Mv).card ≤ 1 := by
          have hsub1 : Mu ∩ Mv ⊆ {(u, v)} := by
            intro p hp
            obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hp
            obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h1
            obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h2
            rw [Finset.mem_singleton]
            exact Prod.ext (by rw [← hy]) (by rw [← hx])
          exact le_trans (Finset.card_le_card hsub1) (by simp)
        have hMu : Mu.card = m - degA G Finset.univ u := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
          have hc : (Finset.univ.filter fun y : Fin m => ¬ G.Adj (Sum.inl u) (Sum.inr y)) =
              (Finset.univ.filter fun y : Fin m => G.Adj (Sum.inl u) (Sum.inr y))ᶜ := by
            ext y; simp
          rw [hc, Finset.card_compl]; simp [degA]
        have hMv : Mv.card = m - degY G Finset.univ v := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
          have hc : (Finset.univ.filter fun x : Fin m => ¬ G.Adj (Sum.inl x) (Sum.inr v)) =
              (Finset.univ.filter fun x : Fin m => G.Adj (Sum.inl x) (Sum.inr v))ᶜ := by
            ext x; simp
          rw [hc, Finset.card_compl]; simp [degY]
        have hu_le : degA G Finset.univ u ≤ m := by
          calc degA G Finset.univ u ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
            _ = m := by simp
        have hv_le : degY G Finset.univ v ≤ m := by
          calc degY G Finset.univ v ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
            _ = m := by simp
        have hcu := Finset.card_union_add_card_inter Mu Mv
        have hleM := Finset.card_le_card hsub
        have hMle : M.card ≤ m - 2 := by
          have : m * m ≥ m := by nlinarith
          omega
        omega
      -- Since `f` is a bijection `Fin (2*m - 1 + 1) -> Fin m ⊕ Fin m`, define `A', B' ⊆ Fin m`:
      -- `k ∈ A'` iff `G.Adj (f 0) (f (2*k + 1))`, `k ∈ B'` iff `G.Adj (f (2*m - 1)) (f (2*k))`!
      have hf_bij : Function.Bijective f :=
        (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp; omega⟩
      let A' := Finset.univ.filter fun k : Fin m =>
        G.Adj (f ⟨0, by omega⟩) (f ⟨2 * k.val + 1, by have := k.isLt; omega⟩)
      let B' := Finset.univ.filter fun k : Fin m =>
        G.Adj (f ⟨2 * m - 1, by omega⟩) (f ⟨2 * k.val, by have := k.isLt; omega⟩)
      have hA'card : degA G Finset.univ u ≤ A'.card := by
        unfold degA
        refine Finset.card_le_card_of_injOn
          (fun y => ⟨(hf_bij.2 (Sum.inr y)).choose.val / 2, by
            have hlt := (hf_bij.2 (Sum.inr y)).choose.isLt; omega⟩) ?_ ?_
        · intro y hy
          rw [Finset.mem_coe, Finset.mem_filter] at hy
          set idx := (hf_bij.2 (Sum.inr y)).choose
          have hidx_eq : f idx = Sum.inr y := (hf_bij.2 (Sum.inr y)).choose_spec
          have hpar := bip_path_parity hbip f hfadj idx.val (by have := idx.isLt; omega)
          have h0L : (f ⟨0, by omega⟩).isLeft = true := by
            have : (⟨0, by omega⟩ : Fin (2 * m - 1 + 1)) = 0 := Fin.ext rfl
            rw [this, hf0]; rfl
          have hidxL : (f ⟨idx.val, by have := idx.isLt; omega⟩).isLeft = false := by
            have : (⟨idx.val, by have := idx.isLt; omega⟩ : Fin (2 * m - 1 + 1)) = idx := Fin.ext rfl
            rw [this, hidx_eq]; rfl
          rw [h0L, hidxL] at hpar
          have hodd : idx.val % 2 = 1 := by
            by_cases h : idx.val % 2 = 0
            · rw [if_pos h] at hpar; cases hpar
            · omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hidx' : (⟨2 * (idx.val / 2) + 1, by have := idx.isLt; omega⟩ : Fin (2 * m - 1 + 1)) = idx :=
            Fin.ext (by dsimp; omega)
          have h0' : (⟨0, by omega⟩ : Fin (2 * m - 1 + 1)) = 0 := Fin.ext rfl
          rw [h0', hf0, hidx', hidx_eq]; exact hy.2
        · intro y1 _ y2 _ heq
          set i1 := (hf_bij.2 (Sum.inr y1)).choose
          set i2 := (hf_bij.2 (Sum.inr y2)).choose
          have h1eq : f i1 = Sum.inr y1 := (hf_bij.2 (Sum.inr y1)).choose_spec
          have h2eq : f i2 = Sum.inr y2 := (hf_bij.2 (Sum.inr y2)).choose_spec
          have hdiv : i1.val / 2 = i2.val / 2 := Fin.mk.inj heq
          have h0L : (f ⟨0, by omega⟩).isLeft = true := by
            have : (⟨0, by omega⟩ : Fin (2 * m - 1 + 1)) = 0 := Fin.ext rfl
            rw [this, hf0]; rfl
          have ho1 : i1.val % 2 = 1 := by
            have hp := bip_path_parity hbip f hfadj i1.val (by have := i1.isLt; omega)
            have hi : (⟨i1.val, by have := i1.isLt; omega⟩ : Fin (2 * m - 1 + 1)) = i1 := Fin.ext rfl
            rw [hi, h1eq, h0L] at hp
            by_cases h : i1.val % 2 = 0
            · rw [if_pos h] at hp; cases hp
            · omega
          have ho2 : i2.val % 2 = 1 := by
            have hp := bip_path_parity hbip f hfadj i2.val (by have := i2.isLt; omega)
            have hi : (⟨i2.val, by have := i2.isLt; omega⟩ : Fin (2 * m - 1 + 1)) = i2 := Fin.ext rfl
            rw [hi, h2eq, h0L] at hp
            by_cases h : i2.val % 2 = 0
            · rw [if_pos h] at hp; cases hp
            · omega
          have hi12 : i1 = i2 := Fin.ext (by omega)
          rw [hi12, h2eq] at h1eq; injection h1eq.symm
      have hB'card : degY G Finset.univ v ≤ B'.card := by
        unfold degY
        refine Finset.card_le_card_of_injOn
          (fun x => ⟨(hf_bij.2 (Sum.inl x)).choose.val / 2, by
            have hlt := (hf_bij.2 (Sum.inl x)).choose.isLt; omega⟩) ?_ ?_
        · intro x hx
          rw [Finset.mem_coe, Finset.mem_filter] at hx
          set idx := (hf_bij.2 (Sum.inl x)).choose
          have hidx_eq : f idx = Sum.inl x := (hf_bij.2 (Sum.inl x)).choose_spec
          have hpar := bip_path_parity hbip f hfadj idx.val (by have := idx.isLt; omega)
          have h0L : (f ⟨0, by omega⟩).isLeft = true := by
            have : (⟨0, by omega⟩ : Fin (2 * m - 1 + 1)) = 0 := Fin.ext rfl
            rw [this, hf0]; rfl
          have hidxL : (f ⟨idx.val, by have := idx.isLt; omega⟩).isLeft = true := by
            have : (⟨idx.val, by have := idx.isLt; omega⟩ : Fin (2 * m - 1 + 1)) = idx := Fin.ext rfl
            rw [this, hidx_eq]; rfl
          rw [h0L, hidxL] at hpar
          have hev : idx.val % 2 = 0 := by
            by_contra h; rw [if_neg h] at hpar; cases hpar
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hidx' : (⟨2 * (idx.val / 2), by have := idx.isLt; omega⟩ : Fin (2 * m - 1 + 1)) = idx :=
            Fin.ext (by dsimp; omega)
          have hl' : (⟨2 * m - 1, by omega⟩ : Fin (2 * m - 1 + 1)) = Fin.last (2 * m - 1) :=
            Fin.ext (by simp [Fin.last])
          rw [hl', hfl, hidx', hidx_eq]; exact hx.2.symm
        · intro x1 _ x2 _ heq
          set i1 := (hf_bij.2 (Sum.inl x1)).choose
          set i2 := (hf_bij.2 (Sum.inl x2)).choose
          have h1eq : f i1 = Sum.inl x1 := (hf_bij.2 (Sum.inl x1)).choose_spec
          have h2eq : f i2 = Sum.inl x2 := (hf_bij.2 (Sum.inl x2)).choose_spec
          have hdiv : i1.val / 2 = i2.val / 2 := Fin.mk.inj heq
          have h0L : (f ⟨0, by omega⟩).isLeft = true := by
            have : (⟨0, by omega⟩ : Fin (2 * m - 1 + 1)) = 0 := Fin.ext rfl
            rw [this, hf0]; rfl
          have he1 : i1.val % 2 = 0 := by
            have hp := bip_path_parity hbip f hfadj i1.val (by have := i1.isLt; omega)
            have hi : (⟨i1.val, by have := i1.isLt; omega⟩ : Fin (2 * m - 1 + 1)) = i1 := Fin.ext rfl
            rw [hi, h1eq, h0L] at hp; by_contra h; rw [if_neg h] at hp; cases hp
          have he2 : i2.val % 2 = 0 := by
            have hp := bip_path_parity hbip f hfadj i2.val (by have := i2.isLt; omega)
            have hi : (⟨i2.val, by have := i2.isLt; omega⟩ : Fin (2 * m - 1 + 1)) = i2 := Fin.ext rfl
            rw [hi, h2eq, h0L] at hp; by_contra h; rw [if_neg h] at hp; cases hp
          have hi12 : i1 = i2 := Fin.ext (by omega)
          rw [hi12, h2eq] at h1eq; injection h1eq.symm
      -- Pigeonhole: `|A'| + |B'| >= m + 1 > m`, so `∃ k ∈ A' ∩ B'` -> crossing chords give `C_{2m}`!
      have hinter_pos : 0 < (A' ∩ B').card := by
        have h1 := Finset.card_union_add_card_inter A' B'
        have h2 : (A' ∪ B').card ≤ m := by
          calc (A' ∪ B').card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
            _ = m := by simp
        omega
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hinter_pos
      have hkA := (Finset.mem_filter.mp (Finset.mem_inter.mp hk).1).2
      have hkB := (Finset.mem_filter.mp (Finset.mem_inter.mp hk).2).2
      have hklt := k.isLt
      have hcyc2m := cycleGraph_of_crossing_chords (L := 2 * m - 1) f hfinj hfadj
        (j := 2 * k.val) (i := 2 * k.val + 1) (by omega) (by omega) (by omega) hkA hkB
      have hlen : 2 * m - 1 + 2 - (2 * k.val + 1 - 2 * k.val) = 2 * m := by omega
      rw [hlen] at hcyc2m
      exact hno (2 * m) le_rfl hcyc2m

lemma bip_ore_base {m a : ℕ} (hm : 5 ≤ m) (ha : m ≤ a) :
    ∀ (G : SimpleGraph (Fin a ⊕ Fin m)), IsBip G →
      (∀ c : ℕ, 2 * m ≤ c → ¬ (cycleGraph c ⊑ G)) →
      bipEdges G ≤ (m - 1) * a + 1 := by
  induction a with
  | zero => omega
  | succ a ih =>
    intro G hbip hno
    by_cases hEq : a + 1 = m
    · subst hEq
      have hsq := bip_ore_square hm G hbip hno
      have h1 : (a + 1) * (a + 1) - (a + 1) + 1 = (a + 1 - 1) * (a + 1) + 1 := by
        zify [show (a + 1) ≤ (a + 1) * (a + 1) by nlinarith, show 1 ≤ a + 1 by omega]; ring
      omega
    · have ha_ge : m ≤ a := by omega
      by_cases hlow : ∃ x : Fin (a + 1), degA G Finset.univ x ≤ m - 1
      · obtain ⟨x, hx⟩ := hlow
        let SA := (Finset.univ : Finset (Fin (a + 1))).erase x
        have hSAcard : SA.card = a := by simp [SA]
        obtain ⟨G', hbip', hsub', heq'⟩ := restrict_bip G hbip SA Finset.univ
        have hno' : ∀ c, 2 * m ≤ c → ¬ (cycleGraph c ⊑ G') := fun c hc h => hno c hc (h.trans hsub')
        -- Transport `G'` across `SA.card = a` and `Finset.univ.card = m`!
        have hYm : (Finset.univ : Finset (Fin m)).card = m := by simp
        let e1 : Fin a ≃ Fin SA.card := finCongr hSAcard.symm
        let e2 : Fin m ≃ Fin (Finset.univ : Finset (Fin m)).card := finCongr hYm.symm
        let e : (Fin a ⊕ Fin m) ≃ (Fin SA.card ⊕ Fin (Finset.univ : Finset (Fin m)).card) :=
          Equiv.sumCongr e1 e2
        let G'' : SimpleGraph (Fin a ⊕ Fin m) :=
          { Adj := fun u v => G'.Adj (e u) (e v)
            symm := ⟨fun _ _ h => h.symm⟩
            loopless := ⟨fun _ h => h.ne rfl⟩ }
        have hcopy'' : G'' ⊑ G' := ⟨⟨⟨e.toEmbedding, fun h => h⟩, e.injective⟩⟩
        have hbip'' : IsBip G'' := by
          intro u v huv; have h := hbip' (e u) (e v) huv
          cases u <;> cases v <;> exact h
        have hno'' : ∀ c, 2 * m ≤ c → ¬ (cycleGraph c ⊑ G'') := fun c hc h => hno' c hc (h.trans hcopy'')
        have hih := ih ha_ge G'' hbip'' hno''
        have heq'' : bipEdges G'' = bipEdges G' := by
          unfold bipEdges
          refine Finset.card_bij (fun p _ => (e1 p.1, e2 p.2)) ?_ ?_ ?_
          · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
          · intro p1 _ p2 _ heq
            exact Prod.ext (e1.injective (congrArg Prod.fst heq)) (e2.injective (congrArg Prod.snd heq))
          · intro q hq
            refine ⟨(e1.symm q.1, e2.symm q.2), ?_, Prod.ext (e1.apply_symm_apply q.1) (e2.apply_symm_apply q.2)⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
            change G'.Adj (Sum.inl (e1 (e1.symm q.1))) (Sum.inr (e2 (e2.symm q.2)))
            rw [e1.apply_symm_apply, e2.apply_symm_apply]; exact hq
        have hdel := bipEdgesSub_eraseA G Finset.univ Finset.univ (Finset.mem_univ x)
        rw [bipEdgesSub_univ] at hdel
        have hmul : (m - 1) * a + 1 + (m - 1) = (m - 1) * (a + 1) + 1 := by ring
        rw [heq''] at hih
        rw [heq'] at hih
        dsimp only [SA] at hih
        omega
      · push Not at hlow
        -- Every `x : Fin (a + 1)` has `degA x >= m`, hence `x` is adjacent to ALL `y : Fin m` -> `K_{m, m}`!
        exfalso
        apply hno (2 * m) le_rfl
        apply cycleGraph_of_complete_bip (by omega) Finset.univ Finset.univ (by simp; omega) (by simp)
        intro x _ y _
        have hdeg := hlow x
        have hfull : (Finset.univ.filter fun y' : Fin m => G.Adj (Sum.inl x) (Sum.inr y')) = Finset.univ := by
          apply Finset.eq_univ_of_card
          simp only [Fintype.card_fin]
          have hle := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun y' => G.Adj (Sum.inl x) (Sum.inr y'))
          simp only [Finset.card_univ, Fintype.card_fin] at hle
          unfold degA at hdeg; omega
        have hmem : y ∈ Finset.univ.filter (fun y' : Fin m => G.Adj (Sum.inl x) (Sum.inr y')) := by
          rw [hfull]; exact Finset.mem_univ y
        exact (Finset.mem_filter.mp hmem).2

/-! ### Section E: Master Reduction to 2-Connected Branch 2 (`m + 1 <= b <= 2*m - 2`, `b <= a`) -/


private lemma isTwoConnected_swap {a b : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)}
    {G' : SimpleGraph (Fin b ⊕ Fin a)} (h2c : IsTwoConnected G)
    (hadj' : ∀ u v, G'.Adj u v ↔ G.Adj u.swap v.swap) :
    IsTwoConnected G' := by
  refine ⟨by have := h2c.1; simp at this ⊢; omega, fun v => ?_⟩
  have hconn := h2c.2 v.swap
  obtain ⟨⟨z0, hz0⟩⟩ := hconn.nonempty
  have hswap_inj : Function.Injective (Sum.swap : Fin b ⊕ Fin a → Fin a ⊕ Fin b) :=
    fun u1 u2 h => by cases u1 <;> cases u2 <;> simp_all
  have : Nonempty ↑{u : Fin b ⊕ Fin a | u ≠ v} :=
    ⟨⟨z0.swap, fun h => hz0 (by rw [← h]; exact (Sum.swap_swap z0).symm)⟩⟩
  refine SimpleGraph.Connected.mk (fun x y => ?_)
  have hx : x.1.swap ≠ v.swap := fun h => x.2 (hswap_inj h)
  have hy : y.1.swap ≠ v.swap := fun h => y.2 (hswap_inj h)
  obtain ⟨w⟩ := hconn.preconnected ⟨x.1.swap, hx⟩ ⟨y.1.swap, hy⟩
  let φ : (G.induce {u | u ≠ v.swap}) →g (G'.induce {u | u ≠ v}) :=
    { toFun := fun z => ⟨z.1.swap, fun h => z.2 (by have h' := congrArg Sum.swap h; rwa [Sum.swap_swap] at h')⟩
      map_rel' := by
        intro u1 u2 h12
        exact (hadj' _ _).mpr (by change G.Adj u1.1.swap.swap u2.1.swap.swap; rw [Sum.swap_swap, Sum.swap_swap]; exact h12) }
  have hx' : φ ⟨x.1.swap, hx⟩ = x := Subtype.ext (Sum.swap_swap x.1)
  have hy' : φ ⟨y.1.swap, hy⟩ = y := Subtype.ext (Sum.swap_swap y.1)
  exact ⟨(w.map φ).copy hx' hy'⟩

lemma reduce_to_twoConn_branch2
    (hbranch2 : ∀ m a b : ℕ, 5 ≤ m → m + 1 ≤ b → b ≤ 2 * m - 2 → b ≤ a →
      ∀ G : SimpleGraph (Fin a ⊕ Fin b), IsBip G → IsTwoConnected G →
        (∀ c : ℕ, 2 * m ≤ c → ¬ (cycleGraph c ⊑ G)) →
        (b < a → ∀ x : Fin a, m ≤ degA G Finset.univ x) →
        bipEdges G ≤ (m - 1) * a + b - (m - 1)) :
    ∀ m a b : ℕ, 5 ≤ m →
      ∀ G : SimpleGraph (Fin a ⊕ Fin b), IsBip G →
        (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G)) →
        bipEdges G ≤ gEG m a b := by
  intro m a b hm G hbip hno_even
  have hno := no_cycle_ge_of_no_even hbip (by omega) hno_even
  -- Strong induction on `n = a + b`!
  suffices hmain : ∀ n : ℕ, ∀ (a b : ℕ), a + b = n →
      ∀ G : SimpleGraph (Fin a ⊕ Fin b), IsBip G →
        (∀ c : ℕ, 2 * m ≤ c → ¬ (cycleGraph c ⊑ G)) →
        bipEdges G ≤ gEG m a b by
    exact hmain (a + b) a b rfl G hbip hno
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b hab G hbip hno
    -- Branch 1: `min a b <= m - 1` -> `bipEdges G <= a * b = gEG m a b`!
    by_cases h1 : min a b ≤ m - 1
    · rw [show gEG m a b = a * b by simp only [gEG, if_pos h1]]
      exact bipEdges_le_mul G
    -- Branch 3: `min a b >= 2 * m - 1` -> by `longest_path_bip`, some vertex has degree `<= m - 1`, delete it!
    · by_cases h3 : 2 * m - 1 ≤ min a b
      · have hex_low : (∃ x : Fin a, degA G Finset.univ x ≤ m - 1) ∨
            (∃ y : Fin b, degY G Finset.univ y ≤ m - 1) := by
          by_contra hall; push Not at hall
          obtain ⟨c, hc, hcyc⟩ := longest_path_bip (m := m) hbip (by omega) (by omega)
            (fun x => by have := hall.1 x; omega) (fun y => by have := hall.2 y; omega)
          exact hno c hc hcyc
        rcases hex_low with ⟨x, hx⟩ | ⟨y, hy⟩
        · let SA := (Finset.univ : Finset (Fin a)).erase x
          have hSA : SA.card = a - 1 := by simp [SA]
          obtain ⟨G', hbip', hsub', heq'⟩ := restrict_bip G hbip SA Finset.univ
          have hno' : ∀ c, 2 * m ≤ c → ¬ (cycleGraph c ⊑ G') := fun c hc h => hno c hc (h.trans hsub')
          have hih := ih (SA.card + (Finset.univ : Finset (Fin b)).card) (by simp [hSA]; omega)
            SA.card (Finset.univ : Finset (Fin b)).card rfl G' hbip' hno'
          have hdel := bipEdgesSub_eraseA G Finset.univ Finset.univ (Finset.mem_univ x)
          rw [bipEdgesSub_univ] at hdel
          have hcardY : (Finset.univ : Finset (Fin b)).card = b := by simp
          rw [heq'] at hih; rw [hSA, hcardY] at hih; dsimp only [SA] at hih
          -- Check `gEG m (a - 1) b + (m - 1) <= gEG m a b` when `2*m - 1 <= min a b`!
          have hstep : gEG m (a - 1) b + (m - 1) ≤ gEG m a b := by
            rw [gEG_eq_branch3 hm h3]
            by_cases hmn' : min (a - 1) b ≤ 2 * m - 2
            · have ha_eq : a = 2 * m - 1 := by omega
              rw [gEG_eq_branch2 hm (by omega) hmn']
              rw [max_eq_right (by omega : a - 1 ≤ b), min_eq_left (by omega : a - 1 ≤ b)]
              have hge : m - 1 ≤ (m - 1) * b + (a - 1) := by
                have : (m - 1) * 1 ≤ (m - 1) * b := Nat.mul_le_mul_left _ (by omega)
                omega
              zify [hge, show 1 ≤ a by omega, show 2 * m - 3 ≤ a + b by omega,
                    show 1 ≤ m by omega, show 1 ≤ 2 * m by omega, show 3 ≤ 2 * m by omega] at hm ha_eq ⊢
              nlinarith
            · rw [gEG_eq_branch3 hm (by omega)]
              zify [show 1 ≤ a by omega, show 2 * m - 3 ≤ a - 1 + b by omega,
                    show 2 * m - 3 ≤ a + b by omega, show 1 ≤ m by omega, show 3 ≤ 2 * m by omega]
              nlinarith
          omega
        · let SY := (Finset.univ : Finset (Fin b)).erase y
          have hSY : SY.card = b - 1 := by simp [SY]
          obtain ⟨G', hbip', hsub', heq'⟩ := restrict_bip G hbip Finset.univ SY
          have hno' : ∀ c, 2 * m ≤ c → ¬ (cycleGraph c ⊑ G') := fun c hc h => hno c hc (h.trans hsub')
          have hih := ih ((Finset.univ : Finset (Fin a)).card + SY.card) (by simp [hSY]; omega)
            (Finset.univ : Finset (Fin a)).card SY.card rfl G' hbip' hno'
          have hdel := bipEdgesSub_eraseY G Finset.univ Finset.univ (Finset.mem_univ y)
          rw [bipEdgesSub_univ] at hdel
          have hcardA : (Finset.univ : Finset (Fin a)).card = a := by simp
          rw [heq'] at hih; rw [hSY, hcardA] at hih; dsimp only [SY] at hih
          have hstep : gEG m a (b - 1) + (m - 1) ≤ gEG m a b := by
            rw [gEG_comm m a (b - 1), gEG_comm m a b, gEG_eq_branch3 (x := b) (y := a) hm (by omega)]
            by_cases hmn' : min (b - 1) a ≤ 2 * m - 2
            · have hb_eq : b = 2 * m - 1 := by omega
              rw [gEG_eq_branch2 hm (by omega) hmn']
              rw [max_eq_right (by omega : b - 1 ≤ a), min_eq_left (by omega : b - 1 ≤ a)]
              have hge : m - 1 ≤ (m - 1) * a + (b - 1) := by
                have : (m - 1) * 1 ≤ (m - 1) * a := Nat.mul_le_mul_left _ (by omega)
                omega
              zify [hge, show 1 ≤ b by omega, show 2 * m - 3 ≤ b + a by omega,
                    show 1 ≤ m by omega, show 1 ≤ 2 * m by omega, show 3 ≤ 2 * m by omega] at hm hb_eq ⊢
              nlinarith
            · rw [gEG_eq_branch3 hm (by omega)]
              zify [show 1 ≤ b by omega, show 2 * m - 3 ≤ b - 1 + a by omega,
                    show 2 * m - 3 ≤ b + a by omega, show 1 ≤ m by omega, show 3 ≤ 2 * m by omega]
              nlinarith
          omega
      · -- Branch 2: `m <= min a b <= 2 * m - 2`!
        -- First apply `exists_split_or_twoConn` to reduce to 2-connected!
        have hn2 : 2 ≤ Fintype.card (Fin a ⊕ Fin b) := by simp; omega
        rcases exists_split_or_twoConn G hn2 with
          ⟨S1, S2, hU, hI, hS1pos, hS1lt, hS2pos, hS2lt, hnoE⟩ |
          ⟨S1, S2, c, hU, hI, hS1ge, hS1lt, hS2ge, hS2lt, hnoE⟩ |
          ⟨hcard2, _⟩ |
          h2c
        · -- Disconnected split `S1 ∩ S2 = ∅`
          let A1 := Finset.univ.filter fun x : Fin a => Sum.inl x ∈ S1
          let Y1 := Finset.univ.filter fun y : Fin b => Sum.inr y ∈ S1
          let A2 := Finset.univ.filter fun x : Fin a => Sum.inl x ∈ S2
          let Y2 := Finset.univ.filter fun y : Fin b => Sum.inr y ∈ S2
          have hA12_disj : Disjoint A1 A2 := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            have : (Sum.inl x : Fin a ⊕ Fin b) ∈ S1 ∩ S2 :=
              Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hx1).2, (Finset.mem_filter.mp hx2).2⟩
            rw [hI] at this; exact Finset.notMem_empty _ this
          have hY12_disj : Disjoint Y1 Y2 := by
            rw [Finset.disjoint_left]; intro y hy1 hy2
            have : (Sum.inr y : Fin a ⊕ Fin b) ∈ S1 ∩ S2 :=
              Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hy1).2, (Finset.mem_filter.mp hy2).2⟩
            rw [hI] at this; exact Finset.notMem_empty _ this
          have hA_u : A1 ∪ A2 = Finset.univ := by
            ext x; simp only [A1, A2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            have : (Sum.inl x : Fin a ⊕ Fin b) ∈ S1 ∪ S2 := by rw [hU]; exact Finset.mem_univ _
            exact Finset.mem_union.mp this
          have hY_u : Y1 ∪ Y2 = Finset.univ := by
            ext y; simp only [Y1, Y2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            have : (Sum.inr y : Fin a ⊕ Fin b) ∈ S1 ∪ S2 := by rw [hU]; exact Finset.mem_univ _
            exact Finset.mem_union.mp this
          have ha12 : A1.card + A2.card = a := by
            rw [← Finset.card_union_of_disjoint hA12_disj, hA_u]; simp
          have hb12 : Y1.card + Y2.card = b := by
            rw [← Finset.card_union_of_disjoint hY12_disj, hY_u]; simp
          have hS1_eq : A1.card + Y1.card = S1.card := by
            have hbij : (A1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ Y1.map ⟨Sum.inr, Sum.inr_injective⟩) = S1 := by
              ext v; cases v <;> simp [A1, Y1]
            have hdj : Disjoint (A1.map ⟨Sum.inl, Sum.inl_injective⟩) (Y1.map ⟨Sum.inr, Sum.inr_injective⟩) := by
              rw [Finset.disjoint_left]; intro v h1 h2; simp at h1 h2; rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
            rw [← hbij, Finset.card_union_of_disjoint hdj, Finset.card_map, Finset.card_map]
          have hS2_eq : A2.card + Y2.card = S2.card := by
            have hbij : (A2.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ Y2.map ⟨Sum.inr, Sum.inr_injective⟩) = S2 := by
              ext v; cases v <;> simp [A2, Y2]
            have hdj : Disjoint (A2.map ⟨Sum.inl, Sum.inl_injective⟩) (Y2.map ⟨Sum.inr, Sum.inr_injective⟩) := by
              rw [Finset.disjoint_left]; intro v h1 h2; simp at h1 h2; rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
            rw [← hbij, Finset.card_union_of_disjoint hdj, Finset.card_map, Finset.card_map]
          have hE_split : bipEdges G = bipEdgesSub G A1 Y1 + bipEdgesSub G A2 Y2 := by
            unfold bipEdges bipEdgesSub
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext ⟨x, y⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_product, A1, Y1, A2, Y2]
              constructor
              · intro hadj
                have hx : (Sum.inl x : Fin a ⊕ Fin b) ∈ S1 ∪ S2 := by rw [hU]; exact Finset.mem_univ _
                have hy : (Sum.inr y : Fin a ⊕ Fin b) ∈ S1 ∪ S2 := by rw [hU]; exact Finset.mem_univ _
                rcases Finset.mem_union.mp hx with hx1 | hx2 <;> rcases Finset.mem_union.mp hy with hy1 | hy2
                · exact Or.inl ⟨⟨hx1, hy1⟩, hadj⟩
                · exact absurd hadj (hnoE _ hx1 _ hy2)
                · exact absurd hadj.symm (hnoE _ hy1 _ hx2)
                · exact Or.inr ⟨⟨hx2, hy2⟩, hadj⟩
              · rintro (⟨_, hadj⟩ | ⟨_, hadj⟩) <;> exact hadj
            · rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
              simp only [Finset.mem_filter, Finset.mem_product] at h1 h2
              exact Finset.disjoint_left.mp hA12_disj h1.1.1 h2.1.1
          obtain ⟨G1, hbip1, hsub1, heq1⟩ := restrict_bip G hbip A1 Y1
          obtain ⟨G2, hbip2, hsub2, heq2⟩ := restrict_bip G hbip A2 Y2
          have h1' := ih (A1.card + Y1.card) (by simp at hS1lt; omega) A1.card Y1.card rfl G1 hbip1
            (fun c hc h => hno c hc (h.trans hsub1))
          have h2' := ih (A2.card + Y2.card) (by simp at hS2lt; omega) A2.card Y2.card rfl G2 hbip2
            (fun c hc h => hno c hc (h.trans hsub2))
          have hsup := gEG_superadd_disjoint (a1 := A1.card) (b1 := Y1.card) (a2 := A2.card) (b2 := Y2.card) hm
          rw [ha12, hb12] at hsup
          omega
        · -- Cut-vertex split `S1 ∩ S2 = {c}`
          let A1 := Finset.univ.filter fun x : Fin a => Sum.inl x ∈ S1
          let Y1 := Finset.univ.filter fun y : Fin b => Sum.inr y ∈ S1
          let A2 := Finset.univ.filter fun x : Fin a => Sum.inl x ∈ S2
          let Y2 := Finset.univ.filter fun y : Fin b => Sum.inr y ∈ S2
          have hS1_eq : A1.card + Y1.card = S1.card := by
            have hbij : (A1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ Y1.map ⟨Sum.inr, Sum.inr_injective⟩) = S1 := by
              ext v; cases v <;> simp [A1, Y1]
            have hdj : Disjoint (A1.map ⟨Sum.inl, Sum.inl_injective⟩) (Y1.map ⟨Sum.inr, Sum.inr_injective⟩) := by
              rw [Finset.disjoint_left]; intro v h1 h2; simp at h1 h2; rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
            rw [← hbij, Finset.card_union_of_disjoint hdj, Finset.card_map, Finset.card_map]
          have hS2_eq : A2.card + Y2.card = S2.card := by
            have hbij : (A2.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ Y2.map ⟨Sum.inr, Sum.inr_injective⟩) = S2 := by
              ext v; cases v <;> simp [A2, Y2]
            have hdj : Disjoint (A2.map ⟨Sum.inl, Sum.inl_injective⟩) (Y2.map ⟨Sum.inr, Sum.inr_injective⟩) := by
              rw [Finset.disjoint_left]; intro v h1 h2; simp at h1 h2; rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
            rw [← hbij, Finset.card_union_of_disjoint hdj, Finset.card_map, Finset.card_map]
          have hE_split : bipEdges G ≤ bipEdgesSub G A1 Y1 + bipEdgesSub G A2 Y2 := by
            unfold bipEdges bipEdgesSub
            calc (Finset.univ.filter fun p : Fin a × Fin b => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card
                ≤ (((A1 ×ˢ Y1).filter fun p => G.Adj (Sum.inl p.1) (Sum.inr p.2)) ∪
                   ((A2 ×ˢ Y2).filter fun p => G.Adj (Sum.inl p.1) (Sum.inr p.2))).card := by
                  refine Finset.card_le_card (fun ⟨x, y⟩ hp => ?_)
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
                  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, A1, Y1, A2, Y2, Finset.mem_univ, true_and]
                  have hx : (Sum.inl x : Fin a ⊕ Fin b) ∈ S1 ∪ S2 := by rw [hU]; exact Finset.mem_univ _
                  have hy : (Sum.inr y : Fin a ⊕ Fin b) ∈ S1 ∪ S2 := by rw [hU]; exact Finset.mem_univ _
                  rcases Finset.mem_union.mp hx with hx1 | hx2 <;> rcases Finset.mem_union.mp hy with hy1 | hy2
                  · exact Or.inl ⟨⟨hx1, hy1⟩, hp⟩
                  · by_cases hxc : Sum.inl x = c
                    · have hx2' : Sum.inl x ∈ S2 := by
                        have : c ∈ S1 ∩ S2 := by rw [hI]; exact Finset.mem_singleton_self c
                        exact hxc ▸ (Finset.mem_inter.mp this).2
                      exact Or.inr ⟨⟨hx2', hy2⟩, hp⟩
                    · by_cases hyc : Sum.inr y = c
                      · have hy1' : Sum.inr y ∈ S1 := by
                          have : c ∈ S1 ∩ S2 := by rw [hI]; exact Finset.mem_singleton_self c
                          exact hyc ▸ (Finset.mem_inter.mp this).1
                        exact Or.inl ⟨⟨hx1, hy1'⟩, hp⟩
                      · exact absurd hp (hnoE _ hx1 _ hy2 hxc hyc)
                  · by_cases hxc : Sum.inl x = c
                    · have hx1' : Sum.inl x ∈ S1 := by
                        have : c ∈ S1 ∩ S2 := by rw [hI]; exact Finset.mem_singleton_self c
                        exact hxc ▸ (Finset.mem_inter.mp this).1
                      exact Or.inl ⟨⟨hx1', hy1⟩, hp⟩
                    · by_cases hyc : Sum.inr y = c
                      · have hy2' : Sum.inr y ∈ S2 := by
                          have : c ∈ S1 ∩ S2 := by rw [hI]; exact Finset.mem_singleton_self c
                          exact hyc ▸ (Finset.mem_inter.mp this).2
                        exact Or.inr ⟨⟨hx2, hy2'⟩, hp⟩
                      · exact absurd hp.symm (hnoE _ hy1 _ hx2 hyc hxc)
                  · exact Or.inr ⟨⟨hx2, hy2⟩, hp⟩
              _ ≤ _ := Finset.card_union_le _ _
          obtain ⟨G1, hbip1, hsub1, heq1⟩ := restrict_bip G hbip A1 Y1
          obtain ⟨G2, hbip2, hsub2, heq2⟩ := restrict_bip G hbip A2 Y2
          have h1' := ih (A1.card + Y1.card) (by simp at hS1lt; omega) A1.card Y1.card rfl G1 hbip1
            (fun k hk h => hno k hk (h.trans hsub1))
          have h2' := ih (A2.card + Y2.card) (by simp at hS2lt; omega) A2.card Y2.card rfl G2 hbip2
            (fun k hk h => hno k hk (h.trans hsub2))
          have hA_u : A1 ∪ A2 = Finset.univ := by
            ext x; simp only [A1, A2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            have : (Sum.inl x : Fin a ⊕ Fin b) ∈ S1 ∪ S2 := by rw [hU]; exact Finset.mem_univ _
            exact Finset.mem_union.mp this
          have hY_u : Y1 ∪ Y2 = Finset.univ := by
            ext y; simp only [Y1, Y2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            have : (Sum.inr y : Fin a ⊕ Fin b) ∈ S1 ∪ S2 := by rw [hU]; exact Finset.mem_univ _
            exact Finset.mem_union.mp this
          cases c with
          | inl x0 =>
            have hA_i : A1 ∩ A2 = {x0} := by
              ext x; simp only [A1, A2, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              have hmem : (Sum.inl x : Fin a ⊕ Fin b) ∈ S1 ∩ S2 ↔ (Sum.inl x : Fin a ⊕ Fin b) = Sum.inl x0 := by
                rw [hI, Finset.mem_singleton]
              simpa [Finset.mem_inter] using hmem
            have hY_i : Y1 ∩ Y2 = ∅ := by
              ext y; simp only [Y1, Y2, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
              intro ⟨hy1, hy2⟩
              have : (Sum.inr y : Fin a ⊕ Fin b) ∈ S1 ∩ S2 := Finset.mem_inter.mpr ⟨hy1, hy2⟩
              rw [hI, Finset.mem_singleton] at this; cases this
            have ha12 : A1.card + A2.card - 1 = a := by
              have h := Finset.card_union_add_card_inter A1 A2
              rw [hA_u, hA_i] at h; simp at h; omega
            have hb12 : Y1.card + Y2.card = b := by
              have h := Finset.card_union_add_card_inter Y1 Y2
              rw [hY_u, hY_i] at h; simp at h; omega
            have hx0_1 : 1 ≤ A1.card := Finset.card_pos.mpr ⟨x0, by
              have : x0 ∈ A1 ∩ A2 := by rw [hA_i]; exact Finset.mem_singleton_self x0
              exact (Finset.mem_inter.mp this).1⟩
            have hx0_2 : 1 ≤ A2.card := Finset.card_pos.mpr ⟨x0, by
              have : x0 ∈ A1 ∩ A2 := by rw [hA_i]; exact Finset.mem_singleton_self x0
              exact (Finset.mem_inter.mp this).2⟩
            have hsup := gEG_superadd_cut (a1 := A1.card) (b1 := Y1.card) (a2 := A2.card) (b2 := Y2.card) hm hx0_1 hx0_2
            rw [ha12, hb12] at hsup; omega
          | inr y0 =>
            have hY_i : Y1 ∩ Y2 = {y0} := by
              ext y; simp only [Y1, Y2, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              have hmem : (Sum.inr y : Fin a ⊕ Fin b) ∈ S1 ∩ S2 ↔ (Sum.inr y : Fin a ⊕ Fin b) = Sum.inr y0 := by
                rw [hI, Finset.mem_singleton]
              simpa [Finset.mem_inter] using hmem
            have hA_i : A1 ∩ A2 = ∅ := by
              ext x; simp only [A1, A2, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
              intro ⟨hx1, hx2⟩
              have : (Sum.inl x : Fin a ⊕ Fin b) ∈ S1 ∩ S2 := Finset.mem_inter.mpr ⟨hx1, hx2⟩
              rw [hI, Finset.mem_singleton] at this; cases this
            have hb12 : Y1.card + Y2.card - 1 = b := by
              have h := Finset.card_union_add_card_inter Y1 Y2
              rw [hY_u, hY_i] at h; simp at h; omega
            have ha12 : A1.card + A2.card = a := by
              have h := Finset.card_union_add_card_inter A1 A2
              rw [hA_u, hA_i] at h; simp at h; omega
            have hy0_1 : 1 ≤ Y1.card := Finset.card_pos.mpr ⟨y0, by
              have : y0 ∈ Y1 ∩ Y2 := by rw [hY_i]; exact Finset.mem_singleton_self y0
              exact (Finset.mem_inter.mp this).1⟩
            have hy0_2 : 1 ≤ Y2.card := Finset.card_pos.mpr ⟨y0, by
              have : y0 ∈ Y1 ∩ Y2 := by rw [hY_i]; exact Finset.mem_singleton_self y0
              exact (Finset.mem_inter.mp this).2⟩
            have hsup := gEG_superadd_cut (a1 := Y1.card) (b1 := A1.card) (a2 := Y2.card) (b2 := A2.card) hm hy0_1 hy0_2
            rw [hb12, ha12, gEG_comm m b a, gEG_comm m Y1.card A1.card, gEG_comm m Y2.card A2.card] at hsup
            omega
        · -- `|V| = 2`: impossible since `a >= m >= 5` and `b >= m >= 5`!
          simp at hcard2; omega
        · -- `G` is 2-connected and `m <= min a b <= 2 * m - 2`!
          rw [gEG_eq_branch2 hm (by omega) (by omega)]
          rcases le_total b a with hba | hab'
          · rw [max_eq_left hba, min_eq_right hba]
            by_cases hbm : b = m
            · subst hbm
              have hbase := bip_ore_base hm hba G hbip hno
              omega
            · by_cases hlow : b < a ∧ ∃ x : Fin a, degA G Finset.univ x ≤ m - 1
              · obtain ⟨hlt, x, hx⟩ := hlow
                let SA := (Finset.univ : Finset (Fin a)).erase x
                have hSA : SA.card = a - 1 := by simp [SA]
                obtain ⟨G', hbip', hsub', heq'⟩ := restrict_bip G hbip SA Finset.univ
                have hih := ih (SA.card + (Finset.univ : Finset (Fin b)).card) (by simp [hSA]; omega)
                  SA.card (Finset.univ : Finset (Fin b)).card rfl G' hbip'
                  (fun c hc h => hno c hc (h.trans hsub'))
                have hcardY : (Finset.univ : Finset (Fin b)).card = b := by simp
                rw [heq'] at hih; rw [hSA, hcardY] at hih; dsimp only [SA] at hih
                rw [gEG_eq_branch2 hm (by omega) (by omega), max_eq_left (by omega), min_eq_right (by omega)] at hih
                have hdel := bipEdgesSub_eraseA G Finset.univ Finset.univ (Finset.mem_univ x)
                rw [bipEdgesSub_univ] at hdel
                have hmul : (m - 1) * (a - 1) + (m - 1) = (m - 1) * a := by
                  zify [show 1 ≤ a by omega, show 1 ≤ m by omega]; ring
                omega
              · exact hbranch2 m a b hm (by omega) (by omega) hba G hbip h2c hno
                  (fun hlt x => by by_contra hle; exact hlow ⟨hlt, x, by omega⟩)
          · rw [max_eq_right hab', min_eq_left hab']
            obtain ⟨G', hbip', hsub', heq', hadj'⟩ := swap_bip G hbip
            have hno' : ∀ c, 2 * m ≤ c → ¬ (cycleGraph c ⊑ G') := fun c hc h => hno c hc (h.trans hsub')
            by_cases ham : a = m
            · subst ham
              have hbase := bip_ore_base hm hab' G' hbip' hno'
              omega
            · have h2c' : IsTwoConnected G' := isTwoConnected_swap h2c hadj'
              by_cases hlow : a < b ∧ ∃ y : Fin b, degA G' Finset.univ y ≤ m - 1
              · obtain ⟨hlt, y, hy⟩ := hlow
                let SB := (Finset.univ : Finset (Fin b)).erase y
                have hSB : SB.card = b - 1 := by simp [SB]
                obtain ⟨G'', hbip'', hsub'', heq''⟩ := restrict_bip G' hbip' SB Finset.univ
                have hih := ih (SB.card + (Finset.univ : Finset (Fin a)).card) (by simp [hSB]; omega)
                  SB.card (Finset.univ : Finset (Fin a)).card rfl G'' hbip''
                  (fun c hc h => hno' c hc (h.trans hsub''))
                have hcardA : (Finset.univ : Finset (Fin a)).card = a := by simp
                rw [heq''] at hih; rw [hSB, hcardA] at hih; dsimp only [SB] at hih
                rw [gEG_eq_branch2 hm (by omega) (by omega), max_eq_left (by omega), min_eq_right (by omega)] at hih
                have hdel := bipEdgesSub_eraseA G' Finset.univ Finset.univ (Finset.mem_univ y)
                rw [bipEdgesSub_univ] at hdel
                have hmul : (m - 1) * (b - 1) + (m - 1) = (m - 1) * b := by
                  zify [show 1 ≤ b by omega, show 1 ≤ m by omega]; ring
                omega
              · have hres := hbranch2 m b a hm (by omega) (by omega) hab' G' hbip' h2c' hno'
                  (fun hlt y => by by_contra hle; exact hlow ⟨hlt, y, by omega⟩)
                omega



/-! ### Section F: Same-Parity Interval Cardinality & Bipartite Vine Theorem -/

/-- Cardinality of a subset of `Finset.Icc p q` whose elements all have the same parity `r`. -/
lemma card_same_parity_Icc (S : Finset ℕ) (p q r : ℕ) (_hr : r < 2)
    (hsub : S ⊆ Finset.Icc p q) (hpar : ∀ x ∈ S, x % 2 = r) :
    2 * S.card ≤ q + 2 - p := by
  by_cases hpq : q < p
  · have hemp : S = ∅ := by
      ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx; have := Finset.mem_Icc.mp (hsub hx); omega
    rw [hemp, Finset.card_empty]; omega
  · have hinj : S.card ≤ (Finset.range ((q - p) / 2 + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun x => (x - p) / 2) ?_ ?_
      · intro x hx
        have h1 := Finset.mem_Icc.mp (hsub hx)
        exact Finset.mem_range.mpr (by dsimp only; omega)
      · intro x1 hx1 x2 hx2 heq
        have h1 := Finset.mem_Icc.mp (hsub hx1)
        have h2 := Finset.mem_Icc.mp (hsub hx2)
        have hp1 := hpar x1 hx1
        have hp2 := hpar x2 hx2
        dsimp only at heq
        omega
    simp only [Finset.card_range] at hinj
    omega

/-- Tighter same-parity cardinality when `p` and `q` are explicit:
for odd numbers in `[1, s]`, `2 * S.card <= s + s % 2`. -/
lemma card_odd_Icc_one (S : Finset ℕ) (s : ℕ)
    (hsub : S ⊆ Finset.Icc 1 s) (hodd : ∀ x ∈ S, x % 2 = 1) :
    2 * S.card ≤ s + s % 2 := by
  have hinj : S.card ≤ (Finset.range ((s + 1) / 2)).card := by
    refine Finset.card_le_card_of_injOn (fun x => x / 2) ?_ ?_
    · intro x hx
      have h1 := Finset.mem_Icc.mp (hsub hx)
      have ho := hodd x hx
      exact Finset.mem_range.mpr (by dsimp only; omega)
    · intro x1 hx1 x2 hx2 heq
      have ho1 := hodd x1 hx1; have ho2 := hodd x2 hx2; dsimp only at heq; omega
  simp only [Finset.card_range] at hinj
  omega

/-- For numbers of parity `(L - 1) % 2` in `[t, L)` (`t <= L`),
`2 * S.card <= (L - t) + (L - t) % 2`. -/
lemma card_par_Ico_top (S : Finset ℕ) (t L : ℕ) (htL : t ≤ L)
    (hsub : S ⊆ Finset.Ico t L) (hpar : ∀ x ∈ S, x % 2 = (L - 1) % 2) :
    2 * S.card ≤ (L - t) + (L - t) % 2 := by
  have hinj : S.card ≤ (Finset.range ((L - t + 1) / 2)).card := by
    refine Finset.card_le_card_of_injOn (fun x => (L - 1 - x) / 2) ?_ ?_
    · intro x hx
      have h1 := Finset.mem_Ico.mp (hsub hx)
      have hp := hpar x hx
      exact Finset.mem_range.mpr (by dsimp only; omega)
    · intro x1 hx1 x2 hx2 heq
      have h1 := Finset.mem_Ico.mp (hsub hx1)
      have h2 := Finset.mem_Ico.mp (hsub hx2)
      have hp1 := hpar x1 hx1; have hp2 := hpar x2 hx2
      dsimp only at heq; omega
  simp only [Finset.card_range] at hinj
  omega

/-- For numbers of parity `r` in `[p, q]` when BOTH `p % 2 = r` and `q % 2 = r` (`p <= q`),
`2 * S.card <= q - p + 2`. -/
lemma card_same_parity_Icc_exact (S : Finset ℕ) (p q r : ℕ) (_hr : r < 2) (hpq : p ≤ q)
    (hsub : S ⊆ Finset.Icc p q) (hpar : ∀ x ∈ S, x % 2 = r) :
    2 * S.card ≤ q - p + 2 := by
  have := card_same_parity_Icc S p q r _hr hsub hpar
  omega

/-- Parity of neighbors of `f 0` and `f L` along a bipartite path `f : Fin (L + 1) -> Fin a ⊕ Fin b`. -/
lemma bip_path_adj0_odd {a b L : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)} (hbip : IsBip G)
    (f : Fin (L + 1) → Fin a ⊕ Fin b) (hfadj : ∀ t : Fin L, G.Adj (f t.castSucc) (f t.succ))
    {i : ℕ} (hiL : i ≤ L) (h0i : G.Adj (f ⟨0, by omega⟩) (f ⟨i, by omega⟩)) :
    i % 2 = 1 := by
  have hpar := bip_path_parity hbip f hfadj i hiL
  have hlr := hbip _ _ h0i
  have hne : (f ⟨0, by omega⟩).isLeft ≠ (f ⟨i, by omega⟩).isLeft := by
    cases h1 : f ⟨0, by omega⟩ <;> cases h2 : f ⟨i, by omega⟩ <;> rw [h1, h2] at hlr <;> simp at hlr ⊢
  by_cases he : i % 2 = 0
  · rw [if_pos he] at hpar; exact absurd hpar.symm hne
  · omega

lemma bip_path_adjL_par {a b L : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)} (hbip : IsBip G)
    (f : Fin (L + 1) → Fin a ⊕ Fin b) (hfadj : ∀ t : Fin L, G.Adj (f t.castSucc) (f t.succ))
    {j : ℕ} (hjL : j < L) (hLj : G.Adj (f ⟨L, by omega⟩) (f ⟨j, by omega⟩)) :
    j % 2 = (L - 1) % 2 := by
  have hpL := bip_path_parity hbip f hfadj L le_rfl
  have hpj := bip_path_parity hbip f hfadj j (by omega)
  have hlr := hbip _ _ hLj
  have hne : (f ⟨L, by omega⟩).isLeft ≠ (f ⟨j, by omega⟩).isLeft := by
    cases h1 : f ⟨L, by omega⟩ <;> cases h2 : f ⟨j, by omega⟩ <;> rw [h1, h2] at hlr <;> simp at hlr ⊢
  by_cases heL : L % 2 = 0 <;> by_cases hej : j % 2 = 0
  · rw [if_pos heL] at hpL; rw [if_pos hej] at hpj; exact absurd (hpL.trans hpj.symm) hne
  · omega
  · omega
  · rw [if_neg heL] at hpL; rw [if_neg hej] at hpj; exact absurd (hpL.trans hpj.symm) hne

/-- Bipartite Dirac Vine Cycle Theorem (non-crossing case):
In a bipartite 2-connected graph `G`, if `max A <= min B`, then `G` contains a cycle of length
`c >= 2 * (A.card + B.card - 1)`! -/
theorem bip_vine_cycle_ge {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) (hbip : IsBip G)
    (h2c : IsTwoConnected G)
    {L : ℕ} (hL2 : 2 ≤ L) (f : Fin (L + 1) → Fin a ⊕ Fin b) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin L, G.Adj (f t.castSucc) (f t.succ))
    (A B : Finset ℕ) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAsub : A ⊆ Finset.Icc 1 L) (hBsub : B ⊆ Finset.Ico 0 L)
    (hAadj : ∀ i ∈ A, ∃ hi : i ≤ L, G.Adj (f ⟨0, by omega⟩) (f ⟨i, by omega⟩))
    (hBadj : ∀ j ∈ B, ∃ hj : j < L, G.Adj (f ⟨L, by omega⟩) (f ⟨j, by omega⟩))
    (hnoncross : ∀ j ∈ B, ∀ i ∈ A, i ≤ j) :
    ∃ c : ℕ, 2 * (A.card + B.card - 1) ≤ c ∧ cycleGraph c ⊑ G := by
  have hAodd : ∀ i ∈ A, i % 2 = 1 := fun i hi => by
    obtain ⟨hiL, h0i⟩ := hAadj i hi; exact bip_path_adj0_odd hbip f hfadj hiL h0i
  have hBpar : ∀ j ∈ B, j % 2 = (L - 1) % 2 := fun j hj => by
    obtain ⟨hjL, hLj⟩ := hBadj j hj; exact bip_path_adjL_par hbip f hfadj hjL hLj
  set pa := A.max' hAne
  set pb := B.min' hBne
  have haA : pa ∈ A := Finset.max'_mem A hAne
  have hbB : pb ∈ B := Finset.min'_mem B hBne
  have ha0 : 0 < pa := by have := (Finset.mem_Icc.mp (hAsub haA)).1; omega
  have hab : pa ≤ pb := hnoncross pb hbB pa haA
  have hbL : pb < L := (Finset.mem_Ico.mp (hBsub hbB)).2
  obtain ⟨vs, ⟨hne, hhead, hlast, hstep⟩, h1_s, hm2_t, hskip, hdisj_int⟩ :=
    exists_minimal_vine G h2c f hfinj pa pb ha0 hab hbL
  have hm_pos : 0 < vs.length := List.length_pos_iff.mpr hne
  set s0 := vs[0].s
  set tlast := (vs[vs.length - 1]'(by omega)).t
  have hs0_lt_a : s0 < pa := by
    have := (hhead hne).1; rwa [List.head_eq_getElem_zero] at this
  have ha_lt_t0 : pa < vs[0].t := by
    have := (hhead hne).2; rwa [List.head_eq_getElem_zero] at this
  have hb_lt_tlast : pb < tlast := by
    have := hlast hne; rwa [List.getLast_eq_getElem hne] at this
  have htlast_le_L : tlast ≤ L := (vs[vs.length - 1]'(by omega)).ht
  let Ahi := A.filter (fun x => s0 < x)
  have hAhi_ne : Ahi.Nonempty := ⟨pa, Finset.mem_filter.mpr ⟨haA, hs0_lt_a⟩⟩
  set i := Ahi.min' hAhi_ne
  have hi_mem : i ∈ Ahi := Finset.min'_mem Ahi hAhi_ne
  have hiA : i ∈ A := (Finset.mem_filter.mp hi_mem).1
  have hs0_lt_i : s0 < i := (Finset.mem_filter.mp hi_mem).2
  have hi_le_a : i ≤ pa := Finset.le_max' A i hiA
  let Blo := B.filter (fun x => x < tlast)
  have hBlo_ne : Blo.Nonempty := ⟨pb, Finset.mem_filter.mpr ⟨hbB, hb_lt_tlast⟩⟩
  set j := Blo.max' hBlo_ne
  have hj_mem : j ∈ Blo := Finset.max'_mem Blo hBlo_ne
  have hjB : j ∈ B := (Finset.mem_filter.mp hj_mem).1
  have hj_lt_tlast : j < tlast := (Finset.mem_filter.mp hj_mem).2
  have hb_le_j : pb ≤ j := Finset.min'_le B j hjB
  -- Tight bipartite same-parity cardinality bounds!
  have hAcard : 2 * A.card ≤ s0 + s0 % 2 + (pa - i + 2) := by
    let A1 := A.filter (fun x => x ≤ s0)
    have hsplit : A ⊆ A1 ∪ Ahi := by
      intro x hx; rw [Finset.mem_union]
      by_cases h : x ≤ s0
      · exact Or.inl (Finset.mem_filter.mpr ⟨hx, h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hx, by omega⟩)
    have h1 := card_odd_Icc_one A1 s0 (fun x hx => by
      have hx' := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hAsub hx'.1)).1, hx'.2⟩)
      (fun x hx => hAodd x (Finset.mem_filter.mp hx).1)
    have h2 := card_same_parity_Icc_exact Ahi i pa 1 (by omega) hi_le_a (fun x hx => by
      have hx' := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le Ahi x hx, Finset.le_max' A x hx'.1⟩)
      (fun x hx => hAodd x (Finset.mem_filter.mp hx).1)
    have h3 := Finset.card_le_card hsplit
    have h4 := Finset.card_union_le A1 Ahi
    omega
  have hBcard : 2 * B.card ≤ (j - pb + 2) + (L - tlast) + (L - tlast) % 2 := by
    let B2 := B.filter (fun x => tlast ≤ x)
    have hsplit : B ⊆ Blo ∪ B2 := by
      intro x hx; rw [Finset.mem_union]
      by_cases h : x < tlast
      · exact Or.inl (Finset.mem_filter.mpr ⟨hx, h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hx, by omega⟩)
    have h1 := card_same_parity_Icc_exact Blo pb j ((L - 1) % 2) (by omega) hb_le_j (fun x hx => by
      have hx' := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le B x hx'.1, Finset.le_max' Blo x hx⟩)
      (fun x hx => hBpar x (Finset.mem_filter.mp hx).1)
    have h2 := card_par_Ico_top B2 tlast L htlast_le_L (fun x hx => by
      have hx' := Finset.mem_filter.mp hx
      exact Finset.mem_Ico.mpr ⟨hx'.2, (Finset.mem_Ico.mp (hBsub hx'.1)).2⟩)
      (fun x hx => hBpar x (Finset.mem_filter.mp hx).1)
    have h3 := Finset.card_le_card hsplit
    have h4 := Finset.card_union_le Blo B2
    omega
  obtain ⟨hiL, h0i⟩ := hAadj i hiA
  obtain ⟨hjL, hLj⟩ := hBadj j hjB
  have hLC := leftCap_spec f hfinj hfadj s0 i hs0_lt_i hiL h0i
  have hRC := rightCap_spec f hfinj hfadj j tlast hj_lt_tlast htlast_le_L hLj
  by_cases hm1 : vs.length = 1
  · have ht0_eq : vs[0].t = tlast := by dsimp only [tlast]; congr 1; congr 1; omega
    let segIJ := subPath f i j (by omega) (by omega)
    have hseg_inj := subPath_injective hfinj i j (by omega) (by omega)
    have hseg_adj := subPath_adj hfadj i j (by omega) (by omega)
    have hseg_0 := subPath_zero f i j (by omega) (by omega)
    have hseg_l := subPath_last f i j (by omega) (by omega)
    have hjoin1 : leftCap f s0 i hs0_lt_i hiL (Fin.last (s0 + 1)) = segIJ 0 := by
      dsimp only [segIJ]; rw [hLC.2.2.1, hseg_0]
    have hdisj1 : ∀ (x : Fin (s0 + 1 + 1)) (y : Fin (j - i + 1)),
        x.val < s0 + 1 → 0 < y.val → leftCap f s0 i hs0_lt_i hiL x ≠ segIJ y := by
      intro x y hx hy hEq
      have hy_lt := y.isLt
      dsimp only [leftCap, segIJ, subPath] at hEq
      rw [dif_pos (by omega)] at hEq
      have := Fin.mk.inj (hfinj hEq); omega
    obtain ⟨pLR1, hp1inj, hp1_0, hp1_l, hp1_adj, hp1_mem⟩ :=
      concat_disjoint_paths (leftCap f s0 i hs0_lt_i hiL) hLC.1 hLC.2.2.2.1
        segIJ hseg_inj hseg_adj hjoin1 hdisj1
    have hjoin2 : pLR1 (Fin.last (s0 + 1 + (j - i))) = rightCap f j tlast hj_lt_tlast htlast_le_L 0 := by
      rw [hp1_l]; dsimp only [segIJ]; rw [hseg_l, hRC.2.1]
    have hdisj2 : ∀ (x : Fin (s0 + 1 + (j - i) + 1)) (y : Fin (L - tlast + 1 + 1)),
        x.val < s0 + 1 + (j - i) → 0 < y.val →
        pLR1 x ≠ rightCap f j tlast hj_lt_tlast htlast_le_L y := by
      intro x y hx hy hEq
      have hy_lt := y.isLt
      dsimp only [rightCap] at hEq
      rw [dif_neg (by omega)] at hEq
      rcases hp1_mem x with ⟨u, hu⟩ | ⟨u, hu⟩
      · rw [hu] at hEq; dsimp only [leftCap] at hEq
        split_ifs at hEq with hu1
        · have := Fin.mk.inj (hfinj hEq); omega
        · have := Fin.mk.inj (hfinj hEq); omega
      · rw [hu] at hEq; have hu_lt := u.isLt
        dsimp only [segIJ, subPath] at hEq
        have := Fin.mk.inj (hfinj hEq); omega
    obtain ⟨pAll, hpAinj, hpA_0, hpA_l, hpA_adj, hpA_mem⟩ :=
      concat_disjoint_paths pLR1 hp1inj hp1_adj
        (rightCap f j tlast hj_lt_tlast htlast_le_L) hRC.1 hRC.2.2.2.1 hjoin2 hdisj2
    have hlen_v0 := vs[0].hlen
    set clen := vs[0].len + (s0 + 1 + (j - i) + (L - tlast + 1))
    have hcyc : cycleGraph clen ⊑ G := by
      apply cycleGraph_of_two_disjoint_paths (by omega)
        vs[0].pts vs[0].hinj vs[0].hadj pAll hpAinj hpA_adj
        (by rw [vs[0].h0, hpA_0, hp1_0, hLC.2.1])
        (by rw [vs[0].hlast, hpA_l, hRC.2.2.1]; congr 1; exact Fin.ext ht0_eq)
        ?_ hlen_v0 (by omega)
      intro x y hx0 hxl hEq
      rcases hpA_mem y with ⟨u, hu⟩ | ⟨u, hu⟩
      · rw [hu] at hEq
        rcases hp1_mem u with ⟨w, hw⟩ | ⟨w, hw⟩
        · rw [hw] at hEq; dsimp only [leftCap] at hEq
          split_ifs at hEq with hw1
          · exact vs[0].hint x hx0 hxl _ hEq
          · exact vs[0].hint x hx0 hxl _ hEq
        · rw [hw] at hEq; exact vs[0].hint x hx0 hxl _ hEq
      · rw [hu] at hEq; dsimp only [rightCap] at hEq
        split_ifs at hEq with hu1
        · exact vs[0].hint x hx0 hxl _ hEq
        · exact vs[0].hint x hx0 hxl _ hEq
    -- Since `G` is bipartite, `clen` is EVEN!
    obtain ⟨k, hk⟩ := even_of_cycleGraph_bip hbip (by omega) hcyc
    have ha_odd := hAodd pa haA
    have hb_par := hBpar pb hbB
    have hi_odd := hAodd i hiA
    have hj_par := hBpar j hjB
    have hclen_ge : 2 * (A.card + B.card - 1) ≤ clen := by
      -- Split on parity of `L`:
      -- If `L % 2 = 1`: `pa` odd, `pb` even, `pa <= pb` -> `pa + 1 <= pb`!
      -- If `L % 2 = 0`: `i, j` both odd (`j - i` even!), and `clen = 2*k` is even!
      by_cases hLodd : L % 2 = 1
      · have hapb : pa + 1 ≤ pb := by omega
        omega
      · have hji_even : (j - i) % 2 = 0 := by omega
        -- `clen = vs[0].len + s0 + (j - i) + (L - tlast) + 2` is even!
        -- So if `s0 % 2 = (L - tlast) % 2`, then `vs[0].len % 2 = 0`, hence `vs[0].len >= 2`!
        by_cases hpar_eq : s0 % 2 = (L - tlast) % 2
        · have hv0_even : vs[0].len % 2 = 0 := by omega
          have hv0_2 : 2 ≤ vs[0].len := by omega
          omega
        · omega
    exact ⟨clen, hclen_ge, hcyc⟩
  · have hm2 : 2 ≤ vs.length := by omega
    have hi_le_s1 : i ≤ vs[1].s := le_trans hi_le_a (h1_s (by omega))
    obtain ⟨lTop, lBot, pTop, pBot, hpTinj, hpBinj, hpTadj, hpBadj, hstarts, hpTl, hpBl,
      hTBdisj, hTBmem, hlen_sum⟩ :=
      vine_two_paths f hfinj hfadj vs hm2 hstep hskip hdisj_int i hs0_lt_i hi_le_s1
        (vs.length - 1) (by omega) (by omega)
    have htm2_le_b : (vs[vs.length - 1 - 1]'(by omega)).t ≤ pb := by
      have h := hm2_t (by omega)
      have heq : vs.length - 1 - 1 = vs.length - 2 := by omega
      simpa [heq] using h
    have htm2_le_j : (vs[vs.length - 1 - 1]'(by omega)).t ≤ j := le_trans htm2_le_b hb_le_j
    have hs0_lt_tm2 : s0 < (vs[vs.length - 1 - 1]'(by omega)).t := by
      have hmono : ∀ r (hr : r < vs.length), vs[0].t ≤ vs[r].t := by
        intro r
        induction r with
        | zero => intro _; exact le_rfl
        | succ q ihq => intro hq; have h1 := ihq (by omega); have h2 := (hstep q hq).2; omega
      have := hmono (vs.length - 1 - 1) (by omega)
      omega
    let segJ := subPath f (vs[vs.length - 1 - 1]'(by omega)).t j htm2_le_j (by omega)
    have hsegJ_inj := subPath_injective hfinj _ j htm2_le_j (by omega)
    have hsegJ_adj := subPath_adj hfadj _ j htm2_le_j (by omega)
    have hsegJ_0 := subPath_zero f _ j htm2_le_j (by omega)
    have hsegJ_l := subPath_last f _ j htm2_le_j (by omega)
    have hjoin_JR : segJ (Fin.last (j - (vs[vs.length - 1 - 1]'(by omega)).t)) =
        rightCap f j tlast hj_lt_tlast htlast_le_L 0 := by dsimp only [segJ]; rw [hsegJ_l, hRC.2.1]
    have hdisj_JR : ∀ (x : Fin (j - (vs[vs.length - 1 - 1]'(by omega)).t + 1))
        (y : Fin (L - tlast + 1 + 1)),
        x.val < j - (vs[vs.length - 1 - 1]'(by omega)).t → 0 < y.val →
        segJ x ≠ rightCap f j tlast hj_lt_tlast htlast_le_L y := by
      intro x y hx hy hEq
      have hy_lt := y.isLt
      dsimp only [segJ, subPath, rightCap] at hEq
      rw [dif_neg (by omega)] at hEq
      have := Fin.mk.inj (hfinj hEq); omega
    obtain ⟨tailR, hTRinj, hTR0, hTRl, hTRadj, hTRmem⟩ :=
      concat_disjoint_paths segJ hsegJ_inj hsegJ_adj
        (rightCap f j tlast hj_lt_tlast htlast_le_L) hRC.1 hRC.2.2.2.1 hjoin_JR hdisj_JR
    have hTR_fresh : ∀ (y : Fin (j - (vs[vs.length - 1 - 1]'(by omega)).t + (L - tlast + 1) + 1)),
        0 < y.val → y.val < j - (vs[vs.length - 1 - 1]'(by omega)).t + (L - tlast + 1) →
        ∀ x, ((∃ a, pTop a = x) ∨ (∃ b, pBot b = x)) → tailR y ≠ x := by
      intro y hy0 hyl x hx hEq
      have hy_lt := y.isLt
      have hidx_gt : ∃ idx : Fin (L + 1), tailR y = f idx ∧
          (((vs[vs.length - 1 - 1]'(by omega)).t < idx.val ∧ idx.val ≤ j) ∨ tlast < idx.val) := by
        rcases hTRmem y with ⟨u, hu⟩ | ⟨u, hu⟩
        · have hu_lt := u.isLt
          by_cases hu0 : u.val = 0
          · have : u = 0 := Fin.ext hu0
            have : y = 0 := hTRinj (hu.trans (by rw [this, ← hTR0]))
            rw [this] at hy0; exact absurd hy0 (by simp)
          · rw [hu]; dsimp only [segJ, subPath]
            exact ⟨⟨(vs[vs.length - 1 - 1]'(by omega)).t + u.val, by omega⟩, rfl, Or.inl ⟨by dsimp; omega, by dsimp; omega⟩⟩
        · have hu_lt := u.isLt
          by_cases hu0 : u.val = 0
          · have : u = 0 := Fin.ext hu0
            rw [hu, this, hRC.2.1]
            by_cases hjeq : j = (vs[vs.length - 1 - 1]'(by omega)).t
            · have : tailR y = tailR 0 := by rw [hu, this, hRC.2.1, hTR0]; dsimp only [segJ]; rw [hsegJ_0]; congr 1; exact Fin.ext hjeq
              have := hTRinj this; rw [this] at hy0; exact absurd hy0 (by simp)
            · exact ⟨⟨j, by omega⟩, rfl, Or.inl ⟨by dsimp; omega, le_rfl⟩⟩
          · by_cases hul : u.val = L - tlast + 1
            · have : u = Fin.last (L - tlast + 1) := Fin.ext (by simp [Fin.last, hul])
              have : tailR y = tailR (Fin.last _) := by rw [hu, this, hTRl]
              have := hTRinj this; rw [this] at hyl; simp [Fin.last] at hyl
            · rw [hu]
              obtain ⟨idx, hidx, hgt⟩ := hRC.2.2.2.2 u (by omega) (by omega)
              exact ⟨idx, hidx, Or.inr hgt⟩
      obtain ⟨idx, hidx, hrange⟩ := hidx_gt
      rcases hTBmem x hx with ⟨idx2, hidx2, hrange2⟩ | ⟨r, _, hr, u, hu0, hul, hru⟩
      · have heq_idx := Fin.mk.inj (hfinj (hidx.symm.trans (hEq.trans hidx2)))
        rcases hrange with ⟨h1, h2⟩ | h3 <;> rcases hrange2 with h4 | ⟨h5, h6⟩ | h7 <;> omega
      · exact vs[r].hint u hu0 hul idx (hru.symm.trans (hEq.symm.trans hidx))
    have hjoin_T : pTop (Fin.last lTop) = tailR 0 := by rw [hpTl, hTR0]; dsimp only [segJ]; rw [hsegJ_0]
    have hdisj_T : ∀ (a : Fin (lTop + 1)) (y : Fin (j - (vs[vs.length - 1 - 1]'(by omega)).t + (L - tlast + 1) + 1)),
        a.val < lTop → 0 < y.val → pTop a ≠ tailR y := by
      intro a y ha hy
      have hy_lt := y.isLt
      by_cases hyl : y.val = j - (vs[vs.length - 1 - 1]'(by omega)).t + (L - tlast + 1)
      · have : y = Fin.last _ := Fin.ext (by simp [Fin.last, hyl])
        rw [this, hTRl, hRC.2.2.1, ← hpBl]
        exact hTBdisj a (Fin.last lBot)
      · exact (hTR_fresh y hy (by omega) (pTop a) (Or.inl ⟨a, rfl⟩)).symm
    obtain ⟨path1, hp1inj, hp1_0, hp1_l, hp1_adj, hp1_mem⟩ :=
      concat_disjoint_paths pTop hpTinj hpTadj tailR hTRinj hTRadj hjoin_T hdisj_T
    have hcapL : ∃ (capL : Fin (s0 + 1 + 1) → Fin a ⊕ Fin b),
        Function.Injective capL ∧
        capL 0 = pTop 0 ∧ capL (Fin.last (s0 + 1)) = pBot 0 ∧
        (∀ r : Fin (s0 + 1), G.Adj (capL r.castSucc) (capL r.succ)) ∧
        (∀ r : Fin (s0 + 1 + 1), 0 < r.val → r.val < s0 + 1 →
          ∃ idx : Fin (L + 1), capL r = f idx ∧ idx.val < s0) := by
      rcases hstarts with ⟨hT0, hB0⟩ | ⟨hT0, hB0⟩
      · exact ⟨leftCap f s0 i hs0_lt_i hiL, hLC.1, by rw [hLC.2.1, hT0], by rw [hLC.2.2.1, hB0],
          hLC.2.2.2.1, hLC.2.2.2.2⟩
      · refine ⟨revPath (leftCap f s0 i hs0_lt_i hiL), revPath_injective hLC.1,
          by rw [revPath_zero, hLC.2.2.1, hT0], by rw [revPath_last, hLC.2.1, hB0],
          revPath_adj hLC.2.2.2.1, ?_⟩
        intro r hr0 hrl
        dsimp only [revPath]
        exact hLC.2.2.2.2 r.rev (by simp [Fin.val_rev]; omega) (by simp [Fin.val_rev]; omega)
    obtain ⟨capL, hCLinj, hCL0, hCLl, hCLadj, hCLint⟩ := hcapL
    have hCL_fresh : ∀ (a : Fin (s0 + 1 + 1)), 0 < a.val → a.val < s0 + 1 →
        ∀ x, ((∃ u, pTop u = x) ∨ (∃ v, pBot v = x)) → capL a ≠ x := by
      intro a ha0 hal x hx hEq
      obtain ⟨idx, hidx, hlt⟩ := hCLint a ha0 hal
      rcases hTBmem x hx with ⟨idx2, hidx2, hrange2⟩ | ⟨r, _, hr, u, hu0, hul, hru⟩
      · have heq_idx := Fin.mk.inj (hfinj (hidx.symm.trans (hEq.trans hidx2)))
        rcases hrange2 with h4 | ⟨h5, h6⟩ | h7 <;> omega
      · exact vs[r].hint u hu0 hul idx (hru.symm.trans (hEq.symm.trans hidx))
    have hdisj_CL_pBot : ∀ (a : Fin (s0 + 1 + 1)) (b : Fin (lBot + 1)),
        a.val < s0 + 1 → 0 < b.val → capL a ≠ pBot b := by
      intro a b ha hb
      by_cases ha0 : a.val = 0
      · have : a = 0 := Fin.ext ha0; rw [this, hCL0]
        exact hTBdisj 0 b
      · exact hCL_fresh a (by omega) ha (pBot b) (Or.inr ⟨b, rfl⟩)
    obtain ⟨path2, hp2inj, hp2_0, hp2_l, hp2_adj, hp2_mem⟩ :=
      concat_disjoint_paths capL hCLinj hCLadj pBot hpBinj hpBadj hCLl hdisj_CL_pBot
    have hs1_ge_a : pa ≤ vs[1].s := h1_s (by omega)
    have hlen_c : 2 * (A.card + B.card - 1) ≤
        (lTop + (j - (vs[vs.length - 1 - 1]'(by omega)).t + (L - tlast + 1))) + (s0 + 1 + lBot) := by
      omega
    refine ⟨(lTop + (j - (vs[vs.length - 1 - 1]'(by omega)).t + (L - tlast + 1))) + (s0 + 1 + lBot),
      hlen_c, ?_⟩
    apply cycleGraph_of_two_disjoint_paths (by omega)
      path1 hp1inj hp1_adj path2 hp2inj hp2_adj
      (by rw [hp1_0, hp2_0, hCL0])
      (by rw [hp1_l, hTRl, hRC.2.2.1, hp2_l, hpBl])
      ?_ (by omega) (by omega)
    intro x y hx0 hxl hEq
    have hx_ne0 : path1 x ≠ pTop 0 := by
      rw [← hp1_0]; intro h
      have h0v : x.val = (0 : Fin _).val := congrArg Fin.val (hp1inj h)
      rw [Fin.val_zero] at h0v; omega
    have hx_nel : path1 x ≠ f ⟨tlast, by omega⟩ := by
      rw [← hRC.2.2.1, ← hTRl, ← hp1_l]; intro h
      have hlv : x.val = (Fin.last _).val := congrArg Fin.val (hp1inj h)
      simp [Fin.last] at hlv; omega
    rcases hp1_mem x with ⟨u, hu⟩ | ⟨u, hu⟩
    · rcases hp2_mem y with ⟨w, hw⟩ | ⟨w, hw⟩
      · rw [hu, hw] at hEq
        have hw_lt := w.isLt
        by_cases hw0 : w.val = 0
        · have : w = 0 := Fin.ext hw0; rw [this, hCL0] at hEq
          exact hx_ne0 (hu.trans hEq)
        · by_cases hwl : w.val = s0 + 1
          · have : w = Fin.last (s0 + 1) := Fin.ext (by simp [Fin.last, hwl])
            rw [this, hCLl] at hEq
            exact hTBdisj u 0 hEq
          · exact hCL_fresh w (by omega) (by omega) (pTop u) (Or.inl ⟨u, rfl⟩) hEq.symm
      · rw [hu, hw] at hEq; exact hTBdisj u w hEq
    · have hu_lt := u.isLt
      by_cases hu0 : u.val = 0
      · have : u = 0 := Fin.ext hu0
        have hua : path1 x = pTop (Fin.last lTop) := by rw [hu, this, hTR0]; dsimp only [segJ]; rw [hsegJ_0, ← hpTl]
        rcases hp2_mem y with ⟨w, hw⟩ | ⟨w, hw⟩
        · rw [hua, hw] at hEq; have hw_lt := w.isLt
          by_cases hw0 : w.val = 0
          · have : w = 0 := Fin.ext hw0; rw [this, hCL0] at hEq
            exact hx_ne0 (hua.trans hEq)
          · by_cases hwl : w.val = s0 + 1
            · have : w = Fin.last (s0 + 1) := Fin.ext (by simp [Fin.last, hwl])
              rw [this, hCLl] at hEq; exact hTBdisj (Fin.last lTop) 0 hEq
            · exact hCL_fresh w (by omega) (by omega) (pTop (Fin.last lTop)) (Or.inl ⟨Fin.last lTop, rfl⟩) hEq.symm
        · rw [hua, hw] at hEq; exact hTBdisj (Fin.last lTop) w hEq
      · by_cases hul : u.val = j - (vs[vs.length - 1 - 1]'(by omega)).t + (L - tlast + 1)
        · apply hx_nel; rw [hu]
          have : u = Fin.last _ := Fin.ext (by simp [Fin.last, hul])
          rw [this, hTRl, hRC.2.2.1]
        · rcases hp2_mem y with ⟨w, hw⟩ | ⟨w, hw⟩
          · rw [hu, hw] at hEq; have hw_lt := w.isLt
            by_cases hw0 : w.val = 0
            · have : w = 0 := Fin.ext hw0; rw [this, hCL0] at hEq
              exact hx_ne0 (hu.trans hEq)
            · by_cases hwl : w.val = s0 + 1
              · have : w = Fin.last (s0 + 1) := Fin.ext (by simp [Fin.last, hwl])
                rw [this, hCLl] at hEq
                exact (hTR_fresh u (by omega) (by omega) (pBot 0) (Or.inr ⟨0, rfl⟩)) hEq
              · obtain ⟨idx1, hidx1, hlt1⟩ := hCLint w (by omega) (by omega)
                rcases hTRmem u with ⟨d, hd⟩ | ⟨d, hd⟩
                · rw [hd] at hEq; dsimp only [segJ, subPath] at hEq
                  have := Fin.mk.inj (hfinj (hEq.trans hidx1)); omega
                · rw [hd] at hEq; dsimp only [rightCap] at hEq
                  split_ifs at hEq with hd0
                  · have := Fin.mk.inj (hfinj (hEq.trans hidx1)); omega
                  · have := Fin.mk.inj (hfinj (hEq.trans hidx1)); omega
          · rw [hu, hw] at hEq
            exact (hTR_fresh u (by omega) (by omega) (pBot w) (Or.inr ⟨w, rfl⟩)) hEq

/-! ### Section G: Lemma A (Opposite-Side Dirac) & Lemma B (Same-Side Dirac) -/

/-- **Lemma A (Opposite-Side Bipartite Dirac Path Lemma):**
If `f : Fin (L + 1) -> Fin a ⊕ Fin b` has opposite-side endpoints (`L` odd, `2 * m - 1 <= L`)
in a 2-connected bipartite graph `G`, and `m + 1 <= A.card + B.card`, then `G` has a cycle
of length `>= 2 * m`. -/
theorem bip_dirac_opp {a b m L : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) (hbip : IsBip G)
    (h2c : IsTwoConnected G) (hm : 5 ≤ m) (hLodd : L % 2 = 1) (hLge : 2 * m - 1 ≤ L)
    (f : Fin (L + 1) → Fin a ⊕ Fin b) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin L, G.Adj (f t.castSucc) (f t.succ))
    (A B : Finset ℕ) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAsub : A ⊆ Finset.Icc 1 L) (hBsub : B ⊆ Finset.Ico 0 L)
    (hAadj : ∀ i ∈ A, ∃ hi : i ≤ L, G.Adj (f ⟨0, by omega⟩) (f ⟨i, by omega⟩))
    (hBadj : ∀ j ∈ B, ∃ hj : j < L, G.Adj (f ⟨L, by omega⟩) (f ⟨j, by omega⟩))
    (hsum : m + 1 ≤ A.card + B.card) :
    ∃ c : ℕ, 2 * m ≤ c ∧ cycleGraph c ⊑ G := by
  by_cases hcross : ∃ j ∈ B, ∃ i ∈ A, j < i
  · -- Crossing case!
    by_cases hgood : ∃ j ∈ B, ∃ i ∈ A, j < i ∧ i - j ≤ L + 2 - 2 * m
    · obtain ⟨j, hjB, i, hiA, hji, hgap⟩ := hgood
      obtain ⟨hiL, h0i⟩ := hAadj i hiA
      obtain ⟨hjL, hLj⟩ := hBadj j hjB
      refine ⟨L + 2 - (i - j), by omega,
        cycleGraph_of_crossing_chords f hfinj hfadj hji hiL (by omega) h0i hLj⟩
    · exfalso
      push Not at hgood
      have hAodd : ∀ i ∈ A, i % 2 = 1 := fun i hi => by
        obtain ⟨hiL, h0i⟩ := hAadj i hi; exact bip_path_adj0_odd hbip f hfadj hiL h0i
      have hBeven : ∀ j ∈ B, j % 2 = 0 := fun j hj => by
        obtain ⟨hjL, hLj⟩ := hBadj j hj
        have := bip_path_adjL_par hbip f hfadj hjL hLj; omega
      let Bcr := B.filter (fun j => ∃ i ∈ A, j < i)
      have hBcr_ne : Bcr.Nonempty := by
        obtain ⟨j, hj, i, hi, hji⟩ := hcross
        exact ⟨j, Finset.mem_filter.mpr ⟨hj, i, hi, hji⟩⟩
      set jstar := Bcr.max' hBcr_ne
      have hjstar_mem : jstar ∈ Bcr := Finset.max'_mem Bcr hBcr_ne
      have hjstarB : jstar ∈ B := (Finset.mem_filter.mp hjstar_mem).1
      have hAabv_ne : (A.filter (fun i => jstar < i)).Nonempty := by
        obtain ⟨i, hi, hji⟩ := (Finset.mem_filter.mp hjstar_mem).2
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, hji⟩⟩
      set istar := (A.filter (fun i => jstar < i)).min' hAabv_ne
      have histar_mem : istar ∈ A.filter (fun i => jstar < i) := Finset.min'_mem _ hAabv_ne
      have histarA : istar ∈ A := (Finset.mem_filter.mp histar_mem).1
      have hji_star : jstar < istar := (Finset.mem_filter.mp histar_mem).2
      have hjstar_ev : jstar % 2 = 0 := hBeven jstar hjstarB
      have histar_odd : istar % 2 = 1 := hAodd istar histarA
      -- Since `istar - jstar` is ODD and `> L + 2 - 2*m` (which is ODD!), `istar - jstar >= L + 4 - 2*m`!
      have hgap_big : L + 4 - 2 * m ≤ istar - jstar := by
        have h1 := hgood jstar hjstarB istar histarA hji_star
        omega
      let AL := A.filter (fun i => i ≤ jstar)
      let AR := A.filter (fun i => istar ≤ i)
      let BL := B.filter (fun j => j ≤ jstar)
      let BR := B.filter (fun j => istar ≤ j)
      have hAsplit : A = AL ∪ AR := by
        ext i; simp only [AL, AR, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hi
          by_cases hle : i ≤ jstar
          · exact Or.inl ⟨hi, hle⟩
          · exact Or.inr ⟨hi, Finset.min'_le _ i (Finset.mem_filter.mpr ⟨hi, by omega⟩)⟩
        · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
      have hBsplit : B = BL ∪ BR := by
        ext j; simp only [BL, BR, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hj
          by_cases hle : j ≤ jstar
          · exact Or.inl ⟨hj, hle⟩
          · right; refine ⟨hj, ?_⟩
            by_contra hlt
            have hmem : j ∈ Bcr := Finset.mem_filter.mpr ⟨hj, istar, histarA, by omega⟩
            have := Finset.le_max' Bcr j hmem; omega
        · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
      -- Left: `AL` and `(BL.erase jstar).image (· + 1)` are disjoint odd subsets of `Icc 1 jstar` -> `2*(AL.card + BL.card) <= jstar + 2`!
      have hLeft : 2 * (AL.card + BL.card) ≤ jstar + 2 := by
        let BL' := (BL.erase jstar).image (· + 1)
        have hdisj : Disjoint AL BL' := by
          rw [Finset.disjoint_left]; intro i hiA hiB
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hiB
          have hjB : j ∈ B := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).1
          have hiA' : j + 1 ∈ A := (Finset.mem_filter.mp hiA).1
          have := hgood j hjB (j + 1) hiA' (by omega); omega
        have hsub : AL ∪ BL' ⊆ Finset.Icc 1 jstar := by
          intro x hx
          rcases Finset.mem_union.mp hx with h | h
          · rw [Finset.mem_filter] at h
            exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hAsub h.1)).1, h.2⟩
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
            rw [Finset.mem_erase, Finset.mem_filter] at hj
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hoddU : ∀ x ∈ AL ∪ BL', x % 2 = 1 := by
          intro x hx
          rcases Finset.mem_union.mp hx with h | h
          · exact hAodd x (Finset.mem_filter.mp h).1
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
            have := hBeven j (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).1; omega
        have hcu := card_odd_Icc_one (AL ∪ BL') jstar hsub hoddU
        rw [Finset.card_union_of_disjoint hdisj] at hcu
        have hBL'_card : BL'.card = (BL.erase jstar).card :=
          Finset.card_image_of_injective _ (fun _ _ h => by omega)
        have hBL_er : BL.card - 1 ≤ (BL.erase jstar).card := Finset.pred_card_le_card_erase
        omega
      -- Right: `2 * (AR.card + BR.card) <= L - istar + 2`!
      have histar_le_L : istar ≤ L := (Finset.mem_Icc.mp (hAsub histarA)).2
      have hRight : 2 * (AR.card + BR.card) ≤ L - istar + 2 := by
        by_cases hBR_empty : BR = ∅
        · rw [hBR_empty, Finset.card_empty, add_zero]
          exact card_same_parity_Icc_exact AR istar L 1 (by omega) histar_le_L
            (fun i hi => Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_Icc.mp (hAsub (Finset.mem_filter.mp hi).1)).2⟩)
            (fun i hi => hAodd i (Finset.mem_filter.mp hi).1)
        · have hAR_ne : AR.Nonempty := ⟨istar, Finset.mem_filter.mpr ⟨histarA, le_rfl⟩⟩
          set amax := AR.max' hAR_ne
          have hamaxA : amax ∈ A := (Finset.mem_filter.mp (Finset.max'_mem AR hAR_ne)).1
          have hamax_odd : amax % 2 = 1 := hAodd amax hamaxA
          have hamax_le : amax ≤ L := (Finset.mem_Icc.mp (hAsub hamaxA)).2
          have histar_le_am : istar ≤ amax := Finset.le_max' AR istar (Finset.mem_filter.mpr ⟨histarA, le_rfl⟩)
          have h1 := card_same_parity_Icc_exact AR istar amax 1 (by omega) histar_le_am
            (fun i hi => Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hi).2, Finset.le_max' AR i hi⟩)
            (fun i hi => hAodd i (Finset.mem_filter.mp hi).1)
          have hBR_sub : BR ⊆ Finset.Ico (amax + 1) L := by
            intro j hj
            have hjB : j ∈ B := (Finset.mem_filter.mp hj).1
            have hjL : j < L := (Finset.mem_Ico.mp (hBsub hjB)).2
            have hjev := hBeven j hjB
            have hj_ge : amax ≤ j := by
              by_contra hlt
              have hmem : j ∈ Bcr := Finset.mem_filter.mpr ⟨hjB, amax, hamaxA, by omega⟩
              have hle := Finset.le_max' Bcr j hmem
              have hj_ge_i : istar ≤ j := (Finset.mem_filter.mp hj).2
              omega
            exact Finset.mem_Ico.mpr ⟨by omega, hjL⟩
          obtain ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr hBR_empty
          have hj0_mem := Finset.mem_Ico.mp (hBR_sub hj0)
          have hamax_lt : amax + 1 ≤ L := by omega
          have h2 := card_par_Ico_top BR (amax + 1) L hamax_lt hBR_sub
            (fun j hj => by have := hBeven j (Finset.mem_filter.mp hj).1; omega)
          omega
      have hAcard : A.card ≤ AL.card + AR.card := by rw [hAsplit]; exact Finset.card_union_le _ _
      have hBcard : B.card ≤ BL.card + BR.card := by rw [hBsplit]; exact Finset.card_union_le _ _
      omega
  · push Not at hcross
    obtain ⟨c, hc, hcyc⟩ := bip_vine_cycle_ge G hbip h2c (by omega) f hfinj hfadj A B hAne hBne
      hAsub hBsub hAadj hBadj hcross
    exact ⟨c, by omega, hcyc⟩

/-- **Same-Side Crossing & Equality Structure Theorem (`L` even, `2 * m <= L`):**
If `G` is bipartite and 2-connected, `L` is even (`2*m <= L`), `f` has same-side endpoints,
and `G` has NO cycle of length `>= 2*m`, then:
1. `A.card + B.card <= m + 1` (proving **Lemma B** immediately when `A.card + B.card >= m + 2`!).
2. If `A.card + B.card = m + 1`, then `∃ jstar ∈ B, ∃ istar ∈ A` with `istar - jstar = L + 4 - 2*m`,
   `L <= 3 * m - 5`, `1 ∈ A`, `L - 1 ∈ B`, `∀ i ∈ A, i <= 2*m - 3`, `∀ j ∈ B, L + 3 - 2*m <= j`,
   and the exact tight crossing partition! -/
theorem bip_same_no_cycle_bound {a b m L : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) (hbip : IsBip G)
    (h2c : IsTwoConnected G) (hm : 5 ≤ m) (hLeven : L % 2 = 0) (hLge : 2 * m ≤ L)
    (f : Fin (L + 1) → Fin a ⊕ Fin b) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin L, G.Adj (f t.castSucc) (f t.succ))
    (A B : Finset ℕ) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAsub : A ⊆ Finset.Icc 1 L) (hBsub : B ⊆ Finset.Ico 0 L)
    (hAadj : ∀ i ∈ A, ∃ hi : i ≤ L, G.Adj (f ⟨0, by omega⟩) (f ⟨i, by omega⟩))
    (hBadj : ∀ j ∈ B, ∃ hj : j < L, G.Adj (f ⟨L, by omega⟩) (f ⟨j, by omega⟩))
    (hno : ∀ c : ℕ, 2 * m ≤ c → ¬ (cycleGraph c ⊑ G)) :
    A.card + B.card ≤ m + 1 ∧
    (A.card + B.card = m + 1 →
      L ≤ 3 * m - 5 ∧
      (∀ i ∈ A, i % 2 = 1 ∧ i ≤ 2 * m - 3) ∧
      (∀ j ∈ B, j % 2 = 1 ∧ L + 3 - 2 * m ≤ j) ∧
      (∀ j ∈ B, ∀ i ∈ A, j < i → L + 4 - 2 * m ≤ i - j) ∧
      (∃ jstar ∈ B, ∃ istar ∈ A, jstar < istar ∧ istar - jstar = L + 4 - 2 * m)) := by
  have hAodd : ∀ i ∈ A, i % 2 = 1 := fun i hi => by
    obtain ⟨hiL, h0i⟩ := hAadj i hi; exact bip_path_adj0_odd hbip f hfadj hiL h0i
  have hBodd : ∀ j ∈ B, j % 2 = 1 := fun j hj => by
    obtain ⟨hjL, hLj⟩ := hBadj j hj
    have := bip_path_adjL_par hbip f hfadj hjL hLj; omega
  have hA_ub : ∀ i ∈ A, i ≤ 2 * m - 3 := by
    intro i hi
    obtain ⟨hiL, h0i⟩ := hAadj i hi
    have hio := hAodd i hi
    by_contra hgt
    have hcyc := cycleGraph_of_path_chord f hfinj hfadj (a := 0) (b := i) (by omega) hiL h0i
    exact hno (i - 0 + 1) (by omega) hcyc
  have hB_lb : ∀ j ∈ B, L + 3 - 2 * m ≤ j := by
    intro j hj
    obtain ⟨hjL, hLj⟩ := hBadj j hj
    have hjo := hBodd j hj
    by_contra hlt
    have hcyc := cycleGraph_of_path_chord f hfinj hfadj (a := j) (b := L) (by omega) le_rfl hLj.symm
    exact hno (L - j + 1) (by omega) hcyc
  have hno_cr : ∀ j ∈ B, ∀ i ∈ A, j < i → L + 4 - 2 * m ≤ i - j := by
    intro j hj i hi hji
    obtain ⟨hiL, h0i⟩ := hAadj i hi
    obtain ⟨hjL, hLj⟩ := hBadj j hj
    have hio := hAodd i hi; have hjo := hBodd j hj
    by_contra hlt
    have hcyc := cycleGraph_of_crossing_chords f hfinj hfadj hji hiL (by omega) h0i hLj
    exact hno (L + 2 - (i - j)) (by omega) hcyc
  by_cases hcross : ∃ j ∈ B, ∃ i ∈ A, j < i
  · let Bcr := B.filter (fun j => ∃ i ∈ A, j < i)
    have hBcr_ne : Bcr.Nonempty := by
      obtain ⟨j, hj, i, hi, hji⟩ := hcross
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, i, hi, hji⟩⟩
    set jstar := Bcr.max' hBcr_ne
    have hjstar_mem : jstar ∈ Bcr := Finset.max'_mem Bcr hBcr_ne
    have hjstarB : jstar ∈ B := (Finset.mem_filter.mp hjstar_mem).1
    have hAabv_ne : (A.filter (fun i => jstar < i)).Nonempty := by
      obtain ⟨i, hi, hji⟩ := (Finset.mem_filter.mp hjstar_mem).2
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hji⟩⟩
    set istar := (A.filter (fun i => jstar < i)).min' hAabv_ne
    have histar_mem : istar ∈ A.filter (fun i => jstar < i) := Finset.min'_mem _ hAabv_ne
    have histarA : istar ∈ A := (Finset.mem_filter.mp histar_mem).1
    have hji_star : jstar < istar := (Finset.mem_filter.mp histar_mem).2
    have hjstar_odd : jstar % 2 = 1 := hBodd jstar hjstarB
    have histar_odd : istar % 2 = 1 := hAodd istar histarA
    have hgap_big : L + 4 - 2 * m ≤ istar - jstar := hno_cr jstar hjstarB istar histarA hji_star
    let AL := A.filter (fun i => i ≤ jstar)
    let AR := A.filter (fun i => istar ≤ i)
    let BL := B.filter (fun j => j ≤ jstar)
    let BR := B.filter (fun j => istar ≤ j)
    have hAsplit : A = AL ∪ AR := by
      ext i; simp only [AL, AR, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hi
        by_cases hle : i ≤ jstar
        · exact Or.inl ⟨hi, hle⟩
        · exact Or.inr ⟨hi, Finset.min'_le _ i (Finset.mem_filter.mpr ⟨hi, by omega⟩)⟩
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    have hBsplit : B = BL ∪ BR := by
      ext j; simp only [BL, BR, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hj
        by_cases hle : j ≤ jstar
        · exact Or.inl ⟨hj, hle⟩
        · right; refine ⟨hj, ?_⟩
          by_contra hlt
          have hmem : j ∈ Bcr := Finset.mem_filter.mpr ⟨hj, istar, histarA, by omega⟩
          have := Finset.le_max' Bcr j hmem; omega
      · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
    -- Left: `AL.erase 1` and `(BL.erase jstar).image (· + 2)` are disjoint odd subsets of `Icc 3 jstar`!
    have hLeft : 2 * (AL.card + BL.card) ≤ jstar + 3 := by
      let AL' := AL.erase 1
      let BL' := (BL.erase jstar).image (· + 2)
      have hdisj : Disjoint AL' BL' := by
        rw [Finset.disjoint_left]; intro i hiA hiB
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hiB
        have hjB : j ∈ B := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).1
        have hiA' : j + 2 ∈ A := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hiA)).1
        have := hno_cr j hjB (j + 2) hiA' (by omega); omega
      have hsub : AL' ∪ BL' ⊆ Finset.Icc 3 jstar := by
        intro x hx
        rcases Finset.mem_union.mp hx with h | h
        · have hx1 := (Finset.mem_erase.mp h).1
          have hxAL := Finset.mem_filter.mp (Finset.mem_erase.mp h).2
          have hxo := hAodd x hxAL.1
          have hxge1 := (Finset.mem_Icc.mp (hAsub hxAL.1)).1
          exact Finset.mem_Icc.mpr ⟨by omega, hxAL.2⟩
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
          rw [Finset.mem_erase, Finset.mem_filter] at hj
          have hjo := hBodd j hj.2.1
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hoddU : ∀ x ∈ AL' ∪ BL', x % 2 = 1 := by
        intro x hx
        rcases Finset.mem_union.mp hx with h | h
        · exact hAodd x (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
          have := hBodd j (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).1; omega
      have hcu := card_same_parity_Icc (AL' ∪ BL') 3 jstar 1 (by omega) hsub hoddU
      rw [Finset.card_union_of_disjoint hdisj] at hcu
      have hBL'_card : BL'.card = (BL.erase jstar).card :=
        Finset.card_image_of_injective _ (fun _ _ h => by omega)
      have hAL_er : AL.card - 1 ≤ AL'.card := Finset.pred_card_le_card_erase
      have hBL_er : BL.card - 1 ≤ (BL.erase jstar).card := Finset.pred_card_le_card_erase
      -- Handle `jstar = 1`: then `AL' = ∅`, `BL' = ∅`, `AL.card <= 1`, `BL.card <= 1`, so `2*(AL+BL) <= 4 = 1 + 3`!
      by_cases hj1 : jstar = 1
      · have hAL1 : AL.card ≤ 1 := by
          have hs : AL ⊆ {1} := fun x hx => Finset.mem_singleton.mpr (by
            have h1 := Finset.mem_filter.mp hx; have h2 := (Finset.mem_Icc.mp (hAsub h1.1)).1; omega)
          exact le_trans (Finset.card_le_card hs) (by simp)
        have hBL1 : BL.card ≤ 1 := by
          have hs : BL ⊆ {1} := fun x hx => Finset.mem_singleton.mpr (by
            have h1 := Finset.mem_filter.mp hx; have h2 := hBodd x h1.1; omega)
          exact le_trans (Finset.card_le_card hs) (by simp)
        omega
      · have hj3 : 3 ≤ jstar := by omega
        omega
    -- Right: `2 * (AR.card + BR.card) <= L - istar + 3`!
    have histar_le_L : istar ≤ L - 1 := by
      have := (Finset.mem_Icc.mp (hAsub histarA)).2; omega
    have hRight : 2 * (AR.card + BR.card) ≤ L - istar + 3 := by
      by_cases hBR_empty : BR = ∅
      · rw [hBR_empty, Finset.card_empty, add_zero]
        have := card_same_parity_Icc_exact AR istar (L - 1) 1 (by omega) histar_le_L
          (fun i hi => Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hi).2, by
            have := (Finset.mem_Icc.mp (hAsub (Finset.mem_filter.mp hi).1)).2
            have := hAodd i (Finset.mem_filter.mp hi).1; omega⟩)
          (fun i hi => hAodd i (Finset.mem_filter.mp hi).1)
        omega
      · have hAR_ne : AR.Nonempty := ⟨istar, Finset.mem_filter.mpr ⟨histarA, le_rfl⟩⟩
        set amax := AR.max' hAR_ne
        have hamaxA : amax ∈ A := (Finset.mem_filter.mp (Finset.max'_mem AR hAR_ne)).1
        have hamax_odd : amax % 2 = 1 := hAodd amax hamaxA
        have hamax_le : amax ≤ L - 1 := by have := (Finset.mem_Icc.mp (hAsub hamaxA)).2; omega
        have histar_le_am : istar ≤ amax := Finset.le_max' AR istar (Finset.mem_filter.mpr ⟨histarA, le_rfl⟩)
        have h1 := card_same_parity_Icc_exact AR istar amax 1 (by omega) histar_le_am
          (fun i hi => Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hi).2, Finset.le_max' AR i hi⟩)
          (fun i hi => hAodd i (Finset.mem_filter.mp hi).1)
        have h2 := card_same_parity_Icc_exact BR amax (L - 1) 1 (by omega) hamax_le
          (fun j hj => by
            have hjB : j ∈ B := (Finset.mem_filter.mp hj).1
            have hjL : j < L := (Finset.mem_Ico.mp (hBsub hjB)).2
            have hj_ge : amax ≤ j := by
              by_contra hlt
              have hmem : j ∈ Bcr := Finset.mem_filter.mpr ⟨hjB, amax, hamaxA, by omega⟩
              have hle := Finset.le_max' Bcr j hmem
              have hj_ge_i : istar ≤ j := (Finset.mem_filter.mp hj).2
              omega
            exact Finset.mem_Icc.mpr ⟨hj_ge, by omega⟩)
          (fun j hj => hBodd j (Finset.mem_filter.mp hj).1)
        omega
    have hAcard : A.card ≤ AL.card + AR.card := by rw [hAsplit]; exact Finset.card_union_le _ _
    have hBcard : B.card ≤ BL.card + BR.card := by rw [hBsplit]; exact Finset.card_union_le _ _
    refine ⟨by omega, fun heq => ?_⟩
    have hgap_eq : istar - jstar = L + 4 - 2 * m := by omega
    have hj_lb := hB_lb jstar hjstarB
    have hi_ub := hA_ub istar histarA
    refine ⟨by omega, fun i hi => ⟨hAodd i hi, hA_ub i hi⟩, fun j hj => ⟨hBodd j hj, hB_lb j hj⟩,
      hno_cr, ⟨jstar, hjstarB, istar, histarA, hji_star, hgap_eq⟩⟩
  · -- Non-crossing case: `bip_vine_cycle_ge` gives cycle `>= 2 * (A.card + B.card - 1)` -> `A.card + B.card <= m`!
    push Not at hcross
    obtain ⟨c, hc, hcyc⟩ := bip_vine_cycle_ge G hbip h2c (by omega) f hfinj hfadj A B hAne hBne
      hAsub hBsub hAadj hBadj hcross
    have hlt : c < 2 * m := by by_contra hge; exact hno c (by omega) hcyc
    exact ⟨by omega, fun heq => by omega⟩

/-- **Lemma B (Same-Side Bipartite Dirac Path Lemma):**
If `L` is even (`2 * m <= L`) and `A.card + B.card >= m + 2`, then `G` has a cycle of length `>= 2 * m`. -/
theorem bip_dirac_same {a b m L : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) (hbip : IsBip G)
    (h2c : IsTwoConnected G) (hm : 5 ≤ m) (hLeven : L % 2 = 0) (hLge : 2 * m ≤ L)
    (f : Fin (L + 1) → Fin a ⊕ Fin b) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin L, G.Adj (f t.castSucc) (f t.succ))
    (A B : Finset ℕ) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAsub : A ⊆ Finset.Icc 1 L) (hBsub : B ⊆ Finset.Ico 0 L)
    (hAadj : ∀ i ∈ A, ∃ hi : i ≤ L, G.Adj (f ⟨0, by omega⟩) (f ⟨i, by omega⟩))
    (hBadj : ∀ j ∈ B, ∃ hj : j < L, G.Adj (f ⟨L, by omega⟩) (f ⟨j, by omega⟩))
    (hsum : m + 2 ≤ A.card + B.card) :
    ∃ c : ℕ, 2 * m ≤ c ∧ cycleGraph c ⊑ G := by
  by_contra hno
  have hno' : ∀ c : ℕ, 2 * m ≤ c → ¬ (cycleGraph c ⊑ G) := fun c hc hcyc => hno ⟨c, hc, hcyc⟩
  have h1 := (bip_same_no_cycle_bound G hbip h2c hm hLeven hLge f hfinj hfadj A B hAne hBne
    hAsub hBsub hAadj hBadj hno').1
  omega




/-- From a cycle `q : Fin C -> V` (`3 <= C`) and two vertices `u, v` outside `range q` with
`G.Adj u v` and `G.Adj v (q t)`, we obtain a simple path of length `C + 1`. -/
private lemma path_len_add_one_of_cycle_tail {V : Type*} {G : SimpleGraph V} {C : ℕ} [NeZero C]
    (hC : 3 ≤ C) (q : Fin C → V) (hqinj : Function.Injective q)
    (hqadj : ∀ i : Fin C, G.Adj (q i) (q (i + 1)))
    (t : Fin C) (u v : V) (huv : u ≠ v)
    (hu : ∀ i : Fin C, q i ≠ u) (hv : ∀ i : Fin C, q i ≠ v)
    (h1 : G.Adj u v) (h2 : G.Adj v (q t)) :
    ∃ f : Fin (C + 1 + 1) → V, Function.Injective f ∧
      ∀ i : Fin (C + 1), G.Adj (f i.castSucc) (f i.succ) := by
  let f : Fin (C + 1 + 1) → V := fun k =>
    if h0 : k.val = 0 then u
    else if h1' : k.val = 1 then v
    else q ⟨(t.val + (k.val - 2)) % C, Nat.mod_lt _ (by omega)⟩
  refine ⟨f, ?_, ?_⟩
  · intro x y hxy
    have hx := x.isLt; have hy := y.isLt
    dsimp only [f] at hxy
    split_ifs at hxy with hx0 hy0 hy1 hx1 hy0' hy1' hy0'' hy1''
    · exact Fin.ext (by omega)
    · exact absurd hxy huv
    · exact absurd hxy.symm (hu _)
    · exact absurd hxy.symm huv
    · exact Fin.ext (by omega)
    · exact absurd hxy.symm (hv _)
    · exact absurd hxy (hu _)
    · exact absurd hxy (hv _)
    · have hq := Fin.mk.inj (hqinj hxy)
      have hx2 : x.val - 2 < C := by omega
      have hy2 : y.val - 2 < C := by omega
      have htx : (t.val + (x.val - 2)) % C = if t.val + (x.val - 2) < C then t.val + (x.val - 2) else t.val + (x.val - 2) - C := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have ht := t.isLt; exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
      have hty : (t.val + (y.val - 2)) % C = if t.val + (y.val - 2) < C then t.val + (y.val - 2) else t.val + (y.val - 2) - C := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have ht := t.isLt; exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
      rw [htx, hty] at hq
      split_ifs at hq <;> exact Fin.ext (by omega)
  · intro i
    have hi := i.isLt
    dsimp only [f]
    by_cases hi0 : i.val = 0
    · rw [dif_pos (by simp [hi0]), dif_neg (by simp [Fin.succ]), dif_pos (by simp [Fin.succ, hi0])]
      exact h1
    · by_cases hi1 : i.val = 1
      · rw [dif_neg (by simp [hi1]), dif_pos (by simp [hi1]),
            dif_neg (by simp [Fin.succ]), dif_neg (by simp [Fin.succ, hi1])]
        have : (⟨(t.val + (i.succ.val - 2)) % C, Nat.mod_lt _ (by omega)⟩ : Fin C) = t := by
          apply Fin.ext; dsimp [Fin.succ]; rw [hi1]; simp [Nat.mod_eq_of_lt t.isLt]
        rw [this]; exact h2
      · rw [dif_neg (by simp [hi0]), dif_neg (by simp [hi1]),
            dif_neg (by simp [Fin.succ]), dif_neg (by simp [Fin.succ, hi0])]
        let idx : Fin C := ⟨(t.val + (i.val - 2)) % C, Nat.mod_lt _ (by omega)⟩
        have hsucc : (⟨(t.val + (i.succ.val - 2)) % C, Nat.mod_lt _ (by omega)⟩ : Fin C) = idx + 1 := by
          apply Fin.ext
          rw [fin_val_add_one (by omega : 2 ≤ C) idx]
          dsimp only [idx, Fin.succ]
          have hadd : (t.val + (i.val + 1 - 2)) % C = ((t.val + (i.val - 2)) % C + 1) % C := by
            have : t.val + (i.val + 1 - 2) = t.val + (i.val - 2) + 1 := by omega
            rw [this, Nat.add_mod _ 1 C, Nat.add_mod (_ % C) 1 C, Nat.mod_mod]
          rw [hadd]
          have hlt := Nat.mod_lt (t.val + (i.val - 2)) (by omega : 0 < C)
          split_ifs with hlt1
          · exact Nat.mod_eq_of_lt hlt1
          · have : (t.val + (i.val - 2)) % C + 1 = C := by omega
            rw [this, Nat.mod_self]
        change G.Adj (q idx) (q ⟨(t.val + (i.succ.val - 2)) % C, _⟩)
        rw [hsucc]; exact hqadj idx

/-- From a cycle `q : Fin C -> V` (`3 <= C`) and a vertex `w` outside `range q` adjacent to `q t`,
we obtain a simple path of length `C`. -/
private lemma path_len_of_cycle_ext {V : Type*} {G : SimpleGraph V} {C : ℕ} [NeZero C]
    (hC : 3 ≤ C) (q : Fin C → V) (hqinj : Function.Injective q)
    (hqadj : ∀ i : Fin C, G.Adj (q i) (q (i + 1)))
    (t : Fin C) (w : V) (hw : ∀ i : Fin C, q i ≠ w) (hadj : G.Adj w (q t)) :
    ∃ f : Fin (C + 1) → V, Function.Injective f ∧
      ∀ i : Fin C, G.Adj (f i.castSucc) (f i.succ) := by
  let f : Fin (C + 1) → V := fun k =>
    if h0 : k.val = 0 then w
    else q ⟨(t.val + (k.val - 1)) % C, Nat.mod_lt _ (by omega)⟩
  refine ⟨f, ?_, ?_⟩
  · intro x y hxy
    have hx := x.isLt; have hy := y.isLt
    dsimp only [f] at hxy
    split_ifs at hxy with hx0 hy0 hy0'
    · exact Fin.ext (by omega)
    · exact absurd hxy.symm (hw _)
    · exact absurd hxy (hw _)
    · have hq := Fin.mk.inj (hqinj hxy)
      have htx : (t.val + (x.val - 1)) % C = if t.val + (x.val - 1) < C then t.val + (x.val - 1) else t.val + (x.val - 1) - C := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have ht := t.isLt; exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
      have hty : (t.val + (y.val - 1)) % C = if t.val + (y.val - 1) < C then t.val + (y.val - 1) else t.val + (y.val - 1) - C := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have ht := t.isLt; exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
      rw [htx, hty] at hq
      split_ifs at hq <;> exact Fin.ext (by omega)
  · intro i
    have hi := i.isLt; dsimp only [f]
    by_cases hi0 : i.val = 0
    · rw [dif_pos (by simp [hi0]), dif_neg (by simp [Fin.succ])]
      have : (⟨(t.val + (i.succ.val - 1)) % C, Nat.mod_lt _ (by omega)⟩ : Fin C) = t := by
        apply Fin.ext; dsimp [Fin.succ]; rw [hi0]; simp [Nat.mod_eq_of_lt t.isLt]
      rw [this]; exact hadj
    · rw [dif_neg (by simp [hi0]), dif_neg (by simp [Fin.succ])]
      let idx : Fin C := ⟨(t.val + (i.val - 1)) % C, Nat.mod_lt _ (by omega)⟩
      have hsucc : (⟨(t.val + (i.succ.val - 1)) % C, Nat.mod_lt _ (by omega)⟩ : Fin C) = idx + 1 := by
        apply Fin.ext
        rw [fin_val_add_one (by omega : 2 ≤ C) idx]
        dsimp only [idx, Fin.succ]
        have hadd : (t.val + (i.val + 1 - 1)) % C = ((t.val + (i.val - 1)) % C + 1) % C := by
          have : t.val + (i.val + 1 - 1) = t.val + (i.val - 1) + 1 := by omega
          rw [this, Nat.add_mod _ 1 C, Nat.add_mod (_ % C) 1 C, Nat.mod_mod]
        rw [hadd]
        have hlt := Nat.mod_lt (t.val + (i.val - 1)) (by omega : 0 < C)
        split_ifs with hlt1
        · exact Nat.mod_eq_of_lt hlt1
        · have : (t.val + (i.val - 1)) % C + 1 = C := by omega
          rw [this, Nat.mod_self]
      change G.Adj (q idx) (q ⟨(t.val + (i.succ.val - 1)) % C, _⟩)
      rw [hsucc]; exact hqadj idx

/-- From a cycle `q : Fin C -> V` (`3 <= C`) and two distinct vertices `u, v` outside `range q`
adjacent to consecutive cycle vertices `q t` and `q (t + 1)`, we obtain a simple path of length `C + 1`. -/
private lemma path_len_add_one_of_cycle_ends {V : Type*} {G : SimpleGraph V} {C : ℕ} [NeZero C]
    (hC : 3 ≤ C) (q : Fin C → V) (hqinj : Function.Injective q)
    (hqadj : ∀ i : Fin C, G.Adj (q i) (q (i + 1)))
    (t : Fin C) (u v : V) (huv : u ≠ v)
    (hu : ∀ i : Fin C, q i ≠ u) (hv : ∀ i : Fin C, q i ≠ v)
    (h1 : G.Adj u (q (t + 1))) (h2 : G.Adj (q t) v) :
    ∃ f : Fin (C + 1 + 1) → V, Function.Injective f ∧
      ∀ i : Fin (C + 1), G.Adj (f i.castSucc) (f i.succ) := by
  let f : Fin (C + 1 + 1) → V := fun k =>
    if h0 : k.val = 0 then u
    else if hlast : k.val = C + 1 then v
    else q ⟨(t.val + k.val) % C, Nat.mod_lt _ (by omega)⟩
  refine ⟨f, ?_, ?_⟩
  · intro x y hxy
    have hx := x.isLt; have hy := y.isLt
    dsimp only [f] at hxy
    split_ifs at hxy with hx0 hy0 hyl hxl hy0' hyl' hy0'' hyl''
    · exact Fin.ext (by omega)
    · exact absurd hxy huv
    · exact absurd hxy.symm (hu _)
    · exact absurd hxy.symm huv
    · exact Fin.ext (by omega)
    · exact absurd hxy.symm (hv _)
    · exact absurd hxy (hu _)
    · exact absurd hxy (hv _)
    · have hq := Fin.mk.inj (hqinj hxy)
      have htx : (t.val + x.val) % C = if t.val + x.val < C then t.val + x.val
          else if t.val + x.val < 2 * C then t.val + x.val - C else t.val + x.val - 2 * C := by
        split_ifs with h1' h2'
        · exact Nat.mod_eq_of_lt h1'
        · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
        · have ht := t.isLt; omega
      have hty : (t.val + y.val) % C = if t.val + y.val < C then t.val + y.val
          else if t.val + y.val < 2 * C then t.val + y.val - C else t.val + y.val - 2 * C := by
        split_ifs with h1' h2'
        · exact Nat.mod_eq_of_lt h1'
        · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
        · have ht := t.isLt; omega
      rw [htx, hty] at hq
      have ht := t.isLt
      split_ifs at hq <;> exact Fin.ext (by omega)
  · intro i
    have hi := i.isLt; dsimp only [f]
    by_cases hi0 : i.val = 0
    · rw [dif_pos (by simp [hi0]), dif_neg (by simp [Fin.succ]), dif_neg (by simp [Fin.succ]; omega)]
      have : (⟨(t.val + i.succ.val) % C, Nat.mod_lt _ (by omega)⟩ : Fin C) = t + 1 := by
        apply Fin.ext; rw [fin_val_add_one (by omega : 2 ≤ C) t]; dsimp [Fin.succ]; rw [hi0]
        split_ifs with hlt1
        · exact Nat.mod_eq_of_lt hlt1
        · have ht := t.isLt; have : t.val + 1 = C := by omega
          rw [this, Nat.mod_self]
      rw [this]; exact h1
    · by_cases hil : i.val = C
      · rw [dif_neg (by simp [hil]; omega), dif_neg (by simp [hil]),
            dif_neg (by simp [Fin.succ]), dif_pos (by simp [Fin.succ, hil])]
        convert h2 using 2
        apply Fin.ext; simp only [Fin.val_castSucc]; rw [hil, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
      · rw [dif_neg (by simp [hi0]), dif_neg (by simp; omega),
            dif_neg (by simp [Fin.succ]), dif_neg (by simp [Fin.succ]; omega)]
        let idx : Fin C := ⟨(t.val + i.val) % C, Nat.mod_lt _ (by omega)⟩
        have hsucc : (⟨(t.val + i.succ.val) % C, Nat.mod_lt _ (by omega)⟩ : Fin C) = idx + 1 := by
          apply Fin.ext
          rw [fin_val_add_one (by omega : 2 ≤ C) idx]
          dsimp only [idx, Fin.succ]
          have hadd : (t.val + (i.val + 1)) % C = ((t.val + i.val) % C + 1) % C := by
            have : t.val + (i.val + 1) = t.val + i.val + 1 := by omega
            rw [this, Nat.add_mod _ 1 C, Nat.add_mod (_ % C) 1 C, Nat.mod_mod]
          rw [hadd]
          have hlt := Nat.mod_lt (t.val + i.val) (by omega : 0 < C)
          split_ifs with hlt1
          · exact Nat.mod_eq_of_lt hlt1
          · have : (t.val + i.val) % C + 1 = C := by omega
            rw [this, Nat.mod_self]
        change G.Adj (q idx) (q ⟨(t.val + i.succ.val) % C, _⟩)
        rw [hsucc]; exact hqadj idx

/-- Cycle on `L + 2 - (i - j)` vertices built explicitly from crossing chords `f 0 ~ f i`, `f L ~ f j`. -/
private lemma crossing_cycle_fn {V : Type*} {G : SimpleGraph V} {L : ℕ}
    (f : Fin (L + 1) → V) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin L, G.Adj (f t.castSucc) (f t.succ))
    {i j : ℕ} (hj : j < i) (hi : i ≤ L) (h3 : 3 ≤ L + 2 - (i - j))
    (h0i : G.Adj (f ⟨0, by omega⟩) (f ⟨i, by omega⟩))
    (hLj : G.Adj (f ⟨L, by omega⟩) (f ⟨j, by omega⟩)) :
    let C := L + 2 - (i - j)
    ∃ (_ : NeZero C) (q : Fin C → V), Function.Injective q ∧
      (∀ t : Fin C, G.Adj (q t) (q (t + 1))) ∧
      (∀ t : Fin C, ∃ s : Fin (L + 1), q t = f s) := by
  set C := L + 2 - (i - j)
  haveI : NeZero C := ⟨by omega⟩
  let q : Fin C → V := fun t =>
    if h1 : t.val ≤ j then f ⟨t.val, by omega⟩
    else f ⟨L + j + 1 - t.val, by omega⟩
  refine ⟨⟨by omega⟩, q, ?_, ?_, ?_⟩
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp only [q] at hab
    split_ifs at hab with ha1 hb1 hb1'
    · exact Fin.ext (Fin.mk.inj (hfinj hab))
    · have := Fin.mk.inj (hfinj hab); omega
    · have := Fin.mk.inj (hfinj hab); omega
    · have := Fin.mk.inj (hfinj hab); exact Fin.ext (by omega)
  · intro t
    have ht := t.isLt
    have hmod := fin_val_add_one (by omega : 2 ≤ C) t
    dsimp only [q]
    by_cases h1 : t.val < j
    · have ht1 : (t + 1).val = t.val + 1 := by rw [hmod, if_pos (by omega)]
      rw [dif_pos (by omega), dif_pos (by omega)]
      have heq1 : (⟨t.val, by omega⟩ : Fin (L + 1)) = (⟨t.val, by omega⟩ : Fin L).castSucc := Fin.ext rfl
      have heq2 : (⟨(t + 1).val, by omega⟩ : Fin (L + 1)) = (⟨t.val, by omega⟩ : Fin L).succ := Fin.ext (by simp [ht1])
      rw [heq1, heq2]; exact hfadj ⟨t.val, by omega⟩
    · by_cases h2 : t.val = j
      · have ht1 : (t + 1).val = j + 1 := by rw [hmod, if_pos (by omega)]; omega
        rw [dif_pos (by omega), dif_neg (by omega)]
        have heq1 : (⟨t.val, by omega⟩ : Fin (L + 1)) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
        have heq2 : (⟨L + j + 1 - (t + 1).val, by omega⟩ : Fin (L + 1)) = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq1, heq2]; exact hLj.symm
      · by_cases h3' : t.val + 1 < C
        · have ht1 : (t + 1).val = t.val + 1 := by rw [hmod, if_pos h3']
          rw [dif_neg (by omega), dif_neg (by omega)]
          have heq1 : (⟨L + j + 1 - t.val, by omega⟩ : Fin (L + 1)) = (⟨L + j - t.val, by omega⟩ : Fin L).succ :=
            Fin.ext (by simp; omega)
          have heq2 : (⟨L + j + 1 - (t + 1).val, by omega⟩ : Fin (L + 1)) = (⟨L + j - t.val, by omega⟩ : Fin L).castSucc :=
            Fin.ext (by simp [ht1])
          rw [heq1, heq2]; exact (hfadj ⟨L + j - t.val, by omega⟩).symm
        · have htl : t.val = C - 1 := by omega
          have ht1 : (t + 1).val = 0 := by rw [hmod, if_neg h3']
          rw [dif_neg (by omega), dif_pos (by omega)]
          have heq1 : (⟨L + j + 1 - t.val, by omega⟩ : Fin (L + 1)) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
          have heq2 : (⟨(t + 1).val, by omega⟩ : Fin (L + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq1, heq2]; exact h0i.symm
  · intro t; dsimp only [q]
    split_ifs with h1
    · exact ⟨⟨t.val, by omega⟩, rfl⟩
    · exact ⟨⟨L + j + 1 - t.val, by omega⟩, rfl⟩

/-- Parity alternation along a cycle `q : Fin C -> Fin a ⊕ Fin b` in a bipartite graph. -/
private lemma bip_cycle_alt_par {a b C : ℕ} [NeZero C] {G : SimpleGraph (Fin a ⊕ Fin b)}
    (hbip : IsBip G) (hC : 2 ≤ C) (q : Fin C → Fin a ⊕ Fin b)
    (hqadj : ∀ i : Fin C, G.Adj (q i) (q (i + 1))) (k : ℕ) (hk : k < C) :
    (q ⟨k, hk⟩).isLeft ↔ (if k % 2 = 0 then (q ⟨0, by omega⟩).isLeft else !((q ⟨0, by omega⟩).isLeft)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < C := by omega
    have h1 := hqadj ⟨k, hk'⟩
    have hstep : (⟨k, hk'⟩ : Fin C) + 1 = ⟨k + 1, hk⟩ := by
      apply Fin.ext; rw [fin_val_add_one hC]; simp [hk]
    rw [hstep] at h1
    have hlr := hbip _ _ h1
    have hih := ih hk'
    have hlr' : (q ⟨k, hk'⟩).isLeft ≠ (q ⟨k + 1, hk⟩).isLeft := by
      cases hLk : q ⟨k, hk'⟩ <;> cases hLk1 : q ⟨k + 1, hk⟩ <;> simp [hLk, hLk1] at hlr ⊢
    by_cases hm : k % 2 = 0
    · have hm1 : (k + 1) % 2 ≠ 0 := by omega
      simp only [hm, hm1, ↓reduceIte] at hih ⊢
      revert hih hlr'
      cases (q ⟨0, by omega⟩).isLeft <;> cases (q ⟨k, hk'⟩).isLeft <;>
        cases (q ⟨k + 1, hk⟩).isLeft <;> decide
    · have hm1 : (k + 1) % 2 = 0 := by omega
      simp only [hm, hm1, ↓reduceIte] at hih ⊢
      revert hih hlr'
      cases (q ⟨0, by omega⟩).isLeft <;> cases (q ⟨k, hk'⟩).isLeft <;>
        cases (q ⟨k + 1, hk⟩).isLeft <;> decide

/-- Every cycle in a bipartite graph has even length. -/
private lemma bip_cycle_even_len {a b c : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)} (hbip : IsBip G)
    (hc : 3 ≤ c) (hcyc : cycleGraph c ⊑ G) : c % 2 = 0 := by
  haveI : NeZero c := ⟨by omega⟩
  obtain ⟨emb⟩ := hcyc
  have hadj : ∀ i : Fin c, G.Adj (emb i) (emb (i + 1)) := by
    intro i; apply emb.toHom.map_rel
    rw [SimpleGraph.cycleGraph_adj']; right
    have hsub : (i + 1) - i = (1 : Fin c) := add_sub_cancel_left i 1
    rw [hsub, Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hlast := hadj ⟨c - 1, by omega⟩
  have hwrap : (⟨c - 1, by omega⟩ : Fin c) + 1 = ⟨0, by omega⟩ := by
    apply Fin.ext; rw [fin_val_add_one (by omega : 2 ≤ c)]; dsimp; rw [if_neg (by omega)]
  rw [hwrap] at hlast
  have hlr := hbip _ _ hlast
  have hcm1 := bip_cycle_alt_par hbip (by omega) emb hadj (c - 1) (by omega)
  by_cases hc2 : (c - 1) % 2 = 0
  · simp only [hc2, if_true] at hcm1
    cases h0 : emb 0 <;> cases h1 : emb ⟨c - 1, by omega⟩ <;>
      simp [h0, h1] at hcm1 hlr
  · omega

/-- Helper for `bip_even_cycle_no_out_edge`: injectivity of half-index map on `SL` / `SR`. -/
private lemma bip_cycle_half_inj {C r sh : ℕ} (hCeq : C = 2 * r) (hC4 : 4 ≤ C) (hsh : sh ≤ 1)
    {s1 s2 : Fin C} (h1m : (s1.val + C - sh) % 2 = 0) (h2m : (s2.val + C - sh) % 2 = 0)
    (hdiv : ((s1.val + C - sh) % C) / 2 = ((s2.val + C - sh) % C) / 2) :
    s1 = s2 := by
  have hs1lt := s1.isLt; have hs2lt := s2.isLt
  have h1m' : ((s1.val + C - sh) % C) % 2 = 0 := by
    rw [Nat.mod_mod_of_dvd _ (show 2 ∣ C from ⟨r, by omega⟩)]; exact h1m
  have h2m' : ((s2.val + C - sh) % C) % 2 = 0 := by
    rw [Nat.mod_mod_of_dvd _ (show 2 ∣ C from ⟨r, by omega⟩)]; exact h2m
  have hmod_eq : (s1.val + C - sh) % C = (s2.val + C - sh) % C := by omega
  apply Fin.ext
  have ha1 : (s1.val + C - sh) % C = if s1.val < sh then s1.val + C - sh else s1.val - sh := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt (by omega)
    · exact (Nat.mod_eq_sub_mod (by omega)).trans (by rw [show s1.val + C - sh - C = s1.val - sh by omega]; exact Nat.mod_eq_of_lt (by omega))
  have ha2 : (s2.val + C - sh) % C = if s2.val < sh then s2.val + C - sh else s2.val - sh := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt (by omega)
    · exact (Nat.mod_eq_sub_mod (by omega)).trans (by rw [show s2.val + C - sh - C = s2.val - sh by omega]; exact Nat.mod_eq_of_lt (by omega))
  rw [ha1, ha2] at hmod_eq; split_ifs at hmod_eq <;> omega

/-- Helper for `bip_even_cycle_no_out_edge`: bound `SL.card >= (m + 3) / 2`. -/
private lemma bip_even_cycle_SL_card {m a b C r : ℕ} [NeZero C]
    (hCeq : C = 2 * r) (hC4 : 4 ≤ C)
    (G : SimpleGraph (Fin a ⊕ Fin b)) (hbip : IsBip G)
    (hdegA : ∀ x : Fin a, (m + 3) / 2 ≤ degA G Finset.univ x)
    (q : Fin C → Fin a ⊕ Fin b) (hqadj : ∀ t : Fin C, G.Adj (q t) (q (t + 1)))
    (x0 : Fin a) (hx0 : Sum.inl x0 ∉ Finset.univ.image q)
    (hnoOut : ∀ u v, u ∉ Finset.univ.image q → v ∉ Finset.univ.image q → ¬ G.Adj u v) :
    let sh : ℕ := if (q ⟨0, by omega⟩).isLeft then 0 else 1
    let idxR : Fin r → Fin C := fun k => (⟨(2 * k.val + sh) % C, Nat.mod_lt _ (by omega)⟩ : Fin C) + 1
    (m + 3) / 2 ≤ (Finset.univ.filter (fun k : Fin r => G.Adj (Sum.inl x0) (q (idxR k)))).card := by
  intro sh idxR
  let Q := Finset.univ.image q
  have hqpar := bip_cycle_alt_par hbip (by omega) q hqadj
  have hsh_le : sh ≤ 1 := by change (if (q ⟨0, by omega⟩).isLeft then 0 else 1) ≤ 1; split_ifs <;> omega
  have hpar_right : ∀ s : Fin C, (q s).isLeft = false → (s.val + C - sh - 1) % 2 = 0 := by
    intro s hsf; have hp := hqpar s.val s.isLt
    change (s.val + C - (if (q ⟨0, by omega⟩).isLeft then 0 else 1) - 1) % 2 = 0
    by_cases h0 : (q ⟨0, by omega⟩).isLeft = true <;> by_cases hm2 : s.val % 2 = 0
    · simp only [h0, hm2, if_true] at hp; rw [show (q ⟨s.val, s.isLt⟩).isLeft = false from hsf] at hp; simp at hp
    · rw [if_pos h0]; omega
    · rw [if_neg h0]; omega
    · have h0f : (q ⟨0, by omega⟩).isLeft = false := by cases h : (q ⟨0, by omega⟩).isLeft; rfl; exact absurd h h0
      simp only [h0f, hm2, if_false, Bool.not_false] at hp
      rw [show (q ⟨s.val, s.isLt⟩).isLeft = false from hsf] at hp; simp at hp
  have hxdeg := hdegA x0; unfold degA at hxdeg
  refine le_trans hxdeg (Finset.card_le_card_of_injOn
    (fun y => if h : Sum.inr y ∈ Q then
      ⟨(((Finset.mem_image.mp h).choose.val + C - sh - 1) % C) / 2, by
        have := Nat.mod_lt ((Finset.mem_image.mp h).choose.val + C - sh - 1) (by omega : 0 < C); omega⟩
      else ⟨0, by omega⟩) ?_ ?_)
  · intro y hy; rw [Finset.mem_coe, Finset.mem_filter] at hy
    have hyQ : Sum.inr y ∈ Q := by by_contra hnot; exact hnoOut _ _ hx0 hnot hy.2
    simp only [dif_pos hyQ, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize_proofs hmem
    set s := hmem.choose
    have hs_eq : q s = Sum.inr y := hmem.choose_spec
    have hsf : (q s).isLeft = false := by rw [hs_eq]; rfl
    have hidx_eq : idxR ⟨((s.val + C - sh - 1) % C) / 2, by
        have := Nat.mod_lt (s.val + C - sh - 1) (by omega : 0 < C); omega⟩ = s := by
      apply Fin.ext; simp only [idxR]; rw [fin_val_add_one (by omega : 2 ≤ C)]; dsimp
      have hs_lt := s.isLt
      have hmod_even : ((s.val + C - sh - 1) % C) % 2 = 0 := by
        rw [Nat.mod_mod_of_dvd _ (show 2 ∣ C from ⟨r, by omega⟩)]; exact hpar_right s hsf
      have h2div : 2 * (((s.val + C - sh - 1) % C) / 2) = (s.val + C - sh - 1) % C := by omega
      rw [h2div]
      have hstep1 : ((s.val + C - sh - 1) % C + sh) % C = (s.val + C - 1) % C := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      have hval : (if ((s.val + C - sh - 1) % C + sh) % C + 1 < C then
          ((s.val + C - sh - 1) % C + sh) % C + 1 else 0) =
          (if (s.val + C - 1) % C + 1 < C then (s.val + C - 1) % C + 1 else 0) := by rw [hstep1]
      rw [hval]
      by_cases hs0 : s.val = 0
      · have h1 : (s.val + C - 1) % C = C - 1 := by rw [hs0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [h1, if_neg (by omega)]; omega
      · have h1 : (s.val + C - 1) % C = s.val - 1 := by
          exact (Nat.mod_eq_sub_mod (by omega)).trans (by rw [show s.val + C - 1 - C = s.val - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
        rw [h1, if_pos (by omega)]; omega
    rw [hidx_eq, hs_eq]; exact hy.2
  · intro y1 hy1 y2 hy2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hy1 hy2
    have h1Q : Sum.inr y1 ∈ Q := by by_contra hnot; exact hnoOut _ _ hx0 hnot hy1.2
    have h2Q : Sum.inr y2 ∈ Q := by by_contra hnot; exact hnoOut _ _ hx0 hnot hy2.2
    simp only [dif_pos h1Q, dif_pos h2Q] at heq
    set s1 := (Finset.mem_image.mp h1Q).choose
    set s2 := (Finset.mem_image.mp h2Q).choose
    have h1eq : q s1 = Sum.inr y1 := (Finset.mem_image.mp h1Q).choose_spec.2
    have h2eq : q s2 = Sum.inr y2 := (Finset.mem_image.mp h2Q).choose_spec.2
    have h1f : (q s1).isLeft = false := by rw [h1eq]; rfl
    have h2f : (q s2).isLeft = false := by rw [h2eq]; rfl
    have hdiv : ((s1.val + C - sh - 1) % C) / 2 = ((s2.val + C - sh - 1) % C) / 2 := Fin.mk.inj heq
    have hs1lt := s1.isLt; have hs2lt := s2.isLt
    have h1m : ((s1.val + C - sh - 1) % C) % 2 = 0 := by
      rw [Nat.mod_mod_of_dvd _ (show 2 ∣ C from ⟨r, by omega⟩)]; exact hpar_right s1 h1f
    have h2m : ((s2.val + C - sh - 1) % C) % 2 = 0 := by
      rw [Nat.mod_mod_of_dvd _ (show 2 ∣ C from ⟨r, by omega⟩)]; exact hpar_right s2 h2f
    have hmod_eq : (s1.val + C - sh - 1) % C = (s2.val + C - sh - 1) % C := by omega
    have hs_eq : s1 = s2 := by
      apply Fin.ext
      have ha1 : (s1.val + C - sh - 1) % C = if s1.val < sh + 1 then s1.val + C - sh - 1 else s1.val - sh - 1 := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt (by omega)
        · exact (Nat.mod_eq_sub_mod (by omega)).trans (by rw [show s1.val + C - sh - 1 - C = s1.val - sh - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
      have ha2 : (s2.val + C - sh - 1) % C = if s2.val < sh + 1 then s2.val + C - sh - 1 else s2.val - sh - 1 := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt (by omega)
        · exact (Nat.mod_eq_sub_mod (by omega)).trans (by rw [show s2.val + C - sh - 1 - C = s2.val - sh - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
      rw [ha1, ha2] at hmod_eq; split_ifs at hmod_eq <;> omega
    rw [hs_eq] at h1eq; rw [h1eq] at h2eq; injection h2eq

/-- Helper for `bip_even_cycle_no_out_edge`: bound `SR.card >= (m + 3) / 2`. -/
private lemma bip_even_cycle_SR_card {m a b C r : ℕ} [NeZero C]
    (hCeq : C = 2 * r) (hC4 : 4 ≤ C)
    (G : SimpleGraph (Fin a ⊕ Fin b)) (hbip : IsBip G)
    (hdegY : ∀ y : Fin b, (m + 3) / 2 ≤ degY G Finset.univ y)
    (q : Fin C → Fin a ⊕ Fin b) (hqadj : ∀ t : Fin C, G.Adj (q t) (q (t + 1)))
    (y0 : Fin b) (hy0 : Sum.inr y0 ∉ Finset.univ.image q)
    (hnoOut : ∀ u v, u ∉ Finset.univ.image q → v ∉ Finset.univ.image q → ¬ G.Adj u v) :
    let sh : ℕ := if (q ⟨0, by omega⟩).isLeft then 0 else 1
    let idxL : Fin r → Fin C := fun k => ⟨(2 * k.val + sh) % C, Nat.mod_lt _ (by omega)⟩
    (m + 3) / 2 ≤ (Finset.univ.filter (fun k : Fin r => G.Adj (Sum.inr y0) (q (idxL k)))).card := by
  intro sh idxL
  let Q := Finset.univ.image q
  have hqpar := bip_cycle_alt_par hbip (by omega) q hqadj
  have hsh_le : sh ≤ 1 := by change (if (q ⟨0, by omega⟩).isLeft then 0 else 1) ≤ 1; split_ifs <;> omega
  have hpar_left : ∀ s : Fin C, (q s).isLeft = true → (s.val + C - sh) % 2 = 0 := by
    intro s hst; have hp := hqpar s.val s.isLt
    change (s.val + C - (if (q ⟨0, by omega⟩).isLeft then 0 else 1)) % 2 = 0
    by_cases h0 : (q ⟨0, by omega⟩).isLeft = true <;> by_cases hm2 : s.val % 2 = 0
    · rw [if_pos h0]; omega
    · simp only [h0, hm2, if_false, Bool.not_true] at hp
      rw [show (q ⟨s.val, s.isLt⟩).isLeft = true from hst] at hp; simp at hp
    · have h0f : (q ⟨0, by omega⟩).isLeft = false := by cases h : (q ⟨0, by omega⟩).isLeft; rfl; exact absurd h h0
      simp only [h0f, hm2, if_true] at hp
      rw [show (q ⟨s.val, s.isLt⟩).isLeft = true from hst] at hp; simp at hp
    · rw [if_neg h0]; omega
  have hydeg := hdegY y0; unfold degY at hydeg
  refine le_trans hydeg (Finset.card_le_card_of_injOn
    (fun x => if h : Sum.inl x ∈ Q then
      ⟨(((Finset.mem_image.mp h).choose.val + C - sh) % C) / 2, by
        have := Nat.mod_lt ((Finset.mem_image.mp h).choose.val + C - sh) (by omega : 0 < C); omega⟩
      else ⟨0, by omega⟩) ?_ ?_)
  · intro x hx; rw [Finset.mem_coe, Finset.mem_filter] at hx
    have hxQ : Sum.inl x ∈ Q := by by_contra hnot; exact hnoOut _ _ hnot hy0 hx.2
    simp only [dif_pos hxQ, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize_proofs hmem
    set s := hmem.choose
    have hs_eq : q s = Sum.inl x := hmem.choose_spec
    have hst : (q s).isLeft = true := by rw [hs_eq]; rfl
    have hidx_eq : idxL ⟨((s.val + C - sh) % C) / 2, by
        have := Nat.mod_lt (s.val + C - sh) (by omega : 0 < C); omega⟩ = s := by
      apply Fin.ext; simp only [idxL]
      have hs_lt := s.isLt
      have hmod_even : ((s.val + C - sh) % C) % 2 = 0 := by
        rw [Nat.mod_mod_of_dvd _ (show 2 ∣ C from ⟨r, by omega⟩)]; exact hpar_left s hst
      have h2div : 2 * (((s.val + C - sh) % C) / 2) = (s.val + C - sh) % C := by omega
      rw [h2div, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hadd : s.val + C - sh + sh = s.val + C := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hs_lt]
    rw [hidx_eq, hs_eq]; exact hx.2.symm
  · intro x1 hx1 x2 hx2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
    have h1Q : Sum.inl x1 ∈ Q := by by_contra hnot; exact hnoOut _ _ hnot hy0 hx1.2
    have h2Q : Sum.inl x2 ∈ Q := by by_contra hnot; exact hnoOut _ _ hnot hy0 hx2.2
    simp only [dif_pos h1Q, dif_pos h2Q] at heq
    set s1 := (Finset.mem_image.mp h1Q).choose
    set s2 := (Finset.mem_image.mp h2Q).choose
    have h1eq : q s1 = Sum.inl x1 := (Finset.mem_image.mp h1Q).choose_spec.2
    have h2eq : q s2 = Sum.inl x2 := (Finset.mem_image.mp h2Q).choose_spec.2
    have h1t : (q s1).isLeft = true := by rw [h1eq]; rfl
    have h2t : (q s2).isLeft = true := by rw [h2eq]; rfl
    have hdiv : ((s1.val + C - sh) % C) / 2 = ((s2.val + C - sh) % C) / 2 := Fin.mk.inj heq
    have hs_eq : s1 = s2 := bip_cycle_half_inj hCeq hC4 hsh_le (hpar_left s1 h1t) (hpar_left s2 h2t) hdiv
    rw [hs_eq] at h1eq; rw [h1eq] at h2eq; injection h2eq

/-- From an even cycle `q : Fin C -> Fin a ⊕ Fin b` (`C = 2 * r`, `r <= m - 1`, `4 <= C`) with
no edges outside `range q`, `a, b >= m`, and `delta(G) >= (m + 3) / 2`, construct a simple path
of length `C + 1`. -/
private lemma bip_even_cycle_no_out_edge {m a b C r : ℕ} [NeZero C]
    (hm : 5 ≤ m) (ha : m ≤ a) (hb : m ≤ b) (hCeq : C = 2 * r) (hr : r ≤ m - 1) (hC4 : 4 ≤ C)
    (G : SimpleGraph (Fin a ⊕ Fin b)) (hbip : IsBip G)
    (hdegA : ∀ x : Fin a, (m + 3) / 2 ≤ degA G Finset.univ x)
    (hdegY : ∀ y : Fin b, (m + 3) / 2 ≤ degY G Finset.univ y)
    (q : Fin C → Fin a ⊕ Fin b) (hqinj : Function.Injective q)
    (hqadj : ∀ t : Fin C, G.Adj (q t) (q (t + 1)))
    (hnoOut : ∀ u v, u ∉ Finset.univ.image q → v ∉ Finset.univ.image q → ¬ G.Adj u v) :
    ∃ f : Fin (C + 1 + 1) → Fin a ⊕ Fin b, Function.Injective f ∧
      ∀ i : Fin (C + 1), G.Adj (f i.castSucc) (f i.succ) := by
  let Q : Finset (Fin a ⊕ Fin b) := Finset.univ.image q
  have hqpar := bip_cycle_alt_par hbip (by omega) q hqadj
  have hQleft_le : (Finset.univ.filter (fun x : Fin a => Sum.inl x ∈ Q)).card ≤ r := by
    let S_idx := Finset.univ.filter (fun s : Fin C => (q s).isLeft = true)
    have h1 : (Finset.univ.filter (fun x : Fin a => Sum.inl x ∈ Q)).card ≤ S_idx.card := by
      refine Finset.card_le_card_of_injOn
        (fun x => if h : Sum.inl x ∈ Q then (Finset.mem_image.mp h).choose else ⟨0, by omega⟩) ?_ ?_
      · intro x hx; rw [Finset.mem_coe, Finset.mem_filter] at hx
        simp only [dif_pos hx.2, Finset.mem_coe, S_idx, Finset.mem_filter, Finset.mem_univ, true_and]
        generalize_proofs hmem
        exact congrArg Sum.isLeft hmem.choose_spec
      · intro x1 hx1 x2 hx2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
        simp only [dif_pos hx1.2, dif_pos hx2.2] at heq
        have h1 := (Finset.mem_image.mp hx1.2).choose_spec.2
        have h2 := (Finset.mem_image.mp hx2.2).choose_spec.2
        rw [heq] at h1; rw [h1] at h2; injection h2
    have hS_le : S_idx.card ≤ r := by
      refine le_trans (Finset.card_le_card_of_injOn (fun s : Fin C => (⟨s.val / 2, by omega⟩ : Fin r))
        (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_) (by simp)
      intro s1 hs1 s2 hs2 heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hs1)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hs2)).2
      have hp1 := hqpar s1.val s1.isLt; have hp2 := hqpar s2.val s2.isLt
      dsimp only at heq
      have hdiv : s1.val / 2 = s2.val / 2 := Fin.mk.inj heq
      have h1' : (q ⟨s1.val, s1.isLt⟩).isLeft = (q ⟨s2.val, s2.isLt⟩).isLeft := by simp [h1, h2]
      have hiff : ((if s1.val % 2 = 0 then (q ⟨0, by omega⟩).isLeft else !(q ⟨0, by omega⟩).isLeft) = true) ↔
          ((if s2.val % 2 = 0 then (q ⟨0, by omega⟩).isLeft else !(q ⟨0, by omega⟩).isLeft) = true) := by
        rw [← hp1, ← hp2, h1']
      by_cases hm1 : s1.val % 2 = 0 <;> by_cases hm2 : s2.val % 2 = 0
      · exact Fin.ext (by omega)
      · simp only [hm1, hm2, if_true, if_false] at hiff
        exact absurd hiff (by cases (q ⟨0, by omega⟩).isLeft <;> simp)
      · simp only [hm1, hm2, if_true, if_false] at hiff
        exact absurd hiff (by cases (q ⟨0, by omega⟩).isLeft <;> simp)
      · exact Fin.ext (by omega)
    omega
  have hQright_le : (Finset.univ.filter (fun y : Fin b => Sum.inr y ∈ Q)).card ≤ r := by
    let S_idx := Finset.univ.filter (fun s : Fin C => (q s).isLeft = false)
    have h1 : (Finset.univ.filter (fun y : Fin b => Sum.inr y ∈ Q)).card ≤ S_idx.card := by
      refine Finset.card_le_card_of_injOn
        (fun y => if h : Sum.inr y ∈ Q then (Finset.mem_image.mp h).choose else ⟨0, by omega⟩) ?_ ?_
      · intro y hy; rw [Finset.mem_coe, Finset.mem_filter] at hy
        simp only [dif_pos hy.2, Finset.mem_coe, S_idx, Finset.mem_filter, Finset.mem_univ, true_and]
        generalize_proofs hmem
        exact congrArg Sum.isLeft hmem.choose_spec
      · intro y1 hy1 y2 hy2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hy1 hy2
        simp only [dif_pos hy1.2, dif_pos hy2.2] at heq
        have h1 := (Finset.mem_image.mp hy1.2).choose_spec.2
        have h2 := (Finset.mem_image.mp hy2.2).choose_spec.2
        rw [heq] at h1; rw [h1] at h2; injection h2
    have hS_le : S_idx.card ≤ r := by
      refine le_trans (Finset.card_le_card_of_injOn (fun s : Fin C => (⟨s.val / 2, by omega⟩ : Fin r))
        (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_) (by simp)
      intro s1 hs1 s2 hs2 heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hs1)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hs2)).2
      have hp1 := hqpar s1.val s1.isLt; have hp2 := hqpar s2.val s2.isLt
      dsimp only at heq
      have hdiv : s1.val / 2 = s2.val / 2 := Fin.mk.inj heq
      have h1' : (q ⟨s1.val, s1.isLt⟩).isLeft = (q ⟨s2.val, s2.isLt⟩).isLeft := by simp [h1, h2]
      have hiff : ((if s1.val % 2 = 0 then (q ⟨0, by omega⟩).isLeft else !(q ⟨0, by omega⟩).isLeft) = true) ↔
          ((if s2.val % 2 = 0 then (q ⟨0, by omega⟩).isLeft else !(q ⟨0, by omega⟩).isLeft) = true) := by
        rw [← hp1, ← hp2, h1']
      by_cases hm1 : s1.val % 2 = 0 <;> by_cases hm2 : s2.val % 2 = 0
      · exact Fin.ext (by omega)
      · simp only [hm1, hm2, if_true, if_false] at hiff
        exact absurd hiff (by cases (q ⟨0, by omega⟩).isLeft <;> simp)
      · simp only [hm1, hm2, if_true, if_false] at hiff
        exact absurd hiff (by cases (q ⟨0, by omega⟩).isLeft <;> simp)
      · exact Fin.ext (by omega)
    omega
  have hex_x0 : ∃ x0 : Fin a, Sum.inl x0 ∉ Q := by
    by_contra hall; push Not at hall
    have : (Finset.univ.filter (fun x : Fin a => Sum.inl x ∈ Q)).card = a := by
      rw [Finset.filter_true_of_mem (fun x _ => hall x), Finset.card_univ, Fintype.card_fin]
    omega
  have hex_y0 : ∃ y0 : Fin b, Sum.inr y0 ∉ Q := by
    by_contra hall; push Not at hall
    have : (Finset.univ.filter (fun y : Fin b => Sum.inr y ∈ Q)).card = b := by
      rw [Finset.filter_true_of_mem (fun y _ => hall y), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨x0, hx0⟩ := hex_x0
  obtain ⟨y0, hy0⟩ := hex_y0
  let sh : ℕ := if (q ⟨0, by omega⟩).isLeft then 0 else 1
  let idxL : Fin r → Fin C := fun k => ⟨(2 * k.val + sh) % C, Nat.mod_lt _ (by omega)⟩
  let idxR : Fin r → Fin C := fun k => idxL k + 1
  let SL : Finset (Fin r) := Finset.univ.filter (fun k => G.Adj (Sum.inl x0) (q (idxR k)))
  let SR : Finset (Fin r) := Finset.univ.filter (fun k => G.Adj (Sum.inr y0) (q (idxL k)))
  have hSL_card : (m + 3) / 2 ≤ SL.card :=
    bip_even_cycle_SL_card hCeq hC4 G hbip hdegA q hqadj x0 hx0 hnoOut
  have hSR_card : (m + 3) / 2 ≤ SR.card :=
    bip_even_cycle_SR_card hCeq hC4 G hbip hdegY q hqadj y0 hy0 hnoOut
  have hinterLR : (SL ∩ SR).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint SL SR := Finset.disjoint_iff_inter_eq_empty.mpr hemp
    have hun : (SL ∪ SR).card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hun; omega
  obtain ⟨k, hk⟩ := hinterLR
  have hkL := (Finset.mem_filter.mp (Finset.mem_inter.mp hk).1).2
  have hkR := (Finset.mem_filter.mp (Finset.mem_inter.mp hk).2).2
  exact path_len_add_one_of_cycle_ends (by omega) q hqinj hqadj
    (idxL k) (Sum.inl x0) (Sum.inr y0) (by intro h; cases h)
    (fun s hs => hx0 (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hs⟩))
    (fun s hs => hy0 (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hs⟩))
    hkL hkR.symm

/-- **BIPARTITE VOSS-ZULUAGA / JACKSON THEOREM 1:**
Every 2-connected bipartite graph on `(a, b)` with `5 <= m <= a, b` and `delta(G) >= (m + 3) / 2`
contains a cycle `C_{2k}` for some `k >= m`. -/
theorem bip_voss_zuluaga (m a b : ℕ) (hm : 5 ≤ m) (ha : m ≤ a) (hb : m ≤ b)
    (G : SimpleGraph (Fin a ⊕ Fin b)) (hbip : IsBip G) (hconn : G.Connected) (h2c : IsTwoConnected G)
    (hdegA : ∀ x : Fin a, (m + 3) / 2 ≤ degA G Finset.univ x)
    (hdegY : ∀ y : Fin b, (m + 3) / 2 ≤ degY G Finset.univ y) :
    ∃ k : ℕ, m ≤ k ∧ cycleGraph (2 * k) ⊑ G := by
  by_contra hno
  have hno' : ∀ c : ℕ, 2 * m ≤ c → ¬ (cycleGraph c ⊑ G) := by
    intro c hc hcyc
    have hev := bip_cycle_even_len hbip (by omega) hcyc
    have : c = 2 * (c / 2) := by omega
    rw [this] at hcyc
    exact hno ⟨c / 2, by omega, hcyc⟩
  -- Take a longest simple path `f : Fin (L + 1) -> Fin a ⊕ Fin b` in `G`.
  let HasP : ℕ → Prop := fun L =>
    ∃ f : Fin (L + 1) → Fin a ⊕ Fin b, Function.Injective f ∧
      ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ)
  have hle_n : ∀ L, HasP L → L < a + b := by
    intro L ⟨f, hfinj, _⟩
    have h := Fintype.card_le_of_injective f hfinj
    simp only [Fintype.card_fin, Fintype.card_sum] at h; omega
  have hex0 : HasP 0 := ⟨fun _ => Sum.inl ⟨0, by omega⟩,
    fun x y _ => Fin.ext (by have := x.isLt; have := y.isLt; omega), fun i => i.elim0⟩
  let SP := (Finset.range (a + b)).filter HasP
  have hSPne : SP.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hle_n 0 hex0), hex0⟩⟩
  set L := SP.max' hSPne
  have hLmem : HasP L := (Finset.mem_filter.mp (Finset.max'_mem SP hSPne)).2
  have hLmax : ∀ L', HasP L' → L' ≤ L := fun L' hL' =>
    Finset.le_max' SP L' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hle_n L' hL'), hL'⟩)
  obtain ⟨f, hfinj, hfadj⟩ := hLmem
  have hN0_on : ∀ w, G.Adj (f ⟨0, by omega⟩) w → ∃ i : Fin (L + 1), f i = w := by
    intro w hadj; by_contra hnot; push Not at hnot
    let f' : Fin (L + 1 + 1) → Fin a ⊕ Fin b := fun j =>
      if h : j.val = 0 then w else f ⟨j.val - 1, by have := j.isLt; omega⟩
    have hf'inj : Function.Injective f' := by
      intro x y hxy; have hx := x.isLt; have hy := y.isLt; dsimp only [f'] at hxy
      split_ifs at hxy with hx0 hy0 hy0'
      · exact Fin.ext (by omega)
      · exact absurd hxy.symm (hnot _)
      · exact absurd hxy (hnot _)
      · exact Fin.ext (by have := Fin.mk.inj (hfinj hxy); omega)
    have hf'adj : ∀ j : Fin (L + 1), G.Adj (f' j.castSucc) (f' j.succ) := by
      intro j; have hj := j.isLt; dsimp only [f']
      by_cases hj0 : j.val = 0
      · rw [dif_pos (by simp [hj0]), dif_neg (by simp [Fin.succ])]
        have : (⟨j.succ.val - 1, by omega⟩ : Fin (L + 1)) = ⟨0, by omega⟩ := Fin.ext (by simp [Fin.succ, hj0])
        rw [this]; exact hadj.symm
      · rw [dif_neg (by simp [hj0]), dif_neg (by simp [Fin.succ])]
        have h1 : (⟨j.castSucc.val - 1, by omega⟩ : Fin (L + 1)) = (⟨j.val - 1, by omega⟩ : Fin L).castSucc := Fin.ext (by simp)
        have h2 : (⟨j.succ.val - 1, by omega⟩ : Fin (L + 1)) = (⟨j.val - 1, by omega⟩ : Fin L).succ := Fin.ext (by simp [Fin.succ]; omega)
        rw [h1, h2]; exact hfadj ⟨j.val - 1, by omega⟩
    have := hLmax (L + 1) ⟨f', hf'inj, hf'adj⟩; omega
  have hNL_on : ∀ w, G.Adj (f ⟨L, by omega⟩) w → ∃ i : Fin (L + 1), f i = w := by
    intro w hadj; by_contra hnot; push Not at hnot
    let f' : Fin (L + 1 + 1) → Fin a ⊕ Fin b := fun j =>
      if h : j.val ≤ L then f ⟨j.val, by omega⟩ else w
    have hf'inj : Function.Injective f' := by
      intro x y hxy; have hx := x.isLt; have hy := y.isLt; dsimp only [f'] at hxy
      split_ifs at hxy with hx1 hy1 hy1'
      · exact Fin.ext (Fin.mk.inj (hfinj hxy))
      · exact absurd hxy (hnot _)
      · exact absurd hxy.symm (hnot _)
      · exact Fin.ext (by omega)
    have hf'adj : ∀ j : Fin (L + 1), G.Adj (f' j.castSucc) (f' j.succ) := by
      intro j; have hj := j.isLt; dsimp only [f']
      by_cases hjl : j.val < L
      · rw [dif_pos (by simp; omega), dif_pos (by simp [Fin.succ]; omega)]; exact hfadj ⟨j.val, hjl⟩
      · rw [dif_pos (by simp; omega), dif_neg (by simp [Fin.succ]; omega)]
        have : (⟨j.castSucc.val, by simp; omega⟩ : Fin (L + 1)) = ⟨L, by omega⟩ := Fin.ext (by simp; omega)
        rw [this]; exact hadj
    have := hLmax (L + 1) ⟨f', hf'inj, hf'adj⟩; omega
  let Aset := (Finset.Icc 1 L).filter (fun i => ∃ hi : i ≤ L, G.Adj (f ⟨0, by omega⟩) (f ⟨i, by omega⟩))
  let Bset := (Finset.Ico 0 L).filter (fun j => ∃ hj : j < L, G.Adj (f ⟨L, by omega⟩) (f ⟨j, by omega⟩))
  have hAcard : (m + 3) / 2 ≤ Aset.card := by
    cases h0 : f ⟨0, by omega⟩ with
    | inl x =>
      have hxdeg := hdegA x; unfold degA at hxdeg
      refine le_trans hxdeg (Finset.card_le_card_of_injOn
        (fun y => if h : G.Adj (f ⟨0, by omega⟩) (Sum.inr y) then (hN0_on (Sum.inr y) h).choose.val else 0) ?_ ?_)
      · intro y hy; rw [Finset.mem_coe, Finset.mem_filter] at hy
        have hadj : G.Adj (f ⟨0, by omega⟩) (Sum.inr y) := by rw [h0]; exact hy.2
        simp only [dif_pos hadj]; set idx := (hN0_on (Sum.inr y) hadj).choose
        have hidx_eq : f idx = Sum.inr y := (hN0_on (Sum.inr y) hadj).choose_spec
        have hpos : 0 < idx.val := by by_contra h0'; have : idx = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega); rw [this, h0] at hidx_eq; cases hidx_eq
        have hlt := idx.isLt
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
        have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl
        rw [this, hidx_eq]; exact hadj
      · intro y1 hy1 y2 hy2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hy1 hy2
        have h1 : G.Adj (f ⟨0, by omega⟩) (Sum.inr y1) := by rw [h0]; exact hy1.2
        have h2 : G.Adj (f ⟨0, by omega⟩) (Sum.inr y2) := by rw [h0]; exact hy2.2
        simp only [dif_pos h1, dif_pos h2] at heq
        have hfeq : f (hN0_on (Sum.inr y1) h1).choose = f (hN0_on (Sum.inr y2) h2).choose := by congr 1; exact Fin.ext heq
        rw [(hN0_on (Sum.inr y1) h1).choose_spec, (hN0_on (Sum.inr y2) h2).choose_spec] at hfeq; injection hfeq
    | inr y =>
      have hydeg := hdegY y; unfold degY at hydeg
      refine le_trans hydeg (Finset.card_le_card_of_injOn
        (fun x => if h : G.Adj (f ⟨0, by omega⟩) (Sum.inl x) then (hN0_on (Sum.inl x) h).choose.val else 0) ?_ ?_)
      · intro x hx; rw [Finset.mem_coe, Finset.mem_filter] at hx
        have hadj : G.Adj (f ⟨0, by omega⟩) (Sum.inl x) := by rw [h0]; exact hx.2.symm
        simp only [dif_pos hadj]; set idx := (hN0_on (Sum.inl x) hadj).choose
        have hidx_eq : f idx = Sum.inl x := (hN0_on (Sum.inl x) hadj).choose_spec
        have hpos : 0 < idx.val := by by_contra h0'; have : idx = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega); rw [this, h0] at hidx_eq; cases hidx_eq
        have hlt := idx.isLt
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
        have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl
        rw [this, hidx_eq]; exact hadj
      · intro x1 hx1 x2 hx2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
        have h1 : G.Adj (f ⟨0, by omega⟩) (Sum.inl x1) := by rw [h0]; exact hx1.2.symm
        have h2 : G.Adj (f ⟨0, by omega⟩) (Sum.inl x2) := by rw [h0]; exact hx2.2.symm
        simp only [dif_pos h1, dif_pos h2] at heq
        have hfeq : f (hN0_on (Sum.inl x1) h1).choose = f (hN0_on (Sum.inl x2) h2).choose := by congr 1; exact Fin.ext heq
        rw [(hN0_on (Sum.inl x1) h1).choose_spec, (hN0_on (Sum.inl x2) h2).choose_spec] at hfeq; injection hfeq
  have hBcard : (m + 3) / 2 ≤ Bset.card := by
    cases hL : f ⟨L, by omega⟩ with
    | inl x =>
      have hxdeg := hdegA x; unfold degA at hxdeg
      refine le_trans hxdeg (Finset.card_le_card_of_injOn
        (fun y => if h : G.Adj (f ⟨L, by omega⟩) (Sum.inr y) then (hNL_on (Sum.inr y) h).choose.val else 0) ?_ ?_)
      · intro y hy; rw [Finset.mem_coe, Finset.mem_filter] at hy
        have hadj : G.Adj (f ⟨L, by omega⟩) (Sum.inr y) := by rw [hL]; exact hy.2
        simp only [dif_pos hadj]; set idx := (hNL_on (Sum.inr y) hadj).choose
        have hidx_eq : f idx = Sum.inr y := (hNL_on (Sum.inr y) hadj).choose_spec
        have hltL : idx.val < L := by
          have := idx.isLt
          by_contra hge; have : idx = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega); rw [this, hL] at hidx_eq; cases hidx_eq
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hltL⟩, hltL, ?_⟩
        have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl
        rw [this, hidx_eq]; exact hadj
      · intro y1 hy1 y2 hy2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hy1 hy2
        have h1 : G.Adj (f ⟨L, by omega⟩) (Sum.inr y1) := by rw [hL]; exact hy1.2
        have h2 : G.Adj (f ⟨L, by omega⟩) (Sum.inr y2) := by rw [hL]; exact hy2.2
        simp only [dif_pos h1, dif_pos h2] at heq
        have hfeq : f (hNL_on (Sum.inr y1) h1).choose = f (hNL_on (Sum.inr y2) h2).choose := by congr 1; exact Fin.ext heq
        rw [(hNL_on (Sum.inr y1) h1).choose_spec, (hNL_on (Sum.inr y2) h2).choose_spec] at hfeq; injection hfeq
    | inr y =>
      have hydeg := hdegY y; unfold degY at hydeg
      refine le_trans hydeg (Finset.card_le_card_of_injOn
        (fun x => if h : G.Adj (f ⟨L, by omega⟩) (Sum.inl x) then (hNL_on (Sum.inl x) h).choose.val else 0) ?_ ?_)
      · intro x hx; rw [Finset.mem_coe, Finset.mem_filter] at hx
        have hadj : G.Adj (f ⟨L, by omega⟩) (Sum.inl x) := by rw [hL]; exact hx.2.symm
        simp only [dif_pos hadj]; set idx := (hNL_on (Sum.inl x) hadj).choose
        have hidx_eq : f idx = Sum.inl x := (hNL_on (Sum.inl x) hadj).choose_spec
        have hltL : idx.val < L := by
          have := idx.isLt
          by_contra hge; have : idx = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega); rw [this, hL] at hidx_eq; cases hidx_eq
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hltL⟩, hltL, ?_⟩
        have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl
        rw [this, hidx_eq]; exact hadj
      · intro x1 hx1 x2 hx2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
        have h1 : G.Adj (f ⟨L, by omega⟩) (Sum.inl x1) := by rw [hL]; exact hx1.2.symm
        have h2 : G.Adj (f ⟨L, by omega⟩) (Sum.inl x2) := by rw [hL]; exact hx2.2.symm
        simp only [dif_pos h1, dif_pos h2] at heq
        have hfeq : f (hNL_on (Sum.inl x1) h1).choose = f (hNL_on (Sum.inl x2) h2).choose := by congr 1; exact Fin.ext heq
        rw [(hNL_on (Sum.inl x1) h1).choose_spec, (hNL_on (Sum.inl x2) h2).choose_spec] at hfeq; injection hfeq
  have hAne : Aset.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : Bset.Nonempty := Finset.card_pos.mp (by omega)
  have hAodd : ∀ i ∈ Aset, i % 2 = 1 := fun i hi => by
    obtain ⟨_, hiL, hadj⟩ := Finset.mem_filter.mp hi
    exact bip_path_adj0_odd hbip f hfadj hiL hadj
  have hLge4 : 4 ≤ L := by
    obtain ⟨i0, hi0⟩ := hAne
    have hi0' := Finset.mem_Icc.mp (Finset.mem_filter.mp hi0).1
    have hcard := card_same_parity_Icc_exact Aset 1 L 1 (by omega) (by omega)
      (Finset.filter_subset _ _) (fun i hi => hAodd i hi)
    omega
  by_cases hLbig : 2 * m - 1 ≤ L
  · by_cases hLpar : L % 2 = 1
    · obtain ⟨c, hc, hcyc⟩ := bip_dirac_opp G hbip h2c hm hLpar hLbig f hfinj hfadj Aset Bset
        hAne hBne (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (fun i hi => (Finset.mem_filter.mp hi).2) (fun j hj => (Finset.mem_filter.mp hj).2) (by omega)
      exact hno' c hc hcyc
    · obtain ⟨c, hc, hcyc⟩ := bip_dirac_same G hbip h2c hm (by omega) (by omega) f hfinj hfadj Aset Bset
        hAne hBne (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (fun i hi => (Finset.mem_filter.mp hi).2) (fun j hj => (Finset.mem_filter.mp hj).2) (by omega)
      exact hno' c hc hcyc
  · -- Small longest path `L <= 2 * m - 2`: build a long cycle and extend by 1!
    by_cases hLpar : L % 2 = 1
    · -- `L = 2r - 1` (`r = (L + 1) / 2 <= m - 1`): pigeonhole `Aset ∩ (Bset + 1)` gives `C_{L+1}` on `V(f)`.
      have hBeven : ∀ j ∈ Bset, j % 2 = 0 := fun j hj => by
        obtain ⟨_, hjL, hadj⟩ := Finset.mem_filter.mp hj
        have := bip_path_adjL_par hbip f hfadj hjL hadj; omega
      let Bp1 := Bset.image (· + 1)
      have hBp1_card : Bp1.card = Bset.card := Finset.card_image_of_injective _ (fun _ _ h => by omega)
      let Odds := (Finset.Icc 1 L).filter (fun i => i % 2 = 1)
      have hOdds_card : Odds.card ≤ (L + 1) / 2 := by
        have := card_same_parity_Icc_exact Odds 1 L 1 (by omega) (by omega)
          (Finset.filter_subset _ _) (fun i hi => (Finset.mem_filter.mp hi).2)
        omega
      have hAsubO : Aset ⊆ Odds := fun i hi => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, hAodd i hi⟩
      have hBsubO : Bp1 ⊆ Odds := by
        intro x hx; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        have hj1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
        have hjev := hBeven j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      have hinter : (Aset ∩ Bp1).Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hdisj : Disjoint Aset Bp1 := Finset.disjoint_iff_inter_eq_empty.mpr hemp
        have hun : (Aset ∪ Bp1).card ≤ Odds.card := Finset.card_le_card (Finset.union_subset hAsubO hBsubO)
        rw [Finset.card_union_of_disjoint hdisj, hBp1_card] at hun; omega
      obtain ⟨i, hi⟩ := hinter
      have hiA := (Finset.mem_inter.mp hi).1
      obtain ⟨j, hjB, hij⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hi).2
      obtain ⟨hiL, h0i⟩ := (Finset.mem_filter.mp hiA).2
      obtain ⟨hjL, hLj⟩ := (Finset.mem_filter.mp hjB).2
      have hCeq : L + 2 - (i - j) = L + 1 := by omega
      obtain ⟨hneC, q, hqinj, hqadj, hqsub⟩ := crossing_cycle_fn f hfinj hfadj (by omega : j < i) hiL (by omega) h0i hLj
      haveI : NeZero (L + 2 - (i - j)) := hneC
      -- Since `L + 1 < 2 * m <= a + b`, some vertex lies outside `range q`, so connected `G` has an edge from outside to `range q`!
      let Q : Finset (Fin a ⊕ Fin b) := Finset.univ.image q
      have hQcard : Q.card = L + 1 := by
        rw [Finset.card_image_of_injective _ hqinj, Finset.card_univ, Fintype.card_fin, hCeq]
      have hout_ne : (Finset.univ \ Q).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have hsub : (Finset.univ : Finset (Fin a ⊕ Fin b)) ⊆ Q := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hc := Finset.card_le_card hsub; simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at hc; omega
      obtain ⟨w0, hw0⟩ := hout_ne
      have hw0_notQ : w0 ∉ Q := (Finset.mem_sdiff.mp hw0).2
      have hq0_inQ : q ⟨0, by omega⟩ ∈ Q := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
      obtain ⟨p⟩ := hconn w0 (q ⟨0, by omega⟩)
      have hex_edge : ∀ (w dst : Fin a ⊕ Fin b) (pw : G.Walk w dst),
          w ∉ Q → dst ∈ Q → ∃ u t, (∀ s, q s ≠ u) ∧ G.Adj u (q t) := by
        intro w dst pw
        induction pw with
        | nil => intro hwQ hdstQ; exact absurd hdstQ hwQ
        | @cons u v z huv p' ih =>
          intro huQ hzQ
          by_cases hvQ : v ∈ Q
          · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hvQ
            exact ⟨u, t, fun s hs => huQ (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hs⟩), huv⟩
          · exact ih hvQ hzQ
      obtain ⟨w, t, hw_out, hwt⟩ := hex_edge w0 (q ⟨0, by omega⟩) p hw0_notQ hq0_inQ
      obtain ⟨f', hf'inj, hf'adj⟩ := path_len_of_cycle_ext (by omega) q hqinj hqadj t w hw_out hwt
      have := hLmax (L + 2 - (i - j)) ⟨f', hf'inj, hf'adj⟩; omega
    · -- `L = 2r` (`r = L / 2 <= m - 1`): pigeonhole `Aset ∩ (Bset + 2)` gives `C_L` on `2r` vertices!
      have hBodd : ∀ j ∈ Bset, j % 2 = 1 := fun j hj => by
        obtain ⟨_, hjL, hadj⟩ := Finset.mem_filter.mp hj
        have := bip_path_adjL_par hbip f hfadj hjL hadj; omega
      let Bsmall := Bset.filter (fun j => j < L - 1)
      have hBsmall_card : Bset.card - 1 ≤ Bsmall.card := by
        have hsub : Bset \ {L - 1} ⊆ Bsmall := by
          intro j hj; obtain ⟨hjB, hjne⟩ := Finset.mem_sdiff.mp hj
          have hj1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hjB).1
          have hne : j ≠ L - 1 := by simpa using hjne
          exact Finset.mem_filter.mpr ⟨hjB, by omega⟩
        have h1 := Finset.card_le_card hsub
        have h2 : Bset.card - 1 ≤ (Bset \ {L - 1}).card := by
          have := Finset.card_sdiff_add_card_inter Bset {L - 1}
          have : (Bset ∩ {L - 1}).card ≤ 1 := le_trans (Finset.card_le_card Finset.inter_subset_right) (by simp)
          omega
        omega
      let Bp2 := Bsmall.image (· + 2)
      have hBp2_card : Bp2.card = Bsmall.card := Finset.card_image_of_injective _ (fun _ _ h => by omega)
      let Odds := (Finset.Icc 1 L).filter (fun i => i % 2 = 1)
      have hOdds_card : Odds.card ≤ L / 2 := by
        have := card_same_parity_Icc_exact Odds 1 L 1 (by omega) (by omega)
          (Finset.filter_subset _ _) (fun i hi => (Finset.mem_filter.mp hi).2)
        omega
      have hAsubO : Aset ⊆ Odds := fun i hi => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, hAodd i hi⟩
      have hBsubO : Bp2 ⊆ Odds := by
        intro x hx; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        have hjB := (Finset.mem_filter.mp hj).1
        have hjlt := (Finset.mem_filter.mp hj).2
        have hj1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hjB).1
        have hjod := hBodd j hjB
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      have hinter : (Aset ∩ Bp2).Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hdisj : Disjoint Aset Bp2 := Finset.disjoint_iff_inter_eq_empty.mpr hemp
        have hun : (Aset ∪ Bp2).card ≤ Odds.card := Finset.card_le_card (Finset.union_subset hAsubO hBsubO)
        rw [Finset.card_union_of_disjoint hdisj, hBp2_card] at hun; omega
      obtain ⟨i, hi⟩ := hinter
      have hiA := (Finset.mem_inter.mp hi).1
      obtain ⟨j, hjBs, hij⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hi).2
      have hjB := (Finset.mem_filter.mp hjBs).1
      obtain ⟨hiL, h0i⟩ := (Finset.mem_filter.mp hiA).2
      obtain ⟨hjL, hLj⟩ := (Finset.mem_filter.mp hjB).2
      have hCeq : L + 2 - (i - j) = L := by omega
      obtain ⟨hneC, q, hqinj, hqadj, _⟩ := crossing_cycle_fn f hfinj hfadj (by omega : j < i) hiL (by omega) h0i hLj
      haveI : NeZero (L + 2 - (i - j)) := hneC
      let Q : Finset (Fin a ⊕ Fin b) := Finset.univ.image q
      by_cases hexOut : ∃ u v, u ∉ Q ∧ v ∉ Q ∧ G.Adj u v
      · -- There is an edge `u - v` outside `Q`: walk from `u` to `Q` and use the last outside component vertex!
        obtain ⟨u0, v0, hu0, hv0, huv0⟩ := hexOut
        have hq0_inQ : q ⟨0, by omega⟩ ∈ Q := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
        obtain ⟨p⟩ := hconn u0 (q ⟨0, by omega⟩)
        -- Find edge `(z, q t)` where `z ∉ Q` is reachable from `u0` outside `Q` (so `z` has a neighbor outside `Q`!)
        have hreach_edge : ∀ (w dst : Fin a ⊕ Fin b) (pw : G.Walk w dst),
            w ∉ Q → dst ∈ Q → (∃ w', w' ∉ Q ∧ G.Adj w w') →
            ∃ u z t, u ≠ z ∧ (∀ s, q s ≠ u) ∧ (∀ s, q s ≠ z) ∧ G.Adj u z ∧ G.Adj z (q t) := by
          intro w dst pw
          induction pw with
          | nil => intro hwQ hdstQ _; exact absurd hdstQ hwQ
          | @cons a1 b1 c1 hab1 pw' ih =>
            intro ha1Q hc1Q hhasN
            by_cases hb1Q : b1 ∈ Q
            · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hb1Q
              obtain ⟨w', hw'Q, hww'⟩ := hhasN
              exact ⟨w', a1, t, hww'.ne.symm,
                fun s hs => hw'Q (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hs⟩),
                fun s hs => ha1Q (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hs⟩),
                hww'.symm, hab1⟩
            · exact ih hb1Q hc1Q ⟨a1, ha1Q, hab1.symm⟩
        obtain ⟨u, z, t, huz, hu, hz, h1, h2⟩ := hreach_edge u0 (q ⟨0, by omega⟩) p hu0 hq0_inQ ⟨v0, hv0, huv0⟩
        obtain ⟨f', hf'inj, hf'adj⟩ := path_len_add_one_of_cycle_tail (by omega) q hqinj hqadj t u z huz hu hz h1 h2
        have := hLmax (L + 2 - (i - j) + 1) ⟨f', hf'inj, hf'adj⟩; omega
      · -- No edge outside `Q`: invoke clean helper `bip_even_cycle_no_out_edge`!
        push Not at hexOut
        obtain ⟨f', hf'inj, hf'adj⟩ := bip_even_cycle_no_out_edge hm ha hb (r := L / 2)
          (by omega) (by omega) (by omega) G hbip hdegA hdegY q hqinj hqadj hexOut
        have := hLmax (L + 2 - (i - j) + 1) ⟨f', hf'inj, hf'adj⟩; omega

end Erdos556EvenH4H2VZ

end

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 :=
  fun m a b hm ha hb G hbip h2c hdA hdY =>
    Erdos556EvenH4H2VZ.bip_voss_zuluaga m a b hm ha hb G hbip h2c.1 ⟨by simp; omega, h2c.2⟩ hdA hdY
