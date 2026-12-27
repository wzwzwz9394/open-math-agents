import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H1_R1

/-!
# Proof of `Erdos556.erdos_556.R1.H3.R1.H1.R1.H1.R1.H1` (Jackson 1985 Theorem 9, `g_EG`)

For every `m >= 5` and every `C_{>= 2m}`-free bipartite graph `G` on `Fin a ⊕ Fin b`,
`e(G) <= g_EG(m, a, b)`.
-/

noncomputable section

open SimpleGraph Finset
open scoped Classical

namespace Erdos556EvenH3H1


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



/-! ### Section H: Generic `(α, β)`-Disintegration & Edge-Maximal Saturation -/

/-- Generic `(α, β)`-disintegration of a bipartite graph `G` on `Fin a ⊕ Fin b` with floors `(fa, fb)`. -/
lemma bip_disintegrate {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) (α β fa fb : ℕ)
    (hfa : fa ≤ a) (hfb : fb ≤ b) :
    ∃ (SA : Finset (Fin a)) (SY : Finset (Fin b)),
      fa ≤ SA.card ∧ fb ≤ SY.card ∧
      bipEdges G ≤ bipEdgesSub G SA SY + α * (a - SA.card) + β * (b - SY.card) ∧
      (∀ x : Fin a, x ∉ SA → degA G SY x ≤ α) ∧
      (∀ y : Fin b, y ∉ SY → degY G SA y ≤ β) ∧
      ((SA.card = fa ∨ SY.card = fb) ∨
        ((∀ x ∈ SA, α + 1 ≤ degA G SY x) ∧ (∀ y ∈ SY, β + 1 ≤ degY G SA y))) ∧
      (∀ (A0 : Finset (Fin a)) (Y0 : Finset (Fin b)),
        (∀ x ∈ A0, α + 1 ≤ degA G Y0 x) →
        (∀ y ∈ Y0, β + 1 ≤ degY G A0 y) →
        A0 ⊆ SA ∧ Y0 ⊆ SY) := by
  suffices hstep : ∀ n : ℕ, ∀ (SA : Finset (Fin a)) (SY : Finset (Fin b)),
      SA.card + SY.card = n → fa ≤ SA.card → fb ≤ SY.card →
      (∀ x : Fin a, x ∉ SA → degA G SY x ≤ α) →
      (∀ y : Fin b, y ∉ SY → degY G SA y ≤ β) →
      (∀ (A0 : Finset (Fin a)) (Y0 : Finset (Fin b)),
        (∀ x ∈ A0, α + 1 ≤ degA G Y0 x) → (∀ y ∈ Y0, β + 1 ≤ degY G A0 y) →
        A0 ⊆ SA ∧ Y0 ⊆ SY) →
      ∃ (SA' : Finset (Fin a)) (SY' : Finset (Fin b)),
        SA' ⊆ SA ∧ SY' ⊆ SY ∧ fa ≤ SA'.card ∧ fb ≤ SY'.card ∧
        bipEdgesSub G SA SY ≤ bipEdgesSub G SA' SY' + α * (SA.card - SA'.card) + β * (SY.card - SY'.card) ∧
        (∀ x : Fin a, x ∉ SA' → degA G SY' x ≤ α) ∧
        (∀ y : Fin b, y ∉ SY' → degY G SA' y ≤ β) ∧
        ((SA'.card = fa ∨ SY'.card = fb) ∨
          ((∀ x ∈ SA', α + 1 ≤ degA G SY' x) ∧ (∀ y ∈ SY', β + 1 ≤ degY G SA' y))) ∧
        (∀ (A0 : Finset (Fin a)) (Y0 : Finset (Fin b)),
          (∀ x ∈ A0, α + 1 ≤ degA G Y0 x) → (∀ y ∈ Y0, β + 1 ≤ degY G A0 y) →
          A0 ⊆ SA' ∧ Y0 ⊆ SY') by
    obtain ⟨SA', SY', _, _, hfa', hfb', hed, houtA, houtY, hcore, hpres⟩ :=
      hstep (a + b) Finset.univ Finset.univ (by simp) (by simp; omega) (by simp; omega)
        (fun x hx => absurd (Finset.mem_univ x) hx) (fun y hy => absurd (Finset.mem_univ y) hy)
        (fun A0 Y0 _ _ => ⟨Finset.subset_univ A0, Finset.subset_univ Y0⟩)
    rw [bipEdgesSub_univ] at hed
    simp only [Finset.card_univ, Fintype.card_fin] at hed
    exact ⟨SA', SY', hfa', hfb', hed, houtA, houtY, hcore, hpres⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro SA SY hsum hfa' hfb' houtA houtY hpres
    by_cases hfloor : SA.card = fa ∨ SY.card = fb
    · exact ⟨SA, SY, Finset.Subset.rfl, Finset.Subset.rfl, hfa', hfb', by simp, houtA, houtY, Or.inl hfloor, hpres⟩
    · push Not at hfloor
      by_cases hlowA : ∃ x ∈ SA, degA G SY x ≤ α
      · obtain ⟨x, hxSA, hxdeg⟩ := hlowA
        let SA1 := SA.erase x
        have hSA1 : SA1.card = SA.card - 1 := Finset.card_erase_of_mem hxSA
        have hpres1 : ∀ (A0 : Finset (Fin a)) (Y0 : Finset (Fin b)),
            (∀ u ∈ A0, α + 1 ≤ degA G Y0 u) → (∀ v ∈ Y0, β + 1 ≤ degY G A0 v) →
            A0 ⊆ SA1 ∧ Y0 ⊆ SY := by
          intro A0 Y0 hA0 hY0
          obtain ⟨h1, h2⟩ := hpres A0 Y0 hA0 hY0
          refine ⟨fun u hu => Finset.mem_erase.mpr ⟨?_, h1 hu⟩, h2⟩
          intro hux; subst hux
          have hle : degA G Y0 u ≤ degA G SY u := Finset.card_le_card (Finset.filter_subset_filter _ h2)
          have := hA0 u hu; omega
        have houtY1 : ∀ y : Fin b, y ∉ SY → degY G SA1 y ≤ β := fun y hy =>
          le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset x SA))) (houtY y hy)
        have houtA1 : ∀ u : Fin a, u ∉ SA1 → degA G SY u ≤ α := fun u hu => by
          by_cases hux : u = x
          · exact hux ▸ hxdeg
          · exact houtA u (fun h => hu (Finset.mem_erase.mpr ⟨hux, h⟩))
        obtain ⟨SA', SY', hsA, hsY, hfa'', hfb'', hed, hoA', hoY', hcore', hpres'⟩ :=
          ih (SA1.card + SY.card) (by omega) SA1 SY rfl (by omega) hfb' houtA1 houtY1 hpres1
        have hdel := bipEdgesSub_eraseA G SA SY hxSA
        have hcard_le : SA'.card ≤ SA1.card := Finset.card_le_card hsA
        have hmul : α * (SA1.card - SA'.card) + α = α * (SA.card - SA'.card) := by
          have : SA.card - SA'.card = (SA1.card - SA'.card) + 1 := by omega
          rw [this, Nat.mul_succ]
        exact ⟨SA', SY', Finset.Subset.trans hsA (Finset.erase_subset x SA), hsY, hfa'', hfb'',
          by dsimp only [SA1] at hdel hed hmul; omega, hoA', hoY', hcore', hpres'⟩
      · by_cases hlowY : ∃ y ∈ SY, degY G SA y ≤ β
        · obtain ⟨y, hySY, hydeg⟩ := hlowY
          let SY1 := SY.erase y
          have hSY1 : SY1.card = SY.card - 1 := Finset.card_erase_of_mem hySY
          have hpres1 : ∀ (A0 : Finset (Fin a)) (Y0 : Finset (Fin b)),
              (∀ u ∈ A0, α + 1 ≤ degA G Y0 u) → (∀ v ∈ Y0, β + 1 ≤ degY G A0 v) →
              A0 ⊆ SA ∧ Y0 ⊆ SY1 := by
            intro A0 Y0 hA0 hY0
            obtain ⟨h1, h2⟩ := hpres A0 Y0 hA0 hY0
            refine ⟨h1, fun v hv => Finset.mem_erase.mpr ⟨?_, h2 hv⟩⟩
            intro hvy; subst hvy
            have hle : degY G A0 v ≤ degY G SA v := Finset.card_le_card (Finset.filter_subset_filter _ h1)
            have := hY0 v hv; omega
          have houtA1 : ∀ x : Fin a, x ∉ SA → degA G SY1 x ≤ α := fun x hx =>
            le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset y SY))) (houtA x hx)
          have houtY1 : ∀ v : Fin b, v ∉ SY1 → degY G SA v ≤ β := fun v hv => by
            by_cases hvy : v = y
            · exact hvy ▸ hydeg
            · exact houtY v (fun h => hv (Finset.mem_erase.mpr ⟨hvy, h⟩))
          obtain ⟨SA', SY', hsA, hsY, hfa'', hfb'', hed, hoA', hoY', hcore', hpres'⟩ :=
            ih (SA.card + SY1.card) (by omega) SA SY1 rfl hfa' (by omega) houtA1 houtY1 hpres1
          have hdel := bipEdgesSub_eraseY G SA SY hySY
          have hcard_le : SY'.card ≤ SY1.card := Finset.card_le_card hsY
          have hmul : β * (SY1.card - SY'.card) + β = β * (SY.card - SY'.card) := by
            have : SY.card - SY'.card = (SY1.card - SY'.card) + 1 := by omega
            rw [this, Nat.mul_succ]
          exact ⟨SA', SY', hsA, Finset.Subset.trans hsY (Finset.erase_subset y SY), hfa'', hfb'',
            by dsimp only [SY1] at hdel hed hmul; omega, hoA', hoY', hcore', hpres'⟩
        · push Not at hlowA hlowY
          exact ⟨SA, SY, Finset.Subset.rfl, Finset.Subset.rfl, hfa', hfb', by simp, houtA, houtY,
            Or.inr ⟨fun x hx => by have := hlowA x hx; omega, fun y hy => by have := hlowY y hy; omega⟩,
            hpres⟩

/-- Edge-maximal `C_{>= 2m}`-free bipartite saturation: every non-edge `(u, v)` has a simple
path of length `L >= 2*m - 1` from `Sum.inl u` to `Sum.inr v`. -/
lemma bip_edge_max_sat {a b m : ℕ} (hm : 5 ≤ m) (G : SimpleGraph (Fin a ⊕ Fin b))
    (hbip : IsBip G) (h2c : IsTwoConnected G)
    (hno : ∀ c : ℕ, 2 * m ≤ c → ¬ (cycleGraph c ⊑ G)) :
    ∃ G' : SimpleGraph (Fin a ⊕ Fin b),
      IsBip G' ∧ IsTwoConnected G' ∧ bipEdges G ≤ bipEdges G' ∧
      (∀ x : Fin a, degA G Finset.univ x ≤ degA G' Finset.univ x) ∧
      (∀ c : ℕ, 2 * m ≤ c → ¬ (cycleGraph c ⊑ G')) ∧
      (∀ (u : Fin a) (v : Fin b), ¬ G'.Adj (Sum.inl u) (Sum.inr v) →
        ∃ L : ℕ, 2 * m - 1 ≤ L ∧ ∃ f : Fin (L + 1) → Fin a ⊕ Fin b,
          Function.Injective f ∧ f 0 = Sum.inl u ∧ f (Fin.last L) = Sum.inr v ∧
          ∀ i : Fin L, G'.Adj (f i.castSucc) (f i.succ)) := by
  suffices h : ∀ d : ℕ, ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      IsBip G → IsTwoConnected G → (∀ c, 2 * m ≤ c → ¬ (cycleGraph c ⊑ G)) →
      a * b - bipEdges G ≤ d →
      ∃ G' : SimpleGraph (Fin a ⊕ Fin b),
        IsBip G' ∧ IsTwoConnected G' ∧ bipEdges G ≤ bipEdges G' ∧
        (∀ x : Fin a, degA G Finset.univ x ≤ degA G' Finset.univ x) ∧
        (∀ c : ℕ, 2 * m ≤ c → ¬ (cycleGraph c ⊑ G')) ∧
        (∀ (u : Fin a) (v : Fin b), ¬ G'.Adj (Sum.inl u) (Sum.inr v) →
          ∃ L : ℕ, 2 * m - 1 ≤ L ∧ ∃ f : Fin (L + 1) → Fin a ⊕ Fin b,
            Function.Injective f ∧ f 0 = Sum.inl u ∧ f (Fin.last L) = Sum.inr v ∧
            ∀ i : Fin L, G'.Adj (f i.castSucc) (f i.succ)) by
    exact h (a * b - bipEdges G) G hbip h2c hno le_rfl
  intro d
  induction d with
  | zero =>
    intro G hbip h2c hno hdist
    have hle := bipEdges_le_mul G
    have hfull : bipEdges G = a * b := by omega
    refine ⟨G, hbip, h2c, le_rfl, fun _ => le_rfl, hno, fun u v hnuv => ?_⟩
    exfalso
    have hlt : bipEdges G < (Finset.univ : Finset (Fin a × Fin b)).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
      intro heq
      have : (u, v) ∈ Finset.univ.filter (fun p : Fin a × Fin b => G.Adj (Sum.inl p.1) (Sum.inr p.2)) := by
        rw [heq]; exact Finset.mem_univ _
      exact hnuv (Finset.mem_filter.mp this).2
    simp at hlt; omega
  | succ d ih =>
    intro G hbip h2c hno hdist
    by_cases hadd : ∃ (u : Fin a) (v : Fin b), ¬ G.Adj (Sum.inl u) (Sum.inr v) ∧
        ∀ c, 2 * m ≤ c → ¬ (cycleGraph c ⊑ addEdge G (Sum.inl u) (Sum.inr v))
    · obtain ⟨u, v, hnuv, hno'⟩ := hadd
      let G1 := addEdge G (Sum.inl u) (Sum.inr v)
      have hbip1 : IsBip G1 := by
        intro x y hxy; rw [adj_addEdge] at hxy
        rcases hxy with h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
        · exact hbip x y h
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      have h2c1 : IsTwoConnected G1 := isTwoConnected_mono (le_addEdge G _ _) h2c
      have hcard1 : bipEdges G1 = bipEdges G + 1 := by
        unfold bipEdges
        have heq : (Finset.univ.filter fun p : Fin a × Fin b => G1.Adj (Sum.inl p.1) (Sum.inr p.2)) =
            insert (u, v) (Finset.univ.filter fun p : Fin a × Fin b => G.Adj (Sum.inl p.1) (Sum.inr p.2)) := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Prod.mk.injEq, G1, adj_addEdge]
          constructor
          · rintro (h | ⟨⟨h1, h2⟩ | ⟨h1, _⟩, _⟩)
            · exact Or.inr h
            · injection h1 with hx; injection h2 with hy; exact Or.inl ⟨hx, hy⟩
            · cases h1
          · rintro (⟨rfl, rfl⟩ | h)
            · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, by simp⟩
            · exact Or.inl h
        rw [heq, Finset.card_insert_of_notMem]; simp [hnuv]
      have hdeg1 : ∀ x : Fin a, degA G Finset.univ x ≤ degA G1 Finset.univ x := fun x =>
        Finset.card_le_card (fun y hy => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (le_addEdge G _ _) (Finset.mem_filter.mp hy).2⟩)
      obtain ⟨G', hbip', h2c', hed', hdeg', hno'', hsat'⟩ := ih G1 hbip1 h2c1 hno' (by omega)
      exact ⟨G', hbip', h2c', by omega, fun x => le_trans (hdeg1 x) (hdeg' x), hno'', hsat'⟩
    · push Not at hadd
      refine ⟨G, hbip, h2c, le_rfl, fun _ => le_rfl, hno, fun u v hnuv => ?_⟩
      obtain ⟨c, hc, hcyc⟩ := hadd u v hnuv
      obtain ⟨f, hfinj, hf0, hfl, hfadj⟩ := exists_path_of_addEdge_cycle (by omega) (hno c hc) hcyc
      exact ⟨c - 1, by omega, f, hfinj, hf0, hfl, hfadj⟩

/-! ### Section I: Path-Extension & Endpoint-Neighborhood Helpers -/

/-- Helper: given a vertex `w ∉ Im(f)` adjacent to `f 0`, and `S ⊆ Icc 2 (L - 1)` of vertices
adjacent to both `w` and `f L` (`L >= 2*m - 1` odd), if `G` has no `C_{>= 2m}`, then `2 * S.card <= m - 1`! -/
lemma bip_ext_w_same_side_bound {a b m L : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)} (hbip : IsBip G)
    (hm : 5 ≤ m) (hLodd : L % 2 = 1) (hLge : 2 * m - 1 ≤ L)
    (f : Fin (L + 1) → Fin a ⊕ Fin b) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin L, G.Adj (f t.castSucc) (f t.succ))
    (w : Fin a ⊕ Fin b) (hw_out : ∀ idx : Fin (L + 1), f idx ≠ w)
    (hw0 : G.Adj w (f ⟨0, by omega⟩))
    (S : Finset ℕ) (_hSsub : S ⊆ Finset.Icc 2 (L - 1))
    (hSadj : ∀ i ∈ S, ∃ hi : i < L, G.Adj w (f ⟨i, by omega⟩) ∧ G.Adj (f ⟨L, by omega⟩) (f ⟨i, by omega⟩))
    (hno : ∀ c : ℕ, 2 * m ≤ c → ¬ (cycleGraph c ⊑ G)) :
    2 * S.card ≤ m - 1 := by
  by_cases hS0 : S.card ≤ 1
  · omega
  · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    -- Every `i ∈ S` is EVEN (since `w ~ f 0` and `w ~ f i`)!
    have hSeven : ∀ i ∈ S, i % 2 = 0 := by
      intro i hi
      obtain ⟨hiL, hwi, hLi⟩ := hSadj i hi
      have := bip_path_adjL_par hbip f hfadj hiL hLi; omega
    -- 1. Every `i ∈ S` satisfies `i <= 2*m - 4` (else cycle `(w, f 0, ..., f i)` of length `i + 2 >= 2*m`)!
    have hS_ub : ∀ i ∈ S, i ≤ 2 * m - 4 := by
      intro i hi
      obtain ⟨hiL, hwi, _⟩ := hSadj i hi
      have hiev := hSeven i hi
      by_contra hgt
      have : NeZero (i + 2) := ⟨by omega⟩
      let q : Fin (i + 2) → Fin a ⊕ Fin b := fun r =>
        if h : r.val = 0 then w else f ⟨r.val - 1, by have := r.isLt; omega⟩
      apply hno (i + 2) (by omega)
      apply cycleGraph_of_fin_adj (by omega) q
      · intro x y hxy; have hx := x.isLt; have hy := y.isLt; dsimp only [q] at hxy
        split_ifs at hxy with hx0 hy0 hy0'
        · exact Fin.ext (by omega)
        · exact absurd hxy.symm (hw_out _)
        · exact absurd hxy (hw_out _)
        · exact Fin.ext (by have := Fin.mk.inj (hfinj hxy); omega)
      · intro r; have hr := r.isLt
        have hmod := fin_val_add_one (by omega : 2 ≤ i + 2) r
        dsimp only [q]
        by_cases hr0 : r.val = 0
        · have hr1 : (r + 1).val = 1 := by rw [hmod, if_pos (by omega), hr0]
          rw [dif_pos hr0, dif_neg (by omega)]
          have : (⟨(r + 1).val - 1, by omega⟩ : Fin (L + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this]; exact hw0
        · by_cases hrl : r.val + 1 < i + 2
          · have hr1 : (r + 1).val = r.val + 1 := by rw [hmod, if_pos hrl]
            rw [dif_neg hr0, dif_neg (by omega)]
            have h1 : (⟨r.val - 1, by omega⟩ : Fin (L + 1)) = (⟨r.val - 1, by omega⟩ : Fin L).castSucc := rfl
            have h2 : (⟨(r + 1).val - 1, by omega⟩ : Fin (L + 1)) = (⟨r.val - 1, by omega⟩ : Fin L).succ :=
              Fin.ext (by simp [Fin.succ, hr1]; omega)
            rw [h1, h2]; exact hfadj ⟨r.val - 1, by omega⟩
          · have hr1 : (r + 1).val = 0 := by rw [hmod, if_neg hrl]
            rw [dif_neg hr0, dif_pos hr1]
            have : (⟨r.val - 1, by omega⟩ : Fin (L + 1)) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [this]; exact hwi.symm
    -- 2. Every `i ∈ S` satisfies `L + 3 - 2*m <= i` (else cycle `(f i, ..., f L)` of length `L - i + 1 >= 2*m`)!
    have hS_lb : ∀ i ∈ S, L + 3 - 2 * m ≤ i := by
      intro i hi
      obtain ⟨hiL, _, hLi⟩ := hSadj i hi
      have hiev := hSeven i hi
      by_contra hlt
      have hcyc := cycleGraph_of_path_chord f hfinj hfadj (a := i) (b := L) (by omega) le_rfl hLi.symm
      exact hno (L - i + 1) (by omega) hcyc
    -- 3. Every `i < j` in `S` satisfies `4 <= j - i` (else cycle `(w, f 0, ..., f i, f L, ..., f j)` of length `L + 3 - (j - i) >= 2*m`)!
    have hS_gap : ∀ i ∈ S, ∀ j ∈ S, i < j → 4 ≤ j - i := by
      intro i hi j hj hij
      obtain ⟨hiL, _, hLi⟩ := hSadj i hi
      obtain ⟨hjL, hwj, _⟩ := hSadj j hj
      have hiev := hSeven i hi; have hjev := hSeven j hj
      by_contra hlt
      have hdiff : j - i = 2 := by omega
      -- Build cycle `(w, f 0, ..., f i, f L, f (L - 1), ..., f j)` of length `L + 3 - (j - i) = L + 1 >= 2*m`!
      set clen := i + 2 + (L - j + 1)
      have hclen_ge : 2 * m ≤ clen := by omega
      have : NeZero clen := ⟨by omega⟩
      let q : Fin clen → Fin a ⊕ Fin b := fun r =>
        if h0 : r.val = 0 then w
        else if h1 : r.val ≤ i + 1 then f ⟨r.val - 1, by omega⟩
        else f ⟨L - (r.val - (i + 2)), by omega⟩
      apply hno clen hclen_ge
      apply cycleGraph_of_fin_adj (by omega) q
      · intro x y hxy; have hx := x.isLt; have hy := y.isLt; dsimp only [q] at hxy
        by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0
        · exact Fin.ext (by omega)
        · rw [dif_pos hx0, dif_neg hy0] at hxy
          split_ifs at hxy <;> exact absurd hxy.symm (hw_out _)
        · rw [dif_neg hx0, dif_pos hy0] at hxy
          split_ifs at hxy <;> exact absurd hxy (hw_out _)
        · rw [dif_neg hx0, dif_neg hy0] at hxy
          by_cases hx1 : x.val ≤ i + 1 <;> by_cases hy1 : y.val ≤ i + 1
          · rw [dif_pos hx1, dif_pos hy1] at hxy
            have := Fin.mk.inj (hfinj hxy); exact Fin.ext (by omega)
          · rw [dif_pos hx1, dif_neg hy1] at hxy
            have := Fin.mk.inj (hfinj hxy); omega
          · rw [dif_neg hx1, dif_pos hy1] at hxy
            have := Fin.mk.inj (hfinj hxy); omega
          · rw [dif_neg hx1, dif_neg hy1] at hxy
            have := Fin.mk.inj (hfinj hxy); exact Fin.ext (by omega)
      · intro r; have hr := r.isLt
        have hmod := fin_val_add_one (by omega : 2 ≤ clen) r
        dsimp only [q]
        by_cases hr0 : r.val = 0
        · have hr1 : (r + 1).val = 1 := by rw [hmod, if_pos (by omega), hr0]
          rw [dif_pos hr0, dif_neg (by omega), dif_pos (by omega)]
          have : (⟨(r + 1).val - 1, by omega⟩ : Fin (L + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this]; exact hw0
        · by_cases hri : r.val < i + 1
          · have hr1 : (r + 1).val = r.val + 1 := by rw [hmod, if_pos (by omega)]
            rw [dif_neg hr0, dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
            have h1 : (⟨r.val - 1, by omega⟩ : Fin (L + 1)) = (⟨r.val - 1, by omega⟩ : Fin L).castSucc := rfl
            have h2 : (⟨(r + 1).val - 1, by omega⟩ : Fin (L + 1)) = (⟨r.val - 1, by omega⟩ : Fin L).succ :=
              Fin.ext (by simp [Fin.succ, hr1]; omega)
            rw [h1, h2]; exact hfadj ⟨r.val - 1, by omega⟩
          · by_cases hrieq : r.val = i + 1
            · have hr1 : (r + 1).val = i + 2 := by rw [hmod, if_pos (by omega), hrieq]
              rw [dif_neg hr0, dif_pos (by omega), dif_neg (by omega), dif_neg (by omega)]
              have h1 : (⟨r.val - 1, by omega⟩ : Fin (L + 1)) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
              have h2 : (⟨L - ((r + 1).val - (i + 2)), by omega⟩ : Fin (L + 1)) = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [h1, h2]; exact hLi.symm
            · by_cases hrl : r.val + 1 < clen
              · have hr1 : (r + 1).val = r.val + 1 := by rw [hmod, if_pos hrl]
                rw [dif_neg hr0, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
                set t := L - (r.val + 1 - (i + 2))
                have htL : t < L := by omega
                have h1 : (⟨L - (r.val - (i + 2)), by omega⟩ : Fin (L + 1)) = (⟨t, htL⟩ : Fin L).succ :=
                  Fin.ext (by simp [Fin.succ, t]; omega)
                have h2 : (⟨L - ((r + 1).val - (i + 2)), by omega⟩ : Fin (L + 1)) = (⟨t, htL⟩ : Fin L).castSucc :=
                  Fin.ext (by simp [t, hr1])
                rw [h1, h2]; exact (hfadj ⟨t, htL⟩).symm
              · have hr1 : (r + 1).val = 0 := by rw [hmod, if_neg hrl]
                rw [dif_neg hr0, dif_neg (by omega), dif_pos hr1]
                have h1 : (⟨L - (r.val - (i + 2)), by omega⟩ : Fin (L + 1)) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [h1]; exact hwj.symm
    -- 4. Inject `S` into `range (((2*m - 4) - (L + 3 - 2*m)) / 4 + 1)` via `i ↦ (i - (L + 3 - 2*m)) / 4`!
    set lo := L + 3 - 2 * m
    set hi := 2 * m - 4
    have hinj : S.card ≤ (Finset.range ((hi - lo) / 4 + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun i => (i - lo) / 4) ?_ ?_
      · intro i hiS
        have h1 := hS_lb i hiS; have h2 := hS_ub i hiS
        exact Finset.mem_range.mpr (by dsimp only; omega)
      · intro i1 hi1 i2 hi2 heq
        have h1a := hS_lb i1 hi1; have h2a := hS_lb i2 hi2
        dsimp only at heq
        rcases lt_trichotomy i1 i2 with hlt | rfl | hgt
        · have := hS_gap i1 hi1 i2 hi2 hlt; omega
        · rfl
        · have := hS_gap i2 hi2 i1 hi1 hgt; omega
    simp only [Finset.card_range] at hinj
    omega

/-! ### Section J: Complete Bipartite Core 2nd Disintegration Lemma -/

/-- **Airtight 2nd Disintegration Outside Complete Bipartite Core `H = K_{s, r}`:**
If `G` is edge-maximal 2-connected `C_{>= 2m}`-free bipartite on `Fin a ⊕ Fin b`,
`H = (A', Y')` is complete bipartite (`s = A'.card, r = Y'.card`) with:
- `2 * s >= m`, `2 * r >= m`,
- `∀ x ∉ A', degA G Y' x < r`, `∀ y ∉ Y', degY G A' y < s`,
- `dA + 1 <= r`, `dY + 1 <= s`,
- `m <= dA + s`, `m <= dY + r`, `m + 1 <= dA + r`, `m + 1 <= dY + s`
(so `(dA + 1) + s >= m + 1`, `(dY + 1) + r >= m + 1`, `(dA + 1) + r >= m + 2`, `(dY + 1) + s >= m + 2`),
then the `(dA, dY)`-disintegration terminates at EXACTLY `H = (A', Y')`, yielding
`bipEdges G <= A'.card * Y'.card + dA * (a - A'.card) + dY * (b - Y'.card)`! -/
theorem bip_complete_core_second_disint {a b m : ℕ} (hm : 5 ≤ m)
    (G : SimpleGraph (Fin a ⊕ Fin b)) (hbip : IsBip G) (h2c : IsTwoConnected G)
    (hno : ∀ c : ℕ, 2 * m ≤ c → ¬ (cycleGraph c ⊑ G))
    (hsat : ∀ (u : Fin a) (v : Fin b), ¬ G.Adj (Sum.inl u) (Sum.inr v) →
      ∃ L : ℕ, 2 * m - 1 ≤ L ∧ ∃ f : Fin (L + 1) → Fin a ⊕ Fin b,
        Function.Injective f ∧ f 0 = Sum.inl u ∧ f (Fin.last L) = Sum.inr v ∧
        ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ))
    (A' : Finset (Fin a)) (Y' : Finset (Fin b))
    (hcomp : ∀ x ∈ A', ∀ y ∈ Y', G.Adj (Sum.inl x) (Sum.inr y))
    (h2s : m ≤ 2 * A'.card) (_h2r : m ≤ 2 * Y'.card)
    (houtA : ∀ x : Fin a, x ∉ A' → degA G Y' x < Y'.card)
    (houtY : ∀ y : Fin b, y ∉ Y' → degY G A' y < A'.card)
    (dA dY : ℕ)
    (hdA_le : dA + 1 ≤ Y'.card) (hdY_le : dY + 1 ≤ A'.card)
    (hoppA : m ≤ dA + A'.card) (hoppY : m ≤ dY + Y'.card)
    (hsameA : m + 1 ≤ dA + Y'.card) (hsameY : m + 1 ≤ dY + A'.card) :
    bipEdges G ≤ A'.card * Y'.card + dA * (a - A'.card) + dY * (b - Y'.card) := by
  obtain ⟨Ab, Yb, _, _, hed, _, _, hcore, hpres⟩ := bip_disintegrate G dA dY 0 0 (Nat.zero_le a) (Nat.zero_le b)
  have hH_degA : ∀ x ∈ A', dA + 1 ≤ degA G Y' x := fun x hx => by
    have : Y'.filter (fun y => G.Adj (Sum.inl x) (Sum.inr y)) = Y' :=
      Finset.filter_true_of_mem (fun y hy => hcomp x hx y hy)
    unfold degA; rw [this]; omega
  have hH_degY : ∀ y ∈ Y', dY + 1 ≤ degY G A' y := fun y hy => by
    have : A'.filter (fun x => G.Adj (Sum.inl x) (Sum.inr y)) = A' :=
      Finset.filter_true_of_mem (fun x hx => hcomp x hx y hy)
    unfold degY; rw [this]; omega
  obtain ⟨hAsub, hYsub⟩ := hpres A' Y' hH_degA hH_degY
  have hAb_pos : 0 < Ab.card := lt_of_lt_of_le (by omega : 0 < A'.card) (Finset.card_le_card hAsub)
  have hYb_pos : 0 < Yb.card := lt_of_lt_of_le (by omega : 0 < Y'.card) (Finset.card_le_card hYsub)
  have hmindeg : (∀ x ∈ Ab, dA + 1 ≤ degA G Yb x) ∧ (∀ y ∈ Yb, dY + 1 ≤ degY G Ab y) := by
    rcases hcore with (h0 | h0) | hmd
    · omega
    · omega
    · exact hmd
  -- Prove `Ab = A' ∧ Yb = Y'`!
  have hEq : Ab = A' ∧ Yb = Y' := by
    by_contra hne
    -- Define `Hb` and `H` as vertex predicates on `Fin a ⊕ Fin b`
    let inH : Fin a ⊕ Fin b → Prop := fun
      | Sum.inl x => x ∈ A'
      | Sum.inr y => y ∈ Y'
    let inHb : Fin a ⊕ Fin b → Prop := fun
      | Sum.inl x => x ∈ Ab
      | Sum.inr y => y ∈ Yb
    have hH_to_Hb : ∀ v, inH v → inHb v := by
      intro v hv; cases v with
      | inl x => exact hAsub hv
      | inr y => exact hYsub hv
    -- Find a starting non-edge between `Hb \ H` and `H`!
    have hex_start : ∃ (v0 v1 : Fin a ⊕ Fin b), inHb v0 ∧ ¬ inH v0 ∧ inH v1 ∧
        ∃ L : ℕ, 2 * m - 1 ≤ L ∧ ∃ f : Fin (L + 1) → Fin a ⊕ Fin b,
          Function.Injective f ∧ f 0 = v0 ∧ f (Fin.last L) = v1 ∧
          ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ) := by
      by_cases hAdiff : ∃ x ∈ Ab, x ∉ A'
      · obtain ⟨x0, hx0Ab, hx0nA⟩ := hAdiff
        have hlt := houtA x0 hx0nA
        have hex_y : ∃ y0 ∈ Y', ¬ G.Adj (Sum.inl x0) (Sum.inr y0) := by
          by_contra hall; push Not at hall
          have h1 : Y'.filter (fun y => G.Adj (Sum.inl x0) (Sum.inr y)) = Y' :=
            Finset.filter_true_of_mem hall
          unfold degA at hlt; rw [h1] at hlt; omega
        obtain ⟨y0, hy0, hna⟩ := hex_y
        obtain ⟨L0, hL0, f0, hf0i, hf00, hf0l, hf0a⟩ := hsat x0 y0 hna
        exact ⟨Sum.inl x0, Sum.inr y0, hx0Ab, hx0nA, hy0, L0, hL0, f0, hf0i, hf00, hf0l, hf0a⟩
      · push Not at hAdiff
        have hAeq : Ab = A' := Finset.Subset.antisymm hAdiff hAsub
        have hYdiff : ∃ y ∈ Yb, y ∉ Y' := by
          by_contra hall; push Not at hall
          exact hne ⟨hAeq, Finset.Subset.antisymm hall hYsub⟩
        obtain ⟨y0, hy0Yb, hy0nY⟩ := hYdiff
        have hlt := houtY y0 hy0nY
        have hex_x : ∃ x0 ∈ A', ¬ G.Adj (Sum.inl x0) (Sum.inr y0) := by
          by_contra hall; push Not at hall
          have h1 : A'.filter (fun x => G.Adj (Sum.inl x) (Sum.inr y0)) = A' :=
            Finset.filter_true_of_mem hall
          unfold degY at hlt; rw [h1] at hlt; omega
        obtain ⟨x0, hx0, hna⟩ := hex_x
        obtain ⟨L0, hL0, f0, hf0i, hf00, hf0l, hf0a⟩ := hsat x0 y0 hna
        -- Reverse `f0` so it starts at `inr y0` and ends at `inl x0`!
        exact ⟨Sum.inr y0, Sum.inl x0, hy0Yb, hy0nY, hx0, L0, hL0, revPath f0,
          revPath_injective hf0i, by rw [revPath_zero, hf0l], by rw [revPath_last, hf00],
          revPath_adj hf0a⟩
    -- Take a LONGEST path `f : Fin (L + 1) -> Fin a ⊕ Fin b` with `f 0 ∈ Hb \ H` and `f L ∈ H`!
    let HasBPath : ℕ → Prop := fun L =>
      ∃ f : Fin (L + 1) → Fin a ⊕ Fin b, Function.Injective f ∧
        inHb (f ⟨0, by omega⟩) ∧ ¬ inH (f ⟨0, by omega⟩) ∧ inH (f ⟨L, by omega⟩) ∧
        ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ)
    have hle_n : ∀ L, HasBPath L → L < a + b := by
      intro L ⟨f, hfinj, _, _, _, _⟩
      have h := Fintype.card_le_of_injective f hfinj
      simp only [Fintype.card_fin, Fintype.card_sum] at h; omega
    obtain ⟨v0, v1, hv0Hb, hv0nH, hv1H, L0, hL0, f0, hf0i, hf00, hf0l, hf0a⟩ := hex_start
    have hex0 : HasBPath L0 := ⟨f0, hf0i, by simpa [hf00] using hv0Hb, by simpa [hf00] using hv0nH,
      by change inH (f0 (Fin.last L0)); rw [hf0l]; exact hv1H, hf0a⟩
    let SP := (Finset.range (a + b)).filter HasBPath
    have hSPne : SP.Nonempty := ⟨L0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hle_n L0 hex0), hex0⟩⟩
    set L := SP.max' hSPne
    have hLge : 2 * m - 1 ≤ L := by
      have := Finset.le_max' SP L0 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hle_n L0 hex0), hex0⟩)
      omega
    have hLmem : HasBPath L := (Finset.mem_filter.mp (Finset.max'_mem SP hSPne)).2
    have hLmax : ∀ L', HasBPath L' → L' ≤ L := fun L' hL' =>
      Finset.le_max' SP L' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hle_n L' hL'), hL'⟩)
    obtain ⟨f, hfinj, hf0Hb, hf0nH, hfLH, hfadj⟩ := hLmem
    -- If `f 0 ~ f L`, immediate cycle of length `L + 1 >= 2*m`!
    by_cases h0L : G.Adj (f ⟨0, by omega⟩) (f ⟨L, by omega⟩)
    · exact hno (L + 1) (by omega) (by
        have hcyc := cycleGraph_of_path_chord f hfinj hfadj (a := 0) (b := L) (by omega) le_rfl h0L
        simpa using hcyc)
    · -- Every `H`-neighbor of `f L` lies on `f` (else append it to `f` -> longer `HasBPath`!)
      have hNL_on : ∀ w, inH w → G.Adj (f ⟨L, by omega⟩) w → ∃ i : Fin (L + 1), f i = w := by
        intro w hwH hadj
        by_contra hnot; push Not at hnot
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
          · rw [dif_pos (by simp; omega), dif_pos (by simp [Fin.succ]; omega)]
            have h1 : (⟨j.castSucc.val, by simp; omega⟩ : Fin (L + 1)) = (⟨j.val, hjl⟩ : Fin L).castSucc := rfl
            have h2 : (⟨j.succ.val, by simp; omega⟩ : Fin (L + 1)) = (⟨j.val, hjl⟩ : Fin L).succ := rfl
            rw [h1, h2]; exact hfadj ⟨j.val, hjl⟩
          · rw [dif_pos (by simp; omega), dif_neg (by simp [Fin.succ]; omega)]
            have : (⟨j.castSucc.val, by simp; omega⟩ : Fin (L + 1)) = ⟨L, by omega⟩ := Fin.ext (by simp; omega)
            rw [this]; exact hadj
        have := hLmax (L + 1) ⟨f', hf'inj, by dsimp only [f']; rw [dif_pos (by omega)]; exact hf0Hb,
          by dsimp only [f']; rw [dif_pos (by omega)]; exact hf0nH,
          by dsimp only [f']; rw [dif_neg (by omega)]; exact hwH, hf'adj⟩
        omega
      -- Every `Hb`-neighbor of `f 0` lies on `f`!
      have hN0_on : ∀ w, inHb w → G.Adj (f ⟨0, by omega⟩) w → ∃ i : Fin (L + 1), f i = w := by
        intro w hwHb hadj
        by_contra hnot; push Not at hnot
        by_cases hwH : inH w
        · -- `w ∈ H \ Im(f)` and `w ~ f 0`! Split on parity of `L`:
          by_cases hLeven : L % 2 = 0
          · -- Same side (`f 0` and `f L` same side -> `w` is on OPPOSITE side from `f L`, so `w ~ f L` in `H`!)
            have hwL : G.Adj (f ⟨L, by omega⟩) w := by
              have hparL := bip_path_parity hbip f hfadj L le_rfl
              rw [if_pos hLeven] at hparL
              have hlr := hbip _ _ hadj
              cases h0 : f ⟨0, by omega⟩ <;> cases hL : f ⟨L, by omega⟩ <;> cases hw : w
              all_goals rw [h0, hL] at hparL; rw [h0, hw] at hlr; simp at hparL hlr
              · exact hcomp _ (by rw [hL] at hfLH; exact hfLH) _ (by rw [hw] at hwH; exact hwH)
              · exact (hcomp _ (by rw [hw] at hwH; exact hwH) _ (by rw [hL] at hfLH; exact hfLH)).symm
            have : NeZero (L + 2) := ⟨by omega⟩
            let q : Fin (L + 2) → Fin a ⊕ Fin b := fun j =>
              if h : j.val = 0 then w else f ⟨j.val - 1, by have := j.isLt; omega⟩
            apply hno (L + 2) (by omega)
            apply cycleGraph_of_fin_adj (by omega) q
            · intro x y hxy; have hx := x.isLt; have hy := y.isLt; dsimp only [q] at hxy
              split_ifs at hxy with hx0 hy0 hy0'
              · exact Fin.ext (by omega)
              · exact absurd hxy.symm (hnot _)
              · exact absurd hxy (hnot _)
              · exact Fin.ext (by have := Fin.mk.inj (hfinj hxy); omega)
            · intro j; have hj := j.isLt
              have hmod := fin_val_add_one (by omega : 2 ≤ L + 2) j
              dsimp only [q]
              by_cases hj0 : j.val = 0
              · have hj1 : (j + 1).val = 1 := by rw [hmod, if_pos (by omega), hj0]
                rw [dif_pos hj0, dif_neg (by omega)]
                have : (⟨(j + 1).val - 1, by omega⟩ : Fin (L + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [this]; exact hadj.symm
              · by_cases hjl : j.val + 1 < L + 2
                · have hj1 : (j + 1).val = j.val + 1 := by rw [hmod, if_pos hjl]
                  rw [dif_neg hj0, dif_neg (by omega)]
                  have h1 : (⟨j.val - 1, by omega⟩ : Fin (L + 1)) = (⟨j.val - 1, by omega⟩ : Fin L).castSucc := rfl
                  have h2 : (⟨(j + 1).val - 1, by omega⟩ : Fin (L + 1)) = (⟨j.val - 1, by omega⟩ : Fin L).succ :=
                    Fin.ext (by simp [Fin.succ, hj1]; omega)
                  rw [h1, h2]; exact hfadj ⟨j.val - 1, by omega⟩
                · have hj1 : (j + 1).val = 0 := by rw [hmod, if_neg hjl]
                  rw [dif_neg hj0, dif_pos hj1]
                  have : (⟨j.val - 1, by omega⟩ : Fin (L + 1)) = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [this]; exact hwL
          · -- Opposite sides (`L` odd): `w` is on SAME side as `f L`, so EVERY `H`-neighbor of `f L` is adjacent to BOTH `w` and `f L`!
            have hLodd : L % 2 = 1 := by omega
            let S := (Finset.Icc 2 (L - 1)).filter (fun i => ∃ hi : i < L,
              G.Adj w (f ⟨i, by omega⟩) ∧ G.Adj (f ⟨L, by omega⟩) (f ⟨i, by omega⟩))
            have hSbnd := bip_ext_w_same_side_bound hbip hm hLodd hLge f hfinj hfadj w hnot hadj.symm
              S (Finset.filter_subset _ _) (fun i hi => (Finset.mem_filter.mp hi).2) hno
            -- Count `S.card >= A'.card` (if `f L ∈ Y'`) or `>= Y'.card` (if `f L ∈ A'`)!
            cases hL : f ⟨L, by omega⟩ with
            | inr yL =>
              have hyL : yL ∈ Y' := by rw [hL] at hfLH; exact hfLH
              have hw_is_Y : ∃ yw ∈ Y', w = Sum.inr yw := by
                have hparL := bip_path_parity hbip f hfadj L le_rfl
                rw [if_neg (by omega : L % 2 ≠ 0), hL] at hparL
                have hlr := hbip _ _ hadj
                cases h0 : f ⟨0, by omega⟩ <;> cases hw : w
                all_goals rw [h0] at hparL; rw [h0, hw] at hlr; simp at hparL hlr
                exact ⟨_, by rw [hw] at hwH; exact hwH, rfl⟩
              obtain ⟨yw, hyw, rfl⟩ := hw_is_Y
              have hleS : A'.card ≤ S.card := by
                refine Finset.card_le_card_of_injOn
                  (fun x => if h : x ∈ A' then (hNL_on (Sum.inl x) h (by rw [hL]; exact (hcomp x h yL hyL).symm)).choose.val else 0) ?_ ?_
                · intro x hx
                  rw [Finset.mem_coe] at hx
                  simp only [dif_pos hx]
                  have h1 : G.Adj (f ⟨L, by omega⟩) (Sum.inl x) := by rw [hL]; exact (hcomp x hx yL hyL).symm
                  set idx := (hNL_on (Sum.inl x) hx h1).choose
                  have hidx_eq : f idx = Sum.inl x := (hNL_on (Sum.inl x) hx h1).choose_spec
                  have hidx_lt : idx.val < L := by
                    have hlt := idx.isLt; by_contra hge
                    have : idx = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [this, hL] at hidx_eq; cases hidx_eq
                  have hidx_ne0 : idx.val ≠ 0 := by
                    intro h0; have : idx = ⟨0, by omega⟩ := Fin.ext h0
                    rw [this] at hidx_eq; exact hf0nH (hidx_eq ▸ hx)
                  have hidx_ev : idx.val % 2 = 0 := by
                    have h2 : G.Adj (f ⟨L, by omega⟩) (f ⟨idx.val, by omega⟩) := by
                      have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl
                      rw [this, hidx_eq]; exact h1
                    have := bip_path_adjL_par hbip f hfadj hidx_lt h2; omega
                  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hidx_lt, ?_, ?_⟩
                  · have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl
                    rw [this, hidx_eq]; exact (hcomp x hx yw hyw).symm
                  · have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl
                    rw [this, hidx_eq]; exact h1
                · intro x1 hx1 x2 hx2 heq
                  rw [Finset.mem_coe] at hx1 hx2
                  simp only [dif_pos hx1, dif_pos hx2] at heq
                  have h1 : G.Adj (f ⟨L, by omega⟩) (Sum.inl x1) := by rw [hL]; exact (hcomp x1 hx1 yL hyL).symm
                  have h2 : G.Adj (f ⟨L, by omega⟩) (Sum.inl x2) := by rw [hL]; exact (hcomp x2 hx2 yL hyL).symm
                  have hfeq : f (hNL_on (Sum.inl x1) hx1 h1).choose = f (hNL_on (Sum.inl x2) hx2 h2).choose := by
                    congr 1; exact Fin.ext heq
                  rw [(hNL_on (Sum.inl x1) hx1 h1).choose_spec, (hNL_on (Sum.inl x2) hx2 h2).choose_spec] at hfeq
                  injection hfeq
              omega
            | inl xL =>
              have hxL : xL ∈ A' := by rw [hL] at hfLH; exact hfLH
              have hw_is_A : ∃ xw ∈ A', w = Sum.inl xw := by
                have hparL := bip_path_parity hbip f hfadj L le_rfl
                rw [if_neg (by omega : L % 2 ≠ 0), hL] at hparL
                have hlr := hbip _ _ hadj
                cases h0 : f ⟨0, by omega⟩ <;> cases hw : w
                all_goals rw [h0] at hparL; rw [h0, hw] at hlr; simp at hparL hlr
                exact ⟨_, by rw [hw] at hwH; exact hwH, rfl⟩
              obtain ⟨xw, hxw, rfl⟩ := hw_is_A
              have hleS : Y'.card ≤ S.card := by
                refine Finset.card_le_card_of_injOn
                  (fun y => if h : y ∈ Y' then (hNL_on (Sum.inr y) h (by rw [hL]; exact hcomp xL hxL y h)).choose.val else 0) ?_ ?_
                · intro y hy
                  rw [Finset.mem_coe] at hy
                  simp only [dif_pos hy]
                  have h1 : G.Adj (f ⟨L, by omega⟩) (Sum.inr y) := by rw [hL]; exact hcomp xL hxL y hy
                  set idx := (hNL_on (Sum.inr y) hy h1).choose
                  have hidx_eq : f idx = Sum.inr y := (hNL_on (Sum.inr y) hy h1).choose_spec
                  have hidx_lt : idx.val < L := by
                    have hlt := idx.isLt; by_contra hge
                    have : idx = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [this, hL] at hidx_eq; cases hidx_eq
                  have hidx_ne0 : idx.val ≠ 0 := by
                    intro h0; have : idx = ⟨0, by omega⟩ := Fin.ext h0
                    rw [this] at hidx_eq; exact hf0nH (hidx_eq ▸ hy)
                  have hidx_ev : idx.val % 2 = 0 := by
                    have h2 : G.Adj (f ⟨L, by omega⟩) (f ⟨idx.val, by omega⟩) := by
                      have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl
                      rw [this, hidx_eq]; exact h1
                    have := bip_path_adjL_par hbip f hfadj hidx_lt h2; omega
                  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hidx_lt, ?_, ?_⟩
                  · have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl
                    rw [this, hidx_eq]; exact hcomp xw hxw y hy
                  · have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl
                    rw [this, hidx_eq]; exact h1
                · intro y1 hy1 y2 hy2 heq
                  rw [Finset.mem_coe] at hy1 hy2
                  simp only [dif_pos hy1, dif_pos hy2] at heq
                  have h1 : G.Adj (f ⟨L, by omega⟩) (Sum.inr y1) := by rw [hL]; exact hcomp xL hxL y1 hy1
                  have h2 : G.Adj (f ⟨L, by omega⟩) (Sum.inr y2) := by rw [hL]; exact hcomp xL hxL y2 hy2
                  have hfeq : f (hNL_on (Sum.inr y1) hy1 h1).choose = f (hNL_on (Sum.inr y2) hy2 h2).choose := by
                    congr 1; exact Fin.ext heq
                  rw [(hNL_on (Sum.inr y1) hy1 h1).choose_spec, (hNL_on (Sum.inr y2) hy2 h2).choose_spec] at hfeq
                  injection hfeq
              omega
        · -- `w ∈ Hb \ H` and `w ∉ Im(f)`: prepend `w` to `f` -> longer `HasBPath`!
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
          have := hLmax (L + 1) ⟨f', hf'inj, by dsimp only [f']; rw [dif_pos rfl]; exact hwHb,
            by dsimp only [f']; rw [dif_pos rfl]; exact hwH,
            by dsimp only [f']; rw [dif_neg (by omega)]; simpa using hfLH, hf'adj⟩
          omega
      -- Now form `Aset ⊆ Icc 1 L` (neighbors of `f 0`) and `Bset ⊆ Ico 0 L` (neighbors of `f L`) and apply Lemma A / Lemma B!
      let Aset := (Finset.Icc 1 L).filter (fun i => ∃ hi : i ≤ L, G.Adj (f ⟨0, by omega⟩) (f ⟨i, by omega⟩))
      let Bset := (Finset.Ico 0 L).filter (fun j => ∃ hj : j < L, G.Adj (f ⟨L, by omega⟩) (f ⟨j, by omega⟩))
      have hAcard : (match f ⟨0, by omega⟩ with | Sum.inl _ => dA + 1 | Sum.inr _ => dY + 1) ≤ Aset.card := by
        cases h0 : f ⟨0, by omega⟩ with
        | inl x0 =>
          have hdeg := hmindeg.1 x0 (by rw [h0] at hf0Hb; exact hf0Hb)
          unfold degA at hdeg
          have hle : (Yb.filter fun y => G.Adj (Sum.inl x0) (Sum.inr y)).card ≤ Aset.card := by
            refine Finset.card_le_card_of_injOn
              (fun y => if h : y ∈ Yb ∧ G.Adj (f ⟨0, by omega⟩) (Sum.inr y) then (hN0_on (Sum.inr y) h.1 h.2).choose.val else 0) ?_ ?_
            · intro y hy
              rw [Finset.mem_coe, Finset.mem_filter] at hy
              have hcond : y ∈ Yb ∧ G.Adj (f ⟨0, by omega⟩) (Sum.inr y) := ⟨hy.1, by rw [h0]; exact hy.2⟩
              simp only [dif_pos hcond]
              set idx := (hN0_on (Sum.inr y) hcond.1 hcond.2).choose
              have hidx_eq : f idx = Sum.inr y := (hN0_on (Sum.inr y) hcond.1 hcond.2).choose_spec
              have hpos : 0 < idx.val := by
                by_contra h0'; have : idx = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [this, h0] at hidx_eq; cases hidx_eq
              have hlt := idx.isLt
              refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
              have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl
              rw [this, hidx_eq]; exact hcond.2
            · intro y1 hy1 y2 hy2 heq
              rw [Finset.mem_coe, Finset.mem_filter] at hy1 hy2
              have h1 : y1 ∈ Yb ∧ G.Adj (f ⟨0, by omega⟩) (Sum.inr y1) := ⟨hy1.1, by rw [h0]; exact hy1.2⟩
              have h2 : y2 ∈ Yb ∧ G.Adj (f ⟨0, by omega⟩) (Sum.inr y2) := ⟨hy2.1, by rw [h0]; exact hy2.2⟩
              simp only [dif_pos h1, dif_pos h2] at heq
              have hfeq : f (hN0_on (Sum.inr y1) h1.1 h1.2).choose = f (hN0_on (Sum.inr y2) h2.1 h2.2).choose := by
                congr 1; exact Fin.ext heq
              rw [(hN0_on (Sum.inr y1) h1.1 h1.2).choose_spec, (hN0_on (Sum.inr y2) h2.1 h2.2).choose_spec] at hfeq
              injection hfeq
          exact le_trans hdeg hle
        | inr y0 =>
          have hdeg := hmindeg.2 y0 (by rw [h0] at hf0Hb; exact hf0Hb)
          unfold degY at hdeg
          have hle : (Ab.filter fun x => G.Adj (Sum.inl x) (Sum.inr y0)).card ≤ Aset.card := by
            refine Finset.card_le_card_of_injOn
              (fun x => if h : x ∈ Ab ∧ G.Adj (f ⟨0, by omega⟩) (Sum.inl x) then (hN0_on (Sum.inl x) h.1 h.2).choose.val else 0) ?_ ?_
            · intro x hx
              rw [Finset.mem_coe, Finset.mem_filter] at hx
              have hcond : x ∈ Ab ∧ G.Adj (f ⟨0, by omega⟩) (Sum.inl x) := ⟨hx.1, by rw [h0]; exact hx.2.symm⟩
              simp only [dif_pos hcond]
              set idx := (hN0_on (Sum.inl x) hcond.1 hcond.2).choose
              have hidx_eq : f idx = Sum.inl x := (hN0_on (Sum.inl x) hcond.1 hcond.2).choose_spec
              have hpos : 0 < idx.val := by
                by_contra h0'; have : idx = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [this, h0] at hidx_eq; cases hidx_eq
              have hlt := idx.isLt
              refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
              have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl
              rw [this, hidx_eq]; exact hcond.2
            · intro x1 hx1 x2 hx2 heq
              rw [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
              have h1 : x1 ∈ Ab ∧ G.Adj (f ⟨0, by omega⟩) (Sum.inl x1) := ⟨hx1.1, by rw [h0]; exact hx1.2.symm⟩
              have h2 : x2 ∈ Ab ∧ G.Adj (f ⟨0, by omega⟩) (Sum.inl x2) := ⟨hx2.1, by rw [h0]; exact hx2.2.symm⟩
              simp only [dif_pos h1, dif_pos h2] at heq
              have hfeq : f (hN0_on (Sum.inl x1) h1.1 h1.2).choose = f (hN0_on (Sum.inl x2) h2.1 h2.2).choose := by
                congr 1; exact Fin.ext heq
              rw [(hN0_on (Sum.inl x1) h1.1 h1.2).choose_spec, (hN0_on (Sum.inl x2) h2.1 h2.2).choose_spec] at hfeq
              injection hfeq
          exact le_trans hdeg hle
      have hBcard : (match f ⟨L, by omega⟩ with | Sum.inl _ => Y'.card | Sum.inr _ => A'.card) ≤ Bset.card := by
        cases hL : f ⟨L, by omega⟩ with
        | inl xL =>
          have hxL : xL ∈ A' := by rw [hL] at hfLH; exact hfLH
          refine Finset.card_le_card_of_injOn
            (fun y => if h : y ∈ Y' then (hNL_on (Sum.inr y) h (by rw [hL]; exact hcomp xL hxL y h)).choose.val else 0) ?_ ?_
          · intro y hy
            rw [Finset.mem_coe] at hy; simp only [dif_pos hy]
            have hadj : G.Adj (f ⟨L, by omega⟩) (Sum.inr y) := by rw [hL]; exact hcomp xL hxL y hy
            set idx := (hNL_on (Sum.inr y) hy hadj).choose
            have hidx_eq : f idx = Sum.inr y := (hNL_on (Sum.inr y) hy hadj).choose_spec
            have hlt : idx.val < L := by
              have h1 := idx.isLt; by_contra hge
              have : idx = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [this, hL] at hidx_eq; cases hidx_eq
            refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, hlt⟩, hlt, ?_⟩
            have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl
            rw [this, hidx_eq]; exact hadj
          · intro y1 hy1 y2 hy2 heq
            rw [Finset.mem_coe] at hy1 hy2; simp only [dif_pos hy1, dif_pos hy2] at heq
            have h1 : G.Adj (f ⟨L, by omega⟩) (Sum.inr y1) := by rw [hL]; exact hcomp xL hxL y1 hy1
            have h2 : G.Adj (f ⟨L, by omega⟩) (Sum.inr y2) := by rw [hL]; exact hcomp xL hxL y2 hy2
            have hfeq : f (hNL_on (Sum.inr y1) hy1 h1).choose = f (hNL_on (Sum.inr y2) hy2 h2).choose := by
              congr 1; exact Fin.ext heq
            rw [(hNL_on (Sum.inr y1) hy1 h1).choose_spec, (hNL_on (Sum.inr y2) hy2 h2).choose_spec] at hfeq
            injection hfeq
        | inr yL =>
          have hyL : yL ∈ Y' := by rw [hL] at hfLH; exact hfLH
          refine Finset.card_le_card_of_injOn
            (fun x => if h : x ∈ A' then (hNL_on (Sum.inl x) h (by rw [hL]; exact (hcomp x h yL hyL).symm)).choose.val else 0) ?_ ?_
          · intro x hx
            rw [Finset.mem_coe] at hx; simp only [dif_pos hx]
            have hadj : G.Adj (f ⟨L, by omega⟩) (Sum.inl x) := by rw [hL]; exact (hcomp x hx yL hyL).symm
            set idx := (hNL_on (Sum.inl x) hx hadj).choose
            have hidx_eq : f idx = Sum.inl x := (hNL_on (Sum.inl x) hx hadj).choose_spec
            have hlt : idx.val < L := by
              have h1 := idx.isLt; by_contra hge
              have : idx = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [this, hL] at hidx_eq; cases hidx_eq
            refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, hlt⟩, hlt, ?_⟩
            have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl
            rw [this, hidx_eq]; exact hadj
          · intro x1 hx1 x2 hx2 heq
            rw [Finset.mem_coe] at hx1 hx2; simp only [dif_pos hx1, dif_pos hx2] at heq
            have h1 : G.Adj (f ⟨L, by omega⟩) (Sum.inl x1) := by rw [hL]; exact (hcomp x1 hx1 yL hyL).symm
            have h2 : G.Adj (f ⟨L, by omega⟩) (Sum.inl x2) := by rw [hL]; exact (hcomp x2 hx2 yL hyL).symm
            have hfeq : f (hNL_on (Sum.inl x1) hx1 h1).choose = f (hNL_on (Sum.inl x2) hx2 h2).choose := by
              congr 1; exact Fin.ext heq
            rw [(hNL_on (Sum.inl x1) hx1 h1).choose_spec, (hNL_on (Sum.inl x2) hx2 h2).choose_spec] at hfeq
            injection hfeq
      -- Dispatch all 4 combinations of `(f 0, f L)` via `bip_dirac_opp` / `bip_dirac_same`!
      have hparL := bip_path_parity hbip f hfadj L le_rfl
      cases h0 : f ⟨0, by omega⟩ <;> cases hL : f ⟨L, by omega⟩ <;> rw [h0] at hAcard <;> rw [hL] at hBcard <;> simp only at hAcard hBcard
      · -- Both Left -> `L` even!
        have hLeven : L % 2 = 0 := by
          rw [h0, hL] at hparL; by_contra h; rw [if_neg h] at hparL; cases hparL
        obtain ⟨c, hc, hcyc⟩ := bip_dirac_same G hbip h2c hm hLeven (by omega) f hfinj hfadj Aset Bset
          (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          (fun i hi => (Finset.mem_filter.mp hi).2) (fun j hj => (Finset.mem_filter.mp hj).2) (by omega)
        exact hno c hc hcyc
      · -- Left and Right -> `L` odd!
        have hLodd : L % 2 = 1 := by
          rw [h0, hL] at hparL; by_cases h : L % 2 = 0
          · rw [if_pos h] at hparL; cases hparL
          · omega
        obtain ⟨c, hc, hcyc⟩ := bip_dirac_opp G hbip h2c hm hLodd hLge f hfinj hfadj Aset Bset
          (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          (fun i hi => (Finset.mem_filter.mp hi).2) (fun j hj => (Finset.mem_filter.mp hj).2) (by omega)
        exact hno c hc hcyc
      · -- Right and Left -> `L` odd!
        have hLodd : L % 2 = 1 := by
          rw [h0, hL] at hparL; by_cases h : L % 2 = 0
          · rw [if_pos h] at hparL; cases hparL
          · omega
        obtain ⟨c, hc, hcyc⟩ := bip_dirac_opp G hbip h2c hm hLodd hLge f hfinj hfadj Aset Bset
          (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          (fun i hi => (Finset.mem_filter.mp hi).2) (fun j hj => (Finset.mem_filter.mp hj).2) (by omega)
        exact hno c hc hcyc
      · -- Both Right -> `L` even!
        have hLeven : L % 2 = 0 := by
          rw [h0, hL] at hparL; by_contra h; rw [if_neg h] at hparL; cases hparL
        obtain ⟨c, hc, hcyc⟩ := bip_dirac_same G hbip h2c hm hLeven (by omega) f hfinj hfadj Aset Bset
          (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          (fun i hi => (Finset.mem_filter.mp hi).2) (fun j hj => (Finset.mem_filter.mp hj).2) (by omega)
        exact hno c hc hcyc
  -- Since `Ab = A'` and `Yb = Y'`, `bipEdgesSub G Ab Yb <= A'.card * Y'.card`!
  rw [hEq.1, hEq.2] at hed
  have hle := bipEdgesSub_le_mul G A' Y'
  omega



/-! ### Section K: Kernel-Decidable Explicit Path-Cycle Witness Checker -/

/-- Decidable check that `idxs : List ℕ` is a valid simple cycle on `0..L` using path edges
`(u, u + 1)` and undirected chords from `extra : List (ℕ × ℕ)`. -/
def pathStepOk (extra : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  (u + 1 == v) || (v + 1 == u) || extra.any (fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u))

def checkPathCycle (L : ℕ) (extra : List (ℕ × ℕ)) (idxs : List ℕ) : Bool :=
  (3 ≤ idxs.length) &&
  idxs.all (fun x => decide (x ≤ L)) &&
  idxs.Nodup &&
  (List.finRange idxs.length).all (fun r =>
    pathStepOk extra idxs[r.val] (idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))))

lemma pathStepOk_sound {a b L : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)}
    (f : Fin (L + 1) → Fin a ⊕ Fin b)
    (hfadj : ∀ t : Fin L, G.Adj (f t.castSucc) (f t.succ))
    (extra : List (ℕ × ℕ))
    (hextra : ∀ p ∈ extra, ∃ h1 : p.1 ≤ L, ∃ h2 : p.2 ≤ L, G.Adj (f ⟨p.1, by omega⟩) (f ⟨p.2, by omega⟩))
    {u v : ℕ} (hu : u ≤ L) (hv : v ≤ L) (hok : pathStepOk extra u v = true) :
    G.Adj (f ⟨u, by omega⟩) (f ⟨v, by omega⟩) := by
  unfold pathStepOk at hok
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at hok
  rcases hok with (h1 | h2) | ⟨p, hp, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
  · subst h1
    exact hfadj ⟨u, by omega⟩
  · subst h2
    exact (hfadj ⟨v, by omega⟩).symm
  · obtain ⟨_, _, hadj⟩ := hextra p hp; exact hadj
  · obtain ⟨_, _, hadj⟩ := hextra p hp; exact hadj.symm

lemma cycle_of_path_list {a b L : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)}
    (f : Fin (L + 1) → Fin a ⊕ Fin b) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin L, G.Adj (f t.castSucc) (f t.succ))
    (extra : List (ℕ × ℕ))
    (hextra : ∀ p ∈ extra, ∃ h1 : p.1 ≤ L, ∃ h2 : p.2 ≤ L, G.Adj (f ⟨p.1, by omega⟩) (f ⟨p.2, by omega⟩))
    (idxs : List ℕ) (hcheck : checkPathCycle L extra idxs = true) :
    cycleGraph idxs.length ⊑ G := by
  unfold checkPathCycle at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcheck
  obtain ⟨⟨⟨hlen, hlt⟩, hnd⟩, hsteps⟩ := hcheck
  have : NeZero idxs.length := ⟨by omega⟩
  let g : Fin idxs.length → Fin a ⊕ Fin b := fun r =>
    f ⟨idxs[r.val], by have := hlt _ (List.getElem_mem r.isLt); omega⟩
  apply cycleGraph_of_fin_adj hlen g
  · intro r1 r2 h12
    have hval := Fin.mk.inj (hfinj h12)
    have hnd' := List.nodup_iff_injective_getElem.mp hnd
    exact hnd' hval
  · intro r
    have hr := r.isLt
    have hmod := fin_val_add_one (by omega : 2 ≤ idxs.length) r
    have hstep := hsteps r (List.mem_finRange r)
    have h1 := hlt _ (List.getElem_mem hr)
    have h2 := hlt _ (List.getElem_mem (Nat.mod_lt (r.val + 1) (by omega)))
    have hnext : (r + 1).val = (r.val + 1) % idxs.length := by
      rw [hmod]
      split_ifs with hlt1
      · exact (Nat.mod_eq_of_lt hlt1).symm
      · have heq : r.val + 1 = idxs.length := by omega
        rw [heq, Nat.mod_self]
    have hfg : g (r + 1) = f ⟨idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ (by omega)), by omega⟩ := by
      dsimp only [g]; congr 1; exact Fin.ext (by simp [hnext])
    rw [hfg]
    exact pathStepOk_sound f hfadj extra hextra h1 h2 hstep

/-- Extended checker allowing one extra vertex `w ∉ Im(f)` encoded as index `L + 1`! -/
def pathStepExtOk (L : ℕ) (extra : List (ℕ × ℕ)) (wAdj : List ℕ) (u v : ℕ) : Bool :=
  if u == L + 1 then wAdj.any (fun t => t == v)
  else if v == L + 1 then wAdj.any (fun t => t == u)
  else pathStepOk extra u v

def checkPathCycleExt (L : ℕ) (extra : List (ℕ × ℕ)) (wAdj : List ℕ) (idxs : List ℕ) : Bool :=
  (3 ≤ idxs.length) &&
  idxs.all (fun x => decide (x ≤ L + 1)) &&
  idxs.Nodup &&
  (List.finRange idxs.length).all (fun r =>
    pathStepExtOk L extra wAdj idxs[r.val] (idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))))

lemma cycle_of_path_list_ext {a b L : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)}
    (f : Fin (L + 1) → Fin a ⊕ Fin b) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin L, G.Adj (f t.castSucc) (f t.succ))
    (w : Fin a ⊕ Fin b) (hw_out : ∀ i : Fin (L + 1), f i ≠ w)
    (extra : List (ℕ × ℕ))
    (hextra : ∀ p ∈ extra, ∃ h1 : p.1 ≤ L, ∃ h2 : p.2 ≤ L, G.Adj (f ⟨p.1, by omega⟩) (f ⟨p.2, by omega⟩))
    (wAdj : List ℕ)
    (hwAdj : ∀ t ∈ wAdj, ∃ ht : t ≤ L, G.Adj w (f ⟨t, by omega⟩))
    (idxs : List ℕ) (hcheck : checkPathCycleExt L extra wAdj idxs = true) :
    cycleGraph idxs.length ⊑ G := by
  unfold checkPathCycleExt at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcheck
  obtain ⟨⟨⟨hlen, hlt⟩, hnd⟩, hsteps⟩ := hcheck
  have : NeZero idxs.length := ⟨by omega⟩
  let g : Fin idxs.length → Fin a ⊕ Fin b := fun r =>
    if h : idxs[r.val] ≤ L then f ⟨idxs[r.val], by omega⟩ else w
  apply cycleGraph_of_fin_adj hlen g
  · intro r1 r2 h12
    have h1 := hlt _ (List.getElem_mem r1.isLt)
    have h2 := hlt _ (List.getElem_mem r2.isLt)
    have hnd' := List.nodup_iff_injective_getElem.mp hnd
    dsimp only [g] at h12
    by_cases ha1 : idxs[r1.val] ≤ L <;> by_cases ha2 : idxs[r2.val] ≤ L
    · rw [dif_pos ha1, dif_pos ha2] at h12
      exact hnd' (Fin.mk.inj (hfinj h12))
    · rw [dif_pos ha1, dif_neg ha2] at h12; exact absurd h12 (hw_out _)
    · rw [dif_neg ha1, dif_pos ha2] at h12; exact absurd h12.symm (hw_out _)
    · have heq : idxs[r1.val] = idxs[r2.val] := by omega
      exact hnd' heq
  · intro r
    have hr := r.isLt
    have hmod := fin_val_add_one (by omega : 2 ≤ idxs.length) r
    have hstep := hsteps r (List.mem_finRange r)
    have hnext : (r + 1).val = (r.val + 1) % idxs.length := by
      rw [hmod]; split_ifs with hlt1
      · exact (Nat.mod_eq_of_lt hlt1).symm
      · have heq : r.val + 1 = idxs.length := by omega
        rw [heq, Nat.mod_self]
    set u := idxs[r.val]
    set v := idxs[(r.val + 1) % idxs.length]'(Nat.mod_lt _ (by omega))
    have hu : u ≤ L + 1 := hlt _ (List.getElem_mem hr)
    have hv : v ≤ L + 1 := hlt _ (List.getElem_mem (Nat.mod_lt _ (by omega)))
    have hgv : g (r + 1) = if h : v ≤ L then f ⟨v, by omega⟩ else w := by
      dsimp only [g, v]; simp only [hnext]
    rw [hgv]; dsimp only [g]
    change G.Adj (if h : u ≤ L then f ⟨u, by omega⟩ else w) (if h : v ≤ L then f ⟨v, by omega⟩ else w)
    unfold pathStepExtOk at hstep
    by_cases huL : u = L + 1
    · rw [if_pos (by simp [huL])] at hstep
      simp only [List.any_eq_true, beq_iff_eq] at hstep
      obtain ⟨t, htW, htv⟩ := hstep
      obtain ⟨htL, hadj⟩ := hwAdj t htW
      rw [dif_neg (by omega), dif_pos (by omega)]
      have htv' : (⟨v, by omega⟩ : Fin (L + 1)) = ⟨t, by omega⟩ := Fin.ext htv.symm
      rw [htv']; exact hadj
    · rw [if_neg (by simp [huL])] at hstep
      by_cases hvL : v = L + 1
      · rw [if_pos (by simp [hvL])] at hstep
        simp only [List.any_eq_true, beq_iff_eq] at hstep
        obtain ⟨t, htW, htu⟩ := hstep
        obtain ⟨htL, hadj⟩ := hwAdj t htW
        rw [dif_pos (by omega), dif_neg (by omega)]
        have htu' : (⟨u, by omega⟩ : Fin (L + 1)) = ⟨t, by omega⟩ := Fin.ext htu.symm
        rw [htu']; exact hadj.symm
      · rw [if_neg (by simp [hvL])] at hstep
        rw [dif_pos (by omega), dif_pos (by omega)]
        exact pathStepOk_sound f hfadj extra hextra (by omega) (by omega) hstep

/-! ### Section L: Exact Escaping Pair Classification for `m = 5` and `m = 7` -/

private lemma finset_eq_of_sub_card {α : Type*} [DecidableEq α] {S T : Finset α}
    (hsub : S ⊆ T) (hcard : T.card ≤ S.card) : S = T :=
  Finset.eq_of_subset_of_card_le hsub hcard

lemma m5_escaping_pair {L : ℕ} (hLeven : L % 2 = 0) (hLge : 10 ≤ L) (hLle : L ≤ 10)
    (A B : Finset ℕ) (hA3 : A.card = 3) (hB3 : B.card = 3)
    (hA : ∀ i ∈ A, i % 2 = 1 ∧ i ≤ 7) (hB : ∀ j ∈ B, j % 2 = 1 ∧ L + 3 - 10 ≤ j)
    (hAsub : A ⊆ Finset.Icc 1 L) (hBsub : B ⊆ Finset.Ico 0 L)
    (hno_cr : ∀ j ∈ B, ∀ i ∈ A, j < i → L + 4 - 10 ≤ i - j)
    (hex : ∃ jstar ∈ B, ∃ istar ∈ A, jstar < istar ∧ istar - jstar = L + 4 - 10) :
    L = 10 ∧ A = {1, 3, 7} ∧ B = {3, 7, 9} := by
  have hL : L = 10 := by omega
  subst hL
  obtain ⟨jstar, hjB, istar, hiA, hji, hgap⟩ := hex
  have hj_prop := hB jstar hjB
  have hi_prop := hA istar hiA
  have hj3 : jstar = 3 := by omega
  have hi7 : istar = 7 := by omega
  subst hj3; subst hi7
  have h5A : 5 ∉ A := fun h => by have := hno_cr 3 hjB 5 h (by omega); omega
  have h5B : 5 ∉ B := fun h => by have := hno_cr 5 h 7 hiA (by omega); omega
  have hA_eq : A = {1, 3, 7} := finset_eq_of_sub_card (fun x hx => by
    have h1 := hA x hx; have h2 := Finset.mem_Icc.mp (hAsub hx)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have : x ≠ 5 := fun h => h5A (h ▸ hx); omega) (by rw [hA3]; decide)
  have hB_eq : B = {3, 7, 9} := finset_eq_of_sub_card (fun x hx => by
    have h1 := hB x hx; have h2 := Finset.mem_Ico.mp (hBsub hx)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have : x ≠ 5 := fun h => h5B (h ▸ hx); omega) (by rw [hB3]; decide)
  exact ⟨rfl, hA_eq, hB_eq⟩

lemma m7_escaping_pairs {L : ℕ} (hLeven : L % 2 = 0) (hLge : 14 ≤ L) (hLle : L ≤ 16)
    (A B : Finset ℕ) (hA4 : A.card = 4) (hB4 : B.card = 4)
    (hA : ∀ i ∈ A, i % 2 = 1 ∧ i ≤ 11) (hB : ∀ j ∈ B, j % 2 = 1 ∧ L + 3 - 14 ≤ j)
    (hAsub : A ⊆ Finset.Icc 1 L) (hBsub : B ⊆ Finset.Ico 0 L)
    (hno_cr : ∀ j ∈ B, ∀ i ∈ A, j < i → L + 4 - 14 ≤ i - j)
    (hex : ∃ jstar ∈ B, ∃ istar ∈ A, jstar < istar ∧ istar - jstar = L + 4 - 14) :
    (L = 16 ∧ A = {1, 3, 5, 11} ∧ B = {5, 11, 13, 15}) ∨
    (L = 14 ∧ (
      (A = {1, 3, 5, 9} ∧ B = {5, 9, 11, 13}) ∨
      (A = {1, 3, 5, 11} ∧ B = {5, 7, 11, 13}) ∨
      (A = {1, 3, 7, 9} ∧ B = {3, 9, 11, 13}) ∨
      (A = {1, 3, 7, 11} ∧ B = {3, 7, 11, 13}) ∨
      (A = {1, 3, 9, 11} ∧ B = {3, 5, 11, 13}))) := by
  have hLcases : L = 16 ∨ L = 14 := by omega
  rcases hLcases with rfl | rfl
  · left
    obtain ⟨jstar, hjB, istar, hiA, hji, hgap⟩ := hex
    have hj_prop := hB jstar hjB; have hi_prop := hA istar hiA
    have hj5 : jstar = 5 := by omega
    have hi11 : istar = 11 := by omega
    subst hj5; subst hi11
    have h7A : 7 ∉ A := fun h => by have := hno_cr 5 hjB 7 h (by omega); omega
    have h9A : 9 ∉ A := fun h => by have := hno_cr 5 hjB 9 h (by omega); omega
    have h7B : 7 ∉ B := fun h => by have := hno_cr 7 h 11 hiA (by omega); omega
    have h9B : 9 ∉ B := fun h => by have := hno_cr 9 h 11 hiA (by omega); omega
    have hA_eq : A = {1, 3, 5, 11} := finset_eq_of_sub_card (fun x hx => by
      have h1 := hA x hx; have h2 := Finset.mem_Icc.mp (hAsub hx)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have : x ≠ 7 := fun h => h7A (h ▸ hx)
      have : x ≠ 9 := fun h => h9A (h ▸ hx); omega) (by rw [hA4]; decide)
    have hB_eq : B = {5, 11, 13, 15} := finset_eq_of_sub_card (fun x hx => by
      have h1 := hB x hx; have h2 := Finset.mem_Ico.mp (hBsub hx)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have : x ≠ 7 := fun h => h7B (h ▸ hx)
      have : x ≠ 9 := fun h => h9B (h ▸ hx); omega) (by rw [hB4]; decide)
    exact ⟨rfl, hA_eq, hB_eq⟩
  · right; refine ⟨rfl, ?_⟩
    obtain ⟨jstar, hjB, istar, hiA, hji, hgap⟩ := hex
    have hj_prop := hB jstar hjB; have hi_prop := hA istar hiA
    have hjcases : jstar = 3 ∨ jstar = 5 ∨ jstar = 7 := by omega
    rcases hjcases with rfl | rfl | rfl
    · have hi7 : istar = 7 := by omega
      subst hi7
      have h5A : 5 ∉ A := fun h => by have := hno_cr 3 hjB 5 h (by omega); omega
      have h5B : 5 ∉ B := fun h => by have := hno_cr 5 h 7 hiA (by omega); omega
      by_cases h9A : 9 ∈ A
      · have h7B : 7 ∉ B := fun h => by have := hno_cr 7 h 9 h9A (by omega); omega
        by_cases h11A : 11 ∈ A
        · have h9B : 9 ∉ B := fun h => by have := hno_cr 9 h 11 h11A (by omega); omega
          exfalso
          have hsub : B ⊆ {3, 11, 13} := fun x hx => by
            have h1 := hB x hx; have h2 := Finset.mem_Ico.mp (hBsub hx)
            simp only [Finset.mem_insert, Finset.mem_singleton]
            have : x ≠ 5 := fun h => h5B (h ▸ hx)
            have : x ≠ 7 := fun h => h7B (h ▸ hx)
            have : x ≠ 9 := fun h => h9B (h ▸ hx); omega
          have := Finset.card_le_card hsub; simp at this; omega
        · right; right; left
          have hA_eq : A = {1, 3, 7, 9} := finset_eq_of_sub_card (fun x hx => by
            have h1 := hA x hx; have h2 := Finset.mem_Icc.mp (hAsub hx)
            simp only [Finset.mem_insert, Finset.mem_singleton]
            have : x ≠ 5 := fun h => h5A (h ▸ hx)
            have : x ≠ 11 := fun h => h11A (h ▸ hx); omega) (by rw [hA4]; decide)
          have hB_eq : B = {3, 9, 11, 13} := finset_eq_of_sub_card (fun x hx => by
            have h1 := hB x hx; have h2 := Finset.mem_Ico.mp (hBsub hx)
            simp only [Finset.mem_insert, Finset.mem_singleton]
            have : x ≠ 5 := fun h => h5B (h ▸ hx)
            have : x ≠ 7 := fun h => h7B (h ▸ hx); omega) (by rw [hB4]; decide)
          exact ⟨hA_eq, hB_eq⟩
      · right; right; right; left
        have hA_eq : A = {1, 3, 7, 11} := finset_eq_of_sub_card (fun x hx => by
          have h1 := hA x hx; have h2 := Finset.mem_Icc.mp (hAsub hx)
          simp only [Finset.mem_insert, Finset.mem_singleton]
          have : x ≠ 5 := fun h => h5A (h ▸ hx)
          have : x ≠ 9 := fun h => h9A (h ▸ hx); omega) (by rw [hA4]; decide)
        have h11A : 11 ∈ A := by rw [hA_eq]; decide
        have h9B : 9 ∉ B := fun h => by have := hno_cr 9 h 11 h11A (by omega); omega
        have hB_eq : B = {3, 7, 11, 13} := finset_eq_of_sub_card (fun x hx => by
          have h1 := hB x hx; have h2 := Finset.mem_Ico.mp (hBsub hx)
          simp only [Finset.mem_insert, Finset.mem_singleton]
          have : x ≠ 5 := fun h => h5B (h ▸ hx)
          have : x ≠ 9 := fun h => h9B (h ▸ hx); omega) (by rw [hB4]; decide)
        exact ⟨hA_eq, hB_eq⟩
    · have hi9 : istar = 9 := by omega
      subst hi9
      have h7A : 7 ∉ A := fun h => by have := hno_cr 5 hjB 7 h (by omega); omega
      have h7B : 7 ∉ B := fun h => by have := hno_cr 7 h 9 hiA (by omega); omega
      by_cases h5A : 5 ∈ A
      · have h3B : 3 ∉ B := fun h => by have := hno_cr 3 h 5 h5A (by omega); omega
        by_cases h11A : 11 ∈ A
        · have h9B : 9 ∉ B := fun h => by have := hno_cr 9 h 11 h11A (by omega); omega
          exfalso
          have hsub : B ⊆ {5, 11, 13} := fun x hx => by
            have h1 := hB x hx; have h2 := Finset.mem_Ico.mp (hBsub hx)
            simp only [Finset.mem_insert, Finset.mem_singleton]
            have : x ≠ 3 := fun h => h3B (h ▸ hx)
            have : x ≠ 7 := fun h => h7B (h ▸ hx)
            have : x ≠ 9 := fun h => h9B (h ▸ hx); omega
          have := Finset.card_le_card hsub; simp at this; omega
        · left
          have hA_eq : A = {1, 3, 5, 9} := finset_eq_of_sub_card (fun x hx => by
            have h1 := hA x hx; have h2 := Finset.mem_Icc.mp (hAsub hx)
            simp only [Finset.mem_insert, Finset.mem_singleton]
            have : x ≠ 7 := fun h => h7A (h ▸ hx)
            have : x ≠ 11 := fun h => h11A (h ▸ hx); omega) (by rw [hA4]; decide)
          have hB_eq : B = {5, 9, 11, 13} := finset_eq_of_sub_card (fun x hx => by
            have h1 := hB x hx; have h2 := Finset.mem_Ico.mp (hBsub hx)
            simp only [Finset.mem_insert, Finset.mem_singleton]
            have : x ≠ 3 := fun h => h3B (h ▸ hx)
            have : x ≠ 7 := fun h => h7B (h ▸ hx); omega) (by rw [hB4]; decide)
          exact ⟨hA_eq, hB_eq⟩
      · right; right; right; right
        have hA_eq : A = {1, 3, 9, 11} := finset_eq_of_sub_card (fun x hx => by
          have h1 := hA x hx; have h2 := Finset.mem_Icc.mp (hAsub hx)
          simp only [Finset.mem_insert, Finset.mem_singleton]
          have : x ≠ 5 := fun h => h5A (h ▸ hx)
          have : x ≠ 7 := fun h => h7A (h ▸ hx); omega) (by rw [hA4]; decide)
        have h11A : 11 ∈ A := by rw [hA_eq]; decide
        have h9B : 9 ∉ B := fun h => by have := hno_cr 9 h 11 h11A (by omega); omega
        have hB_eq : B = {3, 5, 11, 13} := finset_eq_of_sub_card (fun x hx => by
          have h1 := hB x hx; have h2 := Finset.mem_Ico.mp (hBsub hx)
          simp only [Finset.mem_insert, Finset.mem_singleton]
          have : x ≠ 7 := fun h => h7B (h ▸ hx)
          have : x ≠ 9 := fun h => h9B (h ▸ hx); omega) (by rw [hB4]; decide)
        exact ⟨hA_eq, hB_eq⟩
    · have hi11 : istar = 11 := by omega
      subst hi11
      have h9A : 9 ∉ A := fun h => by have := hno_cr 7 hjB 9 h (by omega); omega
      have h9B : 9 ∉ B := fun h => by have := hno_cr 9 h 11 hiA (by omega); omega
      by_cases h5A : 5 ∈ A
      · have h3B : 3 ∉ B := fun h => by have := hno_cr 3 h 5 h5A (by omega); omega
        by_cases h7A : 7 ∈ A
        · have h5B : 5 ∉ B := fun h => by have := hno_cr 5 h 7 h7A (by omega); omega
          exfalso
          have hsub : B ⊆ {7, 11, 13} := fun x hx => by
            have h1 := hB x hx; have h2 := Finset.mem_Ico.mp (hBsub hx)
            simp only [Finset.mem_insert, Finset.mem_singleton]
            have : x ≠ 3 := fun h => h3B (h ▸ hx)
            have : x ≠ 5 := fun h => h5B (h ▸ hx)
            have : x ≠ 9 := fun h => h9B (h ▸ hx); omega
          have := Finset.card_le_card hsub; simp at this; omega
        · right; left
          have hA_eq : A = {1, 3, 5, 11} := finset_eq_of_sub_card (fun x hx => by
            have h1 := hA x hx; have h2 := Finset.mem_Icc.mp (hAsub hx)
            simp only [Finset.mem_insert, Finset.mem_singleton]
            have : x ≠ 7 := fun h => h7A (h ▸ hx)
            have : x ≠ 9 := fun h => h9A (h ▸ hx); omega) (by rw [hA4]; decide)
          have hB_eq : B = {5, 7, 11, 13} := finset_eq_of_sub_card (fun x hx => by
            have h1 := hB x hx; have h2 := Finset.mem_Ico.mp (hBsub hx)
            simp only [Finset.mem_insert, Finset.mem_singleton]
            have : x ≠ 3 := fun h => h3B (h ▸ hx)
            have : x ≠ 9 := fun h => h9B (h ▸ hx); omega) (by rw [hB4]; decide)
          exact ⟨hA_eq, hB_eq⟩
      · right; right; right; left
        have hA_eq : A = {1, 3, 7, 11} := finset_eq_of_sub_card (fun x hx => by
          have h1 := hA x hx; have h2 := Finset.mem_Icc.mp (hAsub hx)
          simp only [Finset.mem_insert, Finset.mem_singleton]
          have : x ≠ 5 := fun h => h5A (h ▸ hx)
          have : x ≠ 9 := fun h => h9A (h ▸ hx); omega) (by rw [hA4]; decide)
        have h7A : 7 ∈ A := by rw [hA_eq]; decide
        have h5B : 5 ∉ B := fun h => by have := hno_cr 5 h 7 h7A (by omega); omega
        have hB_eq : B = {3, 7, 11, 13} := finset_eq_of_sub_card (fun x hx => by
          have h1 := hB x hx; have h2 := Finset.mem_Ico.mp (hBsub hx)
          simp only [Finset.mem_insert, Finset.mem_singleton]
          have : x ≠ 5 := fun h => h5B (h ▸ hx)
          have : x ≠ 9 := fun h => h9B (h ▸ hx); omega) (by rw [hB4]; decide)
        exact ⟨hA_eq, hB_eq⟩

/-! ### Section M: Isolated Algebra Helpers for 2nd Disintegration & Empty `t`-Core -/

private lemma core_alg_r_lt_s {m a b s r : ℕ} (hm : 5 ≤ m) (hb_ge : m + 1 ≤ b) (hba : b ≤ a)
    (hr2 : m + 2 ≤ 2 * r) (hr_ub : r ≤ m - 1) (_hrs : r + 1 ≤ s) (hsa : s ≤ a) (hrb : r ≤ b) :
    s * r + (m + 1 - r) * (a - s) + (m - r) * (b - r) ≤ (m - 1) * a + b - (m - 1) := by
  have hge : m - 1 ≤ (m - 1) * a + b := by
    have : (m - 1) * 1 ≤ (m - 1) * a := Nat.mul_le_mul_left _ (by omega); omega
  have hsa' : (s : ℤ) ≤ a := by exact_mod_cast hsa
  have hrb' : (r : ℤ) ≤ b := by exact_mod_cast hrb
  zify [hge, hsa, hrb, show r ≤ m + 1 by omega, show r ≤ m by omega, show 1 ≤ m by omega] at hm hb_ge hba hr2 hr_ub ⊢
  nlinarith

private lemma core_alg_s_lt_r {m a b s r : ℕ} (hm : 5 ≤ m) (hb_ge : m + 1 ≤ b) (hba : b ≤ a)
    (hs2 : m + 2 ≤ 2 * s) (hs_ub : s ≤ m - 1) (_hsr : s + 1 ≤ r) (hsa : s ≤ a) (hrb : r ≤ b) :
    s * r + (m - s) * (a - s) + (m + 1 - s) * (b - r) ≤ (m - 1) * a + b - (m - 1) := by
  have hge : m - 1 ≤ (m - 1) * a + b := by
    have : (m - 1) * 1 ≤ (m - 1) * a := Nat.mul_le_mul_left _ (by omega); omega
  have hsa' : (s : ℤ) ≤ a := by exact_mod_cast hsa
  have hrb' : (r : ℤ) ≤ b := by exact_mod_cast hrb
  zify [hge, hsa, hrb, show s ≤ m + 1 by omega, show s ≤ m by omega, show 1 ≤ m by omega] at hm hb_ge hba hs2 hs_ub ⊢
  nlinarith

private lemma core_alg_s_eq_r {m a b r : ℕ} (hm : 5 ≤ m) (hb_ge : m + 1 ≤ b) (hba : b ≤ a)
    (hr2 : m + 2 ≤ 2 * r) (hr_ub : r ≤ m - 1) (hra : r ≤ a) (hrb : r ≤ b) :
    r * r + (m + 1 - r) * (a - r) + (m + 1 - r) * (b - r) ≤ (m - 1) * a + b - (m - 1) := by
  have hge : m - 1 ≤ (m - 1) * a + b := by
    have : (m - 1) * 1 ≤ (m - 1) * a := Nat.mul_le_mul_left _ (by omega); omega
  zify [hge, hra, hrb, show r ≤ m + 1 by omega, show 1 ≤ m by omega] at hm hb_ge hba hr2 hr_ub hra hrb ⊢
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ 2 * r - (m + 2) by omega) (show (0 : ℤ) ≤ (m - 1 : ℤ) - r by omega)]

/-- Complete bipartite core with `2*s >= m + 2` and `2*r >= m + 2` ALWAYS satisfies the target bound! -/
lemma bip_complete_core_ge_m2 {a b m : ℕ} (hm : 5 ≤ m) (hb_ge : m + 1 ≤ b) (hba : b ≤ a)
    (G : SimpleGraph (Fin a ⊕ Fin b)) (hbip : IsBip G) (h2c : IsTwoConnected G)
    (hno : ∀ c : ℕ, 2 * m ≤ c → ¬ (cycleGraph c ⊑ G))
    (hsat : ∀ (u : Fin a) (v : Fin b), ¬ G.Adj (Sum.inl u) (Sum.inr v) →
      ∃ L : ℕ, 2 * m - 1 ≤ L ∧ ∃ f : Fin (L + 1) → Fin a ⊕ Fin b,
        Function.Injective f ∧ f 0 = Sum.inl u ∧ f (Fin.last L) = Sum.inr v ∧
        ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ))
    (A' : Finset (Fin a)) (Y' : Finset (Fin b))
    (hcomp : ∀ x ∈ A', ∀ y ∈ Y', G.Adj (Sum.inl x) (Sum.inr y))
    (h2s : m + 2 ≤ 2 * A'.card) (h2r : m + 2 ≤ 2 * Y'.card)
    (houtA : ∀ x : Fin a, x ∉ A' → degA G Y' x < Y'.card)
    (houtY : ∀ y : Fin b, y ∉ Y' → degY G A' y < A'.card) :
    bipEdges G ≤ (m - 1) * a + b - (m - 1) := by
  have hmin : min A'.card Y'.card ≤ m - 1 := by
    by_contra hgt
    exact hno (2 * m) le_rfl (cycleGraph_of_complete_bip (by omega) A' Y' (by omega) (by omega) hcomp)
  have hAs : A'.card ≤ a := by calc A'.card ≤ (Finset.univ : Finset (Fin a)).card := Finset.card_le_univ _
                                _ = a := by simp
  have hYs : Y'.card ≤ b := by calc Y'.card ≤ (Finset.univ : Finset (Fin b)).card := Finset.card_le_univ _
                                _ = b := by simp
  rcases lt_trichotomy Y'.card A'.card with hlt | heq | hgt
  · have h2 := bip_complete_core_second_disint hm G hbip h2c hno hsat A' Y' hcomp
      (by omega) (by omega) houtA houtY (m + 1 - Y'.card) (m - Y'.card)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact le_trans h2 (core_alg_r_lt_s hm hb_ge hba h2r (by omega) (by omega) hAs hYs)
  · have h2 := bip_complete_core_second_disint hm G hbip h2c hno hsat A' Y' hcomp
      (by omega) (by omega) houtA houtY (m + 1 - Y'.card) (m + 1 - Y'.card)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [heq] at h2
    exact le_trans h2 (core_alg_s_eq_r hm hb_ge hba h2s (by omega) hAs (by omega))
  · have h2 := bip_complete_core_second_disint hm G hbip h2c hno hsat A' Y' hcomp
      (by omega) (by omega) houtA houtY (m - A'.card) (m + 1 - A'.card)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact le_trans h2 (core_alg_s_lt_r hm hb_ge hba h2s (by omega) (by omega) hAs hYs)

/-- Pure algebra for empty `t = (m + 1) / 2` core:
`t * (a + b - t) <= (m - 1) * a + b - (m - 1)` for ALL `(m, a, b)` EXCEPT:
`(5, 6, 6), (5, 7, 7), (5, 8, 8), (5, 8, 7), (5, 9, 8), (5, 10, 8), (7, 11, 11), (7, 12, 12)`! -/
lemma empty_t_core_alg {m a b : ℕ} (hm : 5 ≤ m) (hb_ge : m + 1 ≤ b) (hb_le : b ≤ 2 * m - 2)
    (hba : b ≤ a) :
    let t := (m + 1) / 2
    t * (a + b - t) ≤ (m - 1) * a + b - (m - 1) ∨
    (m = 5 ∧ ((a = 8 ∧ b = 7) ∨ (a = 9 ∧ b = 8) ∨ (a = 10 ∧ b = 8))) ∨
    (m = 5 ∧ a = b ∧ (b = 6 ∨ b = 7 ∨ b = 8)) ∨
    (m = 7 ∧ a = b ∧ (b = 11 ∨ b = 12)) := by
  dsimp only
  set t := (m + 1) / 2
  by_cases hwin : t * (a + b - t) ≤ (m - 1) * a + b - (m - 1)
  · exact Or.inl hwin
  · right
    have hge : m - 1 ≤ (m - 1) * a + b := by
      have : (m - 1) * 1 ≤ (m - 1) * a := Nat.mul_le_mul_left _ (by omega); omega
    have hlt : (m - 1) * a + b - (m - 1) < t * (a + b - t) := by omega
    -- First show `m < 9` and `m % 2 = 1` (so `m = 5` or `m = 7`)!
    have hm_odd_small : m = 5 ∨ m = 7 := by
      by_contra hnot
      by_cases hmev : m % 2 = 0
      · have ht : 2 * t = m := by omega
        zify [hge, show t ≤ a + b by omega, show 1 ≤ m by omega] at hm hb_ge hb_le hba hlt ht
        nlinarith
      · have hm9 : 9 ≤ m := by omega
        have ht : 2 * t = m + 1 := by omega
        zify [hge, show t ≤ a + b by omega, show 1 ≤ m by omega, show 2 ≤ 2 * m by omega] at hm9 hb_ge hb_le hba hlt ht
        nlinarith
    rcases hm_odd_small with rfl | rfl
    · have ht : t = 3 := by omega
      rw [ht] at hlt; omega
    · have ht : t = 4 := by omega
      rw [ht] at hlt; omega



/-! ### Section N: Helper Lemmas for the 5 Balanced Pairs (`m ∈ {5, 7}`) -/

/-- Helper: given an even-length path `f : Fin (L + 1) -> Fin a ⊕ Fin b` starting at `Sum.inr y0`,
all even indices `2*k` map to `Sum.inr` and all odd indices `2*k + 1` map to `Sum.inl`. -/
lemma bip_path_even_inr {a b L : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)} (hbip : IsBip G)
    (f : Fin (L + 1) → Fin a ⊕ Fin b) (hfadj : ∀ t : Fin L, G.Adj (f t.castSucc) (f t.succ))
    {y0 : Fin b} (hf0 : f ⟨0, by omega⟩ = Sum.inr y0) :
    (∀ k (hk : k ≤ L), k % 2 = 0 → ∃ y : Fin b, f ⟨k, by omega⟩ = Sum.inr y) ∧
    (∀ k (hk : k ≤ L), k % 2 = 1 → ∃ x : Fin a, f ⟨k, by omega⟩ = Sum.inl x) := by
  constructor
  · intro k hk hev
    have hp := bip_path_parity hbip f hfadj k hk
    rw [if_pos hev, hf0] at hp
    cases h : f ⟨k, by omega⟩ with
    | inl x => rw [h] at hp; cases hp
    | inr y => exact ⟨y, rfl⟩
  · intro k hk hodd
    have hp := bip_path_parity hbip f hfadj k hk
    rw [if_neg (by omega : k % 2 ≠ 0), hf0] at hp
    cases h : f ⟨k, by omega⟩ with
    | inl x => exact ⟨x, rfl⟩
    | inr y => rw [h] at hp; cases hp

/-- Common-outside-neighbor exclusion: on an even-length path `f : Fin (L + 1) -> Fin a ⊕ Fin b`
with `L >= 2*m`, `f 1` and `f (L - 1)` CANNOT share any neighbor `w ∉ Im(f)` (else `(w, f 1, ..., f (L - 1))`
is a cycle of length `L >= 2*m`)! -/
lemma no_common_outside_1_Lm1 {a b m L : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)}
    (hm : 5 ≤ m) (hLge : 2 * m ≤ L)
    (f : Fin (L + 1) → Fin a ⊕ Fin b) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin L, G.Adj (f t.castSucc) (f t.succ))
    (hno : ∀ c : ℕ, 2 * m ≤ c → ¬ (cycleGraph c ⊑ G))
    (w : Fin a ⊕ Fin b) (hw_out : ∀ i : Fin (L + 1), f i ≠ w)
    (h1 : G.Adj w (f ⟨1, by omega⟩)) (h2 : G.Adj w (f ⟨L - 1, by omega⟩)) :
    False := by
  have : NeZero L := ⟨by omega⟩
  let g : Fin L → Fin a ⊕ Fin b := fun r =>
    if h : r.val = 0 then w else f ⟨r.val, by have := r.isLt; omega⟩
  apply hno L hLge
  apply cycleGraph_of_fin_adj (by omega) g
  · intro x y hxy; have hx := x.isLt; have hy := y.isLt; dsimp only [g] at hxy
    split_ifs at hxy with hx0 hy0 hy0'
    · exact Fin.ext (by omega)
    · exact absurd hxy.symm (hw_out _)
    · exact absurd hxy (hw_out _)
    · exact Fin.ext (Fin.mk.inj (hfinj hxy))
  · intro r; have hr := r.isLt
    have hmod := fin_val_add_one (by omega : 2 ≤ L) r
    dsimp only [g]
    by_cases hr0 : r.val = 0
    · have hr1 : (r + 1).val = 1 := by rw [hmod, if_pos (by omega), hr0]
      rw [dif_pos hr0, dif_neg (by omega)]
      have : (⟨(r + 1).val, by omega⟩ : Fin (L + 1)) = ⟨1, by omega⟩ := Fin.ext hr1
      rw [this]; exact h1
    · by_cases hrl : r.val + 1 < L
      · have hr1 : (r + 1).val = r.val + 1 := by rw [hmod, if_pos hrl]
        rw [dif_neg hr0, dif_neg (by omega)]
        have h1' : (⟨r.val, by omega⟩ : Fin (L + 1)) = (⟨r.val, by omega⟩ : Fin L).castSucc := rfl
        have h2' : (⟨(r + 1).val, by omega⟩ : Fin (L + 1)) = (⟨r.val, by omega⟩ : Fin L).succ :=
          Fin.ext (by simp [Fin.succ, hr1])
        rw [h1', h2']; exact hfadj ⟨r.val, by omega⟩
      · have hr1 : (r + 1).val = 0 := by rw [hmod, if_neg hrl]
        rw [dif_neg hr0, dif_pos hr1]
        have : (⟨r.val, by omega⟩ : Fin (L + 1)) = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [this]; exact h2.symm

/-- Universal `|Y|` lower bound from `f 1` and `f (L - 1)` on an even-length path `f` starting in `Y`!
Returns the exact disjoint decomposition of `Y`:
`onY` (`L/2 + 1` vertices on `f`), `out1` (neighbors of `f 1` in `SY \ onY`), `out2` (neighbors of `f (L - 1)` in `SY \ onY`)! -/
lemma outside_Y_counting {a b m L : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)} (hbip : IsBip G)
    (hm : 5 ≤ m) (hLeven : L % 2 = 0) (hLge : 2 * m ≤ L)
    (f : Fin (L + 1) → Fin a ⊕ Fin b) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin L, G.Adj (f t.castSucc) (f t.succ))
    (hno : ∀ c : ℕ, 2 * m ≤ c → ¬ (cycleGraph c ⊑ G))
    {y0 : Fin b} (hf0 : f ⟨0, by omega⟩ = Sum.inr y0)
    {x1 x2 : Fin a} (hf1 : f ⟨1, by omega⟩ = Sum.inl x1) (hfLm1 : f ⟨L - 1, by omega⟩ = Sum.inl x2)
    (SY : Finset (Fin b))
    (ok1 ok2 : Finset ℕ)
    (hok1 : ∀ i : Fin (L + 1), ∀ y : Fin b, f i = Sum.inr y → G.Adj (Sum.inl x1) (Sum.inr y) → i.val ∈ ok1)
    (hok2 : ∀ i : Fin (L + 1), ∀ y : Fin b, f i = Sum.inr y → G.Adj (Sum.inl x2) (Sum.inr y) → i.val ∈ ok2) :
    let onY : Finset (Fin b) := Finset.univ.filter (fun y => ∃ i : Fin (L + 1), f i = Sum.inr y)
    let out1 : Finset (Fin b) := (SY.filter fun y => G.Adj (Sum.inl x1) (Sum.inr y)) \ onY
    let out2 : Finset (Fin b) := (SY.filter fun y => G.Adj (Sum.inl x2) (Sum.inr y)) \ onY
    onY.card = L / 2 + 1 ∧
    Disjoint out1 out2 ∧
    degA G SY x1 - ok1.card ≤ out1.card ∧
    degA G SY x2 - ok2.card ≤ out2.card ∧
    onY.card + out1.card + out2.card ≤ b := by
  dsimp only
  set onY : Finset (Fin b) := Finset.univ.filter (fun y => ∃ i : Fin (L + 1), f i = Sum.inr y)
  set out1 : Finset (Fin b) := (SY.filter fun y => G.Adj (Sum.inl x1) (Sum.inr y)) \ onY
  set out2 : Finset (Fin b) := (SY.filter fun y => G.Adj (Sum.inl x2) (Sum.inr y)) \ onY
  have hev := (bip_path_even_inr hbip f hfadj hf0).1
  have hodd := (bip_path_even_inr hbip f hfadj hf0).2
  have honY_card : onY.card = L / 2 + 1 := by
    have h1 : (Finset.range (L / 2 + 1)).card = L / 2 + 1 := Finset.card_range _
    rw [← h1]
    refine Finset.card_bij (fun y hy => (Finset.mem_filter.mp hy).2.choose.val / 2) ?_ ?_ ?_
    · intro y hy
      have hlt := (Finset.mem_filter.mp hy).2.choose.isLt
      exact Finset.mem_range.mpr (by omega)
    · intro y1 hy1 y2 hy2 heq
      set i1 := (Finset.mem_filter.mp hy1).2.choose
      set i2 := (Finset.mem_filter.mp hy2).2.choose
      have h1eq : f i1 = Sum.inr y1 := (Finset.mem_filter.mp hy1).2.choose_spec
      have h2eq : f i2 = Sum.inr y2 := (Finset.mem_filter.mp hy2).2.choose_spec
      have he1 : i1.val % 2 = 0 := by
        by_contra h; obtain ⟨x, hx⟩ := hodd i1.val (by have := i1.isLt; omega) (by omega)
        have : (⟨i1.val, by have := i1.isLt; omega⟩ : Fin (L + 1)) = i1 := Fin.ext rfl
        rw [this, h1eq] at hx; cases hx
      have he2 : i2.val % 2 = 0 := by
        by_contra h; obtain ⟨x, hx⟩ := hodd i2.val (by have := i2.isLt; omega) (by omega)
        have : (⟨i2.val, by have := i2.isLt; omega⟩ : Fin (L + 1)) = i2 := Fin.ext rfl
        rw [this, h2eq] at hx; cases hx
      have hi12 : i1 = i2 := Fin.ext (by omega)
      rw [hi12, h2eq] at h1eq; exact Sum.inr.inj h1eq.symm
    · intro k hk
      have hkl := Finset.mem_range.mp hk
      obtain ⟨y, hy⟩ := hev (2 * k) (by omega) (by omega)
      have hmem : y ∈ onY := Finset.mem_filter.mpr ⟨Finset.mem_univ y, ⟨⟨2 * k, by omega⟩, hy⟩⟩
      refine ⟨y, hmem, ?_⟩
      set i := (Finset.mem_filter.mp hmem).2.choose
      have hieq : f i = Sum.inr y := (Finset.mem_filter.mp hmem).2.choose_spec
      have hval : i.val = 2 * k := Fin.mk.inj (hfinj (hieq.trans hy.symm))
      change i.val / 2 = k; omega
  have hdisj12 : Disjoint out1 out2 := by
    rw [Finset.disjoint_left]; intro y hy1 hy2
    rw [Finset.mem_sdiff, Finset.mem_filter] at hy1 hy2
    have hw_out : ∀ i : Fin (L + 1), f i ≠ Sum.inr y := fun i hi =>
      hy1.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ y, i, hi⟩)
    exact no_common_outside_1_Lm1 hm hLge f hfinj hfadj hno (Sum.inr y) hw_out
      (by rw [hf1]; exact hy1.1.2.symm) (by rw [hfLm1]; exact hy2.1.2.symm)
  have hout1_lb : degA G SY x1 - ok1.card ≤ out1.card := by
    let N1 := SY.filter fun y => G.Adj (Sum.inl x1) (Sum.inr y)
    have hsub : N1 ⊆ out1 ∪ (N1 ∩ onY) := by
      intro y hy; rw [Finset.mem_union]
      by_cases h : y ∈ onY
      · exact Or.inr (Finset.mem_inter.mpr ⟨hy, h⟩)
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hy, h⟩)
    have hon1 : (N1 ∩ onY).card ≤ ok1.card := by
      refine Finset.card_le_card_of_injOn
        (fun y => if h : y ∈ onY then (Finset.mem_filter.mp h).2.choose.val else 0) ?_ ?_
      · intro y hy
        rw [Finset.mem_coe, Finset.mem_inter] at hy
        simp only [dif_pos hy.2]
        exact hok1 _ y (Finset.mem_filter.mp hy.2).2.choose_spec (Finset.mem_filter.mp hy.1).2
      · intro y1 hy1 y2 hy2 heq
        rw [Finset.mem_coe, Finset.mem_inter] at hy1 hy2
        simp only [dif_pos hy1.2, dif_pos hy2.2] at heq
        have hfeq : f (Finset.mem_filter.mp hy1.2).2.choose = f (Finset.mem_filter.mp hy2.2).2.choose := by
          congr 1; exact Fin.ext heq
        rw [(Finset.mem_filter.mp hy1.2).2.choose_spec, (Finset.mem_filter.mp hy2.2).2.choose_spec] at hfeq
        exact Sum.inr.inj hfeq
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le out1 (N1 ∩ onY)
    change N1.card - ok1.card ≤ out1.card; omega
  have hout2_lb : degA G SY x2 - ok2.card ≤ out2.card := by
    let N2 := SY.filter fun y => G.Adj (Sum.inl x2) (Sum.inr y)
    have hsub : N2 ⊆ out2 ∪ (N2 ∩ onY) := by
      intro y hy; rw [Finset.mem_union]
      by_cases h : y ∈ onY
      · exact Or.inr (Finset.mem_inter.mpr ⟨hy, h⟩)
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hy, h⟩)
    have hon2 : (N2 ∩ onY).card ≤ ok2.card := by
      refine Finset.card_le_card_of_injOn
        (fun y => if h : y ∈ onY then (Finset.mem_filter.mp h).2.choose.val else 0) ?_ ?_
      · intro y hy
        rw [Finset.mem_coe, Finset.mem_inter] at hy
        simp only [dif_pos hy.2]
        exact hok2 _ y (Finset.mem_filter.mp hy.2).2.choose_spec (Finset.mem_filter.mp hy.1).2
      · intro y1 hy1 y2 hy2 heq
        rw [Finset.mem_coe, Finset.mem_inter] at hy1 hy2
        simp only [dif_pos hy1.2, dif_pos hy2.2] at heq
        have hfeq : f (Finset.mem_filter.mp hy1.2).2.choose = f (Finset.mem_filter.mp hy2.2).2.choose := by
          congr 1; exact Fin.ext heq
        rw [(Finset.mem_filter.mp hy1.2).2.choose_spec, (Finset.mem_filter.mp hy2.2).2.choose_spec] at hfeq
        exact Sum.inr.inj hfeq
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le out2 (N2 ∩ onY)
    change N2.card - ok2.card ≤ out2.card; omega
  have hsum_le : onY.card + out1.card + out2.card ≤ b := by
    have hd1 : Disjoint onY out1 := Finset.disjoint_sdiff
    have hd2 : Disjoint (onY ∪ out1) out2 :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_sdiff, hdisj12⟩
    calc onY.card + out1.card + out2.card
        = ((onY ∪ out1) ∪ out2).card := by
          rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
      _ ≤ (Finset.univ : Finset (Fin b)).card := Finset.card_le_univ _
      _ = b := by simp
  exact ⟨honY_card, hdisj12, hout1_lb, hout2_lb, hsum_le⟩


private lemma bip_K_small_kill_m5 {a : ℕ} (ha : a = 6 ∨ a = 7 ∨ a = 8)
    (G : SimpleGraph (Fin a ⊕ Fin a)) (hbip : IsBip G)
    (hno : ∀ c : ℕ, 10 ≤ c → ¬ (cycleGraph c ⊑ G))
    (A' Y' : Finset (Fin a)) (hr6 : 6 ≤ Y'.card)
    (hcomp : ∀ x ∈ A', ∀ y ∈ Y', G.Adj (Sum.inl x) (Sum.inr y))
    (f : Fin 11 → Fin a ⊕ Fin a) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin 10, G.Adj (f t.castSucc) (f t.succ))
    {y0 : Fin a} (h0 : f ⟨0, by omega⟩ = Sum.inr y0) (hy0n : y0 ∉ Y')
    (h03 : G.Adj (f ⟨0, by omega⟩) (f ⟨3, by omega⟩))
    (h07 : G.Adj (f ⟨0, by omega⟩) (f ⟨7, by omega⟩))
    (h103 : G.Adj (f ⟨10, by omega⟩) (f ⟨3, by omega⟩))
    {x9 : Fin a} (hx9eq : f ⟨9, by omega⟩ = Sum.inl x9) (hx9A' : x9 ∈ A') : False := by
  have hev := (bip_path_even_inr hbip f hfadj h0).1
  obtain ⟨y2, hy2⟩ := hev 2 (by omega) (by omega)
  obtain ⟨y4, hy4⟩ := hev 4 (by omega) (by omega)
  obtain ⟨y6, hy6⟩ := hev 6 (by omega) (by omega)
  have hex_in : y2 ∈ Y' ∨ y4 ∈ Y' ∨ y6 ∈ Y' := by
    by_contra hall; push Not at hall
    have hsub : ({y0, y2, y4, y6} : Finset (Fin a)) ⊆ Y'ᶜ := by
      intro y hy; rw [Finset.mem_compl]; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> tauto
    have hne : ∀ u v : Fin 11, u ≠ v → f u ≠ f v := fun u v huv h => huv (hfinj h)
    have h02 : y0 ≠ y2 := fun h => hne ⟨0, by omega⟩ ⟨2, by omega⟩ (by intro h; have := Fin.mk.inj h; omega) (by rw [h0, hy2, h])
    have h04 : y0 ≠ y4 := fun h => hne ⟨0, by omega⟩ ⟨4, by omega⟩ (by intro h; have := Fin.mk.inj h; omega) (by rw [h0, hy4, h])
    have h06 : y0 ≠ y6 := fun h => hne ⟨0, by omega⟩ ⟨6, by omega⟩ (by intro h; have := Fin.mk.inj h; omega) (by rw [h0, hy6, h])
    have h24 : y2 ≠ y4 := fun h => hne ⟨2, by omega⟩ ⟨4, by omega⟩ (by intro h; have := Fin.mk.inj h; omega) (by rw [hy2, hy4, h])
    have h26 : y2 ≠ y6 := fun h => hne ⟨2, by omega⟩ ⟨6, by omega⟩ (by intro h; have := Fin.mk.inj h; omega) (by rw [hy2, hy6, h])
    have h46 : y4 ≠ y6 := fun h => hne ⟨4, by omega⟩ ⟨6, by omega⟩ (by intro h; have := Fin.mk.inj h; omega) (by rw [hy4, hy6, h])
    have hnd : ({y0, y2, y4, y6} : Finset (Fin a)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h02, h04, h06]),
          Finset.card_insert_of_notMem (by simp [h24, h26]),
          Finset.card_insert_of_notMem (by simp [h46]), Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    rw [hnd, Finset.card_compl, Fintype.card_fin] at hle; omega
  rcases hex_in with h2in | h4in | h6in
  · have h29 : G.Adj (f ⟨2, by omega⟩) (f ⟨9, by omega⟩) := by rw [hy2, hx9eq]; exact (hcomp x9 hx9A' y2 h2in).symm
    exact hno 10 le_rfl (cycle_of_path_list f hfinj hfadj [(0, 3), (2, 9)]
      (fun p hp => by
        simp at hp; rcases hp with rfl | rfl
        · exact ⟨by omega, by omega, h03⟩
        · exact ⟨by omega, by omega, h29⟩)
      [0, 1, 2, 9, 8, 7, 6, 5, 4, 3] (by decide))
  · have h49 : G.Adj (f ⟨4, by omega⟩) (f ⟨9, by omega⟩) := by rw [hy4, hx9eq]; exact (hcomp x9 hx9A' y4 h4in).symm
    exact hno 10 le_rfl (cycle_of_path_list f hfinj hfadj [(0, 7), (10, 3), (4, 9)]
      (fun p hp => by
        simp at hp; rcases hp with rfl | rfl | rfl
        · exact ⟨by omega, by omega, h07⟩
        · exact ⟨by omega, by omega, h103⟩
        · exact ⟨by omega, by omega, h49⟩)
      [0, 1, 2, 3, 10, 9, 4, 5, 6, 7] (by decide))
  · have h69 : G.Adj (f ⟨6, by omega⟩) (f ⟨9, by omega⟩) := by rw [hy6, hx9eq]; exact (hcomp x9 hx9A' y6 h6in).symm
    exact hno 10 le_rfl (cycle_of_path_list f hfinj hfadj [(0, 7), (6, 9)]
      (fun p hp => by
        simp at hp; rcases hp with rfl | rfl
        · exact ⟨by omega, by omega, h07⟩
        · exact ⟨by omega, by omega, h69⟩)
      [0, 1, 2, 3, 4, 5, 6, 9, 8, 7] (by decide))

private lemma bip_K_small_kill_m7 {a L : ℕ} (ha : a = 11 ∨ a = 12) (hL : L = 14 ∨ L = 16)
    (G : SimpleGraph (Fin a ⊕ Fin a)) (hbip : IsBip G)
    (hno : ∀ c : ℕ, 14 ≤ c → ¬ (cycleGraph c ⊑ G))
    (A' Y' : Finset (Fin a)) (hr11 : 11 ≤ Y'.card)
    (hcomp : ∀ x ∈ A', ∀ y ∈ Y', G.Adj (Sum.inl x) (Sum.inr y))
    (f : Fin (L + 1) → Fin a ⊕ Fin a) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin L, G.Adj (f t.castSucc) (f t.succ))
    {y0 : Fin a} (h0 : f ⟨0, by omega⟩ = Sum.inr y0) (hy0n : y0 ∉ Y')
    (h03 : G.Adj (f ⟨0, by omega⟩) (f ⟨3, by omega⟩))
    {x13 : Fin a} (hx13eq : f ⟨13, by omega⟩ = Sum.inl x13) (hx13A' : x13 ∈ A') : False := by
  have hev := (bip_path_even_inr hbip f hfadj h0).1
  obtain ⟨y2, hy2⟩ := hev 2 (by omega) (by omega)
  have h2in : y2 ∈ Y' := by
    by_contra h2n
    have h02 : y0 ≠ y2 := fun h => by
      exact absurd (Fin.mk.inj (hfinj ((h0.trans (congrArg Sum.inr h)).trans hy2.symm))) (by decide)
    have hsub : ({y0, y2} : Finset (Fin a)) ⊆ Y'ᶜ := fun y hy => by
      rw [Finset.mem_compl]; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair h02, Finset.card_compl, Fintype.card_fin] at hle; omega
  have h2_13 : G.Adj (f ⟨2, by omega⟩) (f ⟨13, by omega⟩) := by rw [hy2, hx13eq]; exact (hcomp x13 hx13A' y2 h2in).symm
  rcases hL with rfl | rfl
  · exact hno 14 le_rfl (cycle_of_path_list f hfinj hfadj [(0, 3), (2, 13)]
      (fun p hp => by
        simp at hp; rcases hp with rfl | rfl
        · exact ⟨by omega, by omega, h03⟩
        · exact ⟨by omega, by omega, h2_13⟩)
      [0, 1, 2, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3] (by decide))
  · exact hno 14 le_rfl (cycle_of_path_list f hfinj hfadj [(0, 3), (2, 13)]
      (fun p hp => by
        simp at hp; rcases hp with rfl | rfl
        · exact ⟨by omega, by omega, h03⟩
        · exact ⟨by omega, by omega, h2_13⟩)
      [0, 1, 2, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3] (by decide))

/-- **Subcase 1 of 5 Balanced Pairs (`H = K_{s, r}` with `s = (m + 1) / 2`):**
Handles `m = 5, s = 3, r >= 6, a = b <= 8` and `m = 7, s = 4, r >= 11, a = b <= 12`
by running symmetric `(β, β)`-disintegration (`β = (m - 1) / 2`) and killing the ONLY escaping
`(Hb \ H, H)` case (`f 0 ∈ Yb \ Y'`, `f L ∈ Y'`) via explicit 1-line `cycle_of_path_list`! -/
lemma bip_K_small_side_m5_m7 {a m : ℕ} (hm57 : (m = 5 ∧ (a = 6 ∨ a = 7 ∨ a = 8)) ∨ (m = 7 ∧ (a = 11 ∨ a = 12)))
    (G : SimpleGraph (Fin a ⊕ Fin a)) (hbip : IsBip G) (h2c : IsTwoConnected G)
    (hno : ∀ c : ℕ, 2 * m ≤ c → ¬ (cycleGraph c ⊑ G))
    (hsat : ∀ (u : Fin a) (v : Fin a), ¬ G.Adj (Sum.inl u) (Sum.inr v) →
      ∃ L : ℕ, 2 * m - 1 ≤ L ∧ ∃ f : Fin (L + 1) → Fin a ⊕ Fin a,
        Function.Injective f ∧ f 0 = Sum.inl u ∧ f (Fin.last L) = Sum.inr v ∧
        ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ))
    (A' Y' : Finset (Fin a))
    (hcomp : ∀ x ∈ A', ∀ y ∈ Y', G.Adj (Sum.inl x) (Sum.inr y))
    (hs_eq : A'.card = (m + 1) / 2)
    (hr_ge : (m = 5 → 6 ≤ Y'.card) ∧ (m = 7 → 11 ≤ Y'.card))
    (houtA : ∀ x : Fin a, x ∉ A' → degA G Y' x < Y'.card)
    (houtY : ∀ y : Fin a, y ∉ Y' → degY G A' y < A'.card) :
    bipEdges G ≤ (m - 1) * a + a - (m - 1) := by
  have hm : 5 ≤ m := by rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  set β := (m - 1) / 2
  obtain ⟨Ab, Yb, _, _, hed, _, _, hcore, hpres⟩ := bip_disintegrate G β β 0 0 (Nat.zero_le a) (Nat.zero_le a)
  have hH_degA : ∀ x ∈ A', β + 1 ≤ degA G Y' x := fun x hx => by
    have : Y'.filter (fun y => G.Adj (Sum.inl x) (Sum.inr y)) = Y' := Finset.filter_true_of_mem (fun y hy => hcomp x hx y hy)
    unfold degA; rw [this]; rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hH_degY : ∀ y ∈ Y', β + 1 ≤ degY G A' y := fun y hy => by
    have : A'.filter (fun x => G.Adj (Sum.inl x) (Sum.inr y)) = A' := Finset.filter_true_of_mem (fun x hx => hcomp x hx y hy)
    unfold degY; rw [this]; rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  obtain ⟨hAsub, hYsub⟩ := hpres A' Y' hH_degA hH_degY
  have hAb_pos : 0 < Ab.card := lt_of_lt_of_le (by rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega) (Finset.card_le_card hAsub)
  have hYb_pos : 0 < Yb.card := lt_of_lt_of_le (by rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega) (Finset.card_le_card hYsub)
  have hmindeg : (∀ x ∈ Ab, β + 1 ≤ degA G Yb x) ∧ (∀ y ∈ Yb, β + 1 ≤ degY G Ab y) := by
    rcases hcore with (h0 | h0) | hmd <;> [omega; omega; exact hmd]
  have hEq : Ab = A' ∧ Yb = Y' := by
    by_contra hne
    let inH : Fin a ⊕ Fin a → Prop := fun | Sum.inl x => x ∈ A' | Sum.inr y => y ∈ Y'
    let inHb : Fin a ⊕ Fin a → Prop := fun | Sum.inl x => x ∈ Ab | Sum.inr y => y ∈ Yb
    have hex_start : ∃ (v0 v1 : Fin a ⊕ Fin a), inHb v0 ∧ ¬ inH v0 ∧ inH v1 ∧
        ∃ L : ℕ, 2 * m - 1 ≤ L ∧ ∃ f : Fin (L + 1) → Fin a ⊕ Fin a,
          Function.Injective f ∧ f 0 = v0 ∧ f (Fin.last L) = v1 ∧
          ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ) := by
      by_cases hAdiff : ∃ x ∈ Ab, x ∉ A'
      · obtain ⟨x0, hx0Ab, hx0nA⟩ := hAdiff
        have hlt := houtA x0 hx0nA
        have hex_y : ∃ y0 ∈ Y', ¬ G.Adj (Sum.inl x0) (Sum.inr y0) := by
          by_contra hall; push Not at hall
          have h1 : Y'.filter (fun y => G.Adj (Sum.inl x0) (Sum.inr y)) = Y' := Finset.filter_true_of_mem hall
          unfold degA at hlt; rw [h1] at hlt; omega
        obtain ⟨y0, hy0, hna⟩ := hex_y
        obtain ⟨L0, hL0, f0, hf0i, hf00, hf0l, hf0a⟩ := hsat x0 y0 hna
        exact ⟨Sum.inl x0, Sum.inr y0, hx0Ab, hx0nA, hy0, L0, hL0, f0, hf0i, hf00, hf0l, hf0a⟩
      · push Not at hAdiff
        have hAeq : Ab = A' := Finset.Subset.antisymm hAdiff hAsub
        have hYdiff : ∃ y ∈ Yb, y ∉ Y' := by
          by_contra hall; push Not at hall; exact hne ⟨hAeq, Finset.Subset.antisymm hall hYsub⟩
        obtain ⟨y0, hy0Yb, hy0nY⟩ := hYdiff
        have hlt := houtY y0 hy0nY
        have hex_x : ∃ x0 ∈ A', ¬ G.Adj (Sum.inl x0) (Sum.inr y0) := by
          by_contra hall; push Not at hall
          have h1 : A'.filter (fun x => G.Adj (Sum.inl x) (Sum.inr y0)) = A' := Finset.filter_true_of_mem hall
          unfold degY at hlt; rw [h1] at hlt; omega
        obtain ⟨x0, hx0, hna⟩ := hex_x
        obtain ⟨L0, hL0, f0, hf0i, hf00, hf0l, hf0a⟩ := hsat x0 y0 hna
        exact ⟨Sum.inr y0, Sum.inl x0, hy0Yb, hy0nY, hx0, L0, hL0, revPath f0,
          revPath_injective hf0i, by rw [revPath_zero, hf0l], by rw [revPath_last, hf00], revPath_adj hf0a⟩
    let HasBPath : ℕ → Prop := fun L =>
      ∃ f : Fin (L + 1) → Fin a ⊕ Fin a, Function.Injective f ∧
        inHb (f ⟨0, by omega⟩) ∧ ¬ inH (f ⟨0, by omega⟩) ∧ inH (f ⟨L, by omega⟩) ∧
        ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ)
    have hle_n : ∀ L, HasBPath L → L < a + a := by
      intro L ⟨f, hfinj, _, _, _, _⟩
      have h := Fintype.card_le_of_injective f hfinj; simp only [Fintype.card_fin, Fintype.card_sum] at h; omega
    obtain ⟨v0, v1, hv0Hb, hv0nH, hv1H, L0, hL0, f0, hf0i, hf00, hf0l, hf0a⟩ := hex_start
    have hex0 : HasBPath L0 := ⟨f0, hf0i, by simpa [hf00] using hv0Hb, by simpa [hf00] using hv0nH,
      by change inH (f0 (Fin.last L0)); rw [hf0l]; exact hv1H, hf0a⟩
    let SP := (Finset.range (a + a)).filter HasBPath
    have hSPne : SP.Nonempty := ⟨L0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hle_n L0 hex0), hex0⟩⟩
    obtain ⟨L, hLge, hLmem, hLmax⟩ :
        ∃ L, 2 * m - 1 ≤ L ∧ HasBPath L ∧ (∀ L', HasBPath L' → L' ≤ L) :=
      ⟨SP.max' hSPne,
       by have := Finset.le_max' SP L0 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hle_n L0 hex0), hex0⟩); omega,
       (Finset.mem_filter.mp (Finset.max'_mem SP hSPne)).2,
       fun L' hL' => Finset.le_max' SP L' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hle_n L' hL'), hL'⟩)⟩
    obtain ⟨f, hfinj, hf0Hb, hf0nH, hfLH, hfadj⟩ := hLmem
    by_cases h0L : G.Adj (f ⟨0, by omega⟩) (f ⟨L, by omega⟩)
    · exact hno (L + 1) (by omega) (by
        have hcyc := cycleGraph_of_path_chord f hfinj hfadj (a := 0) (b := L) (by omega) le_rfl h0L; simpa using hcyc)
    · have hNL_on : ∀ w, inH w → G.Adj (f ⟨L, by omega⟩) w → ∃ i : Fin (L + 1), f i = w := by
        intro w hwH hadj; by_contra hnot; push Not at hnot
        let f' : Fin (L + 1 + 1) → Fin a ⊕ Fin a := fun j => if h : j.val ≤ L then f ⟨j.val, by omega⟩ else w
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
          · rw [dif_pos (by simp; omega), dif_pos (by simp [Fin.succ]; omega)]
            exact hfadj ⟨j.val, hjl⟩
          · rw [dif_pos (by simp; omega), dif_neg (by simp [Fin.succ]; omega)]
            have : (⟨j.castSucc.val, by simp; omega⟩ : Fin (L + 1)) = ⟨L, by omega⟩ := Fin.ext (by simp; omega)
            rw [this]; exact hadj
        have := hLmax (L + 1) ⟨f', hf'inj, by dsimp only [f']; rw [dif_pos (by omega)]; exact hf0Hb,
          by dsimp only [f']; rw [dif_pos (by omega)]; exact hf0nH,
          by dsimp only [f']; rw [dif_neg (by omega)]; exact hwH, hf'adj⟩; omega
      have hN0_on : ∀ w, inHb w → G.Adj (f ⟨0, by omega⟩) w → ∃ i : Fin (L + 1), f i = w := by
        intro w hwHb hadj; by_contra hnot; push Not at hnot
        by_cases hwH : inH w
        · by_cases hLeven : L % 2 = 0
          · have hwL : G.Adj (f ⟨L, by omega⟩) w := by
              have hparL := bip_path_parity hbip f hfadj L le_rfl; rw [if_pos hLeven] at hparL
              have hlr := hbip _ _ hadj
              cases h0 : f ⟨0, by omega⟩ <;> cases hL : f ⟨L, by omega⟩ <;> cases hw : w
              all_goals rw [h0, hL] at hparL; rw [h0, hw] at hlr; simp at hparL hlr
              · exact hcomp _ (by rw [hL] at hfLH; exact hfLH) _ (by rw [hw] at hwH; exact hwH)
              · exact (hcomp _ (by rw [hw] at hwH; exact hwH) _ (by rw [hL] at hfLH; exact hfLH)).symm
            have : NeZero (L + 2) := ⟨by omega⟩
            let q : Fin (L + 2) → Fin a ⊕ Fin a := fun j => if h : j.val = 0 then w else f ⟨j.val - 1, by have := j.isLt; omega⟩
            apply hno (L + 2) (by omega); apply cycleGraph_of_fin_adj (by omega) q
            · intro x y hxy; have hx := x.isLt; have hy := y.isLt; dsimp only [q] at hxy
              split_ifs at hxy with hx0 hy0 hy0'
              · exact Fin.ext (by omega)
              · exact absurd hxy.symm (hnot _)
              · exact absurd hxy (hnot _)
              · exact Fin.ext (by have := Fin.mk.inj (hfinj hxy); omega)
            · intro j; have hj := j.isLt; have hmod := fin_val_add_one (by omega : 2 ≤ L + 2) j; dsimp only [q]
              by_cases hj0 : j.val = 0
              · have hj1 : (j + 1).val = 1 := by rw [hmod, if_pos (by omega), hj0]
                rw [dif_pos hj0, dif_neg (by omega)]
                have : (⟨(j + 1).val - 1, by omega⟩ : Fin (L + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [this]; exact hadj.symm
              · by_cases hjl : j.val + 1 < L + 2
                · have hj1 : (j + 1).val = j.val + 1 := by rw [hmod, if_pos hjl]
                  rw [dif_neg hj0, dif_neg (by omega)]
                  have h1 : (⟨j.val - 1, by omega⟩ : Fin (L + 1)) = (⟨j.val - 1, by omega⟩ : Fin L).castSucc := rfl
                  have h2 : (⟨(j + 1).val - 1, by omega⟩ : Fin (L + 1)) = (⟨j.val - 1, by omega⟩ : Fin L).succ :=
                    Fin.ext (by simp [Fin.succ, hj1]; omega)
                  rw [h1, h2]; exact hfadj ⟨j.val - 1, by omega⟩
                · have hj1 : (j + 1).val = 0 := by rw [hmod, if_neg hjl]
                  rw [dif_neg hj0, dif_pos hj1]
                  have : (⟨j.val - 1, by omega⟩ : Fin (L + 1)) = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [this]; exact hwL
          · have hLodd : L % 2 = 1 := by omega
            let S := (Finset.Icc 2 (L - 1)).filter (fun i => ∃ hi : i < L,
              G.Adj w (f ⟨i, by omega⟩) ∧ G.Adj (f ⟨L, by omega⟩) (f ⟨i, by omega⟩))
            have hSbnd := bip_ext_w_same_side_bound hbip hm hLodd hLge f hfinj hfadj w hnot hadj.symm
              S (Finset.filter_subset _ _) (fun i hi => (Finset.mem_filter.mp hi).2) hno
            cases hL : f ⟨L, by omega⟩ with
            | inr yL =>
              have hyL : yL ∈ Y' := by rw [hL] at hfLH; exact hfLH
              have hw_is_Y : ∃ yw ∈ Y', w = Sum.inr yw := by
                have hparL := bip_path_parity hbip f hfadj L le_rfl
                rw [if_neg (by omega : L % 2 ≠ 0), hL] at hparL
                have hlr := hbip _ _ hadj
                cases h0 : f ⟨0, by omega⟩ <;> cases hw : w
                all_goals rw [h0] at hparL; rw [h0, hw] at hlr; simp at hparL hlr
                exact ⟨_, by rw [hw] at hwH; exact hwH, rfl⟩
              obtain ⟨yw, hyw, rfl⟩ := hw_is_Y
              have hleS : A'.card ≤ S.card := by
                refine Finset.card_le_card_of_injOn
                  (fun x => if h : x ∈ A' then (hNL_on (Sum.inl x) h (by rw [hL]; exact (hcomp x h yL hyL).symm)).choose.val else 0) ?_ ?_
                · intro x hx; rw [Finset.mem_coe] at hx; simp only [dif_pos hx]
                  have h1 : G.Adj (f ⟨L, by omega⟩) (Sum.inl x) := by rw [hL]; exact (hcomp x hx yL hyL).symm
                  set idx := (hNL_on (Sum.inl x) hx h1).choose
                  have hidx_eq : f idx = Sum.inl x := (hNL_on (Sum.inl x) hx h1).choose_spec
                  have hidx_lt : idx.val < L := by
                    have hlt := idx.isLt; by_contra hge
                    have : idx = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega); rw [this, hL] at hidx_eq; cases hidx_eq
                  have hidx_ne0 : idx.val ≠ 0 := by
                    intro h0; have : idx = ⟨0, by omega⟩ := Fin.ext h0; rw [this] at hidx_eq; exact hf0nH (hidx_eq ▸ hx)
                  have hidx_ev : idx.val % 2 = 0 := by
                    have h2 : G.Adj (f ⟨L, by omega⟩) (f ⟨idx.val, by omega⟩) := by
                      have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl; rw [this, hidx_eq]; exact h1
                    have := bip_path_adjL_par hbip f hfadj hidx_lt h2; omega
                  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hidx_lt, ?_, ?_⟩
                  · have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl; rw [this, hidx_eq]; exact (hcomp x hx yw hyw).symm
                  · have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl; rw [this, hidx_eq]; exact h1
                · intro x1 hx1 x2 hx2 heq; rw [Finset.mem_coe] at hx1 hx2; simp only [dif_pos hx1, dif_pos hx2] at heq
                  have h1 : G.Adj (f ⟨L, by omega⟩) (Sum.inl x1) := by rw [hL]; exact (hcomp x1 hx1 yL hyL).symm
                  have h2 : G.Adj (f ⟨L, by omega⟩) (Sum.inl x2) := by rw [hL]; exact (hcomp x2 hx2 yL hyL).symm
                  have hfeq : f (hNL_on (Sum.inl x1) hx1 h1).choose = f (hNL_on (Sum.inl x2) hx2 h2).choose := by congr 1; exact Fin.ext heq
                  rw [(hNL_on (Sum.inl x1) hx1 h1).choose_spec, (hNL_on (Sum.inl x2) hx2 h2).choose_spec] at hfeq; injection hfeq
              rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
            | inl xL =>
              have hxL : xL ∈ A' := by rw [hL] at hfLH; exact hfLH
              have hw_is_A : ∃ xw ∈ A', w = Sum.inl xw := by
                have hparL := bip_path_parity hbip f hfadj L le_rfl
                rw [if_neg (by omega : L % 2 ≠ 0), hL] at hparL
                have hlr := hbip _ _ hadj
                cases h0 : f ⟨0, by omega⟩ <;> cases hw : w
                all_goals rw [h0] at hparL; rw [h0, hw] at hlr; simp at hparL hlr
                exact ⟨_, by rw [hw] at hwH; exact hwH, rfl⟩
              obtain ⟨xw, hxw, rfl⟩ := hw_is_A
              have hleS : Y'.card ≤ S.card := by
                refine Finset.card_le_card_of_injOn
                  (fun y => if h : y ∈ Y' then (hNL_on (Sum.inr y) h (by rw [hL]; exact hcomp xL hxL y h)).choose.val else 0) ?_ ?_
                · intro y hy; rw [Finset.mem_coe] at hy; simp only [dif_pos hy]
                  have h1 : G.Adj (f ⟨L, by omega⟩) (Sum.inr y) := by rw [hL]; exact hcomp xL hxL y hy
                  set idx := (hNL_on (Sum.inr y) hy h1).choose
                  have hidx_eq : f idx = Sum.inr y := (hNL_on (Sum.inr y) hy h1).choose_spec
                  have hidx_lt : idx.val < L := by
                    have hlt := idx.isLt; by_contra hge
                    have : idx = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega); rw [this, hL] at hidx_eq; cases hidx_eq
                  have hidx_ne0 : idx.val ≠ 0 := by
                    intro h0; have : idx = ⟨0, by omega⟩ := Fin.ext h0; rw [this] at hidx_eq; exact hf0nH (hidx_eq ▸ hy)
                  have hidx_ev : idx.val % 2 = 0 := by
                    have h2 : G.Adj (f ⟨L, by omega⟩) (f ⟨idx.val, by omega⟩) := by
                      have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl; rw [this, hidx_eq]; exact h1
                    have := bip_path_adjL_par hbip f hfadj hidx_lt h2; omega
                  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hidx_lt, ?_, ?_⟩
                  · have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl; rw [this, hidx_eq]; exact hcomp xw hxw y hy
                  · have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl; rw [this, hidx_eq]; exact h1
                · intro y1 hy1 y2 hy2 heq; rw [Finset.mem_coe] at hy1 hy2; simp only [dif_pos hy1, dif_pos hy2] at heq
                  have h1 : G.Adj (f ⟨L, by omega⟩) (Sum.inr y1) := by rw [hL]; exact hcomp xL hxL y1 hy1
                  have h2 : G.Adj (f ⟨L, by omega⟩) (Sum.inr y2) := by rw [hL]; exact hcomp xL hxL y2 hy2
                  have hfeq : f (hNL_on (Sum.inr y1) hy1 h1).choose = f (hNL_on (Sum.inr y2) hy2 h2).choose := by congr 1; exact Fin.ext heq
                  rw [(hNL_on (Sum.inr y1) hy1 h1).choose_spec, (hNL_on (Sum.inr y2) hy2 h2).choose_spec] at hfeq; injection hfeq
              rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
        · let f' : Fin (L + 1 + 1) → Fin a ⊕ Fin a := fun j => if h : j.val = 0 then w else f ⟨j.val - 1, by have := j.isLt; omega⟩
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
          have := hLmax (L + 1) ⟨f', hf'inj, by dsimp only [f']; rw [dif_pos rfl]; exact hwHb,
            by dsimp only [f']; rw [dif_pos rfl]; exact hwH,
            by dsimp only [f']; rw [dif_neg (by omega)]; simpa using hfLH, hf'adj⟩; omega
      let Aset := (Finset.Icc 1 L).filter (fun i => ∃ hi : i ≤ L, G.Adj (f ⟨0, by omega⟩) (f ⟨i, by omega⟩))
      let Bset := (Finset.Ico 0 L).filter (fun j => ∃ hj : j < L, G.Adj (f ⟨L, by omega⟩) (f ⟨j, by omega⟩))
      have hAcard : β + 1 ≤ Aset.card := by
        cases h0 : f ⟨0, by omega⟩ with
        | inl x0 =>
          have hdeg := hmindeg.1 x0 (by rw [h0] at hf0Hb; exact hf0Hb); unfold degA at hdeg
          have hle : (Yb.filter fun y => G.Adj (Sum.inl x0) (Sum.inr y)).card ≤ Aset.card := by
            refine Finset.card_le_card_of_injOn
              (fun y => if h : y ∈ Yb ∧ G.Adj (f ⟨0, by omega⟩) (Sum.inr y) then (hN0_on (Sum.inr y) h.1 h.2).choose.val else 0) ?_ ?_
            · intro y hy; rw [Finset.mem_coe, Finset.mem_filter] at hy
              have hcond : y ∈ Yb ∧ G.Adj (f ⟨0, by omega⟩) (Sum.inr y) := ⟨hy.1, by rw [h0]; exact hy.2⟩
              simp only [dif_pos hcond]; set idx := (hN0_on (Sum.inr y) hcond.1 hcond.2).choose
              have hidx_eq : f idx = Sum.inr y := (hN0_on (Sum.inr y) hcond.1 hcond.2).choose_spec
              have hpos : 0 < idx.val := by by_contra h0'; have : idx = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega); rw [this, h0] at hidx_eq; cases hidx_eq
              have hlt := idx.isLt
              refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
              have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl; rw [this, hidx_eq]; exact hcond.2
            · intro y1 hy1 y2 hy2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hy1 hy2
              have h1 : y1 ∈ Yb ∧ G.Adj (f ⟨0, by omega⟩) (Sum.inr y1) := ⟨hy1.1, by rw [h0]; exact hy1.2⟩
              have h2 : y2 ∈ Yb ∧ G.Adj (f ⟨0, by omega⟩) (Sum.inr y2) := ⟨hy2.1, by rw [h0]; exact hy2.2⟩
              simp only [dif_pos h1, dif_pos h2] at heq
              have hfeq : f (hN0_on (Sum.inr y1) h1.1 h1.2).choose = f (hN0_on (Sum.inr y2) h2.1 h2.2).choose := by congr 1; exact Fin.ext heq
              rw [(hN0_on (Sum.inr y1) h1.1 h1.2).choose_spec, (hN0_on (Sum.inr y2) h2.1 h2.2).choose_spec] at hfeq; injection hfeq
          omega
        | inr y0 =>
          have hdeg := hmindeg.2 y0 (by rw [h0] at hf0Hb; exact hf0Hb); unfold degY at hdeg
          have hle : (Ab.filter fun x => G.Adj (Sum.inl x) (Sum.inr y0)).card ≤ Aset.card := by
            refine Finset.card_le_card_of_injOn
              (fun x => if h : x ∈ Ab ∧ G.Adj (f ⟨0, by omega⟩) (Sum.inl x) then (hN0_on (Sum.inl x) h.1 h.2).choose.val else 0) ?_ ?_
            · intro x hx; rw [Finset.mem_coe, Finset.mem_filter] at hx
              have hcond : x ∈ Ab ∧ G.Adj (f ⟨0, by omega⟩) (Sum.inl x) := ⟨hx.1, by rw [h0]; exact hx.2.symm⟩
              simp only [dif_pos hcond]; set idx := (hN0_on (Sum.inl x) hcond.1 hcond.2).choose
              have hidx_eq : f idx = Sum.inl x := (hN0_on (Sum.inl x) hcond.1 hcond.2).choose_spec
              have hpos : 0 < idx.val := by by_contra h0'; have : idx = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega); rw [this, h0] at hidx_eq; cases hidx_eq
              have hlt := idx.isLt
              refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
              have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl; rw [this, hidx_eq]; exact hcond.2
            · intro x1 hx1 x2 hx2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
              have h1 : x1 ∈ Ab ∧ G.Adj (f ⟨0, by omega⟩) (Sum.inl x1) := ⟨hx1.1, by rw [h0]; exact hx1.2.symm⟩
              have h2 : x2 ∈ Ab ∧ G.Adj (f ⟨0, by omega⟩) (Sum.inl x2) := ⟨hx2.1, by rw [h0]; exact hx2.2.symm⟩
              simp only [dif_pos h1, dif_pos h2] at heq
              have hfeq : f (hN0_on (Sum.inl x1) h1.1 h1.2).choose = f (hN0_on (Sum.inl x2) h2.1 h2.2).choose := by congr 1; exact Fin.ext heq
              rw [(hN0_on (Sum.inl x1) h1.1 h1.2).choose_spec, (hN0_on (Sum.inl x2) h2.1 h2.2).choose_spec] at hfeq; injection hfeq
          omega
      have hBcard : (match f ⟨L, by omega⟩ with | Sum.inl _ => Y'.card | Sum.inr _ => A'.card) ≤ Bset.card := by
        cases hL : f ⟨L, by omega⟩ with
        | inl xL =>
          have hxL : xL ∈ A' := by rw [hL] at hfLH; exact hfLH
          refine Finset.card_le_card_of_injOn
            (fun y => if h : y ∈ Y' then (hNL_on (Sum.inr y) h (by rw [hL]; exact hcomp xL hxL y h)).choose.val else 0) ?_ ?_
          · intro y hy; rw [Finset.mem_coe] at hy; simp only [dif_pos hy]
            have hadj : G.Adj (f ⟨L, by omega⟩) (Sum.inr y) := by rw [hL]; exact hcomp xL hxL y hy
            set idx := (hNL_on (Sum.inr y) hy hadj).choose
            have hidx_eq : f idx = Sum.inr y := (hNL_on (Sum.inr y) hy hadj).choose_spec
            have hlt : idx.val < L := by have h1 := idx.isLt; by_contra hge; have : idx = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega); rw [this, hL] at hidx_eq; cases hidx_eq
            refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, hlt⟩, hlt, ?_⟩
            have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl; rw [this, hidx_eq]; exact hadj
          · intro y1 hy1 y2 hy2 heq; rw [Finset.mem_coe] at hy1 hy2; simp only [dif_pos hy1, dif_pos hy2] at heq
            have h1 : G.Adj (f ⟨L, by omega⟩) (Sum.inr y1) := by rw [hL]; exact hcomp xL hxL y1 hy1
            have h2 : G.Adj (f ⟨L, by omega⟩) (Sum.inr y2) := by rw [hL]; exact hcomp xL hxL y2 hy2
            have hfeq : f (hNL_on (Sum.inr y1) hy1 h1).choose = f (hNL_on (Sum.inr y2) hy2 h2).choose := by congr 1; exact Fin.ext heq
            rw [(hNL_on (Sum.inr y1) hy1 h1).choose_spec, (hNL_on (Sum.inr y2) hy2 h2).choose_spec] at hfeq; injection hfeq
        | inr yL =>
          have hyL : yL ∈ Y' := by rw [hL] at hfLH; exact hfLH
          refine Finset.card_le_card_of_injOn
            (fun x => if h : x ∈ A' then (hNL_on (Sum.inl x) h (by rw [hL]; exact (hcomp x h yL hyL).symm)).choose.val else 0) ?_ ?_
          · intro x hx; rw [Finset.mem_coe] at hx; simp only [dif_pos hx]
            have hadj : G.Adj (f ⟨L, by omega⟩) (Sum.inl x) := by rw [hL]; exact (hcomp x hx yL hyL).symm
            set idx := (hNL_on (Sum.inl x) hx hadj).choose
            have hidx_eq : f idx = Sum.inl x := (hNL_on (Sum.inl x) hx hadj).choose_spec
            have hlt : idx.val < L := by have h1 := idx.isLt; by_contra hge; have : idx = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega); rw [this, hL] at hidx_eq; cases hidx_eq
            refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, hlt⟩, hlt, ?_⟩
            have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl; rw [this, hidx_eq]; exact hadj
          · intro x1 hx1 x2 hx2 heq; rw [Finset.mem_coe] at hx1 hx2; simp only [dif_pos hx1, dif_pos hx2] at heq
            have h1 : G.Adj (f ⟨L, by omega⟩) (Sum.inl x1) := by rw [hL]; exact (hcomp x1 hx1 yL hyL).symm
            have h2 : G.Adj (f ⟨L, by omega⟩) (Sum.inl x2) := by rw [hL]; exact (hcomp x2 hx2 yL hyL).symm
            have hfeq : f (hNL_on (Sum.inl x1) hx1 h1).choose = f (hNL_on (Sum.inl x2) hx2 h2).choose := by congr 1; exact Fin.ext heq
            rw [(hNL_on (Sum.inl x1) hx1 h1).choose_spec, (hNL_on (Sum.inl x2) hx2 h2).choose_spec] at hfeq; injection hfeq
      have hparL := bip_path_parity hbip f hfadj L le_rfl
      cases h0 : f ⟨0, by omega⟩ <;> cases hL : f ⟨L, by omega⟩ <;> rw [hL] at hBcard <;> dsimp only at hBcard
      · -- Both Left -> `(β + 1) + Y'.card >= m + 2` -> `bip_dirac_same`!
        have hLeven : L % 2 = 0 := by rw [h0, hL] at hparL; by_contra h; rw [if_neg h] at hparL; cases hparL
        obtain ⟨c, hc, hcyc⟩ := bip_dirac_same G hbip h2c hm hLeven (by omega) f hfinj hfadj Aset Bset
          (Finset.card_pos.mp (by rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega))
          (Finset.card_pos.mp (by rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega))
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          (fun i hi => (Finset.mem_filter.mp hi).2) (fun j hj => (Finset.mem_filter.mp hj).2)
          (by rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
        exact hno c hc hcyc
      · -- Left, Right -> `(β + 1) + A'.card = m + 1` -> `bip_dirac_opp`!
        have hLodd : L % 2 = 1 := by
          rw [h0, hL] at hparL
          by_cases h : L % 2 = 0
          · rw [if_pos h] at hparL; cases hparL
          · omega
        obtain ⟨c, hc, hcyc⟩ := bip_dirac_opp G hbip h2c hm hLodd hLge f hfinj hfadj Aset Bset
          (Finset.card_pos.mp (by rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega))
          (Finset.card_pos.mp (by rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega))
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          (fun i hi => (Finset.mem_filter.mp hi).2) (fun j hj => (Finset.mem_filter.mp hj).2)
          (by rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
        exact hno c hc hcyc
      · -- Right, Left -> `(β + 1) + Y'.card >= m + 1` -> `bip_dirac_opp`!
        have hLodd : L % 2 = 1 := by
          rw [h0, hL] at hparL
          by_cases h : L % 2 = 0
          · rw [if_pos h] at hparL; cases hparL
          · omega
        obtain ⟨c, hc, hcyc⟩ := bip_dirac_opp G hbip h2c hm hLodd hLge f hfinj hfadj Aset Bset
          (Finset.card_pos.mp (by rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega))
          (Finset.card_pos.mp (by rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega))
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          (fun i hi => (Finset.mem_filter.mp hi).2) (fun j hj => (Finset.mem_filter.mp hj).2)
          (by rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
        exact hno c hc hcyc
      · -- Both Right (`f 0 = inr y0 ∉ Y'`, `f L = inr yL ∈ Y'`): ONLY escaping case!
        rename_i y0 yL
        have hLeven : L % 2 = 0 := by rw [h0, hL] at hparL; by_contra h; rw [if_neg h] at hparL; cases hparL
        have hsb := bip_same_no_cycle_bound G hbip h2c hm hLeven (by omega) f hfinj hfadj Aset Bset
          (Finset.card_pos.mp (by rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega))
          (Finset.card_pos.mp (by rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega))
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          (fun i hi => (Finset.mem_filter.mp hi).2) (fun j hj => (Finset.mem_filter.mp hj).2) hno
        have hsum_eq : Aset.card + Bset.card = m + 1 := by rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
        have hAeq_c : Aset.card = (m + 1) / 2 := by rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
        have hBeq_c : Bset.card = (m + 1) / 2 := by rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
        obtain ⟨hLle, hAprop, hBprop, hno_cr, hex⟩ := hsb.2 hsum_eq
        -- Helper: EVERY `j ∈ Bset` satisfies `f j = Sum.inl x` with `x ∈ A'` (because all `A'.card = Bset.card`
        -- elements of `A'` map injectively into `Bset`!)!
        have hB_in_A' : ∀ j ∈ Bset, ∃ (hjL : j < L) (x : Fin a), f ⟨j, by omega⟩ = Sum.inl x ∧ x ∈ A' := by
          have hyL : yL ∈ Y' := by rw [hL] at hfLH; exact hfLH
          let S_A' : Finset ℕ := A'.image (fun x =>
            if h : x ∈ A' then (hNL_on (Sum.inl x) h (by rw [hL]; exact (hcomp x h yL hyL).symm)).choose.val else 0)
          have hsub : S_A' ⊆ Bset := by
            intro j hj; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
            simp only [dif_pos hx]
            have hadj : G.Adj (f ⟨L, by omega⟩) (Sum.inl x) := by rw [hL]; exact (hcomp x hx yL hyL).symm
            set idx := (hNL_on (Sum.inl x) hx hadj).choose
            have hidx_eq : f idx = Sum.inl x := (hNL_on (Sum.inl x) hx hadj).choose_spec
            have hlt : idx.val < L := by have h1 := idx.isLt; by_contra hge; have : idx = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega); rw [this, hL] at hidx_eq; cases hidx_eq
            refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, hlt⟩, hlt, ?_⟩
            have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl; rw [this, hidx_eq]; exact hadj
          have hcard : S_A'.card = A'.card := Finset.card_image_of_injOn (fun x1 hx1 x2 hx2 heq => by
            rw [Finset.mem_coe] at hx1 hx2; simp only [dif_pos hx1, dif_pos hx2] at heq
            have h1 : G.Adj (f ⟨L, by omega⟩) (Sum.inl x1) := by rw [hL]; exact (hcomp x1 hx1 yL hyL).symm
            have h2 : G.Adj (f ⟨L, by omega⟩) (Sum.inl x2) := by rw [hL]; exact (hcomp x2 hx2 yL hyL).symm
            have hfeq : f (hNL_on (Sum.inl x1) hx1 h1).choose = f (hNL_on (Sum.inl x2) hx2 h2).choose := by congr 1; exact Fin.ext heq
            rw [(hNL_on (Sum.inl x1) hx1 h1).choose_spec, (hNL_on (Sum.inl x2) hx2 h2).choose_spec] at hfeq; injection hfeq)
          have hEqB : S_A' = Bset := Finset.eq_of_subset_of_card_le hsub (by omega)
          intro j hj; rw [← hEqB] at hj; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
          simp only [dif_pos hx]
          have hadj : G.Adj (f ⟨L, by omega⟩) (Sum.inl x) := by rw [hL]; exact (hcomp x hx yL hyL).symm
          set idx := (hNL_on (Sum.inl x) hx hadj).choose
          have hidx_eq : f idx = Sum.inl x := (hNL_on (Sum.inl x) hx hadj).choose_spec
          have hlt : idx.val < L := by have h1 := idx.isLt; by_contra hge; have : idx = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega); rw [this, hL] at hidx_eq; cases hidx_eq
          exact ⟨hlt, x, by have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl; rw [this]; exact hidx_eq, hx⟩
        rcases hm57 with ⟨rfl, ha5⟩ | ⟨rfl, ha7⟩
        · obtain ⟨rfl, hA5, hB5⟩ := m5_escaping_pair hLeven (by omega) (by omega) Aset Bset hAeq_c hBeq_c
            hAprop hBprop (Finset.filter_subset _ _) (Finset.filter_subset _ _) hno_cr hex
          obtain ⟨_, x9, hx9eq, hx9A'⟩ := hB_in_A' 9 (by rw [hB5]; decide)
          exact bip_K_small_kill_m5 ha5 G hbip hno A' Y' (hr_ge.1 rfl) hcomp f hfinj hfadj h0
            (by rw [h0] at hf0nH; exact hf0nH)
            (Finset.mem_filter.mp (by rw [hA5]; decide : 3 ∈ Aset)).2.2
            (Finset.mem_filter.mp (by rw [hA5]; decide : 7 ∈ Aset)).2.2
            (Finset.mem_filter.mp (by rw [hB5]; decide : 3 ∈ Bset)).2.2
            hx9eq hx9A'
        · have h3_13 : 3 ∈ Aset ∧ 13 ∈ Bset := by
            rcases m7_escaping_pairs hLeven (by omega) (by omega) Aset Bset hAeq_c hBeq_c
              hAprop hBprop (Finset.filter_subset _ _) (Finset.filter_subset _ _) hno_cr hex with
              ⟨_, hA, hB⟩ | ⟨_, (⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩)⟩
            all_goals rw [hA, hB]; decide
          obtain ⟨_, x13, hx13eq, hx13A'⟩ := hB_in_A' 13 h3_13.2
          exact bip_K_small_kill_m7 ha7 (by omega) G hbip hno A' Y' (hr_ge.2 rfl) hcomp f hfinj hfadj h0
            (by rw [h0] at hf0nH; exact hf0nH)
            (Finset.mem_filter.mp h3_13.1).2.2 hx13eq hx13A'
  -- `Ab = A'` and `Yb = Y'`!
  rw [hEq.1, hEq.2] at hed
  have hle := bipEdgesSub_le_mul G A' Y'
  have hYle : Y'.card ≤ a := by calc Y'.card ≤ (Finset.univ : Finset (Fin a)).card := Finset.card_le_univ _
                                _ = a := by simp
  rcases hm57 with ⟨rfl, ha5⟩ | ⟨rfl, ha7⟩
  · have hβ : β = 2 := by omega
    have hA3 : A'.card = 3 := by omega
    rw [hA3] at hle hed; rw [hβ] at hed; omega
  · have hβ : β = 3 := by omega
    have hA4 : A'.card = 4 := by omega
    rw [hA4] at hle hed; rw [hβ] at hed; omega



/-! ### Section O: Non-Complete Core for the 5 Balanced Pairs (`m ∈ {5, 7}`) -/

/-- Helper: given a path `f : Fin (L + 1) -> V`, reversing `f` preserves all path properties
and maps index `i` to `L - i`. -/
private lemma revPath_apply_val {V : Type*} {L : ℕ} (f : Fin (L + 1) → V) (k : ℕ) (hk : k ≤ L := by omega) :
    revPath f ⟨k, by omega⟩ = f ⟨L - k, by omega⟩ := by
  dsimp only [revPath]; congr 1; exact Fin.ext (by simp [Fin.val_rev])

/-- Helper: for any symmetric pair `(L, extra)` where `f` and `revPath f` share the SAME
chord list (i.e. `m = 5, L = 10`; `m = 7, L = 16`; `m = 7, L = 14` for `P1, P4, P5`),
if `f 1` can only hit `ok1` on `f`, then `f (L - 1)` can only hit `ok1.image (L - ·)` on `f`! -/
private lemma bip_m5_noncomp_kill {a : ℕ} (ha : a ≤ 8) (G : SimpleGraph (Fin a ⊕ Fin a)) (hbip : IsBip G)
    (hno : ∀ c : ℕ, 10 ≤ c → ¬ (cycleGraph c ⊑ G))
    (f : Fin 11 → Fin a ⊕ Fin a) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin 10, G.Adj (f t.castSucc) (f t.succ))
    {y0 : Fin a} (hf0 : f ⟨0, by omega⟩ = Sum.inr y0)
    (h03 : G.Adj (f ⟨0, by omega⟩) (f ⟨3, by omega⟩))
    (h07 : G.Adj (f ⟨0, by omega⟩) (f ⟨7, by omega⟩))
    (h103 : G.Adj (f ⟨10, by omega⟩) (f ⟨3, by omega⟩))
    (h107 : G.Adj (f ⟨10, by omega⟩) (f ⟨7, by omega⟩))
    (SY : Finset (Fin a))
    {x1 x9 : Fin a} (hf1 : f ⟨1, by omega⟩ = Sum.inl x1) (hf9 : f ⟨9, by omega⟩ = Sum.inl x9)
    (hd1 : 4 ≤ degA G SY x1) (hd9 : 4 ≤ degA G SY x9) : False := by
  have h1_ok : ∀ (g : Fin 11 → Fin a ⊕ Fin a), Function.Injective g →
      (∀ t : Fin 10, G.Adj (g t.castSucc) (g t.succ)) →
      G.Adj (g ⟨0, by omega⟩) (g ⟨3, by omega⟩) → G.Adj (g ⟨0, by omega⟩) (g ⟨7, by omega⟩) →
      G.Adj (g ⟨10, by omega⟩) (g ⟨3, by omega⟩) → G.Adj (g ⟨10, by omega⟩) (g ⟨7, by omega⟩) →
      ∀ (i : Fin 11), i.val % 2 = 0 → G.Adj (g ⟨1, by omega⟩) (g i) → i.val ∈ ({0, 2} : Finset ℕ) := by
    intro g hgi hga g03 g07 g103 g107 i hiev hadj
    have hilt := i.isLt
    have hcases : i.val = 0 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 8 ∨ i.val = 10 := by omega
    rcases hcases with h | h | h | h | h | h
    · simp [h]
    · simp [h]
    · exfalso; have h14 : G.Adj (g ⟨1, by omega⟩) (g ⟨4, by omega⟩) := by have hi_eq : (⟨4, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hi_eq]; exact hadj
      exact hno 10 le_rfl (cycle_of_path_list g hgi hga [(0, 3), (10, 3), (1, 4)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl | rfl
          · exact ⟨by omega, by omega, g03⟩
          · exact ⟨by omega, by omega, g103⟩
          · exact ⟨by omega, by omega, h14⟩)
        [0, 1, 4, 5, 6, 7, 8, 9, 10, 3] (by decide))
    · exfalso; have h16 : G.Adj (g ⟨1, by omega⟩) (g ⟨6, by omega⟩) := by have hi_eq : (⟨6, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hi_eq]; exact hadj
      exact hno 10 le_rfl (cycle_of_path_list g hgi hga [(0, 7), (10, 3), (1, 6)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl | rfl
          · exact ⟨by omega, by omega, g07⟩
          · exact ⟨by omega, by omega, g103⟩
          · exact ⟨by omega, by omega, h16⟩)
        [0, 1, 6, 5, 4, 3, 10, 9, 8, 7] (by decide))
    · exfalso; have h18 : G.Adj (g ⟨1, by omega⟩) (g ⟨8, by omega⟩) := by have hi_eq : (⟨8, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hi_eq]; exact hadj
      exact hno 10 le_rfl (cycle_of_path_list g hgi hga [(0, 7), (10, 3), (1, 8)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl | rfl
          · exact ⟨by omega, by omega, g07⟩
          · exact ⟨by omega, by omega, g103⟩
          · exact ⟨by omega, by omega, h18⟩)
        [0, 1, 8, 9, 10, 3, 4, 5, 6, 7] (by decide))
    · exfalso; have h110 : G.Adj (g ⟨1, by omega⟩) (g ⟨10, by omega⟩) := by have hi_eq : (⟨10, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hi_eq]; exact hadj
      exact hno 10 le_rfl (cycle_of_path_list g hgi hga [(0, 3), (1, 10)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl
          · exact ⟨by omega, by omega, g03⟩
          · exact ⟨by omega, by omega, h110⟩)
        [0, 1, 10, 9, 8, 7, 6, 5, 4, 3] (by decide))
  have hodd := (bip_path_even_inr hbip f hfadj hf0).2
  have hok1 : ∀ i : Fin 11, ∀ y : Fin a, f i = Sum.inr y → G.Adj (Sum.inl x1) (Sum.inr y) → i.val ∈ ({0, 2} : Finset ℕ) := by
    intro i y hfi hadj
    have hiev : i.val % 2 = 0 := by
      by_contra h; obtain ⟨x, hx⟩ := hodd i.val (by omega) (by omega)
      have : (⟨i.val, by omega⟩ : Fin 11) = i := Fin.ext rfl; rw [this, hfi] at hx; cases hx
    exact h1_ok f hfinj hfadj h03 h07 h103 h107 i hiev (by rw [hf1, hfi]; exact hadj)
  have hok2 : ∀ i : Fin 11, ∀ y : Fin a, f i = Sum.inr y → G.Adj (Sum.inl x9) (Sum.inr y) → i.val ∈ ({8, 10} : Finset ℕ) := by
    intro i y hfi hadj
    have hiev : i.val % 2 = 0 := by
      by_contra h; obtain ⟨x, hx⟩ := hodd i.val (by omega) (by omega)
      have : (⟨i.val, by omega⟩ : Fin 11) = i := Fin.ext rfl; rw [this, hfi] at hx; cases hx
    have hrev := h1_ok (revPath f) (revPath_injective hfinj) (revPath_adj hfadj)
      (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact h107)
      (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact h103)
      (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact h07)
      (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact h03)
      ⟨10 - i.val, by omega⟩ (by dsimp; omega)
      (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; have : (⟨10 - (10 - i.val), by omega⟩ : Fin 11) = i := Fin.ext (by dsimp; omega); rw [this, hf9, hfi]; exact hadj)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrev ⊢; omega
  have hcnt := outside_Y_counting (m := 5) hbip (by omega) (by omega) (by omega) f hfinj hfadj hno hf0 hf1 hf9 SY {0, 2} {8, 10} hok1 hok2
  have hc1 : ({0, 2} : Finset ℕ).card = 2 := by decide
  have hc2 : ({8, 10} : Finset ℕ).card = 2 := by decide
  omega

private lemma bip_m7_q8_noncomp_kill {a : ℕ} (ha : a ≤ 12) (G : SimpleGraph (Fin a ⊕ Fin a)) (hbip : IsBip G)
    (hno : ∀ c : ℕ, 14 ≤ c → ¬ (cycleGraph c ⊑ G))
    (f : Fin 17 → Fin a ⊕ Fin a) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin 16, G.Adj (f t.castSucc) (f t.succ))
    {y0 : Fin a} (hf0 : f ⟨0, by omega⟩ = Sum.inr y0)
    (h03 : G.Adj (f ⟨0, by omega⟩) (f ⟨3, by omega⟩))
    (_h05 : G.Adj (f ⟨0, by omega⟩) (f ⟨5, by omega⟩))
    (h011 : G.Adj (f ⟨0, by omega⟩) (f ⟨11, by omega⟩))
    (h165 : G.Adj (f ⟨16, by omega⟩) (f ⟨5, by omega⟩))
    (_h1611 : G.Adj (f ⟨16, by omega⟩) (f ⟨11, by omega⟩))
    (h1613 : G.Adj (f ⟨16, by omega⟩) (f ⟨13, by omega⟩))
    (SY : Finset (Fin a))
    {x1 x15 : Fin a} (hf1 : f ⟨1, by omega⟩ = Sum.inl x1) (hf15 : f ⟨15, by omega⟩ = Sum.inl x15)
    (hd1 : 5 ≤ degA G SY x1) (hd15 : 5 ≤ degA G SY x15) : False := by
  have h1_ok : ∀ (g : Fin 17 → Fin a ⊕ Fin a), Function.Injective g →
      (∀ t : Fin 16, G.Adj (g t.castSucc) (g t.succ)) →
      G.Adj (g ⟨0, by omega⟩) (g ⟨3, by omega⟩) → G.Adj (g ⟨0, by omega⟩) (g ⟨11, by omega⟩) →
      G.Adj (g ⟨16, by omega⟩) (g ⟨5, by omega⟩) →
      ∀ (i : Fin 17), i.val % 2 = 0 → G.Adj (g ⟨1, by omega⟩) (g i) → i.val ∈ ({0, 2, 4} : Finset ℕ) := by
    intro g hgi hga g03 g011 g165 i hiev hadj
    have hilt := i.isLt
    have hcases : i.val = 0 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 8 ∨ i.val = 10 ∨ i.val = 12 ∨ i.val = 14 ∨ i.val = 16 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
    · exfalso; have h16 : G.Adj (g ⟨1, by omega⟩) (g ⟨6, by omega⟩) := by have hi_eq : (⟨6, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hi_eq]; exact hadj
      exact hno 16 (by omega) (cycle_of_path_list g hgi hga [(0, 3), (16, 5), (1, 6)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl | rfl
          · exact ⟨by omega, by omega, g03⟩
          · exact ⟨by omega, by omega, g165⟩
          · exact ⟨by omega, by omega, h16⟩)
        [0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 5, 4, 3] (by decide))
    · exfalso; have h18 : G.Adj (g ⟨1, by omega⟩) (g ⟨8, by omega⟩) := by have hi_eq : (⟨8, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hi_eq]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list g hgi hga [(0, 3), (16, 5), (1, 8)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl | rfl
          · exact ⟨by omega, by omega, g03⟩
          · exact ⟨by omega, by omega, g165⟩
          · exact ⟨by omega, by omega, h18⟩)
        [0, 1, 8, 9, 10, 11, 12, 13, 14, 15, 16, 5, 4, 3] (by decide))
    · exfalso; have h110 : G.Adj (g ⟨1, by omega⟩) (g ⟨10, by omega⟩) := by have hi_eq : (⟨10, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hi_eq]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list g hgi hga [(0, 11), (16, 5), (1, 10)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl | rfl
          · exact ⟨by omega, by omega, g011⟩
          · exact ⟨by omega, by omega, g165⟩
          · exact ⟨by omega, by omega, h110⟩)
        [0, 1, 10, 9, 8, 7, 6, 5, 16, 15, 14, 13, 12, 11] (by decide))
    · exfalso; have h112 : G.Adj (g ⟨1, by omega⟩) (g ⟨12, by omega⟩) := by have hi_eq : (⟨12, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hi_eq]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list g hgi hga [(0, 11), (16, 5), (1, 12)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl | rfl
          · exact ⟨by omega, by omega, g011⟩
          · exact ⟨by omega, by omega, g165⟩
          · exact ⟨by omega, by omega, h112⟩)
        [0, 1, 12, 13, 14, 15, 16, 5, 6, 7, 8, 9, 10, 11] (by decide))
    · exfalso; have h114 : G.Adj (g ⟨1, by omega⟩) (g ⟨14, by omega⟩) := by have hi_eq : (⟨14, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hi_eq]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list g hgi hga [(0, 3), (1, 14)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl
          · exact ⟨by omega, by omega, g03⟩
          · exact ⟨by omega, by omega, h114⟩)
        [0, 1, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3] (by decide))
    · exfalso; have h116 : G.Adj (g ⟨1, by omega⟩) (g ⟨16, by omega⟩) := by have hi_eq : (⟨16, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hi_eq]; exact hadj
      exact hno 16 (by omega) (cycle_of_path_list g hgi hga [(0, 3), (1, 16)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl
          · exact ⟨by omega, by omega, g03⟩
          · exact ⟨by omega, by omega, h116⟩)
        [0, 1, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3] (by decide))
  have hodd := (bip_path_even_inr hbip f hfadj hf0).2
  have hok1 : ∀ i : Fin 17, ∀ y : Fin a, f i = Sum.inr y → G.Adj (Sum.inl x1) (Sum.inr y) → i.val ∈ ({0, 2, 4} : Finset ℕ) := by
    intro i y hfi hadj
    have hiev : i.val % 2 = 0 := by
      by_contra h; obtain ⟨x, hx⟩ := hodd i.val (by omega) (by omega)
      have : (⟨i.val, by omega⟩ : Fin 17) = i := Fin.ext rfl; rw [this, hfi] at hx; cases hx
    exact h1_ok f hfinj hfadj h03 h011 h165 i hiev (by rw [hf1, hfi]; exact hadj)
  have hok2 : ∀ i : Fin 17, ∀ y : Fin a, f i = Sum.inr y → G.Adj (Sum.inl x15) (Sum.inr y) → i.val ∈ ({12, 14, 16} : Finset ℕ) := by
    intro i y hfi hadj
    have hiev : i.val % 2 = 0 := by
      by_contra h; obtain ⟨x, hx⟩ := hodd i.val (by omega) (by omega)
      have : (⟨i.val, by omega⟩ : Fin 17) = i := Fin.ext rfl; rw [this, hfi] at hx; cases hx
    have hrev := h1_ok (revPath f) (revPath_injective hfinj) (revPath_adj hfadj)
      (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact h1613)
      (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact h165)
      (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact h011)
      ⟨16 - i.val, by omega⟩ (by dsimp; omega)
      (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; have : (⟨16 - (16 - i.val), by omega⟩ : Fin 17) = i := Fin.ext (by dsimp; omega); rw [this, hf15, hfi]; exact hadj)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrev ⊢; omega
  have hcnt := outside_Y_counting (m := 7) hbip (by omega) (by omega) (by omega) f hfinj hfadj hno hf0 hf1 hf15 SY {0, 2, 4} {12, 14, 16} hok1 hok2
  have hc1 : ({0, 2, 4} : Finset ℕ).card = 3 := by decide
  have hc2 : ({12, 14, 16} : Finset ℕ).card = 3 := by decide
  omega

/-- Kill pairs `P2, P3, P4, P5` at `m = 7, L = 14, a <= 12`. -/
private lemma bip_m7_P2_kill {a : ℕ} (ha : a ≤ 12) (G : SimpleGraph (Fin a ⊕ Fin a)) (hbip : IsBip G)
    (hno : ∀ c : ℕ, 14 ≤ c → ¬ (cycleGraph c ⊑ G))
    (f : Fin 15 → Fin a ⊕ Fin a) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin 14, G.Adj (f t.castSucc) (f t.succ))
    {y0 : Fin a} (hf0 : f ⟨0, by omega⟩ = Sum.inr y0)
    (h03 : G.Adj (f ⟨0, by omega⟩) (f ⟨3, by omega⟩))
    (h05 : G.Adj (f ⟨0, by omega⟩) (f ⟨5, by omega⟩))
    (h011 : G.Adj (f ⟨0, by omega⟩) (f ⟨11, by omega⟩))
    (h145 : G.Adj (f ⟨14, by omega⟩) (f ⟨5, by omega⟩))
    (h147 : G.Adj (f ⟨14, by omega⟩) (f ⟨7, by omega⟩))
    (h1411 : G.Adj (f ⟨14, by omega⟩) (f ⟨11, by omega⟩))
    (SY : Finset (Fin a))
    {x1 x13 : Fin a} (hf1 : f ⟨1, by omega⟩ = Sum.inl x1) (hf13 : f ⟨13, by omega⟩ = Sum.inl x13)
    (hd1 : 5 ≤ degA G SY x1) (hd13 : 5 ≤ degA G SY x13) : False := by
  have hodd := (bip_path_even_inr hbip f hfadj hf0).2
  have hok1 : ∀ i : Fin 15, ∀ y : Fin a, f i = Sum.inr y → G.Adj (Sum.inl x1) (Sum.inr y) → i.val ∈ ({0, 2, 4} : Finset ℕ) := by
    intro i y hfi hadj; have hilt := i.isLt
    have hiev : i.val % 2 = 0 := by
      by_contra h; obtain ⟨x, hx⟩ := hodd i.val (by omega) (by omega)
      have : (⟨i.val, by omega⟩ : Fin 15) = i := Fin.ext rfl; rw [this, hfi] at hx; cases hx
    have hcases : i.val = 0 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 8 ∨ i.val = 10 ∨ i.val = 12 ∨ i.val = 14 := by omega
    rcases hcases with h | h | h | h | h | h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
    · exfalso; have h1e : G.Adj (f ⟨1, by omega⟩) (f ⟨6, by omega⟩) := by have hi_eq : (⟨6, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hf1, hi_eq, hfi]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list f hfinj hfadj [(0, 3), (14, 5), (1, 6)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl | rfl
          · exact ⟨by omega, by omega, h03⟩
          · exact ⟨by omega, by omega, h145⟩
          · exact ⟨by omega, by omega, h1e⟩)
        [0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 5, 4, 3] (by decide))
    · exfalso; have h1e : G.Adj (f ⟨1, by omega⟩) (f ⟨8, by omega⟩) := by have hi_eq : (⟨8, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hf1, hi_eq, hfi]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list f hfinj hfadj [(0, 3), (14, 7), (1, 8)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl | rfl
          · exact ⟨by omega, by omega, h03⟩
          · exact ⟨by omega, by omega, h147⟩
          · exact ⟨by omega, by omega, h1e⟩)
        [0, 1, 8, 9, 10, 11, 12, 13, 14, 7, 6, 5, 4, 3] (by decide))
    · exfalso; have h1e : G.Adj (f ⟨1, by omega⟩) (f ⟨10, by omega⟩) := by have hi_eq : (⟨10, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hf1, hi_eq, hfi]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list f hfinj hfadj [(0, 3), (0, 11), (14, 5), (1, 10)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl | rfl | rfl
          · exact ⟨by omega, by omega, h03⟩
          · exact ⟨by omega, by omega, h011⟩
          · exact ⟨by omega, by omega, h145⟩
          · exact ⟨by omega, by omega, h1e⟩)
        [0, 3, 2, 1, 10, 9, 8, 7, 6, 5, 14, 13, 12, 11] (by decide))
    · exfalso; have h1e : G.Adj (f ⟨1, by omega⟩) (f ⟨12, by omega⟩) := by have hi_eq : (⟨12, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hf1, hi_eq, hfi]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list f hfinj hfadj [(0, 3), (14, 11), (1, 12)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl | rfl
          · exact ⟨by omega, by omega, h03⟩
          · exact ⟨by omega, by omega, h1411⟩
          · exact ⟨by omega, by omega, h1e⟩)
        [0, 1, 12, 13, 14, 11, 10, 9, 8, 7, 6, 5, 4, 3] (by decide))
    · exfalso; have h1e : G.Adj (f ⟨1, by omega⟩) (f ⟨14, by omega⟩) := by have hi_eq : (⟨14, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hf1, hi_eq, hfi]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list f hfinj hfadj [(0, 3), (1, 14)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl
          · exact ⟨by omega, by omega, h03⟩
          · exact ⟨by omega, by omega, h1e⟩)
        [0, 1, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3] (by decide))
  have hok2 : ∀ i : Fin 15, ∀ y : Fin a, f i = Sum.inr y → G.Adj (Sum.inl x13) (Sum.inr y) → i.val ∈ ({12, 14} : Finset ℕ) := by
    intro i y hfi hadj; have hilt := i.isLt
    have hiev : i.val % 2 = 0 := by
      by_contra h; obtain ⟨x, hx⟩ := hodd i.val (by omega) (by omega)
      have : (⟨i.val, by omega⟩ : Fin 15) = i := Fin.ext rfl; rw [this, hfi] at hx; cases hx
    have hcases : i.val = 0 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 8 ∨ i.val = 10 ∨ i.val = 12 ∨ i.val = 14 := by omega
    rcases hcases with h | h | h | h | h | h | h | h
    · exfalso; have h1e : G.Adj (f ⟨13, by omega⟩) (f ⟨0, by omega⟩) := by have hi_eq : (⟨0, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hf13, hi_eq, hfi]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list f hfinj hfadj [(13, 0)]
        (fun p hp => by simp at hp; subst hp; exact ⟨by omega, by omega, h1e⟩)
        [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (by decide))
    · exfalso; have h1e : G.Adj (f ⟨13, by omega⟩) (f ⟨2, by omega⟩) := by have hi_eq : (⟨2, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hf13, hi_eq, hfi]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list f hfinj hfadj [(0, 3), (13, 2)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl
          · exact ⟨by omega, by omega, h03⟩
          · exact ⟨by omega, by omega, h1e⟩)
        [0, 1, 2, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3] (by decide))
    · exfalso; have h1e : G.Adj (f ⟨13, by omega⟩) (f ⟨4, by omega⟩) := by have hi_eq : (⟨4, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hf13, hi_eq, hfi]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list f hfinj hfadj [(0, 5), (13, 4)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl
          · exact ⟨by omega, by omega, h05⟩
          · exact ⟨by omega, by omega, h1e⟩)
        [0, 1, 2, 3, 4, 13, 12, 11, 10, 9, 8, 7, 6, 5] (by decide))
    · exfalso; have h1e : G.Adj (f ⟨13, by omega⟩) (f ⟨6, by omega⟩) := by have hi_eq : (⟨6, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hf13, hi_eq, hfi]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list f hfinj hfadj [(0, 11), (14, 7), (13, 6)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl | rfl
          · exact ⟨by omega, by omega, h011⟩
          · exact ⟨by omega, by omega, h147⟩
          · exact ⟨by omega, by omega, h1e⟩)
        [0, 1, 2, 3, 4, 5, 6, 13, 14, 7, 8, 9, 10, 11] (by decide))
    · exfalso; have h1e : G.Adj (f ⟨13, by omega⟩) (f ⟨8, by omega⟩) := by have hi_eq : (⟨8, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hf13, hi_eq, hfi]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list f hfinj hfadj [(0, 11), (14, 7), (13, 8)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl | rfl
          · exact ⟨by omega, by omega, h011⟩
          · exact ⟨by omega, by omega, h147⟩
          · exact ⟨by omega, by omega, h1e⟩)
        [0, 1, 2, 3, 4, 5, 6, 7, 14, 13, 8, 9, 10, 11] (by decide))
    · exfalso; have h1e : G.Adj (f ⟨13, by omega⟩) (f ⟨10, by omega⟩) := by have hi_eq : (⟨10, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hf13, hi_eq, hfi]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list f hfinj hfadj [(0, 11), (13, 10)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl
          · exact ⟨by omega, by omega, h011⟩
          · exact ⟨by omega, by omega, h1e⟩)
        [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 12, 11] (by decide))
    · simp [h]
    · simp [h]
  have hcnt := outside_Y_counting (m := 7) hbip (by omega) (by omega) (by omega) f hfinj hfadj hno hf0 hf1 hf13 SY {0, 2, 4} {12, 14} hok1 hok2
  have hc1 : ({0, 2, 4} : Finset ℕ).card = 3 := by decide
  have hc2 : ({12, 14} : Finset ℕ).card = 2 := by decide
  omega

private lemma bip_m7_P4_kill {a : ℕ} (ha : a ≤ 12) (G : SimpleGraph (Fin a ⊕ Fin a)) (hbip : IsBip G)
    (hno : ∀ c : ℕ, 14 ≤ c → ¬ (cycleGraph c ⊑ G))
    (f : Fin 15 → Fin a ⊕ Fin a) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin 14, G.Adj (f t.castSucc) (f t.succ))
    {y0 : Fin a} (hf0 : f ⟨0, by omega⟩ = Sum.inr y0)
    (h03 : G.Adj (f ⟨0, by omega⟩) (f ⟨3, by omega⟩))
    (h07 : G.Adj (f ⟨0, by omega⟩) (f ⟨7, by omega⟩))
    (h011 : G.Adj (f ⟨0, by omega⟩) (f ⟨11, by omega⟩))
    (h143 : G.Adj (f ⟨14, by omega⟩) (f ⟨3, by omega⟩))
    (h147 : G.Adj (f ⟨14, by omega⟩) (f ⟨7, by omega⟩))
    (h1411 : G.Adj (f ⟨14, by omega⟩) (f ⟨11, by omega⟩))
    (SY : Finset (Fin a))
    {x1 x13 : Fin a} (hf1 : f ⟨1, by omega⟩ = Sum.inl x1) (hf13 : f ⟨13, by omega⟩ = Sum.inl x13)
    (hd1 : 5 ≤ degA G SY x1) (hd13 : 5 ≤ degA G SY x13) : False := by
  have h1_ok : ∀ (g : Fin 15 → Fin a ⊕ Fin a), Function.Injective g →
      (∀ t : Fin 14, G.Adj (g t.castSucc) (g t.succ)) →
      G.Adj (g ⟨0, by omega⟩) (g ⟨3, by omega⟩) → G.Adj (g ⟨0, by omega⟩) (g ⟨7, by omega⟩) →
      G.Adj (g ⟨0, by omega⟩) (g ⟨11, by omega⟩) → G.Adj (g ⟨14, by omega⟩) (g ⟨3, by omega⟩) →
      ∀ (i : Fin 15), i.val % 2 = 0 → G.Adj (g ⟨1, by omega⟩) (g i) → i.val ∈ ({0, 2} : Finset ℕ) := by
    intro g hgi hga g03 g07 g011 g143 i hiev hadj; have hilt := i.isLt
    have hcases : i.val = 0 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 8 ∨ i.val = 10 ∨ i.val = 12 ∨ i.val = 14 := by omega
    rcases hcases with h | h | h | h | h | h | h | h
    · simp [h]
    · simp [h]
    · exfalso; have h1e : G.Adj (g ⟨1, by omega⟩) (g ⟨4, by omega⟩) := by have hi_eq : (⟨4, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hi_eq]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list g hgi hga [(0, 3), (14, 3), (1, 4)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl | rfl
          · exact ⟨by omega, by omega, g03⟩
          · exact ⟨by omega, by omega, g143⟩
          · exact ⟨by omega, by omega, h1e⟩)
        [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 3] (by decide))
    · exfalso; have h1e : G.Adj (g ⟨1, by omega⟩) (g ⟨6, by omega⟩) := by have hi_eq : (⟨6, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hi_eq]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list g hgi hga [(0, 7), (14, 3), (1, 6)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl | rfl
          · exact ⟨by omega, by omega, g07⟩
          · exact ⟨by omega, by omega, g143⟩
          · exact ⟨by omega, by omega, h1e⟩)
        [0, 1, 6, 5, 4, 3, 14, 13, 12, 11, 10, 9, 8, 7] (by decide))
    · exfalso; have h1e : G.Adj (g ⟨1, by omega⟩) (g ⟨8, by omega⟩) := by have hi_eq : (⟨8, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hi_eq]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list g hgi hga [(0, 7), (14, 3), (1, 8)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl | rfl
          · exact ⟨by omega, by omega, g07⟩
          · exact ⟨by omega, by omega, g143⟩
          · exact ⟨by omega, by omega, h1e⟩)
        [0, 1, 8, 9, 10, 11, 12, 13, 14, 3, 4, 5, 6, 7] (by decide))
    · exfalso; have h1e : G.Adj (g ⟨1, by omega⟩) (g ⟨10, by omega⟩) := by have hi_eq : (⟨10, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hi_eq]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list g hgi hga [(0, 11), (14, 3), (1, 10)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl | rfl
          · exact ⟨by omega, by omega, g011⟩
          · exact ⟨by omega, by omega, g143⟩
          · exact ⟨by omega, by omega, h1e⟩)
        [0, 1, 10, 9, 8, 7, 6, 5, 4, 3, 14, 13, 12, 11] (by decide))
    · exfalso; have h1e : G.Adj (g ⟨1, by omega⟩) (g ⟨12, by omega⟩) := by have hi_eq : (⟨12, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hi_eq]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list g hgi hga [(0, 11), (14, 3), (1, 12)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl | rfl
          · exact ⟨by omega, by omega, g011⟩
          · exact ⟨by omega, by omega, g143⟩
          · exact ⟨by omega, by omega, h1e⟩)
        [0, 1, 12, 13, 14, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide))
    · exfalso; have h1e : G.Adj (g ⟨1, by omega⟩) (g ⟨14, by omega⟩) := by have hi_eq : (⟨14, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hi_eq]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list g hgi hga [(0, 3), (1, 14)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl
          · exact ⟨by omega, by omega, g03⟩
          · exact ⟨by omega, by omega, h1e⟩)
        [0, 1, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3] (by decide))
  have hodd := (bip_path_even_inr hbip f hfadj hf0).2
  have hok1 : ∀ i : Fin 15, ∀ y : Fin a, f i = Sum.inr y → G.Adj (Sum.inl x1) (Sum.inr y) → i.val ∈ ({0, 2} : Finset ℕ) := by
    intro i y hfi hadj
    have hiev : i.val % 2 = 0 := by
      by_contra h; obtain ⟨x, hx⟩ := hodd i.val (by omega) (by omega)
      have : (⟨i.val, by omega⟩ : Fin 15) = i := Fin.ext rfl; rw [this, hfi] at hx; cases hx
    exact h1_ok f hfinj hfadj h03 h07 h011 h143 i hiev (by rw [hf1, hfi]; exact hadj)
  have hok2 : ∀ i : Fin 15, ∀ y : Fin a, f i = Sum.inr y → G.Adj (Sum.inl x13) (Sum.inr y) → i.val ∈ ({12, 14} : Finset ℕ) := by
    intro i y hfi hadj
    have hiev : i.val % 2 = 0 := by
      by_contra h; obtain ⟨x, hx⟩ := hodd i.val (by omega) (by omega)
      have : (⟨i.val, by omega⟩ : Fin 15) = i := Fin.ext rfl; rw [this, hfi] at hx; cases hx
    have hrev := h1_ok (revPath f) (revPath_injective hfinj) (revPath_adj hfadj)
      (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact h1411)
      (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact h147)
      (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact h143)
      (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact h011)
      ⟨14 - i.val, by omega⟩ (by dsimp; omega)
      (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; have : (⟨14 - (14 - i.val), by omega⟩ : Fin 15) = i := Fin.ext (by dsimp; omega); rw [this, hf13, hfi]; exact hadj)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrev ⊢; omega
  have hcnt := outside_Y_counting (m := 7) hbip (by omega) (by omega) (by omega) f hfinj hfadj hno hf0 hf1 hf13 SY {0, 2} {12, 14} hok1 hok2
  have hc1 : ({0, 2} : Finset ℕ).card = 2 := by decide
  have hc2 : ({12, 14} : Finset ℕ).card = 2 := by decide
  omega

private lemma bip_m7_P5_kill {a : ℕ} (ha : a ≤ 12) (G : SimpleGraph (Fin a ⊕ Fin a)) (hbip : IsBip G)
    (hno : ∀ c : ℕ, 14 ≤ c → ¬ (cycleGraph c ⊑ G))
    (f : Fin 15 → Fin a ⊕ Fin a) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin 14, G.Adj (f t.castSucc) (f t.succ))
    {y0 : Fin a} (hf0 : f ⟨0, by omega⟩ = Sum.inr y0)
    (h03 : G.Adj (f ⟨0, by omega⟩) (f ⟨3, by omega⟩))
    (h09 : G.Adj (f ⟨0, by omega⟩) (f ⟨9, by omega⟩))
    (h011 : G.Adj (f ⟨0, by omega⟩) (f ⟨11, by omega⟩))
    (h143 : G.Adj (f ⟨14, by omega⟩) (f ⟨3, by omega⟩))
    (h145 : G.Adj (f ⟨14, by omega⟩) (f ⟨5, by omega⟩))
    (h1411 : G.Adj (f ⟨14, by omega⟩) (f ⟨11, by omega⟩))
    (SY : Finset (Fin a))
    {x1 x13 : Fin a} (hf1 : f ⟨1, by omega⟩ = Sum.inl x1) (hf13 : f ⟨13, by omega⟩ = Sum.inl x13)
    (hd1 : 5 ≤ degA G SY x1) (hd13 : 5 ≤ degA G SY x13) : False := by
  have h1_ok : ∀ (g : Fin 15 → Fin a ⊕ Fin a), Function.Injective g →
      (∀ t : Fin 14, G.Adj (g t.castSucc) (g t.succ)) →
      G.Adj (g ⟨0, by omega⟩) (g ⟨3, by omega⟩) → G.Adj (g ⟨0, by omega⟩) (g ⟨9, by omega⟩) →
      G.Adj (g ⟨0, by omega⟩) (g ⟨11, by omega⟩) → G.Adj (g ⟨14, by omega⟩) (g ⟨3, by omega⟩) →
      G.Adj (g ⟨14, by omega⟩) (g ⟨5, by omega⟩) →
      ∀ (i : Fin 15), i.val % 2 = 0 → G.Adj (g ⟨1, by omega⟩) (g i) → i.val ∈ ({0, 2} : Finset ℕ) := by
    intro g hgi hga g03 g09 g011 g143 g145 i hiev hadj; have hilt := i.isLt
    have hcases : i.val = 0 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 8 ∨ i.val = 10 ∨ i.val = 12 ∨ i.val = 14 := by omega
    rcases hcases with h | h | h | h | h | h | h | h
    · simp [h]
    · simp [h]
    · exfalso; have h1e : G.Adj (g ⟨1, by omega⟩) (g ⟨4, by omega⟩) := by have hi_eq : (⟨4, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hi_eq]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list g hgi hga [(0, 3), (14, 3), (1, 4)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl | rfl
          · exact ⟨by omega, by omega, g03⟩
          · exact ⟨by omega, by omega, g143⟩
          · exact ⟨by omega, by omega, h1e⟩)
        [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 3] (by decide))
    · exfalso; have h1e : G.Adj (g ⟨1, by omega⟩) (g ⟨6, by omega⟩) := by have hi_eq : (⟨6, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hi_eq]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list g hgi hga [(0, 3), (14, 5), (1, 6)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl | rfl
          · exact ⟨by omega, by omega, g03⟩
          · exact ⟨by omega, by omega, g145⟩
          · exact ⟨by omega, by omega, h1e⟩)
        [0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 5, 4, 3] (by decide))
    · exfalso; have h1e : G.Adj (g ⟨1, by omega⟩) (g ⟨8, by omega⟩) := by have hi_eq : (⟨8, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hi_eq]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list g hgi hga [(0, 9), (14, 3), (1, 8)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl | rfl
          · exact ⟨by omega, by omega, g09⟩
          · exact ⟨by omega, by omega, g143⟩
          · exact ⟨by omega, by omega, h1e⟩)
        [0, 1, 8, 7, 6, 5, 4, 3, 14, 13, 12, 11, 10, 9] (by decide))
    · exfalso; have h1e : G.Adj (g ⟨1, by omega⟩) (g ⟨10, by omega⟩) := by have hi_eq : (⟨10, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hi_eq]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list g hgi hga [(0, 11), (14, 3), (1, 10)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl | rfl
          · exact ⟨by omega, by omega, g011⟩
          · exact ⟨by omega, by omega, g143⟩
          · exact ⟨by omega, by omega, h1e⟩)
        [0, 1, 10, 9, 8, 7, 6, 5, 4, 3, 14, 13, 12, 11] (by decide))
    · exfalso; have h1e : G.Adj (g ⟨1, by omega⟩) (g ⟨12, by omega⟩) := by have hi_eq : (⟨12, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hi_eq]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list g hgi hga [(0, 11), (14, 3), (1, 12)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl | rfl
          · exact ⟨by omega, by omega, g011⟩
          · exact ⟨by omega, by omega, g143⟩
          · exact ⟨by omega, by omega, h1e⟩)
        [0, 1, 12, 13, 14, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide))
    · exfalso; have h1e : G.Adj (g ⟨1, by omega⟩) (g ⟨14, by omega⟩) := by have hi_eq : (⟨14, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hi_eq]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list g hgi hga [(0, 3), (1, 14)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl
          · exact ⟨by omega, by omega, g03⟩
          · exact ⟨by omega, by omega, h1e⟩)
        [0, 1, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3] (by decide))
  have hodd := (bip_path_even_inr hbip f hfadj hf0).2
  have hok1 : ∀ i : Fin 15, ∀ y : Fin a, f i = Sum.inr y → G.Adj (Sum.inl x1) (Sum.inr y) → i.val ∈ ({0, 2} : Finset ℕ) := by
    intro i y hfi hadj
    have hiev : i.val % 2 = 0 := by
      by_contra h; obtain ⟨x, hx⟩ := hodd i.val (by omega) (by omega)
      have : (⟨i.val, by omega⟩ : Fin 15) = i := Fin.ext rfl; rw [this, hfi] at hx; cases hx
    exact h1_ok f hfinj hfadj h03 h09 h011 h143 h145 i hiev (by rw [hf1, hfi]; exact hadj)
  have hok2 : ∀ i : Fin 15, ∀ y : Fin a, f i = Sum.inr y → G.Adj (Sum.inl x13) (Sum.inr y) → i.val ∈ ({12, 14} : Finset ℕ) := by
    intro i y hfi hadj
    have hiev : i.val % 2 = 0 := by
      by_contra h; obtain ⟨x, hx⟩ := hodd i.val (by omega) (by omega)
      have : (⟨i.val, by omega⟩ : Fin 15) = i := Fin.ext rfl; rw [this, hfi] at hx; cases hx
    have hrev := h1_ok (revPath f) (revPath_injective hfinj) (revPath_adj hfadj)
      (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact h1411)
      (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact h145)
      (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact h143)
      (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact h011)
      (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact h09)
      ⟨14 - i.val, by omega⟩ (by dsimp; omega)
      (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; have : (⟨14 - (14 - i.val), by omega⟩ : Fin 15) = i := Fin.ext (by dsimp; omega); rw [this, hf13, hfi]; exact hadj)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrev ⊢; omega
  have hcnt := outside_Y_counting (m := 7) hbip (by omega) (by omega) (by omega) f hfinj hfadj hno hf0 hf1 hf13 SY {0, 2} {12, 14} hok1 hok2
  have hc1 : ({0, 2} : Finset ℕ).card = 2 := by decide
  have hc2 : ({12, 14} : Finset ℕ).card = 2 := by decide
  omega


private lemma bip_m7_P1_no_xout (G : SimpleGraph (Fin 12 ⊕ Fin 12)) (hbip : IsBip G)
    (hno : ∀ c : ℕ, 14 ≤ c → ¬ (cycleGraph c ⊑ G))
    (SA SY : Finset (Fin 12)) (hmdA : ∀ x ∈ SA, 5 ≤ degA G SY x)
    (f : Fin 15 → Fin 12 ⊕ Fin 12) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin 14, G.Adj (f t.castSucc) (f t.succ))
    (hmax14 : ∀ g : Fin 16 → Fin 12 ⊕ Fin 12, Function.Injective g →
      (match g ⟨0, by omega⟩ with | Sum.inl x => x ∈ SA | Sum.inr y => y ∈ SY) →
      (match g ⟨15, by omega⟩ with | Sum.inl x => x ∈ SA | Sum.inr y => y ∈ SY) →
      (∀ t : Fin 15, G.Adj (g t.castSucc) (g t.succ)) → False)
    {y0 y2 y4 y6 y8 y10 y12 y14 : Fin 12}
    (hf0 : f ⟨0, by omega⟩ = Sum.inr y0) (hy2 : f ⟨2, by omega⟩ = Sum.inr y2)
    (hy4 : f ⟨4, by omega⟩ = Sum.inr y4) (hy6 : f ⟨6, by omega⟩ = Sum.inr y6)
    (hy8 : f ⟨8, by omega⟩ = Sum.inr y8) (hy10 : f ⟨10, by omega⟩ = Sum.inr y10)
    (hy12 : f ⟨12, by omega⟩ = Sum.inr y12) (hf14 : f ⟨14, by omega⟩ = Sum.inr y14)
    (hy0SY : y0 ∈ SY) (hy14SY : y14 ∈ SY)
    (h03 : G.Adj (f ⟨0, by omega⟩) (f ⟨3, by omega⟩))
    (h09 : G.Adj (f ⟨0, by omega⟩) (f ⟨9, by omega⟩))
    (h145 : G.Adj (f ⟨14, by omega⟩) (f ⟨5, by omega⟩))
    {x1 x3 x5 x7 x9 x11 x13 : Fin 12}
    (hf1 : f ⟨1, by omega⟩ = Sum.inl x1) (hf3 : f ⟨3, by omega⟩ = Sum.inl x3)
    (hf5 : f ⟨5, by omega⟩ = Sum.inl x5) (hf7 : f ⟨7, by omega⟩ = Sum.inl x7)
    (hf9 : f ⟨9, by omega⟩ = Sum.inl x9) (hf11 : f ⟨11, by omega⟩ = Sum.inl x11)
    (hf13 : f ⟨13, by omega⟩ = Sum.inl x13)
    (hunivY : (Finset.univ.filter (fun y => ∃ i : Fin 15, f i = Sum.inr y) ∪
      (SY.filter fun y => G.Adj (Sum.inl x1) (Sum.inr y)) \ Finset.univ.filter (fun y => ∃ i : Fin 15, f i = Sum.inr y)) ∪
      (SY.filter fun y => G.Adj (Sum.inl x13) (Sum.inr y)) \ Finset.univ.filter (fun y => ∃ i : Fin 15, f i = Sum.inr y) = Finset.univ) :
    ∀ x ∈ SA, x ∈ ({x1, x3, x5, x7, x9, x11, x13} : Finset (Fin 12)) := by
  have hodd := (bip_path_even_inr hbip f hfadj hf0).2
  have hev := (bip_path_even_inr hbip f hfadj hf0).1
  set onY : Finset (Fin 12) := Finset.univ.filter (fun y => ∃ i : Fin 15, f i = Sum.inr y)
  set out1 : Finset (Fin 12) := (SY.filter fun y => G.Adj (Sum.inl x1) (Sum.inr y)) \ onY
  set out2 : Finset (Fin 12) := (SY.filter fun y => G.Adj (Sum.inl x13) (Sum.inr y)) \ onY
  intro x hxSA; by_contra hnot
  have hx_out : ∀ i : Fin 15, f i ≠ Sum.inl x := by
    intro i hi; have hilt := i.isLt
    have hio : i.val % 2 = 1 := by
      by_contra h; obtain ⟨y, hy⟩ := hev i.val (by omega) (by omega)
      have : (⟨i.val, by omega⟩ : Fin 15) = i := Fin.ext rfl; rw [this, hi] at hy; cases hy
    have hc : i.val = 1 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 9 ∨ i.val = 11 ∨ i.val = 13 := by omega
    rcases hc with h | h | h | h | h | h | h
    · exact hnot (by simp [Sum.inl.inj (hi.symm.trans (by rw [show i = ⟨1, by omega⟩ from Fin.ext h, hf1]))])
    · exact hnot (by simp [Sum.inl.inj (hi.symm.trans (by rw [show i = ⟨3, by omega⟩ from Fin.ext h, hf3]))])
    · exact hnot (by simp [Sum.inl.inj (hi.symm.trans (by rw [show i = ⟨5, by omega⟩ from Fin.ext h, hf5]))])
    · exact hnot (by simp [Sum.inl.inj (hi.symm.trans (by rw [show i = ⟨7, by omega⟩ from Fin.ext h, hf7]))])
    · exact hnot (by simp [Sum.inl.inj (hi.symm.trans (by rw [show i = ⟨9, by omega⟩ from Fin.ext h, hf9]))])
    · exact hnot (by simp [Sum.inl.inj (hi.symm.trans (by rw [show i = ⟨11, by omega⟩ from Fin.ext h, hf11]))])
    · exact hnot (by simp [Sum.inl.inj (hi.symm.trans (by rw [show i = ⟨13, by omega⟩ from Fin.ext h, hf13]))])
  -- `x` cannot be adjacent to `y0`, `y14`, nor any `y ∈ out1 ∪ out2` (else length-15 `(H, H)`-path!)
  have hnx0 : ¬ G.Adj (Sum.inl x) (Sum.inr y0) := by
    intro hadj
    let g : Fin 16 → Fin 12 ⊕ Fin 12 := fun r => if h : r.val = 0 then Sum.inl x else f ⟨r.val - 1, by have := r.isLt; omega⟩
    refine hmax14 g ?_ (by dsimp only [g]; rw [dif_pos rfl]; exact hxSA)
      (by dsimp only [g]; rw [dif_neg (by omega)]; have : (⟨14, by omega⟩ : Fin 15) = ⟨14, by omega⟩ := rfl; rw [hf14]; exact hy14SY) ?_
    · intro r1 r2 h12; have hr1 := r1.isLt; have hr2 := r2.isLt; dsimp only [g] at h12
      split_ifs at h12 with h1 h2 h2'
      · exact Fin.ext (by omega)
      · exact absurd h12.symm (hx_out _)
      · exact absurd h12 (hx_out _)
      · exact Fin.ext (by have := Fin.mk.inj (hfinj h12); omega)
    · intro r; have hr := r.isLt; dsimp only [g]
      by_cases hr0 : r.val = 0
      · rw [dif_pos (by simp [hr0]), dif_neg (by simp [Fin.succ])]
        have : (⟨r.succ.val - 1, by omega⟩ : Fin 15) = ⟨0, by omega⟩ := Fin.ext (by simp [Fin.succ, hr0])
        rw [this, hf0]; exact hadj
      · rw [dif_neg (by simp [hr0]), dif_neg (by simp [Fin.succ])]
        have h1 : (⟨r.castSucc.val - 1, by omega⟩ : Fin 15) = (⟨r.val - 1, by omega⟩ : Fin 14).castSucc := Fin.ext (by simp)
        have h2 : (⟨r.succ.val - 1, by omega⟩ : Fin 15) = (⟨r.val - 1, by omega⟩ : Fin 14).succ := Fin.ext (by simp [Fin.succ]; omega)
        rw [h1, h2]; exact hfadj ⟨r.val - 1, by omega⟩
  have hnx14 : ¬ G.Adj (Sum.inl x) (Sum.inr y14) := by
    intro hadj
    let g : Fin 16 → Fin 12 ⊕ Fin 12 := fun r => if h : r.val ≤ 14 then f ⟨r.val, by omega⟩ else Sum.inl x
    refine hmax14 g ?_ (by dsimp only [g]; rw [dif_pos (by omega), hf0]; exact hy0SY)
      (by dsimp only [g]; rw [dif_neg (by omega)]; exact hxSA) ?_
    · intro r1 r2 h12; have hr1 := r1.isLt; have hr2 := r2.isLt; dsimp only [g] at h12
      split_ifs at h12 with h1 h2 h2'
      · exact Fin.ext (Fin.mk.inj (hfinj h12))
      · exact absurd h12 (hx_out _)
      · exact absurd h12.symm (hx_out _)
      · exact Fin.ext (by omega)
    · intro r; have hr := r.isLt; dsimp only [g]
      by_cases hrl : r.val < 14
      · rw [dif_pos (by simp; omega), dif_pos (by simp [Fin.succ]; omega)]; exact hfadj ⟨r.val, hrl⟩
      · rw [dif_pos (by simp; omega), dif_neg (by simp [Fin.succ]; omega)]
        have : (⟨r.castSucc.val, r.isLt⟩ : Fin 15) = ⟨14, by omega⟩ := Fin.ext (by simp; omega)
        rw [this, hf14]; exact hadj.symm
  have hnx_o1 : ∀ y ∈ out1, ¬ G.Adj (Sum.inl x) (Sum.inr y) := by
    intro y hy hadj
    have hy_out : ∀ i : Fin 15, f i ≠ Sum.inr y := fun i hi =>
      (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ y, i, hi⟩)
    have hy1 : G.Adj (Sum.inr y) (f ⟨1, by omega⟩) := by rw [hf1]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2.symm
    -- Path `(x, y, f 1, f 2, ..., f 14)` of length 15 with endpoints `x ∈ SA`, `y14 ∈ SY`!
    let g : Fin 16 → Fin 12 ⊕ Fin 12 := fun r =>
      if h0 : r.val = 0 then Sum.inl x else if h1 : r.val = 1 then Sum.inr y else f ⟨r.val - 1, by have := r.isLt; omega⟩
    refine hmax14 g ?_ (by dsimp only [g]; rw [dif_pos rfl]; exact hxSA)
      (by dsimp only [g]; rw [dif_neg (by omega), dif_neg (by omega), hf14]; exact hy14SY) ?_
    · intro r1 r2 h12; have hr1 := r1.isLt; have hr2 := r2.isLt; dsimp only [g] at h12
      by_cases a0 : r1.val = 0 <;> by_cases b0 : r2.val = 0
      · exact Fin.ext (by omega)
      · rw [dif_pos a0, dif_neg b0] at h12
        by_cases b1 : r2.val = 1
        · rw [dif_pos b1] at h12; cases h12
        · rw [dif_neg b1] at h12; exact absurd h12.symm (hx_out _)
      · rw [dif_neg a0, dif_pos b0] at h12
        by_cases a1 : r1.val = 1
        · rw [dif_pos a1] at h12; cases h12
        · rw [dif_neg a1] at h12; exact absurd h12 (hx_out _)
      · rw [dif_neg a0, dif_neg b0] at h12
        by_cases a1 : r1.val = 1 <;> by_cases b1 : r2.val = 1
        · exact Fin.ext (by omega)
        · rw [dif_pos a1, dif_neg b1] at h12; exact absurd h12.symm (hy_out _)
        · rw [dif_neg a1, dif_pos b1] at h12; exact absurd h12 (hy_out _)
        · rw [dif_neg a1, dif_neg b1] at h12; exact Fin.ext (by have := Fin.mk.inj (hfinj h12); omega)
    · intro r; have hr := r.isLt; dsimp only [g]
      by_cases hr0 : r.val = 0
      · rw [dif_pos (by simp [hr0]), dif_neg (by simp [Fin.succ, hr0]), dif_pos (by simp [Fin.succ, hr0])]; exact hadj
      · by_cases hr1 : r.val = 1
        · rw [dif_neg (by simp [hr0]), dif_pos (by simp [hr1]), dif_neg (by simp [Fin.succ, hr1]), dif_neg (by simp [Fin.succ, hr1])]
          have : (⟨r.succ.val - 1, by omega⟩ : Fin 15) = ⟨1, by omega⟩ := Fin.ext (by simp [Fin.succ, hr1])
          rw [this]; exact hy1
        · rw [dif_neg (by simp [hr0]), dif_neg (by simp [hr1]), dif_neg (by simp [Fin.succ]), dif_neg (by simp [Fin.succ]; omega)]
          have h1 : (⟨r.castSucc.val - 1, by omega⟩ : Fin 15) = (⟨r.val - 1, by omega⟩ : Fin 14).castSucc := Fin.ext (by simp)
          have h2 : (⟨r.succ.val - 1, by omega⟩ : Fin 15) = (⟨r.val - 1, by omega⟩ : Fin 14).succ := Fin.ext (by simp [Fin.succ]; omega)
          rw [h1, h2]; exact hfadj ⟨r.val - 1, by omega⟩
  have hnx_o2 : ∀ y ∈ out2, ¬ G.Adj (Sum.inl x) (Sum.inr y) := by
    intro y hy hadj
    have hy_out : ∀ i : Fin 15, f i ≠ Sum.inr y := fun i hi =>
      (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ y, i, hi⟩)
    have hy13 : G.Adj (f ⟨13, by omega⟩) (Sum.inr y) := by rw [hf13]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
    let g : Fin 16 → Fin 12 ⊕ Fin 12 := fun r =>
      if h1 : r.val ≤ 13 then f ⟨r.val, by omega⟩ else if h2 : r.val = 14 then Sum.inr y else Sum.inl x
    refine hmax14 g ?_ (by dsimp only [g]; rw [dif_pos (by omega), hf0]; exact hy0SY)
      (by dsimp only [g]; rw [dif_neg (by omega), dif_neg (by omega)]; exact hxSA) ?_
    · intro r1 r2 h12; have hr1 := r1.isLt; have hr2 := r2.isLt; dsimp only [g] at h12
      by_cases a1 : r1.val ≤ 13 <;> by_cases b1 : r2.val ≤ 13
      · rw [dif_pos a1, dif_pos b1] at h12; exact Fin.ext (Fin.mk.inj (hfinj h12))
      · rw [dif_pos a1, dif_neg b1] at h12; split_ifs at h12
        · exact absurd h12 (hy_out _)
        · exact absurd h12 (hx_out _)
      · rw [dif_neg a1, dif_pos b1] at h12; split_ifs at h12
        · exact absurd h12.symm (hy_out _)
        · exact absurd h12.symm (hx_out _)
      · rw [dif_neg a1, dif_neg b1] at h12
        by_cases a2 : r1.val = 14 <;> by_cases b2 : r2.val = 14
        · exact Fin.ext (by omega)
        · rw [dif_pos a2, dif_neg b2] at h12; cases h12
        · rw [dif_neg a2, dif_pos b2] at h12; cases h12
        · exact Fin.ext (by omega)
    · intro r; have hr := r.isLt; dsimp only [g]
      by_cases hrl : r.val < 13
      · rw [dif_pos (by simp; omega), dif_pos (by simp [Fin.succ]; omega)]; exact hfadj ⟨r.val, by omega⟩
      · by_cases hr13 : r.val = 13
        · rw [dif_pos (by simp [hr13]), dif_neg (by simp [Fin.succ, hr13]), dif_pos (by simp [Fin.succ, hr13])]
          have : (⟨r.castSucc.val, r.isLt⟩ : Fin 15) = ⟨13, by omega⟩ := Fin.ext (by simp [hr13])
          rw [this]; exact hy13
        · have hr14 : r.val = 14 := by omega
          rw [dif_neg (by simp [hr14]), dif_pos (by simp [hr14]), dif_neg (by simp [Fin.succ, hr14]), dif_neg (by simp [Fin.succ, hr14])]
          exact hadj.symm
  -- Hence `N_SY(x) ⊆ {y2, y4, y6, y8, y10, y12}` with `|N_SY(x)| >= 5`!
  have hNx_sub : (SY.filter fun y => G.Adj (Sum.inl x) (Sum.inr y)) ⊆ {y2, y4, y6, y8, y10, y12} := by
    intro y hy
    have hadj := (Finset.mem_filter.mp hy).2
    have hmem : y ∈ (onY ∪ out1) ∪ out2 := by rw [hunivY]; exact Finset.mem_univ y
    rcases Finset.mem_union.mp hmem with h12 | ho2
    · rcases Finset.mem_union.mp h12 with hon | ho1
      · obtain ⟨i, hfi⟩ := (Finset.mem_filter.mp hon).2
        have hiev : i.val % 2 = 0 := by
          by_contra h; obtain ⟨x', hx'⟩ := hodd i.val (by omega) (by omega)
          have : (⟨i.val, by omega⟩ : Fin 15) = i := Fin.ext rfl; rw [this, hfi] at hx'; cases hx'
        have hlt := i.isLt
        have hc : i.val = 0 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 8 ∨ i.val = 10 ∨ i.val = 12 ∨ i.val = 14 := by omega
        rcases hc with h | h | h | h | h | h | h | h
        · exact absurd (Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨0, by omega⟩ from Fin.ext h, hf0])) ▸ hadj) hnx0
        · simp [Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨2, by omega⟩ from Fin.ext h, hy2]))]
        · simp [Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨4, by omega⟩ from Fin.ext h, hy4]))]
        · simp [Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨6, by omega⟩ from Fin.ext h, hy6]))]
        · simp [Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨8, by omega⟩ from Fin.ext h, hy8]))]
        · simp [Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨10, by omega⟩ from Fin.ext h, hy10]))]
        · simp [Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨12, by omega⟩ from Fin.ext h, hy12]))]
        · exact absurd (Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨14, by omega⟩ from Fin.ext h, hf14])) ▸ hadj) hnx14
      · exact absurd hadj (hnx_o1 y ho1)
    · exact absurd hadj (hnx_o2 y ho2)
  have hxdeg := hmdA x hxSA
  -- At most 1 of `{y2, y4, y6, y8, y10, y12}` is missed -> must hit `(y2, y6)` or `(y4, y6)` or `(y2, y8)`!
  have hhit : (G.Adj (Sum.inl x) (Sum.inr y2) ∧ G.Adj (Sum.inl x) (Sum.inr y6)) ∨
      (G.Adj (Sum.inl x) (Sum.inr y4) ∧ G.Adj (Sum.inl x) (Sum.inr y6)) ∨
      (G.Adj (Sum.inl x) (Sum.inr y2) ∧ G.Adj (Sum.inl x) (Sum.inr y8)) := by
    by_contra hnot3; push Not at hnot3
    by_cases h2 : G.Adj (Sum.inl x) (Sum.inr y2)
    · have h6 : ¬ G.Adj (Sum.inl x) (Sum.inr y6) := hnot3.1 h2
      have h8 : ¬ G.Adj (Sum.inl x) (Sum.inr y8) := hnot3.2.2 h2
      have hsub4 : (SY.filter fun y => G.Adj (Sum.inl x) (Sum.inr y)) ⊆ {y2, y4, y10, y12} := by
        intro y hy; have h6' := hNx_sub hy; simp only [Finset.mem_insert, Finset.mem_singleton] at h6' ⊢
        have hadj := (Finset.mem_filter.mp hy).2
        rcases h6' with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd hadj h6
        · exact absurd hadj h8
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      have hle := Finset.card_le_card hsub4
      have h4 : ({y2, y4, y10, y12} : Finset (Fin 12)).card ≤ 4 := by
        calc ({y2, y4, y10, y12} : Finset (Fin 12)).card ≤ ({y4, y10, y12} : Finset (Fin 12)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({y10, y12} : Finset (Fin 12)).card + 1 + 1 := by linarith [Finset.card_insert_le y4 {y10, y12}]
          _ ≤ 2 + 1 + 1 := by linarith [Finset.card_le_two (a := y10) (b := y12)]
          _ = 4 := rfl
      unfold degA at hxdeg; omega
    · by_cases h4 : G.Adj (Sum.inl x) (Sum.inr y4)
      · have h6 : ¬ G.Adj (Sum.inl x) (Sum.inr y6) := hnot3.2.1 h4
        have hsub4 : (SY.filter fun y => G.Adj (Sum.inl x) (Sum.inr y)) ⊆ {y4, y8, y10, y12} := by
          intro y hy; have h6' := hNx_sub hy; simp only [Finset.mem_insert, Finset.mem_singleton] at h6' ⊢
          have hadj := (Finset.mem_filter.mp hy).2
          rcases h6' with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hadj h2
          · exact Or.inl rfl
          · exact absurd hadj h6
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        have hle := Finset.card_le_card hsub4
        have h4' : ({y4, y8, y10, y12} : Finset (Fin 12)).card ≤ 4 := by
          calc ({y4, y8, y10, y12} : Finset (Fin 12)).card ≤ ({y8, y10, y12} : Finset (Fin 12)).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({y10, y12} : Finset (Fin 12)).card + 1 + 1 := by linarith [Finset.card_insert_le y8 {y10, y12}]
            _ ≤ 2 + 1 + 1 := by linarith [Finset.card_le_two (a := y10) (b := y12)]
            _ = 4 := rfl
        unfold degA at hxdeg; omega
      · have hsub4 : (SY.filter fun y => G.Adj (Sum.inl x) (Sum.inr y)) ⊆ {y6, y8, y10, y12} := by
          intro y hy; have h6' := hNx_sub hy; simp only [Finset.mem_insert, Finset.mem_singleton] at h6' ⊢
          have hadj := (Finset.mem_filter.mp hy).2
          rcases h6' with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hadj h2
          · exact absurd hadj h4
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        have hle := Finset.card_le_card hsub4
        have h4' : ({y6, y8, y10, y12} : Finset (Fin 12)).card ≤ 4 := by
          calc ({y6, y8, y10, y12} : Finset (Fin 12)).card ≤ ({y8, y10, y12} : Finset (Fin 12)).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({y10, y12} : Finset (Fin 12)).card + 1 + 1 := by linarith [Finset.card_insert_le y8 {y10, y12}]
            _ ≤ 2 + 1 + 1 := by linarith [Finset.card_le_two (a := y10) (b := y12)]
            _ = 4 := rfl
        unfold degA at hxdeg; omega
  rcases hhit with ⟨hx2, hx6⟩ | ⟨hx4, hx6⟩ | ⟨hx2, hx8⟩
  · exact hno 16 (by omega) (cycle_of_path_list_ext f hfinj hfadj (Sum.inl x) hx_out
      [(0, 3), (14, 5)] (fun p hp => by
                          simp at hp; rcases hp with rfl | rfl
                          · exact ⟨by omega, by omega, h03⟩
                          · exact ⟨by omega, by omega, h145⟩)
      [2, 6] (fun t ht => by
               simp at ht; rcases ht with rfl | rfl
               · exact ⟨by omega, by rw [hy2]; exact hx2⟩
               · exact ⟨by omega, by rw [hy6]; exact hx6⟩)
      [0, 1, 2, 15, 6, 7, 8, 9, 10, 11, 12, 13, 14, 5, 4, 3] (by decide))
  · exact hno 14 le_rfl (cycle_of_path_list_ext f hfinj hfadj (Sum.inl x) hx_out
      [(0, 9), (14, 5)] (fun p hp => by
                          simp at hp; rcases hp with rfl | rfl
                          · exact ⟨by omega, by omega, h09⟩
                          · exact ⟨by omega, by omega, h145⟩)
      [4, 6] (fun t ht => by
               simp at ht; rcases ht with rfl | rfl
               · exact ⟨by omega, by rw [hy4]; exact hx4⟩
               · exact ⟨by omega, by rw [hy6]; exact hx6⟩)
      [0, 1, 2, 3, 4, 15, 6, 5, 14, 13, 12, 11, 10, 9] (by decide))
  · exact hno 14 le_rfl (cycle_of_path_list_ext f hfinj hfadj (Sum.inl x) hx_out
      [(0, 9), (14, 5)] (fun p hp => by
                          simp at hp; rcases hp with rfl | rfl
                          · exact ⟨by omega, by omega, h09⟩
                          · exact ⟨by omega, by omega, h145⟩)
      [2, 8] (fun t ht => by
               simp at ht; rcases ht with rfl | rfl
               · exact ⟨by omega, by rw [hy2]; exact hx2⟩
               · exact ⟨by omega, by rw [hy8]; exact hx8⟩)
      [0, 1, 2, 15, 8, 7, 6, 5, 14, 13, 12, 11, 10, 9] (by decide))

private lemma bip_m7_P1_no_x7 (G : SimpleGraph (Fin 12 ⊕ Fin 12)) (hbip : IsBip G)
    (hno : ∀ c : ℕ, 14 ≤ c → ¬ (cycleGraph c ⊑ G))
    (SA SY : Finset (Fin 12)) (hmdA : ∀ x ∈ SA, 5 ≤ degA G SY x)
    (f : Fin 15 → Fin 12 ⊕ Fin 12) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin 14, G.Adj (f t.castSucc) (f t.succ))
    {y0 y6 y8 : Fin 12} (hf0 : f ⟨0, by omega⟩ = Sum.inr y0)
    (hy6 : f ⟨6, by omega⟩ = Sum.inr y6) (hy8 : f ⟨8, by omega⟩ = Sum.inr y8)
    (h03 : G.Adj (f ⟨0, by omega⟩) (f ⟨3, by omega⟩))
    (h09 : G.Adj (f ⟨0, by omega⟩) (f ⟨9, by omega⟩))
    (h145 : G.Adj (f ⟨14, by omega⟩) (f ⟨5, by omega⟩))
    (h149 : G.Adj (f ⟨14, by omega⟩) (f ⟨9, by omega⟩))
    (h1411 : G.Adj (f ⟨14, by omega⟩) (f ⟨11, by omega⟩))
    {x1 x7 x13 : Fin 12}
    (hf1 : f ⟨1, by omega⟩ = Sum.inl x1) (hf7 : f ⟨7, by omega⟩ = Sum.inl x7)
    (hf13 : f ⟨13, by omega⟩ = Sum.inl x13)
    (hunivY : (Finset.univ.filter (fun y => ∃ i : Fin 15, f i = Sum.inr y) ∪
      (SY.filter fun y => G.Adj (Sum.inl x1) (Sum.inr y)) \ Finset.univ.filter (fun y => ∃ i : Fin 15, f i = Sum.inr y)) ∪
      (SY.filter fun y => G.Adj (Sum.inl x13) (Sum.inr y)) \ Finset.univ.filter (fun y => ∃ i : Fin 15, f i = Sum.inr y) = Finset.univ) :
    x7 ∉ SA := by
  have hodd := (bip_path_even_inr hbip f hfadj hf0).2
  set onY : Finset (Fin 12) := Finset.univ.filter (fun y => ∃ i : Fin 15, f i = Sum.inr y)
  set out1 : Finset (Fin 12) := (SY.filter fun y => G.Adj (Sum.inl x1) (Sum.inr y)) \ onY
  set out2 : Finset (Fin 12) := (SY.filter fun y => G.Adj (Sum.inl x13) (Sum.inr y)) \ onY
  intro hx7SA
  have hsub7 : (SY.filter fun y => G.Adj (Sum.inl x7) (Sum.inr y)) ⊆ {y6, y8} := by
    intro y hy
    have hadj := (Finset.mem_filter.mp hy).2
    have hmem : y ∈ (onY ∪ out1) ∪ out2 := by rw [hunivY]; exact Finset.mem_univ y
    rcases Finset.mem_union.mp hmem with h12 | ho2
    · rcases Finset.mem_union.mp h12 with hon | ho1
      · obtain ⟨i, hfi⟩ := (Finset.mem_filter.mp hon).2
        have hiev : i.val % 2 = 0 := by
          by_contra h; obtain ⟨x, hx⟩ := hodd i.val (by omega) (by omega)
          have : (⟨i.val, by omega⟩ : Fin 15) = i := Fin.ext rfl; rw [this, hfi] at hx; cases hx
        have hlt := i.isLt
        have hc : i.val = 0 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 8 ∨ i.val = 10 ∨ i.val = 12 ∨ i.val = 14 := by omega
        rcases hc with h | h | h | h | h | h | h | h
        · exfalso; have h7e : G.Adj (f ⟨7, by omega⟩) (f ⟨0, by omega⟩) := by have hi_eq : (⟨0, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hf7, hi_eq, hfi]; exact hadj
          exact hno 14 le_rfl (cycle_of_path_list f hfinj hfadj [(14, 5), (7, 0)]
            (fun p hp => by
              simp at hp; rcases hp with rfl | rfl
              · exact ⟨by omega, by omega, h145⟩
              · exact ⟨by omega, by omega, h7e⟩)
            [0, 1, 2, 3, 4, 5, 14, 13, 12, 11, 10, 9, 8, 7] (by decide))
        · exfalso; have h7e : G.Adj (f ⟨7, by omega⟩) (f ⟨2, by omega⟩) := by have hi_eq : (⟨2, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hf7, hi_eq, hfi]; exact hadj
          exact hno 14 le_rfl (cycle_of_path_list f hfinj hfadj [(0, 3), (14, 5), (7, 2)]
            (fun p hp => by
              simp at hp; rcases hp with rfl | rfl | rfl
              · exact ⟨by omega, by omega, h03⟩
              · exact ⟨by omega, by omega, h145⟩
              · exact ⟨by omega, by omega, h7e⟩)
            [0, 1, 2, 7, 8, 9, 10, 11, 12, 13, 14, 5, 4, 3] (by decide))
        · exfalso; have h7e : G.Adj (f ⟨7, by omega⟩) (f ⟨4, by omega⟩) := by have hi_eq : (⟨4, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hf7, hi_eq, hfi]; exact hadj
          exact hno 14 le_rfl (cycle_of_path_list f hfinj hfadj [(0, 9), (14, 5), (7, 4)]
            (fun p hp => by
              simp at hp; rcases hp with rfl | rfl | rfl
              · exact ⟨by omega, by omega, h09⟩
              · exact ⟨by omega, by omega, h145⟩
              · exact ⟨by omega, by omega, h7e⟩)
            [0, 1, 2, 3, 4, 7, 6, 5, 14, 13, 12, 11, 10, 9] (by decide))
        · simp [Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨6, by omega⟩ from Fin.ext h, hy6]))]
        · simp [Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨8, by omega⟩ from Fin.ext h, hy8]))]
        · exfalso; have h7e : G.Adj (f ⟨7, by omega⟩) (f ⟨10, by omega⟩) := by have hi_eq : (⟨10, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hf7, hi_eq, hfi]; exact hadj
          exact hno 14 le_rfl (cycle_of_path_list f hfinj hfadj [(0, 9), (14, 9), (7, 10)]
            (fun p hp => by
              simp at hp; rcases hp with rfl | rfl | rfl
              · exact ⟨by omega, by omega, h09⟩
              · exact ⟨by omega, by omega, h149⟩
              · exact ⟨by omega, by omega, h7e⟩)
            [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 9] (by decide))
        · exfalso; have h7e : G.Adj (f ⟨7, by omega⟩) (f ⟨12, by omega⟩) := by have hi_eq : (⟨12, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hf7, hi_eq, hfi]; exact hadj
          exact hno 14 le_rfl (cycle_of_path_list f hfinj hfadj [(0, 9), (14, 11), (7, 12)]
            (fun p hp => by
              simp at hp; rcases hp with rfl | rfl | rfl
              · exact ⟨by omega, by omega, h09⟩
              · exact ⟨by omega, by omega, h1411⟩
              · exact ⟨by omega, by omega, h7e⟩)
            [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 11, 10, 9] (by decide))
        · exfalso; have h7e : G.Adj (f ⟨7, by omega⟩) (f ⟨14, by omega⟩) := by have hi_eq : (⟨14, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hf7, hi_eq, hfi]; exact hadj
          exact hno 14 le_rfl (cycle_of_path_list f hfinj hfadj [(0, 9), (7, 14)]
            (fun p hp => by
              simp at hp; rcases hp with rfl | rfl
              · exact ⟨by omega, by omega, h09⟩
              · exact ⟨by omega, by omega, h7e⟩)
            [0, 1, 2, 3, 4, 5, 6, 7, 14, 13, 12, 11, 10, 9] (by decide))
      · exfalso
        have hy_out : ∀ i : Fin 15, f i ≠ Sum.inr y := fun i hi =>
          (Finset.mem_sdiff.mp ho1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ y, i, hi⟩)
        have hy1 : G.Adj (Sum.inr y) (f ⟨1, by omega⟩) := by rw [hf1]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp ho1).1).2.symm
        have hy7 : G.Adj (Sum.inr y) (f ⟨7, by omega⟩) := by rw [hf7]; exact hadj.symm
        exact hno 14 le_rfl (cycle_of_path_list_ext f hfinj hfadj (Sum.inr y) hy_out
          [(0, 3), (14, 5)] (fun p hp => by
                              simp at hp; rcases hp with rfl | rfl
                              · exact ⟨by omega, by omega, h03⟩
                              · exact ⟨by omega, by omega, h145⟩)
          [1, 7] (fun t ht => by
                   simp at ht; rcases ht with rfl | rfl
                   · exact ⟨by omega, hy1⟩
                   · exact ⟨by omega, hy7⟩)
          [0, 1, 15, 7, 8, 9, 10, 11, 12, 13, 14, 5, 4, 3] (by decide))
    · exfalso
      have hy_out : ∀ i : Fin 15, f i ≠ Sum.inr y := fun i hi =>
        (Finset.mem_sdiff.mp ho2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ y, i, hi⟩)
      have hy13 : G.Adj (Sum.inr y) (revPath f ⟨1, by omega⟩) := by
        rw [revPath_apply_val _ _ (by omega), hf13]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp ho2).1).2.symm
      have hy7 : G.Adj (Sum.inr y) (revPath f ⟨7, by omega⟩) := by
        rw [revPath_apply_val _ _ (by omega), hf7]; exact hadj.symm
      exact hno 14 le_rfl (cycle_of_path_list_ext (revPath f) (revPath_injective hfinj) (revPath_adj hfadj) (Sum.inr y)
        (fun i hi => hy_out i.rev (by simpa [revPath] using hi))
        [(0, 3), (14, 5)] (fun p hp => by
                            simp at hp; rcases hp with rfl | rfl
                            · exact ⟨by omega, by omega, by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact h1411⟩
                            · exact ⟨by omega, by omega, by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact h09⟩)
        [1, 7] (fun t ht => by
                 simp at ht; rcases ht with rfl | rfl
                 · exact ⟨by omega, hy13⟩
                 · exact ⟨by omega, hy7⟩)
        [0, 1, 15, 7, 8, 9, 10, 11, 12, 13, 14, 5, 4, 3] (by decide))
  have hx7d := hmdA x7 hx7SA
  have hle := Finset.card_le_card hsub7
  have h2 : ({y6, y8} : Finset (Fin 12)).card ≤ 2 := Finset.card_le_two
  unfold degA at hx7d; omega

/-- Unique surviving pair `P1` (`L = 14, A = {1,3,5,9}, B = {5,9,11,13}`) at `m = 7, a ∈ {11, 12}`:
kills `a = 11` directly, and at `a = 12` proves `bipEdgesSub G SA SY <= 44`, `SA.card = 6`, `10 <= SY.card`
so `bipEdges G <= 44 + 4 * 6 + 3 * 2 = 74 <= 78`! -/
private lemma bip_m7_P1_bound {a : ℕ} (ha : a = 11 ∨ a = 12) (G : SimpleGraph (Fin a ⊕ Fin a)) (hbip : IsBip G)
    (hno : ∀ c : ℕ, 14 ≤ c → ¬ (cycleGraph c ⊑ G))
    (SA SY : Finset (Fin a))
    (hmdA : ∀ x ∈ SA, 5 ≤ degA G SY x)
    (hed : bipEdges G ≤ bipEdgesSub G SA SY + 4 * (a - SA.card) + 3 * (a - SY.card))
    (f : Fin 15 → Fin a ⊕ Fin a) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin 14, G.Adj (f t.castSucc) (f t.succ))
    (hmax14 : ∀ g : Fin 16 → Fin a ⊕ Fin a, Function.Injective g →
      (match g ⟨0, by omega⟩ with | Sum.inl x => x ∈ SA | Sum.inr y => y ∈ SY) →
      (match g ⟨15, by omega⟩ with | Sum.inl x => x ∈ SA | Sum.inr y => y ∈ SY) →
      (∀ t : Fin 15, G.Adj (g t.castSucc) (g t.succ)) → False)
    {y0 y14 : Fin a} (hf0 : f ⟨0, by omega⟩ = Sum.inr y0) (hf14 : f ⟨14, by omega⟩ = Sum.inr y14)
    (hy0SY : y0 ∈ SY) (hy14SY : y14 ∈ SY)
    (h03 : G.Adj (f ⟨0, by omega⟩) (f ⟨3, by omega⟩))
    (h05 : G.Adj (f ⟨0, by omega⟩) (f ⟨5, by omega⟩))
    (h09 : G.Adj (f ⟨0, by omega⟩) (f ⟨9, by omega⟩))
    (h145 : G.Adj (f ⟨14, by omega⟩) (f ⟨5, by omega⟩))
    (h149 : G.Adj (f ⟨14, by omega⟩) (f ⟨9, by omega⟩))
    (h1411 : G.Adj (f ⟨14, by omega⟩) (f ⟨11, by omega⟩))
    {x1 x3 x5 x7 x9 x11 x13 : Fin a}
    (hf1 : f ⟨1, by omega⟩ = Sum.inl x1) (hf3 : f ⟨3, by omega⟩ = Sum.inl x3)
    (hf5 : f ⟨5, by omega⟩ = Sum.inl x5) (hf7 : f ⟨7, by omega⟩ = Sum.inl x7)
    (hf9 : f ⟨9, by omega⟩ = Sum.inl x9) (hf11 : f ⟨11, by omega⟩ = Sum.inl x11)
    (hf13 : f ⟨13, by omega⟩ = Sum.inl x13)
    (hx1SA : x1 ∈ SA) (hx13SA : x13 ∈ SA) :
    bipEdges G ≤ 6 * a + a - 6 := by
  have h1_ok : ∀ (g : Fin 15 → Fin a ⊕ Fin a), Function.Injective g →
      (∀ t : Fin 14, G.Adj (g t.castSucc) (g t.succ)) →
      G.Adj (g ⟨0, by omega⟩) (g ⟨3, by omega⟩) → G.Adj (g ⟨0, by omega⟩) (g ⟨9, by omega⟩) →
      G.Adj (g ⟨14, by omega⟩) (g ⟨5, by omega⟩) → G.Adj (g ⟨14, by omega⟩) (g ⟨9, by omega⟩) →
      G.Adj (g ⟨14, by omega⟩) (g ⟨11, by omega⟩) →
      ∀ (i : Fin 15), i.val % 2 = 0 → G.Adj (g ⟨1, by omega⟩) (g i) → i.val ∈ ({0, 2, 4} : Finset ℕ) := by
    intro g hgi hga g03 g09 g145 g149 g1411 i hiev hadj; have hilt := i.isLt
    have hcases : i.val = 0 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 8 ∨ i.val = 10 ∨ i.val = 12 ∨ i.val = 14 := by omega
    rcases hcases with h | h | h | h | h | h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
    · exfalso; have h1e : G.Adj (g ⟨1, by omega⟩) (g ⟨6, by omega⟩) := by have hi_eq : (⟨6, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hi_eq]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list g hgi hga [(0, 3), (14, 5), (1, 6)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl | rfl
          · exact ⟨by omega, by omega, g03⟩
          · exact ⟨by omega, by omega, g145⟩
          · exact ⟨by omega, by omega, h1e⟩)
        [0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 5, 4, 3] (by decide))
    · exfalso; have h1e : G.Adj (g ⟨1, by omega⟩) (g ⟨8, by omega⟩) := by have hi_eq : (⟨8, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hi_eq]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list g hgi hga [(0, 3), (0, 9), (14, 5), (1, 8)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl | rfl | rfl
          · exact ⟨by omega, by omega, g03⟩
          · exact ⟨by omega, by omega, g09⟩
          · exact ⟨by omega, by omega, g145⟩
          · exact ⟨by omega, by omega, h1e⟩)
        [0, 3, 2, 1, 8, 7, 6, 5, 14, 13, 12, 11, 10, 9] (by decide))
    · exfalso; have h1e : G.Adj (g ⟨1, by omega⟩) (g ⟨10, by omega⟩) := by have hi_eq : (⟨10, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hi_eq]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list g hgi hga [(0, 3), (14, 9), (1, 10)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl | rfl
          · exact ⟨by omega, by omega, g03⟩
          · exact ⟨by omega, by omega, g149⟩
          · exact ⟨by omega, by omega, h1e⟩)
        [0, 1, 10, 11, 12, 13, 14, 9, 8, 7, 6, 5, 4, 3] (by decide))
    · exfalso; have h1e : G.Adj (g ⟨1, by omega⟩) (g ⟨12, by omega⟩) := by have hi_eq : (⟨12, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hi_eq]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list g hgi hga [(0, 3), (14, 11), (1, 12)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl | rfl
          · exact ⟨by omega, by omega, g03⟩
          · exact ⟨by omega, by omega, g1411⟩
          · exact ⟨by omega, by omega, h1e⟩)
        [0, 1, 12, 13, 14, 11, 10, 9, 8, 7, 6, 5, 4, 3] (by decide))
    · exfalso; have h1e : G.Adj (g ⟨1, by omega⟩) (g ⟨14, by omega⟩) := by have hi_eq : (⟨14, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hi_eq]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list g hgi hga [(0, 3), (1, 14)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl
          · exact ⟨by omega, by omega, g03⟩
          · exact ⟨by omega, by omega, h1e⟩)
        [0, 1, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3] (by decide))
  have hodd := (bip_path_even_inr hbip f hfadj hf0).2
  have hev := (bip_path_even_inr hbip f hfadj hf0).1
  have hok1 : ∀ i : Fin 15, ∀ y : Fin a, f i = Sum.inr y → G.Adj (Sum.inl x1) (Sum.inr y) → i.val ∈ ({0, 2, 4} : Finset ℕ) := by
    intro i y hfi hadj
    have hiev : i.val % 2 = 0 := by
      by_contra h; obtain ⟨x, hx⟩ := hodd i.val (by omega) (by omega)
      have : (⟨i.val, by omega⟩ : Fin 15) = i := Fin.ext rfl; rw [this, hfi] at hx; cases hx
    exact h1_ok f hfinj hfadj h03 h09 h145 h149 h1411 i hiev (by rw [hf1, hfi]; exact hadj)
  have hok2 : ∀ i : Fin 15, ∀ y : Fin a, f i = Sum.inr y → G.Adj (Sum.inl x13) (Sum.inr y) → i.val ∈ ({10, 12, 14} : Finset ℕ) := by
    intro i y hfi hadj
    have hiev : i.val % 2 = 0 := by
      by_contra h; obtain ⟨x, hx⟩ := hodd i.val (by omega) (by omega)
      have : (⟨i.val, by omega⟩ : Fin 15) = i := Fin.ext rfl; rw [this, hfi] at hx; cases hx
    have hrev := h1_ok (revPath f) (revPath_injective hfinj) (revPath_adj hfadj)
      (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact h1411)
      (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact h145)
      (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact h09)
      (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact h05)
      (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact h03)
      ⟨14 - i.val, by omega⟩ (by dsimp; omega)
      (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; have : (⟨14 - (14 - i.val), by omega⟩ : Fin 15) = i := Fin.ext (by dsimp; omega); rw [this, hf13, hfi]; exact hadj)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrev ⊢; omega
  have hcnt := outside_Y_counting (m := 7) hbip (by omega) (by omega) (by omega) f hfinj hfadj hno hf0 hf1 hf13 SY {0, 2, 4} {10, 12, 14} hok1 hok2
  have hc1 : ({0, 2, 4} : Finset ℕ).card = 3 := by decide
  have hc2 : ({10, 12, 14} : Finset ℕ).card = 3 := by decide
  have hd1 := hmdA x1 hx1SA
  have hd13 := hmdA x13 hx13SA
  rcases ha with rfl | rfl
  · omega
  set onY : Finset (Fin 12) := Finset.univ.filter (fun y => ∃ i : Fin 15, f i = Sum.inr y)
  set out1 : Finset (Fin 12) := (SY.filter fun y => G.Adj (Sum.inl x1) (Sum.inr y)) \ onY
  set out2 : Finset (Fin 12) := (SY.filter fun y => G.Adj (Sum.inl x13) (Sum.inr y)) \ onY
  change onY.card = 14 / 2 + 1 ∧ Disjoint out1 out2 ∧ degA G SY x1 - ({0, 2, 4} : Finset ℕ).card ≤ out1.card ∧
    degA G SY x13 - ({10, 12, 14} : Finset ℕ).card ≤ out2.card ∧ onY.card + out1.card + out2.card ≤ 12 at hcnt
  have hout1_c : out1.card = 2 := by omega
  have hout2_c : out2.card = 2 := by omega
  have hunivY : (onY ∪ out1) ∪ out2 = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hd1' : Disjoint onY out1 := Finset.disjoint_sdiff
    have hd2' : Disjoint (onY ∪ out1) out2 := Finset.disjoint_union_left.mpr ⟨Finset.disjoint_sdiff, hcnt.2.1⟩
    rw [Finset.card_union_of_disjoint hd2', Finset.card_union_of_disjoint hd1']; simp; omega
  -- Helper: `y2, y4, y6, y8, y10, y12` on `f`!
  obtain ⟨y2, hy2⟩ := hev 2 (by omega) (by omega)
  obtain ⟨y4, hy4⟩ := hev 4 (by omega) (by omega)
  obtain ⟨y6, hy6⟩ := hev 6 (by omega) (by omega)
  obtain ⟨y8, hy8⟩ := hev 8 (by omega) (by omega)
  obtain ⟨y10, hy10⟩ := hev 10 (by omega) (by omega)
  obtain ⟨y12, hy12⟩ := hev 12 (by omega) (by omega)
  -- Since `degA SY x1 >= 5` and `out1.card = 2`, `N_SY(x1) ∩ onY` has size `>= 3`, hence equals `{y0, y2, y4}` -> `y0, y2, y4 ∈ SY`!
  -- Similarly `y10, y12, y14 ∈ SY`, plus `out1, out2 ⊆ SY`, so `SY.card >= 10`!
  have h1_hits_all : y2 ∈ SY ∧ y4 ∈ SY ∧ G.Adj (Sum.inl x1) (Sum.inr y4) := by
    let N1 := SY.filter fun y => G.Adj (Sum.inl x1) (Sum.inr y)
    have hsub : N1 ∩ onY ⊆ {y0, y2, y4} := by
      intro y hy
      obtain ⟨hyN, hyO⟩ := Finset.mem_inter.mp hy
      obtain ⟨i, hfi⟩ := (Finset.mem_filter.mp hyO).2
      have hi := hok1 i y hfi (Finset.mem_filter.mp hyN).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      rcases hi with h | h | h
      · left; exact Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨0, by omega⟩ from Fin.ext h, hf0]))
      · right; left; exact Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨2, by omega⟩ from Fin.ext h, hy2]))
      · right; right; exact Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨4, by omega⟩ from Fin.ext h, hy4]))
    have hcard_ge : 3 ≤ (N1 ∩ onY).card := by
      have hsub2 : N1 ⊆ out1 ∪ (N1 ∩ onY) := fun y hy => by
        rw [Finset.mem_union]; by_cases h : y ∈ onY
        · exact Or.inr (Finset.mem_inter.mpr ⟨hy, h⟩)
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨hy, h⟩)
      have h1 := Finset.card_le_card hsub2
      have h2 := Finset.card_union_le out1 (N1 ∩ onY)
      change 5 ≤ N1.card at hd1; omega
    have hcard_le : ({y0, y2, y4} : Finset (Fin 12)).card ≤ 3 := by
      calc ({y0, y2, y4} : Finset (Fin 12)).card ≤ ({y2, y4} : Finset (Fin 12)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({y4} : Finset (Fin 12)).card + 1 + 1 := by linarith [Finset.card_insert_le y2 {y4}]
        _ = 3 := by simp
    have hEq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hm2 : y2 ∈ N1 ∩ onY := by rw [hEq]; simp
    have hm4 : y4 ∈ N1 ∩ onY := by rw [hEq]; simp
    exact ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hm2).1).1,
      (Finset.mem_filter.mp (Finset.mem_inter.mp hm4).1).1,
      (Finset.mem_filter.mp (Finset.mem_inter.mp hm4).1).2⟩
  have h13_hits_all : y10 ∈ SY ∧ y12 ∈ SY ∧ G.Adj (Sum.inl x13) (Sum.inr y10) := by
    let N2 := SY.filter fun y => G.Adj (Sum.inl x13) (Sum.inr y)
    have hsub : N2 ∩ onY ⊆ {y10, y12, y14} := by
      intro y hy
      obtain ⟨hyN, hyO⟩ := Finset.mem_inter.mp hy
      obtain ⟨i, hfi⟩ := (Finset.mem_filter.mp hyO).2
      have hi := hok2 i y hfi (Finset.mem_filter.mp hyN).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      rcases hi with h | h | h
      · left; exact Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨10, by omega⟩ from Fin.ext h, hy10]))
      · right; left; exact Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨12, by omega⟩ from Fin.ext h, hy12]))
      · right; right; exact Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨14, by omega⟩ from Fin.ext h, hf14]))
    have hcard_ge : 3 ≤ (N2 ∩ onY).card := by
      have hsub2 : N2 ⊆ out2 ∪ (N2 ∩ onY) := fun y hy => by
        rw [Finset.mem_union]; by_cases h : y ∈ onY
        · exact Or.inr (Finset.mem_inter.mpr ⟨hy, h⟩)
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨hy, h⟩)
      have h1 := Finset.card_le_card hsub2
      have h2 := Finset.card_union_le out2 (N2 ∩ onY)
      change 5 ≤ N2.card at hd13; omega
    have hcard_le : ({y10, y12, y14} : Finset (Fin 12)).card ≤ 3 := by
      calc ({y10, y12, y14} : Finset (Fin 12)).card ≤ ({y12, y14} : Finset (Fin 12)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({y14} : Finset (Fin 12)).card + 1 + 1 := by linarith [Finset.card_insert_le y12 {y14}]
        _ = 3 := by simp
    have hEq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hm10 : y10 ∈ N2 ∩ onY := by rw [hEq]; simp
    have hm12 : y12 ∈ N2 ∩ onY := by rw [hEq]; simp
    exact ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hm10).1).1,
      (Finset.mem_filter.mp (Finset.mem_inter.mp hm12).1).1,
      (Finset.mem_filter.mp (Finset.mem_inter.mp hm10).1).2⟩
  have hSY_ge10 : 10 ≤ SY.card := by
    -- Only `y6` and `y8` can lie outside `SY`!
    have hsub : SYᶜ ⊆ {y6, y8} := by
      intro y hy; rw [Finset.mem_compl] at hy
      have hmem : y ∈ (onY ∪ out1) ∪ out2 := by rw [hunivY]; exact Finset.mem_univ y
      rcases Finset.mem_union.mp hmem with h12 | h3
      · rcases Finset.mem_union.mp h12 with hon | ho1
        · obtain ⟨i, hfi⟩ := (Finset.mem_filter.mp hon).2
          have hiev : i.val % 2 = 0 := by
            by_contra h; obtain ⟨x, hx⟩ := hodd i.val (by omega) (by omega)
            have : (⟨i.val, by omega⟩ : Fin 15) = i := Fin.ext rfl; rw [this, hfi] at hx; cases hx
          have hlt := i.isLt
          have hcases : i.val = 0 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 8 ∨ i.val = 10 ∨ i.val = 12 ∨ i.val = 14 := by omega
          rcases hcases with h | h | h | h | h | h | h | h
          · exact absurd (Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨0, by omega⟩ from Fin.ext h, hf0])) ▸ hy0SY) hy
          · exact absurd (Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨2, by omega⟩ from Fin.ext h, hy2])) ▸ h1_hits_all.1) hy
          · exact absurd (Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨4, by omega⟩ from Fin.ext h, hy4])) ▸ h1_hits_all.2.1) hy
          · simp [Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨6, by omega⟩ from Fin.ext h, hy6]))]
          · simp [Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨8, by omega⟩ from Fin.ext h, hy8]))]
          · exact absurd (Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨10, by omega⟩ from Fin.ext h, hy10])) ▸ h13_hits_all.1) hy
          · exact absurd (Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨12, by omega⟩ from Fin.ext h, hy12])) ▸ h13_hits_all.2.1) hy
          · exact absurd (Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨14, by omega⟩ from Fin.ext h, hf14])) ▸ hy14SY) hy
        · exact absurd (Finset.mem_filter.mp (Finset.mem_sdiff.mp ho1).1).1 hy
      · exact absurd (Finset.mem_filter.mp (Finset.mem_sdiff.mp h3).1).1 hy
    have hle := Finset.card_le_card hsub
    have h2 : ({y6, y8} : Finset (Fin 12)).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_compl, Fintype.card_fin] at hle; omega
  have hSA_on_path := bip_m7_P1_no_xout G hbip hno SA SY hmdA f hfinj hfadj
    (fun g hg h0 h15 ha => hmax14 g hg (by cases h : g ⟨0, by omega⟩ <;> simp_all) (by cases h : g ⟨15, by omega⟩ <;> simp_all) ha)
    hf0 hy2 hy4 hy6 hy8 hy10 hy12 hf14 hy0SY hy14SY h03 h09 h145 hf1 hf3 hf5 hf7 hf9 hf11 hf13
    hunivY
  have hx7_not := bip_m7_P1_no_x7 G hbip hno SA SY hmdA f hfinj hfadj
    hf0 hy6 hy8 h03 h09 h145 h149 h1411 hf1 hf7 hf13 hunivY
  -- Degree bounds `degA SY x1 <= 5`, `degA SY x3 <= 5`, `degA SY x11 <= 5`, `degA SY x13 <= 5`!
  have hd_x1 : degA G SY x1 ≤ 5 := by
    have hsub : (SY.filter fun y => G.Adj (Sum.inl x1) (Sum.inr y)) ⊆ out1 ∪ {y0, y2, y4} := by
      intro y hy; rw [Finset.mem_union]
      by_cases h : y ∈ onY
      · right; obtain ⟨i, hfi⟩ := (Finset.mem_filter.mp h).2
        have hi := hok1 i y hfi (Finset.mem_filter.mp hy).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
        rcases hi with h' | h' | h'
        · left; exact Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨0, by omega⟩ from Fin.ext h', hf0]))
        · right; left; exact Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨2, by omega⟩ from Fin.ext h', hy2]))
        · right; right; exact Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨4, by omega⟩ from Fin.ext h', hy4]))
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hy, h⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le out1 {y0, y2, y4}
    have h3 : ({y0, y2, y4} : Finset (Fin 12)).card ≤ 3 := by
      calc ({y0, y2, y4} : Finset (Fin 12)).card ≤ ({y2, y4} : Finset (Fin 12)).card + 1 := Finset.card_insert_le _ _
        _ ≤ 2 + 1 := by linarith [Finset.card_le_two (a := y2) (b := y4)]
        _ = 3 := rfl
    unfold degA; omega
  have hd_x13 : degA G SY x13 ≤ 5 := by
    have hsub : (SY.filter fun y => G.Adj (Sum.inl x13) (Sum.inr y)) ⊆ out2 ∪ {y10, y12, y14} := by
      intro y hy; rw [Finset.mem_union]
      by_cases h : y ∈ onY
      · right; obtain ⟨i, hfi⟩ := (Finset.mem_filter.mp h).2
        have hi := hok2 i y hfi (Finset.mem_filter.mp hy).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
        rcases hi with h' | h' | h'
        · left; exact Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨10, by omega⟩ from Fin.ext h', hy10]))
        · right; left; exact Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨12, by omega⟩ from Fin.ext h', hy12]))
        · right; right; exact Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨14, by omega⟩ from Fin.ext h', hf14]))
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hy, h⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le out2 {y10, y12, y14}
    have h3 : ({y10, y12, y14} : Finset (Fin 12)).card ≤ 3 := by
      calc ({y10, y12, y14} : Finset (Fin 12)).card ≤ ({y12, y14} : Finset (Fin 12)).card + 1 := Finset.card_insert_le _ _
        _ ≤ 2 + 1 := by linarith [Finset.card_le_two (a := y12) (b := y14)]
        _ = 3 := rfl
    unfold degA; omega
  -- Helper for `x3` and (by reversal!) `x11`: `degA SY x3 <= 5` and `degA SY x11 <= 5`!
  have h3_ok : ∀ (g : Fin 15 → Fin 12 ⊕ Fin 12), Function.Injective g →
      (∀ t : Fin 14, G.Adj (g t.castSucc) (g t.succ)) →
      G.Adj (g ⟨0, by omega⟩) (g ⟨5, by omega⟩) → G.Adj (g ⟨0, by omega⟩) (g ⟨9, by omega⟩) →
      G.Adj (g ⟨14, by omega⟩) (g ⟨5, by omega⟩) → G.Adj (g ⟨14, by omega⟩) (g ⟨11, by omega⟩) →
      ∀ (i : Fin 15), i.val % 2 = 0 → G.Adj (g ⟨3, by omega⟩) (g i) → i.val ∈ ({0, 2, 4} : Finset ℕ) := by
    intro g hgi hga g05 g09 g145 g1411 i hiev hadj; have hilt := i.isLt
    have hc : i.val = 0 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 8 ∨ i.val = 10 ∨ i.val = 12 ∨ i.val = 14 := by omega
    rcases hc with h | h | h | h | h | h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
    · exfalso; have h3e : G.Adj (g ⟨3, by omega⟩) (g ⟨6, by omega⟩) := by have hi_eq : (⟨6, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hi_eq]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list g hgi hga [(0, 5), (14, 5), (3, 6)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl | rfl
          · exact ⟨by omega, by omega, g05⟩
          · exact ⟨by omega, by omega, g145⟩
          · exact ⟨by omega, by omega, h3e⟩)
        [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 5] (by decide))
    · exfalso; have h3e : G.Adj (g ⟨3, by omega⟩) (g ⟨8, by omega⟩) := by have hi_eq : (⟨8, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hi_eq]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list g hgi hga [(0, 9), (14, 5), (3, 8)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl | rfl
          · exact ⟨by omega, by omega, g09⟩
          · exact ⟨by omega, by omega, g145⟩
          · exact ⟨by omega, by omega, h3e⟩)
        [0, 1, 2, 3, 8, 7, 6, 5, 14, 13, 12, 11, 10, 9] (by decide))
    · exfalso; have h3e : G.Adj (g ⟨3, by omega⟩) (g ⟨10, by omega⟩) := by have hi_eq : (⟨10, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hi_eq]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list g hgi hga [(0, 9), (14, 5), (3, 10)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl | rfl
          · exact ⟨by omega, by omega, g09⟩
          · exact ⟨by omega, by omega, g145⟩
          · exact ⟨by omega, by omega, h3e⟩)
        [0, 1, 2, 3, 10, 11, 12, 13, 14, 5, 6, 7, 8, 9] (by decide))
    · exfalso; have h3e : G.Adj (g ⟨3, by omega⟩) (g ⟨12, by omega⟩) := by have hi_eq : (⟨12, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hi_eq]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list g hgi hga [(0, 5), (14, 11), (3, 12)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl | rfl
          · exact ⟨by omega, by omega, g05⟩
          · exact ⟨by omega, by omega, g1411⟩
          · exact ⟨by omega, by omega, h3e⟩)
        [0, 1, 2, 3, 12, 13, 14, 11, 10, 9, 8, 7, 6, 5] (by decide))
    · exfalso; have h3e : G.Adj (g ⟨3, by omega⟩) (g ⟨14, by omega⟩) := by have hi_eq : (⟨14, by omega⟩ : Fin _) = i := Fin.ext h.symm; rw [hi_eq]; exact hadj
      exact hno 14 le_rfl (cycle_of_path_list g hgi hga [(0, 5), (3, 14)]
        (fun p hp => by
          simp at hp; rcases hp with rfl | rfl
          · exact ⟨by omega, by omega, g05⟩
          · exact ⟨by omega, by omega, h3e⟩)
        [0, 1, 2, 3, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5] (by decide))
  have hd_x3 : degA G SY x3 ≤ 5 := by
    have hsub : (SY.filter fun y => G.Adj (Sum.inl x3) (Sum.inr y)) ⊆ out1 ∪ {y0, y2, y4} := by
      intro y hy; rw [Finset.mem_union]
      have hadj := (Finset.mem_filter.mp hy).2
      have hmem : y ∈ (onY ∪ out1) ∪ out2 := by rw [hunivY]; exact Finset.mem_univ y
      rcases Finset.mem_union.mp hmem with h12 | ho2
      · rcases Finset.mem_union.mp h12 with hon | ho1
        · right; obtain ⟨i, hfi⟩ := (Finset.mem_filter.mp hon).2
          have hiev : i.val % 2 = 0 := by
            by_contra h; obtain ⟨x, hx⟩ := hodd i.val (by omega) (by omega)
            have : (⟨i.val, by omega⟩ : Fin 15) = i := Fin.ext rfl; rw [this, hfi] at hx; cases hx
          have hi := h3_ok f hfinj hfadj h05 h09 h145 h1411 i hiev (by rw [hf3, hfi]; exact hadj)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
          rcases hi with h' | h' | h'
          · left; exact Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨0, by omega⟩ from Fin.ext h', hf0]))
          · right; left; exact Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨2, by omega⟩ from Fin.ext h', hy2]))
          · right; right; exact Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨4, by omega⟩ from Fin.ext h', hy4]))
        · exact Or.inl ho1
      · exfalso
        have hy_out : ∀ i : Fin 15, f i ≠ Sum.inr y := fun i hi =>
          (Finset.mem_sdiff.mp ho2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ y, i, hi⟩)
        have hy13 : G.Adj (Sum.inr y) (f ⟨13, by omega⟩) := by rw [hf13]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp ho2).1).2.symm
        have hy3 : G.Adj (Sum.inr y) (f ⟨3, by omega⟩) := by rw [hf3]; exact hadj.symm
        exact hno 14 le_rfl (cycle_of_path_list_ext f hfinj hfadj (Sum.inr y) hy_out
          [(0, 5)] (fun p hp => by simp at hp; subst hp; exact ⟨by omega, by omega, h05⟩)
          [3, 13] (fun t ht => by
                    simp at ht; rcases ht with rfl | rfl
                    · exact ⟨by omega, hy3⟩
                    · exact ⟨by omega, hy13⟩)
          [0, 1, 2, 3, 15, 13, 12, 11, 10, 9, 8, 7, 6, 5] (by decide))
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le out1 {y0, y2, y4}
    have h3 : ({y0, y2, y4} : Finset (Fin 12)).card ≤ 3 := by
      calc ({y0, y2, y4} : Finset (Fin 12)).card ≤ ({y2, y4} : Finset (Fin 12)).card + 1 := Finset.card_insert_le _ _
        _ ≤ 2 + 1 := by linarith [Finset.card_le_two (a := y2) (b := y4)]
        _ = 3 := rfl
    unfold degA; omega
  have hd_x11 : degA G SY x11 ≤ 5 := by
    have hsub : (SY.filter fun y => G.Adj (Sum.inl x11) (Sum.inr y)) ⊆ out2 ∪ {y10, y12, y14} := by
      intro y hy; rw [Finset.mem_union]
      have hadj := (Finset.mem_filter.mp hy).2
      have hmem : y ∈ (onY ∪ out1) ∪ out2 := by rw [hunivY]; exact Finset.mem_univ y
      rcases Finset.mem_union.mp hmem with h12 | ho2
      · rcases Finset.mem_union.mp h12 with hon | ho1
        · right; obtain ⟨i, hfi⟩ := (Finset.mem_filter.mp hon).2
          have hiev : i.val % 2 = 0 := by
            by_contra h; obtain ⟨x, hx⟩ := hodd i.val (by omega) (by omega)
            have : (⟨i.val, by omega⟩ : Fin 15) = i := Fin.ext rfl; rw [this, hfi] at hx; cases hx
          have hi := h3_ok (revPath f) (revPath_injective hfinj) (revPath_adj hfadj)
            (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact h149)
            (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact h145)
            (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact h09)
            (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact h03)
            ⟨14 - i.val, by omega⟩ (by dsimp; omega)
            (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; have : (⟨14 - (14 - i.val), by omega⟩ : Fin 15) = i := Fin.ext (by dsimp; omega); rw [this, hf11, hfi]; exact hadj)
          have hilt := i.isLt
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
          rcases hi with h' | h' | h'
          · right; right; exact Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨14, by omega⟩ from Fin.ext (by dsimp; omega), hf14]))
          · right; left; exact Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨12, by omega⟩ from Fin.ext (by dsimp; omega), hy12]))
          · left; exact Sum.inr.inj (hfi.symm.trans (by rw [show i = ⟨10, by omega⟩ from Fin.ext (by dsimp; omega), hy10]))
        · exfalso
          have hy_out : ∀ i : Fin 15, f i ≠ Sum.inr y := fun i hi =>
            (Finset.mem_sdiff.mp ho1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ y, i, hi⟩)
          have hy1 : G.Adj (Sum.inr y) (revPath f ⟨13, by omega⟩) := by
            rw [revPath_apply_val _ _ (by omega), hf1]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp ho1).1).2.symm
          have hy11 : G.Adj (Sum.inr y) (revPath f ⟨3, by omega⟩) := by
            rw [revPath_apply_val _ _ (by omega), hf11]; exact hadj.symm
          exact hno 14 le_rfl (cycle_of_path_list_ext (revPath f) (revPath_injective hfinj) (revPath_adj hfadj) (Sum.inr y)
            (fun i hi => hy_out i.rev (by simpa [revPath] using hi))
            [(0, 5)] (fun p hp => by simp at hp; subst hp; exact ⟨by omega, by omega, by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact h149⟩)
            [3, 13] (fun t ht => by
                      simp at ht; rcases ht with rfl | rfl
                      · exact ⟨by omega, hy11⟩
                      · exact ⟨by omega, hy1⟩)
            [0, 1, 2, 3, 15, 13, 12, 11, 10, 9, 8, 7, 6, 5] (by decide))
      · exact Or.inl ho2
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le out2 {y10, y12, y14}
    have h3 : ({y10, y12, y14} : Finset (Fin 12)).card ≤ 3 := by
      calc ({y10, y12, y14} : Finset (Fin 12)).card ≤ ({y12, y14} : Finset (Fin 12)).card + 1 := Finset.card_insert_le _ _
        _ ≤ 2 + 1 := by linarith [Finset.card_le_two (a := y12) (b := y14)]
        _ = 3 := rfl
    unfold degA; omega
  -- Final sum: `SA ⊆ {x1, x3, x5, x9, x11, x13}` -> `bipEdgesSub G SA SY + 4 * (12 - SA.card) <= 68`!
  have hSA_sub6 : SA ⊆ {x1, x3, x5, x9, x11, x13} := by
    intro x hx; have h7 := hSA_on_path x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at h7 ⊢
    rcases h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd hx hx7_not
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hsum_deg : bipEdgesSub G SA SY + 4 * (12 - SA.card) ≤ 68 := by
    rw [bipEdgesSub_eq_sum_degA]
    -- Every `x ∈ SA` has `degA SY x <= w x` where `w` is `5` on `{x1, x3, x11, x13}` and `12` on `{x5, x9}`,
    -- and every `x ∈ {x1, x3, x5, x9, x11, x13} \ SA` contributes `4 <= w x`!
    -- Even simpler: `∑ x ∈ SA, (degA SY x - 4) <= ∑ x ∈ {x1, x3, x5, x9, x11, x13}, (w x - 4) = 1 + 1 + 8 + 8 + 1 + 1 = 20`!
    -- So `∑ x ∈ SA, degA SY x <= 4 * SA.card + 20`, giving `bipEdgesSub + 4 * (12 - SA.card) <= 48 + 20 = 68`!!
    have hSA_le12 : SA.card ≤ 12 := by calc SA.card ≤ (Finset.univ : Finset (Fin 12)).card := Finset.card_le_univ _
                                           _ = 12 := by simp
    let w : Fin 12 → ℕ := fun x => if x = x5 ∨ x = x9 then 12 else 5
    have hdeg_le_w : ∀ x ∈ SA, degA G SY x ≤ w x := by
      intro x hx; dsimp only [w]
      split_ifs with h59
      · calc degA G SY x ≤ SY.card := Finset.card_filter_le _ _
          _ ≤ (Finset.univ : Finset (Fin 12)).card := Finset.card_le_univ _
          _ = 12 := by simp
      · have h6 := hSA_sub6 hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h6
        rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hd_x1
        · exact hd_x3
        · exact absurd (Or.inl rfl) h59
        · exact absurd (Or.inr rfl) h59
        · exact hd_x11
        · exact hd_x13
    have hsum_ex : ∑ x ∈ SA, (degA G SY x - 4) ≤ ∑ x ∈ ({x1, x3, x5, x9, x11, x13} : Finset (Fin 12)), (w x - 4) := by
      calc ∑ x ∈ SA, (degA G SY x - 4)
          ≤ ∑ x ∈ SA, (w x - 4) := Finset.sum_le_sum (fun x hx => Nat.sub_le_sub_right (hdeg_le_w x hx) 4)
        _ ≤ ∑ x ∈ ({x1, x3, x5, x9, x11, x13} : Finset (Fin 12)), (w x - 4) :=
            Finset.sum_le_sum_of_subset hSA_sub6
    have hw_sum : ∑ x ∈ ({x1, x3, x5, x9, x11, x13} : Finset (Fin 12)), (w x - 4) ≤ 20 := by
      have hne : ∀ u v : Fin 15, u ≠ v → f u ≠ f v := fun u v huv h => huv (hfinj h)
      have h59 : x5 ≠ x9 := fun h => hne ⟨5, by omega⟩ ⟨9, by omega⟩ (by intro h; have := Fin.mk.inj h; omega) (by rw [hf5, hf9, h])
      have h1_5 : x1 ≠ x5 := fun h => hne ⟨1, by omega⟩ ⟨5, by omega⟩ (by intro h; have := Fin.mk.inj h; omega) (by rw [hf1, hf5, h])
      have h1_9 : x1 ≠ x9 := fun h => hne ⟨1, by omega⟩ ⟨9, by omega⟩ (by intro h; have := Fin.mk.inj h; omega) (by rw [hf1, hf9, h])
      have h3_5 : x3 ≠ x5 := fun h => hne ⟨3, by omega⟩ ⟨5, by omega⟩ (by intro h; have := Fin.mk.inj h; omega) (by rw [hf3, hf5, h])
      have h3_9 : x3 ≠ x9 := fun h => hne ⟨3, by omega⟩ ⟨9, by omega⟩ (by intro h; have := Fin.mk.inj h; omega) (by rw [hf3, hf9, h])
      have h11_5 : x11 ≠ x5 := fun h => hne ⟨11, by omega⟩ ⟨5, by omega⟩ (by intro h; have := Fin.mk.inj h; omega) (by rw [hf11, hf5, h])
      have h11_9 : x11 ≠ x9 := fun h => hne ⟨11, by omega⟩ ⟨9, by omega⟩ (by intro h; have := Fin.mk.inj h; omega) (by rw [hf11, hf9, h])
      have h13_5 : x13 ≠ x5 := fun h => hne ⟨13, by omega⟩ ⟨5, by omega⟩ (by intro h; have := Fin.mk.inj h; omega) (by rw [hf13, hf5, h])
      have h13_9 : x13 ≠ x9 := fun h => hne ⟨13, by omega⟩ ⟨9, by omega⟩ (by intro h; have := Fin.mk.inj h; omega) (by rw [hf13, hf9, h])
      calc ∑ x ∈ ({x1, x3, x5, x9, x11, x13} : Finset (Fin 12)), (w x - 4)
          ≤ (w x1 - 4) + ((w x3 - 4) + ((w x5 - 4) + ((w x9 - 4) + ((w x11 - 4) + (w x13 - 4))))) := by

            calc ∑ x ∈ insert x1 {x3, x5, x9, x11, x13}, (w x - 4)
                ≤ (w x1 - 4) + ∑ x ∈ ({x3, x5, x9, x11, x13} : Finset (Fin 12)), (w x - 4) := by
                  by_cases hm : x1 ∈ ({x3, x5, x9, x11, x13} : Finset (Fin 12))
                  · rw [Finset.insert_eq_of_mem hm]; omega
                  · rw [Finset.sum_insert hm]
              _ ≤ (w x1 - 4) + ((w x3 - 4) + ∑ x ∈ ({x5, x9, x11, x13} : Finset (Fin 12)), (w x - 4)) := by
                  by_cases hm : x3 ∈ ({x5, x9, x11, x13} : Finset (Fin 12))
                  · rw [Finset.insert_eq_of_mem hm]; omega
                  · rw [Finset.sum_insert hm]
              _ ≤ (w x1 - 4) + ((w x3 - 4) + ((w x5 - 4) + ∑ x ∈ ({x9, x11, x13} : Finset (Fin 12)), (w x - 4))) := by
                  by_cases hm : x5 ∈ ({x9, x11, x13} : Finset (Fin 12))
                  · rw [Finset.insert_eq_of_mem hm]; omega
                  · rw [Finset.sum_insert hm]
              _ ≤ (w x1 - 4) + ((w x3 - 4) + ((w x5 - 4) + ((w x9 - 4) + ∑ x ∈ ({x11, x13} : Finset (Fin 12)), (w x - 4)))) := by
                  by_cases hm : x9 ∈ ({x11, x13} : Finset (Fin 12))
                  · rw [Finset.insert_eq_of_mem hm]; omega
                  · rw [Finset.sum_insert hm]
              _ ≤ (w x1 - 4) + ((w x3 - 4) + ((w x5 - 4) + ((w x9 - 4) + ((w x11 - 4) + (w x13 - 4))))) := by
                  by_cases hm : x11 ∈ ({x13} : Finset (Fin 12))
                  · rw [Finset.insert_eq_of_mem hm, Finset.sum_singleton]; omega
                  · rw [Finset.sum_insert hm, Finset.sum_singleton]
        _ = 20 := by
            simp only [w, if_neg (not_or.mpr ⟨h1_5, h1_9⟩), if_neg (not_or.mpr ⟨h3_5, h3_9⟩),
              if_pos (Or.inl rfl : x5 = x5 ∨ x5 = x9), if_pos (Or.inr rfl : x9 = x5 ∨ x9 = x9),
              if_neg (not_or.mpr ⟨h11_5, h11_9⟩), if_neg (not_or.mpr ⟨h13_5, h13_9⟩)]
    have hsum_add : ∑ x ∈ SA, degA G SY x = ∑ x ∈ SA, (degA G SY x - 4) + 4 * SA.card := by
      have h1 : ∑ x ∈ SA, degA G SY x = ∑ x ∈ SA, ((degA G SY x - 4) + 4) :=
        Finset.sum_congr rfl (fun x hx => by have := hmdA x hx; omega)
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]; ring
    omega
  omega

/-- **Complete Proof of All 5 Balanced Pairs (`(5,6,6), (5,7,7), (5,8,8), (7,11,11), (7,12,12)`):** -/
theorem bip_five_balanced_pairs {a m : ℕ}
    (hm57 : (m = 5 ∧ (a = 6 ∨ a = 7 ∨ a = 8)) ∨ (m = 7 ∧ (a = 11 ∨ a = 12)))
    (G : SimpleGraph (Fin a ⊕ Fin a)) (hbip : IsBip G) (h2c : IsTwoConnected G)
    (hno : ∀ c : ℕ, 2 * m ≤ c → ¬ (cycleGraph c ⊑ G))
    (hsat : ∀ (u : Fin a) (v : Fin a), ¬ G.Adj (Sum.inl u) (Sum.inr v) →
      ∃ L : ℕ, 2 * m - 1 ≤ L ∧ ∃ f : Fin (L + 1) → Fin a ⊕ Fin a,
        Function.Injective f ∧ f 0 = Sum.inl u ∧ f (Fin.last L) = Sum.inr v ∧
        ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ)) :
    bipEdges G ≤ (m - 1) * a + a - (m - 1) := by
  have hm : 5 ≤ m := by rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  set α := (m + 1) / 2
  set β := (m - 1) / 2
  obtain ⟨SA, SY, hSAge, hSYge, hed, houtA, houtY, hcore, _⟩ :=
    bip_disintegrate G α β β α (by rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
      (by rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
  have hSAle : SA.card ≤ a := by calc SA.card ≤ (Finset.univ : Finset (Fin a)).card := Finset.card_le_univ _
                                      _ = a := by simp
  have hSYle : SY.card ≤ a := by calc SY.card ≤ (Finset.univ : Finset (Fin a)).card := Finset.card_le_univ _
                                      _ = a := by simp
  rcases hcore with (hSAeq | hSYeq) | ⟨hmdA, hmdY⟩
  · -- Floor `SA.card = β`: `bipEdges G <= β * SY.card + α * (a - β) + β * (a - SY.card) = (α + β) * a - α * β`!
    have hmul := bipEdgesSub_le_mul G SA SY
    rw [hSAeq] at hmul hed
    rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · have hα : α = 3 := by omega
      have hβ : β = 2 := by omega
      rw [hβ] at hmul; rw [hα, hβ] at hed; omega
    · have hα : α = 4 := by omega
      have hβ : β = 3 := by omega
      rw [hβ] at hmul; rw [hα, hβ] at hed; omega
  · -- Floor `SY.card = α`: `bipEdges G <= SA.card * α + α * (a - SA.card) + β * (a - α) = (α + β) * a - α * β`!
    have hmul := bipEdgesSub_le_mul G SA SY
    rw [hSYeq] at hmul hed
    rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · have hα : α = 3 := by omega
      have hβ : β = 2 := by omega
      rw [hα] at hmul; rw [hα, hβ] at hed; omega
    · have hα : α = 4 := by omega
      have hβ : β = 3 := by omega
      rw [hα] at hmul; rw [hα, hβ] at hed; omega
  · -- Non-floor `(α, β)`-core `H = (SA, SY)`: `SA.card >= β + 1`, `SY.card >= α + 1`!
    have hSA_lb : β + 1 ≤ SA.card := by
      have hne : SY.Nonempty := Finset.card_pos.mp (by rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
      obtain ⟨y, hy⟩ := hne
      have hd := hmdY y hy; have hle : degY G SA y ≤ SA.card := Finset.card_filter_le _ _; omega
    have hSY_lb : α + 1 ≤ SY.card := by
      have hne : SA.Nonempty := Finset.card_pos.mp (by rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
      obtain ⟨x, hx⟩ := hne
      have hd := hmdA x hx; have hle : degA G SY x ≤ SY.card := Finset.card_filter_le _ _; omega
    by_cases hcomp : ∀ x ∈ SA, ∀ y ∈ SY, G.Adj (Sum.inl x) (Sum.inr y)
    · -- Complete bipartite core `K_{s, r}`!
      by_cases hs_big : α + 1 ≤ SA.card
      · exact bip_complete_core_ge_m2 hm (by rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega) le_rfl
          G hbip h2c hno hsat SA SY hcomp (by rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
          (by rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
          (fun x hx => by have := houtA x hx; omega) (fun y hy => by have := houtY y hy; omega)
      · have hs_eq : SA.card = (m + 1) / 2 := by rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
        by_cases hr_small : (m = 5 ∧ SY.card ≤ 5) ∨ (m = 7 ∧ SY.card ≤ 10)
        · have hmul := bipEdgesSub_le_mul G SA SY
          rcases hr_small with ⟨rfl, hr5⟩ | ⟨rfl, hr10⟩
          · have hα : α = 3 := by omega
            have hβ : β = 2 := by omega
            have hA3 : SA.card = 3 := by omega
            rw [hA3] at hmul hed; rw [hα, hβ] at hed; omega
          · have hα : α = 4 := by omega
            have hβ : β = 3 := by omega
            have hA4 : SA.card = 4 := by omega
            rw [hA4] at hmul hed; rw [hα, hβ] at hed; omega
        · exact bip_K_small_side_m5_m7 hm57 G hbip h2c hno hsat SA SY hcomp hs_eq
            ⟨fun h5 => by rcases hm57 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega,
             fun h7 => by rcases hm57 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩
            (fun x hx => by have := houtA x hx; rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
            (fun y hy => by have := houtY y hy; rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
    · -- Non-complete `(α, β)`-core `H = (SA, SY)`: take longest `(H, H)`-path!
      push Not at hcomp
      obtain ⟨u0, hu0, v0, hv0, hnuv0⟩ := hcomp
      let inH : Fin a ⊕ Fin a → Prop := fun | Sum.inl x => x ∈ SA | Sum.inr y => y ∈ SY
      let HasHPath : ℕ → Prop := fun L =>
        ∃ f : Fin (L + 1) → Fin a ⊕ Fin a, Function.Injective f ∧
          inH (f ⟨0, by omega⟩) ∧ inH (f ⟨L, by omega⟩) ∧
          ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ)
      have hle_n : ∀ L, HasHPath L → L < a + a := by
        intro L ⟨f, hfinj, _, _, _⟩
        have h := Fintype.card_le_of_injective f hfinj; simp only [Fintype.card_fin, Fintype.card_sum] at h; omega
      obtain ⟨L0, hL0, f0, hf0i, hf00, hf0l, hf0a⟩ := hsat u0 v0 hnuv0
      have hex0 : HasHPath L0 := ⟨f0, hf0i, by simpa [hf00] using hu0,
        by change inH (f0 (Fin.last L0)); rw [hf0l]; exact hv0, hf0a⟩
      let SP := (Finset.range (a + a)).filter HasHPath
      have hSPne : SP.Nonempty := ⟨L0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hle_n L0 hex0), hex0⟩⟩
      obtain ⟨L, hLge, hLmem, hLmax⟩ :
          ∃ L, 2 * m - 1 ≤ L ∧ HasHPath L ∧ (∀ L', HasHPath L' → L' ≤ L) :=
        ⟨SP.max' hSPne,
         by have := Finset.le_max' SP L0 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hle_n L0 hex0), hex0⟩); omega,
         (Finset.mem_filter.mp (Finset.max'_mem SP hSPne)).2,
         fun L' hL' => Finset.le_max' SP L' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hle_n L' hL'), hL'⟩)⟩
      obtain ⟨f, hfinj, hf0H, hfLH, hfadj⟩ := hLmem
      by_cases h0L : G.Adj (f ⟨0, by omega⟩) (f ⟨L, by omega⟩)
      · exact absurd (by have hcyc := cycleGraph_of_path_chord f hfinj hfadj (a := 0) (b := L) (by omega) le_rfl h0L; simpa using hcyc)
          (hno (L + 1) (by omega))
      · have hN0_on : ∀ w, inH w → G.Adj (f ⟨0, by omega⟩) w → ∃ i : Fin (L + 1), f i = w := by
          intro w hwH hadj; by_contra hnot; push Not at hnot
          let f' : Fin (L + 1 + 1) → Fin a ⊕ Fin a := fun j => if h : j.val = 0 then w else f ⟨j.val - 1, by have := j.isLt; omega⟩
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
          have := hLmax (L + 1) ⟨f', hf'inj, by dsimp only [f']; rw [dif_pos rfl]; exact hwH,
            by dsimp only [f']; rw [dif_neg (by omega)]; simpa using hfLH, hf'adj⟩; omega
        have hNL_on : ∀ w, inH w → G.Adj (f ⟨L, by omega⟩) w → ∃ i : Fin (L + 1), f i = w := by
          intro w hwH hadj; by_contra hnot; push Not at hnot
          let f' : Fin (L + 1 + 1) → Fin a ⊕ Fin a := fun j => if h : j.val ≤ L then f ⟨j.val, by omega⟩ else w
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
          have := hLmax (L + 1) ⟨f', hf'inj, by dsimp only [f']; rw [dif_pos (by omega)]; exact hf0H,
            by dsimp only [f']; rw [dif_neg (by omega)]; exact hwH, hf'adj⟩; omega
        let Aset := (Finset.Icc 1 L).filter (fun i => ∃ hi : i ≤ L, G.Adj (f ⟨0, by omega⟩) (f ⟨i, by omega⟩))
        let Bset := (Finset.Ico 0 L).filter (fun j => ∃ hj : j < L, G.Adj (f ⟨L, by omega⟩) (f ⟨j, by omega⟩))
        have hAcard : (match f ⟨0, by omega⟩ with | Sum.inl _ => α + 1 | Sum.inr _ => β + 1) ≤ Aset.card := by
          cases h0 : f ⟨0, by omega⟩ with
          | inl x0 =>
            have hdeg := hmdA x0 (by rw [h0] at hf0H; exact hf0H); unfold degA at hdeg
            refine le_trans hdeg (Finset.card_le_card_of_injOn
              (fun y => if h : y ∈ SY ∧ G.Adj (f ⟨0, by omega⟩) (Sum.inr y) then (hN0_on (Sum.inr y) h.1 h.2).choose.val else 0) ?_ ?_)
            · intro y hy; rw [Finset.mem_coe, Finset.mem_filter] at hy
              have hcond : y ∈ SY ∧ G.Adj (f ⟨0, by omega⟩) (Sum.inr y) := ⟨hy.1, by rw [h0]; exact hy.2⟩
              simp only [dif_pos hcond]; set idx := (hN0_on (Sum.inr y) hcond.1 hcond.2).choose
              have hidx_eq : f idx = Sum.inr y := (hN0_on (Sum.inr y) hcond.1 hcond.2).choose_spec
              have hpos : 0 < idx.val := by by_contra h0'; have : idx = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega); rw [this, h0] at hidx_eq; cases hidx_eq
              have hlt := idx.isLt
              refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
              have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl; rw [this, hidx_eq]; exact hcond.2
            · intro y1 hy1 y2 hy2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hy1 hy2
              have h1 : y1 ∈ SY ∧ G.Adj (f ⟨0, by omega⟩) (Sum.inr y1) := ⟨hy1.1, by rw [h0]; exact hy1.2⟩
              have h2 : y2 ∈ SY ∧ G.Adj (f ⟨0, by omega⟩) (Sum.inr y2) := ⟨hy2.1, by rw [h0]; exact hy2.2⟩
              simp only [dif_pos h1, dif_pos h2] at heq
              have hfeq : f (hN0_on (Sum.inr y1) h1.1 h1.2).choose = f (hN0_on (Sum.inr y2) h2.1 h2.2).choose := by congr 1; exact Fin.ext heq
              rw [(hN0_on (Sum.inr y1) h1.1 h1.2).choose_spec, (hN0_on (Sum.inr y2) h2.1 h2.2).choose_spec] at hfeq; injection hfeq
          | inr y0 =>
            have hdeg := hmdY y0 (by rw [h0] at hf0H; exact hf0H); unfold degY at hdeg
            refine le_trans hdeg (Finset.card_le_card_of_injOn
              (fun x => if h : x ∈ SA ∧ G.Adj (f ⟨0, by omega⟩) (Sum.inl x) then (hN0_on (Sum.inl x) h.1 h.2).choose.val else 0) ?_ ?_)
            · intro x hx; rw [Finset.mem_coe, Finset.mem_filter] at hx
              have hcond : x ∈ SA ∧ G.Adj (f ⟨0, by omega⟩) (Sum.inl x) := ⟨hx.1, by rw [h0]; exact hx.2.symm⟩
              simp only [dif_pos hcond]; set idx := (hN0_on (Sum.inl x) hcond.1 hcond.2).choose
              have hidx_eq : f idx = Sum.inl x := (hN0_on (Sum.inl x) hcond.1 hcond.2).choose_spec
              have hpos : 0 < idx.val := by by_contra h0'; have : idx = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega); rw [this, h0] at hidx_eq; cases hidx_eq
              have hlt := idx.isLt
              refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
              have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl; rw [this, hidx_eq]; exact hcond.2
            · intro x1 hx1 x2 hx2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
              have h1 : x1 ∈ SA ∧ G.Adj (f ⟨0, by omega⟩) (Sum.inl x1) := ⟨hx1.1, by rw [h0]; exact hx1.2.symm⟩
              have h2 : x2 ∈ SA ∧ G.Adj (f ⟨0, by omega⟩) (Sum.inl x2) := ⟨hx2.1, by rw [h0]; exact hx2.2.symm⟩
              simp only [dif_pos h1, dif_pos h2] at heq
              have hfeq : f (hN0_on (Sum.inl x1) h1.1 h1.2).choose = f (hN0_on (Sum.inl x2) h2.1 h2.2).choose := by congr 1; exact Fin.ext heq
              rw [(hN0_on (Sum.inl x1) h1.1 h1.2).choose_spec, (hN0_on (Sum.inl x2) h2.1 h2.2).choose_spec] at hfeq; injection hfeq
        have hBcard : (match f ⟨L, by omega⟩ with | Sum.inl _ => α + 1 | Sum.inr _ => β + 1) ≤ Bset.card := by
          cases hL : f ⟨L, by omega⟩ with
          | inl xL =>
            have hdeg := hmdA xL (by rw [hL] at hfLH; exact hfLH); unfold degA at hdeg
            refine le_trans hdeg (Finset.card_le_card_of_injOn
              (fun y => if h : y ∈ SY ∧ G.Adj (f ⟨L, by omega⟩) (Sum.inr y) then (hNL_on (Sum.inr y) h.1 h.2).choose.val else 0) ?_ ?_)
            · intro y hy; rw [Finset.mem_coe, Finset.mem_filter] at hy
              have hcond : y ∈ SY ∧ G.Adj (f ⟨L, by omega⟩) (Sum.inr y) := ⟨hy.1, by rw [hL]; exact hy.2⟩
              simp only [dif_pos hcond]; set idx := (hNL_on (Sum.inr y) hcond.1 hcond.2).choose
              have hidx_eq : f idx = Sum.inr y := (hNL_on (Sum.inr y) hcond.1 hcond.2).choose_spec
              have hlt : idx.val < L := by have h1 := idx.isLt; by_contra hge; have : idx = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega); rw [this, hL] at hidx_eq; cases hidx_eq
              refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, hlt⟩, hlt, ?_⟩
              have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl; rw [this, hidx_eq]; exact hcond.2
            · intro y1 hy1 y2 hy2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hy1 hy2
              have h1 : y1 ∈ SY ∧ G.Adj (f ⟨L, by omega⟩) (Sum.inr y1) := ⟨hy1.1, by rw [hL]; exact hy1.2⟩
              have h2 : y2 ∈ SY ∧ G.Adj (f ⟨L, by omega⟩) (Sum.inr y2) := ⟨hy2.1, by rw [hL]; exact hy2.2⟩
              simp only [dif_pos h1, dif_pos h2] at heq
              have hfeq : f (hNL_on (Sum.inr y1) h1.1 h1.2).choose = f (hNL_on (Sum.inr y2) h2.1 h2.2).choose := by congr 1; exact Fin.ext heq
              rw [(hNL_on (Sum.inr y1) h1.1 h1.2).choose_spec, (hNL_on (Sum.inr y2) h2.1 h2.2).choose_spec] at hfeq; injection hfeq
          | inr yL =>
            have hdeg := hmdY yL (by rw [hL] at hfLH; exact hfLH); unfold degY at hdeg
            refine le_trans hdeg (Finset.card_le_card_of_injOn
              (fun x => if h : x ∈ SA ∧ G.Adj (f ⟨L, by omega⟩) (Sum.inl x) then (hNL_on (Sum.inl x) h.1 h.2).choose.val else 0) ?_ ?_)
            · intro x hx; rw [Finset.mem_coe, Finset.mem_filter] at hx
              have hcond : x ∈ SA ∧ G.Adj (f ⟨L, by omega⟩) (Sum.inl x) := ⟨hx.1, by rw [hL]; exact hx.2.symm⟩
              simp only [dif_pos hcond]; set idx := (hNL_on (Sum.inl x) hcond.1 hcond.2).choose
              have hidx_eq : f idx = Sum.inl x := (hNL_on (Sum.inl x) hcond.1 hcond.2).choose_spec
              have hlt : idx.val < L := by have h1 := idx.isLt; by_contra hge; have : idx = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega); rw [this, hL] at hidx_eq; cases hidx_eq
              refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, hlt⟩, hlt, ?_⟩
              have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl; rw [this, hidx_eq]; exact hcond.2
            · intro x1 hx1 x2 hx2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
              have h1 : x1 ∈ SA ∧ G.Adj (f ⟨L, by omega⟩) (Sum.inl x1) := ⟨hx1.1, by rw [hL]; exact hx1.2.symm⟩
              have h2 : x2 ∈ SA ∧ G.Adj (f ⟨L, by omega⟩) (Sum.inl x2) := ⟨hx2.1, by rw [hL]; exact hx2.2.symm⟩
              simp only [dif_pos h1, dif_pos h2] at heq
              have hfeq : f (hNL_on (Sum.inl x1) h1.1 h1.2).choose = f (hNL_on (Sum.inl x2) h2.1 h2.2).choose := by congr 1; exact Fin.ext heq
              rw [(hNL_on (Sum.inl x1) h1.1 h1.2).choose_spec, (hNL_on (Sum.inl x2) h2.1 h2.2).choose_spec] at hfeq; injection hfeq
        have hparL := bip_path_parity hbip f hfadj L le_rfl
        cases h0 : f ⟨0, by omega⟩ <;> cases hL : f ⟨L, by omega⟩ <;> rw [h0] at hAcard <;> rw [hL] at hBcard <;> simp only at hAcard hBcard
        · -- Both Left: `2 * (α + 1) >= m + 2` -> `bip_dirac_same`!
          have hLeven : L % 2 = 0 := by rw [h0, hL] at hparL; by_contra h; rw [if_neg h] at hparL; cases hparL
          obtain ⟨c, hc, hcyc⟩ := bip_dirac_same G hbip h2c hm hLeven (by omega) f hfinj hfadj Aset Bset
            (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
            (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            (fun i hi => (Finset.mem_filter.mp hi).2) (fun j hj => (Finset.mem_filter.mp hj).2)
            (by rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
          exact absurd hcyc (hno c hc)
        · -- Left, Right: `bip_dirac_opp`!
          have hLodd : L % 2 = 1 := by
            rw [h0, hL] at hparL
            by_cases h : L % 2 = 0
            · rw [if_pos h] at hparL; cases hparL
            · omega
          obtain ⟨c, hc, hcyc⟩ := bip_dirac_opp G hbip h2c hm hLodd hLge f hfinj hfadj Aset Bset
            (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
            (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            (fun i hi => (Finset.mem_filter.mp hi).2) (fun j hj => (Finset.mem_filter.mp hj).2)
            (by rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
          exact absurd hcyc (hno c hc)
        · -- Right, Left: `bip_dirac_opp`!
          have hLodd : L % 2 = 1 := by
            rw [h0, hL] at hparL
            by_cases h : L % 2 = 0
            · rw [if_pos h] at hparL; cases hparL
            · omega
          obtain ⟨c, hc, hcyc⟩ := bip_dirac_opp G hbip h2c hm hLodd hLge f hfinj hfadj Aset Bset
            (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
            (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            (fun i hi => (Finset.mem_filter.mp hi).2) (fun j hj => (Finset.mem_filter.mp hj).2)
            (by rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
          exact absurd hcyc (hno c hc)
        · -- Both Right (`f 0 = inr y0 ∈ SY`, `f L = inr yL ∈ SY`): exact pair dispatch!
          rename_i y0 yL
          have hy0SY : y0 ∈ SY := by rw [h0] at hf0H; exact hf0H
          have hyLSY : yL ∈ SY := by rw [hL] at hfLH; exact hfLH
          have hLeven : L % 2 = 0 := by rw [h0, hL] at hparL; by_contra h; rw [if_neg h] at hparL; cases hparL
          have hsb := bip_same_no_cycle_bound G hbip h2c hm hLeven (by omega) f hfinj hfadj Aset Bset
            (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
            (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            (fun i hi => (Finset.mem_filter.mp hi).2) (fun j hj => (Finset.mem_filter.mp hj).2) hno
          have hsum_eq : Aset.card + Bset.card = m + 1 := by rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
          have hAeq_c : Aset.card = β + 1 := by rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
          have hBeq_c : Bset.card = β + 1 := by rcases hm57 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
          obtain ⟨hLle, hAprop, hBprop, hno_cr, hex⟩ := hsb.2 hsum_eq
          -- Every `i ∈ Aset` has `f i = Sum.inl x` with `x ∈ SA` (since `degY SA y0 >= β + 1 = Aset.card`, injection is surjective!),
          -- and similarly every `j ∈ Bset` has `f j = Sum.inl x` with `x ∈ SA`!
          have hA_in_SA : ∀ i ∈ Aset, ∃ (hiL : i ≤ L) (x : Fin a), f ⟨i, by omega⟩ = Sum.inl x ∧ x ∈ SA := by
            let S0 : Finset ℕ := (SA.filter fun x => G.Adj (Sum.inl x) (Sum.inr y0)).image (fun x =>
              if h : x ∈ SA ∧ G.Adj (f ⟨0, by omega⟩) (Sum.inl x) then (hN0_on (Sum.inl x) h.1 h.2).choose.val else 0)
            have hsub : S0 ⊆ Aset := by
              intro i hi; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
              rw [Finset.mem_filter] at hx
              have hcond : x ∈ SA ∧ G.Adj (f ⟨0, by omega⟩) (Sum.inl x) := ⟨hx.1, by rw [h0]; exact hx.2.symm⟩
              simp only [dif_pos hcond]; set idx := (hN0_on (Sum.inl x) hcond.1 hcond.2).choose
              have hidx_eq : f idx = Sum.inl x := (hN0_on (Sum.inl x) hcond.1 hcond.2).choose_spec
              have hpos : 0 < idx.val := by by_contra h0'; have : idx = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega); rw [this, h0] at hidx_eq; cases hidx_eq
              have hlt := idx.isLt
              refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
              have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl; rw [this, hidx_eq]; exact hcond.2
            have hcard : (SA.filter fun x => G.Adj (Sum.inl x) (Sum.inr y0)).card = S0.card :=
              (Finset.card_image_of_injOn (fun x1 hx1 x2 hx2 heq => by
                rw [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
                have h1 : x1 ∈ SA ∧ G.Adj (f ⟨0, by omega⟩) (Sum.inl x1) := ⟨hx1.1, by rw [h0]; exact hx1.2.symm⟩
                have h2 : x2 ∈ SA ∧ G.Adj (f ⟨0, by omega⟩) (Sum.inl x2) := ⟨hx2.1, by rw [h0]; exact hx2.2.symm⟩
                simp only [dif_pos h1, dif_pos h2] at heq
                have hfeq : f (hN0_on (Sum.inl x1) h1.1 h1.2).choose = f (hN0_on (Sum.inl x2) h2.1 h2.2).choose := by congr 1; exact Fin.ext heq
                rw [(hN0_on (Sum.inl x1) h1.1 h1.2).choose_spec, (hN0_on (Sum.inl x2) h2.1 h2.2).choose_spec] at hfeq; injection hfeq)).symm
            have hdeg := hmdY y0 hy0SY; unfold degY at hdeg
            have hEqA : S0 = Aset := Finset.eq_of_subset_of_card_le hsub (by omega)
            intro i hi; rw [← hEqA] at hi; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
            rw [Finset.mem_filter] at hx
            have hcond : x ∈ SA ∧ G.Adj (f ⟨0, by omega⟩) (Sum.inl x) := ⟨hx.1, by rw [h0]; exact hx.2.symm⟩
            simp only [dif_pos hcond]; set idx := (hN0_on (Sum.inl x) hcond.1 hcond.2).choose
            have hidx_eq : f idx = Sum.inl x := (hN0_on (Sum.inl x) hcond.1 hcond.2).choose_spec
            exact ⟨by have := idx.isLt; omega, x, by have : (⟨idx.val, by have := idx.isLt; omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl; rw [this]; exact hidx_eq, hx.1⟩
          have hB_in_SA : ∀ j ∈ Bset, ∃ (hjL : j < L) (x : Fin a), f ⟨j, by omega⟩ = Sum.inl x ∧ x ∈ SA := by
            let SL : Finset ℕ := (SA.filter fun x => G.Adj (Sum.inl x) (Sum.inr yL)).image (fun x =>
              if h : x ∈ SA ∧ G.Adj (f ⟨L, by omega⟩) (Sum.inl x) then (hNL_on (Sum.inl x) h.1 h.2).choose.val else 0)
            have hsub : SL ⊆ Bset := by
              intro j hj; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
              rw [Finset.mem_filter] at hx
              have hcond : x ∈ SA ∧ G.Adj (f ⟨L, by omega⟩) (Sum.inl x) := ⟨hx.1, by rw [hL]; exact hx.2.symm⟩
              simp only [dif_pos hcond]; set idx := (hNL_on (Sum.inl x) hcond.1 hcond.2).choose
              have hidx_eq : f idx = Sum.inl x := (hNL_on (Sum.inl x) hcond.1 hcond.2).choose_spec
              have hlt : idx.val < L := by have h1 := idx.isLt; by_contra hge; have : idx = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega); rw [this, hL] at hidx_eq; cases hidx_eq
              refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, hlt⟩, hlt, ?_⟩
              have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl; rw [this, hidx_eq]; exact hcond.2
            have hcard : (SA.filter fun x => G.Adj (Sum.inl x) (Sum.inr yL)).card = SL.card :=
              (Finset.card_image_of_injOn (fun x1 hx1 x2 hx2 heq => by
                rw [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
                have h1 : x1 ∈ SA ∧ G.Adj (f ⟨L, by omega⟩) (Sum.inl x1) := ⟨hx1.1, by rw [hL]; exact hx1.2.symm⟩
                have h2 : x2 ∈ SA ∧ G.Adj (f ⟨L, by omega⟩) (Sum.inl x2) := ⟨hx2.1, by rw [hL]; exact hx2.2.symm⟩
                simp only [dif_pos h1, dif_pos h2] at heq
                have hfeq : f (hNL_on (Sum.inl x1) h1.1 h1.2).choose = f (hNL_on (Sum.inl x2) h2.1 h2.2).choose := by congr 1; exact Fin.ext heq
                rw [(hNL_on (Sum.inl x1) h1.1 h1.2).choose_spec, (hNL_on (Sum.inl x2) h2.1 h2.2).choose_spec] at hfeq; injection hfeq)).symm
            have hdeg := hmdY yL hyLSY; unfold degY at hdeg
            have hEqB : SL = Bset := Finset.eq_of_subset_of_card_le hsub (by omega)
            intro j hj; rw [← hEqB] at hj; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
            rw [Finset.mem_filter] at hx
            have hcond : x ∈ SA ∧ G.Adj (f ⟨L, by omega⟩) (Sum.inl x) := ⟨hx.1, by rw [hL]; exact hx.2.symm⟩
            simp only [dif_pos hcond]; set idx := (hNL_on (Sum.inl x) hcond.1 hcond.2).choose
            have hidx_eq : f idx = Sum.inl x := (hNL_on (Sum.inl x) hcond.1 hcond.2).choose_spec
            have hlt : idx.val < L := by have h1 := idx.isLt; by_contra hge; have : idx = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega); rw [this, hL] at hidx_eq; cases hidx_eq
            exact ⟨hlt, x, by have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl; rw [this]; exact hidx_eq, hx.1⟩
          rcases hm57 with ⟨rfl, ha5⟩ | ⟨rfl, ha7⟩
          · -- `m = 5`: `L = 10, Aset = {1, 3, 7}, Bset = {3, 7, 9}`!
            have hA3 : Aset.card = 3 := by omega
            have hB3 : Bset.card = 3 := by omega
            obtain ⟨rfl, hA5, hB5⟩ := m5_escaping_pair hLeven (by omega) (by omega) Aset Bset hA3 hB3
              hAprop hBprop (Finset.filter_subset _ _) (Finset.filter_subset _ _) hno_cr hex
            obtain ⟨_, x1, hf1, hx1⟩ := hA_in_SA 1 (by rw [hA5]; decide)
            obtain ⟨_, x9, hf9, hx9⟩ := hB_in_SA 9 (by rw [hB5]; decide)
            exact absurd (bip_m5_noncomp_kill (by omega) G hbip hno f hfinj hfadj h0
              (Finset.mem_filter.mp (by rw [hA5]; decide : 3 ∈ Aset)).2.2
              (Finset.mem_filter.mp (by rw [hA5]; decide : 7 ∈ Aset)).2.2
              (Finset.mem_filter.mp (by rw [hB5]; decide : 3 ∈ Bset)).2.2
              (Finset.mem_filter.mp (by rw [hB5]; decide : 7 ∈ Bset)).2.2
              SY hf1 hf9 (hmdA x1 hx1) (hmdA x9 hx9)) False.elim
          · -- `m = 7`: dispatch `L = 16` and the 5 pairs of `L = 14`!
            have hA4 : Aset.card = 4 := by omega
            have hB4 : Bset.card = 4 := by omega
            rcases m7_escaping_pairs hLeven (by omega) (by omega) Aset Bset hA4 hB4
              hAprop hBprop (Finset.filter_subset _ _) (Finset.filter_subset _ _) hno_cr hex with
              ⟨rfl, hA16, hB16⟩ | ⟨rfl, hP1 | hP2 | hP3 | hP4 | hP5⟩
            · obtain ⟨_, x1, hf1, hx1⟩ := hA_in_SA 1 (by rw [hA16]; decide)
              obtain ⟨_, x15, hf15, hx15⟩ := hB_in_SA 15 (by rw [hB16]; decide)
              exact absurd (bip_m7_q8_noncomp_kill (by omega) G hbip hno f hfinj hfadj h0
                (Finset.mem_filter.mp (by rw [hA16]; decide : 3 ∈ Aset)).2.2
                (Finset.mem_filter.mp (by rw [hA16]; decide : 5 ∈ Aset)).2.2
                (Finset.mem_filter.mp (by rw [hA16]; decide : 11 ∈ Aset)).2.2
                (Finset.mem_filter.mp (by rw [hB16]; decide : 5 ∈ Bset)).2.2
                (Finset.mem_filter.mp (by rw [hB16]; decide : 11 ∈ Bset)).2.2
                (Finset.mem_filter.mp (by rw [hB16]; decide : 13 ∈ Bset)).2.2
                SY hf1 hf15 (hmdA x1 hx1) (hmdA x15 hx15)) False.elim
            · -- P1: `A = {1,3,5,9}, B = {5,9,11,13}`!
              obtain ⟨hA14, hB14⟩ := hP1
              obtain ⟨_, x1, hf1, hx1⟩ := hA_in_SA 1 (by rw [hA14]; decide)
              obtain ⟨_, x3, hf3, _⟩ := hA_in_SA 3 (by rw [hA14]; decide)
              obtain ⟨_, x5, hf5, _⟩ := hA_in_SA 5 (by rw [hA14]; decide)
              obtain ⟨x7, hf7⟩ := (bip_path_even_inr hbip f hfadj h0).2 7 (by omega) (by omega)
              obtain ⟨_, x9, hf9, _⟩ := hA_in_SA 9 (by rw [hA14]; decide)
              obtain ⟨_, x11, hf11, _⟩ := hB_in_SA 11 (by rw [hB14]; decide)
              obtain ⟨_, x13, hf13, hx13⟩ := hB_in_SA 13 (by rw [hB14]; decide)
              have hmax14 : ∀ g : Fin 16 → Fin a ⊕ Fin a, Function.Injective g →
                  (match g ⟨0, by omega⟩ with | Sum.inl x => x ∈ SA | Sum.inr y => y ∈ SY) →
                  (match g ⟨15, by omega⟩ with | Sum.inl x => x ∈ SA | Sum.inr y => y ∈ SY) →
                  (∀ t : Fin 15, G.Adj (g t.castSucc) (g t.succ)) → False := fun g hgi hg0 hg15 hga => by
                have := hLmax 15 ⟨g, hgi, hg0, hg15, hga⟩; omega
              exact bip_m7_P1_bound ha7 G hbip hno SA SY hmdA (by dsimp only [α, β] at hed; exact hed)
                f hfinj hfadj hmax14 h0 hL hy0SY hyLSY
                (Finset.mem_filter.mp (by rw [hA14]; decide : 3 ∈ Aset)).2.2
                (Finset.mem_filter.mp (by rw [hA14]; decide : 5 ∈ Aset)).2.2
                (Finset.mem_filter.mp (by rw [hA14]; decide : 9 ∈ Aset)).2.2
                (Finset.mem_filter.mp (by rw [hB14]; decide : 5 ∈ Bset)).2.2
                (Finset.mem_filter.mp (by rw [hB14]; decide : 9 ∈ Bset)).2.2
                (Finset.mem_filter.mp (by rw [hB14]; decide : 11 ∈ Bset)).2.2
                hf1 hf3 hf5 hf7 hf9 hf11 hf13 hx1 hx13
            · -- P2: `A = {1,3,5,11}, B = {5,7,11,13}`!
              obtain ⟨hA14, hB14⟩ := hP2
              obtain ⟨_, x1, hf1, hx1⟩ := hA_in_SA 1 (by rw [hA14]; decide)
              obtain ⟨_, x13, hf13, hx13⟩ := hB_in_SA 13 (by rw [hB14]; decide)
              exact absurd (bip_m7_P2_kill (by omega) G hbip hno f hfinj hfadj h0
                (Finset.mem_filter.mp (by rw [hA14]; decide : 3 ∈ Aset)).2.2
                (Finset.mem_filter.mp (by rw [hA14]; decide : 5 ∈ Aset)).2.2
                (Finset.mem_filter.mp (by rw [hA14]; decide : 11 ∈ Aset)).2.2
                (Finset.mem_filter.mp (by rw [hB14]; decide : 5 ∈ Bset)).2.2
                (Finset.mem_filter.mp (by rw [hB14]; decide : 7 ∈ Bset)).2.2
                (Finset.mem_filter.mp (by rw [hB14]; decide : 11 ∈ Bset)).2.2
                SY hf1 hf13 (hmdA x1 hx1) (hmdA x13 hx13)) False.elim
            · -- P3: `A = {1,3,7,9}, B = {3,9,11,13}` -> exact reversal of P2!
              obtain ⟨hA14, hB14⟩ := hP3
              obtain ⟨_, x1, hf1, hx1⟩ := hA_in_SA 1 (by rw [hA14]; decide)
              obtain ⟨_, x13, hf13, hx13⟩ := hB_in_SA 13 (by rw [hB14]; decide)
              exact absurd (bip_m7_P2_kill (by omega) G hbip hno (revPath f) (revPath_injective hfinj) (revPath_adj hfadj)
                (by rw [revPath_apply_val _ _ (by omega)]; exact hL)
                (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact (Finset.mem_filter.mp (by rw [hB14]; decide : 11 ∈ Bset)).2.2)
                (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact (Finset.mem_filter.mp (by rw [hB14]; decide : 9 ∈ Bset)).2.2)
                (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact (Finset.mem_filter.mp (by rw [hB14]; decide : 3 ∈ Bset)).2.2)
                (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact (Finset.mem_filter.mp (by rw [hA14]; decide : 9 ∈ Aset)).2.2)
                (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact (Finset.mem_filter.mp (by rw [hA14]; decide : 7 ∈ Aset)).2.2)
                (by rw [revPath_apply_val _ _ (by omega), revPath_apply_val _ _ (by omega)]; exact (Finset.mem_filter.mp (by rw [hA14]; decide : 3 ∈ Aset)).2.2)
                SY (by rw [revPath_apply_val _ _ (by omega)]; exact hf13) (by rw [revPath_apply_val _ _ (by omega)]; exact hf1)
                (hmdA x13 hx13) (hmdA x1 hx1)) False.elim
            · -- P4: `A = {1,3,7,11}, B = {3,7,11,13}`!
              obtain ⟨hA14, hB14⟩ := hP4
              obtain ⟨_, x1, hf1, hx1⟩ := hA_in_SA 1 (by rw [hA14]; decide)
              obtain ⟨_, x13, hf13, hx13⟩ := hB_in_SA 13 (by rw [hB14]; decide)
              exact absurd (bip_m7_P4_kill (by omega) G hbip hno f hfinj hfadj h0
                (Finset.mem_filter.mp (by rw [hA14]; decide : 3 ∈ Aset)).2.2
                (Finset.mem_filter.mp (by rw [hA14]; decide : 7 ∈ Aset)).2.2
                (Finset.mem_filter.mp (by rw [hA14]; decide : 11 ∈ Aset)).2.2
                (Finset.mem_filter.mp (by rw [hB14]; decide : 3 ∈ Bset)).2.2
                (Finset.mem_filter.mp (by rw [hB14]; decide : 7 ∈ Bset)).2.2
                (Finset.mem_filter.mp (by rw [hB14]; decide : 11 ∈ Bset)).2.2
                SY hf1 hf13 (hmdA x1 hx1) (hmdA x13 hx13)) False.elim
            · -- P5: `A = {1,3,9,11}, B = {3,5,11,13}`!
              obtain ⟨hA14, hB14⟩ := hP5
              obtain ⟨_, x1, hf1, hx1⟩ := hA_in_SA 1 (by rw [hA14]; decide)
              obtain ⟨_, x13, hf13, hx13⟩ := hB_in_SA 13 (by rw [hB14]; decide)
              exact absurd (bip_m7_P5_kill (by omega) G hbip hno f hfinj hfadj h0
                (Finset.mem_filter.mp (by rw [hA14]; decide : 3 ∈ Aset)).2.2
                (Finset.mem_filter.mp (by rw [hA14]; decide : 9 ∈ Aset)).2.2
                (Finset.mem_filter.mp (by rw [hA14]; decide : 11 ∈ Aset)).2.2
                (Finset.mem_filter.mp (by rw [hB14]; decide : 3 ∈ Bset)).2.2
                (Finset.mem_filter.mp (by rw [hB14]; decide : 5 ∈ Bset)).2.2
                (Finset.mem_filter.mp (by rw [hB14]; decide : 11 ∈ Bset)).2.2
                SY hf1 hf13 (hmdA x1 hx1) (hmdA x13 hx13)) False.elim

/-! ### Section P: Master Theorem `bip_twoConn_branch2` & Complete `g_EG` Theorem! -/

theorem bip_twoConn_branch2 (m a b : ℕ) (hm : 5 ≤ m) (hb_ge : m + 1 ≤ b) (hb_le : b ≤ 2 * m - 2)
    (hba : b ≤ a) (G : SimpleGraph (Fin a ⊕ Fin b)) (hbip : IsBip G) (h2c : IsTwoConnected G)
    (hno : ∀ c : ℕ, 2 * m ≤ c → ¬ (cycleGraph c ⊑ G))
    (hdeg_gt : b < a → ∀ x : Fin a, m ≤ degA G Finset.univ x) :
    bipEdges G ≤ (m - 1) * a + b - (m - 1) := by
  obtain ⟨G', hbip', h2c', hed_le, hdeg_le, hno', hsat'⟩ := bip_edge_max_sat hm G hbip h2c hno
  suffices hG' : bipEdges G' ≤ (m - 1) * a + b - (m - 1) by omega
  set t := (m + 1) / 2
  have h2t : m + 2 ≤ 2 * (t + 1) := by omega
  obtain ⟨SA, SY, hSAge, hSYge, hed, houtA, houtY, hcore, _⟩ :=
    bip_disintegrate G' t t t t (by omega) (by omega)
  have hSAle : SA.card ≤ a := by calc SA.card ≤ (Finset.univ : Finset (Fin a)).card := Finset.card_le_univ _
                                      _ = a := by simp
  have hSYle : SY.card ≤ b := by calc SY.card ≤ (Finset.univ : Finset (Fin b)).card := Finset.card_le_univ _
                                      _ = b := by simp
  rcases hcore with (hSAeq | hSYeq) | ⟨hmdA, hmdY⟩
  · -- Empty `t`-core (`SA.card = t` or `SY.card = t`) -> `bipEdges G' <= t * (a + b - t)`!
    have hmul := bipEdgesSub_le_mul G' SA SY
    have htbnd : bipEdges G' ≤ t * (a + b - t) := by
      rw [hSAeq] at hmul hed
      have heq : t * SY.card + t * (a - t) + t * (b - SY.card) = t * (a + b - t) := by
        zify [show t ≤ a by omega, show SY.card ≤ b by omega, show t ≤ a + b by omega]; ring
      omega
    rcases empty_t_core_alg hm hb_ge hb_le hba with hwin | ⟨rfl, h3⟩ | ⟨rfl, rfl, h5b⟩ | ⟨rfl, rfl, h7b⟩
    · exact le_trans htbnd hwin
    · -- Unbalanced `m = 5` pairs `(8,7), (9,8), (10,8)`: `bipEdges G' >= 5 * a > 3 * (a + b - 3)`!
      have hge_ma : 5 * a ≤ bipEdges G' := by
        rw [← bipEdgesSub_univ, bipEdgesSub_eq_sum_degA]
        calc 5 * a = ∑ _x : Fin a, 5 := by simp [mul_comm]
          _ ≤ ∑ x : Fin a, degA G' Finset.univ x := Finset.sum_le_sum (fun x _ =>
              le_trans (hdeg_gt (by rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega) x) (hdeg_le x))
      have ht3 : t = 3 := by omega
      rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · exact bip_five_balanced_pairs (Or.inl ⟨rfl, h5b⟩) G' hbip' h2c' hno' hsat'
    · exact bip_five_balanced_pairs (Or.inr ⟨rfl, h7b⟩) G' hbip' h2c' hno' hsat'
  · have hmul := bipEdgesSub_le_mul G' SA SY
    have htbnd : bipEdges G' ≤ t * (a + b - t) := by
      rw [hSYeq] at hmul hed
      have heq : SA.card * t + t * (a - SA.card) + t * (b - t) = t * (a + b - t) := by
        zify [show t ≤ b by omega, show SA.card ≤ a by omega, show t ≤ a + b by omega]; ring
      omega
    rcases empty_t_core_alg hm hb_ge hb_le hba with hwin | ⟨rfl, h3⟩ | ⟨rfl, rfl, h5b⟩ | ⟨rfl, rfl, h7b⟩
    · exact le_trans htbnd hwin
    · have hge_ma : 5 * a ≤ bipEdges G' := by
        rw [← bipEdgesSub_univ, bipEdgesSub_eq_sum_degA]
        calc 5 * a = ∑ _x : Fin a, 5 := by simp [mul_comm]
          _ ≤ ∑ x : Fin a, degA G' Finset.univ x := Finset.sum_le_sum (fun x _ =>
              le_trans (hdeg_gt (by rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega) x) (hdeg_le x))
      have ht3 : t = 3 := by omega
      rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · exact bip_five_balanced_pairs (Or.inl ⟨rfl, h5b⟩) G' hbip' h2c' hno' hsat'
    · exact bip_five_balanced_pairs (Or.inr ⟨rfl, h7b⟩) G' hbip' h2c' hno' hsat'
  · -- Nonempty `t`-core `H = (SA, SY)`: MUST be complete bipartite (since `2 * (t + 1) >= m + 2`)!
    have hSA_lb : t + 1 ≤ SA.card := by
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < SY.card)
      have := hmdY y hy; have hle : degY G' SA y ≤ SA.card := Finset.card_filter_le _ _; omega
    have hSY_lb : t + 1 ≤ SY.card := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < SA.card)
      have := hmdA x hx; have hle : degA G' SY x ≤ SY.card := Finset.card_filter_le _ _; omega
    have hcomp : ∀ x ∈ SA, ∀ y ∈ SY, G'.Adj (Sum.inl x) (Sum.inr y) := by
      by_contra hnot; push Not at hnot
      obtain ⟨u0, hu0, v0, hv0, hnuv0⟩ := hnot
      let inH : Fin a ⊕ Fin b → Prop := fun | Sum.inl x => x ∈ SA | Sum.inr y => y ∈ SY
      let HasHPath : ℕ → Prop := fun L =>
        ∃ f : Fin (L + 1) → Fin a ⊕ Fin b, Function.Injective f ∧
          inH (f ⟨0, by omega⟩) ∧ inH (f ⟨L, by omega⟩) ∧
          ∀ i : Fin L, G'.Adj (f i.castSucc) (f i.succ)
      have hle_n : ∀ L, HasHPath L → L < a + b := by
        intro L ⟨f, hfinj, _, _, _⟩
        have h := Fintype.card_le_of_injective f hfinj; simp only [Fintype.card_fin, Fintype.card_sum] at h; omega
      obtain ⟨L0, hL0, f0, hf0i, hf00, hf0l, hf0a⟩ := hsat' u0 v0 hnuv0
      have hex0 : HasHPath L0 := ⟨f0, hf0i, by simpa [hf00] using hu0,
        by change inH (f0 (Fin.last L0)); rw [hf0l]; exact hv0, hf0a⟩
      let SP := (Finset.range (a + b)).filter HasHPath
      have hSPne : SP.Nonempty := ⟨L0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hle_n L0 hex0), hex0⟩⟩
      obtain ⟨L, hLge, hLmem, hLmax⟩ :
          ∃ L, 2 * m - 1 ≤ L ∧ HasHPath L ∧ (∀ L', HasHPath L' → L' ≤ L) :=
        ⟨SP.max' hSPne,
         by have := Finset.le_max' SP L0 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hle_n L0 hex0), hex0⟩); omega,
         (Finset.mem_filter.mp (Finset.max'_mem SP hSPne)).2,
         fun L' hL' => Finset.le_max' SP L' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hle_n L' hL'), hL'⟩)⟩
      obtain ⟨f, hfinj, hf0H, hfLH, hfadj⟩ := hLmem
      by_cases h0L : G'.Adj (f ⟨0, by omega⟩) (f ⟨L, by omega⟩)
      · exact hno' (L + 1) (by omega) (by
          have hcyc := cycleGraph_of_path_chord f hfinj hfadj (a := 0) (b := L) (by omega) le_rfl h0L; simpa using hcyc)
      · have hN0_on : ∀ w, inH w → G'.Adj (f ⟨0, by omega⟩) w → ∃ i : Fin (L + 1), f i = w := by
          intro w hwH hadj; by_contra hnot; push Not at hnot
          let f' : Fin (L + 1 + 1) → Fin a ⊕ Fin b := fun j => if h : j.val = 0 then w else f ⟨j.val - 1, by have := j.isLt; omega⟩
          have hf'inj : Function.Injective f' := by
            intro x y hxy; have hx := x.isLt; have hy := y.isLt; dsimp only [f'] at hxy
            split_ifs at hxy with hx0 hy0 hy0'
            · exact Fin.ext (by omega)
            · exact absurd hxy.symm (hnot _)
            · exact absurd hxy (hnot _)
            · exact Fin.ext (by have := Fin.mk.inj (hfinj hxy); omega)
          have hf'adj : ∀ j : Fin (L + 1), G'.Adj (f' j.castSucc) (f' j.succ) := by
            intro j; have hj := j.isLt; dsimp only [f']
            by_cases hj0 : j.val = 0
            · rw [dif_pos (by simp [hj0]), dif_neg (by simp [Fin.succ])]
              have : (⟨j.succ.val - 1, by omega⟩ : Fin (L + 1)) = ⟨0, by omega⟩ := Fin.ext (by simp [Fin.succ, hj0])
              rw [this]; exact hadj.symm
            · rw [dif_neg (by simp [hj0]), dif_neg (by simp [Fin.succ])]
              have h1 : (⟨j.castSucc.val - 1, by omega⟩ : Fin (L + 1)) = (⟨j.val - 1, by omega⟩ : Fin L).castSucc := Fin.ext (by simp)
              have h2 : (⟨j.succ.val - 1, by omega⟩ : Fin (L + 1)) = (⟨j.val - 1, by omega⟩ : Fin L).succ := Fin.ext (by simp [Fin.succ]; omega)
              rw [h1, h2]; exact hfadj ⟨j.val - 1, by omega⟩
          have := hLmax (L + 1) ⟨f', hf'inj, by dsimp only [f']; rw [dif_pos rfl]; exact hwH,
            by dsimp only [f']; rw [dif_neg (by omega)]; simpa using hfLH, hf'adj⟩; omega
        have hNL_on : ∀ w, inH w → G'.Adj (f ⟨L, by omega⟩) w → ∃ i : Fin (L + 1), f i = w := by
          intro w hwH hadj; by_contra hnot; push Not at hnot
          let f' : Fin (L + 1 + 1) → Fin a ⊕ Fin b := fun j => if h : j.val ≤ L then f ⟨j.val, by omega⟩ else w
          have hf'inj : Function.Injective f' := by
            intro x y hxy; have hx := x.isLt; have hy := y.isLt; dsimp only [f'] at hxy
            split_ifs at hxy with hx1 hy1 hy1'
            · exact Fin.ext (Fin.mk.inj (hfinj hxy))
            · exact absurd hxy (hnot _)
            · exact absurd hxy.symm (hnot _)
            · exact Fin.ext (by omega)
          have hf'adj : ∀ j : Fin (L + 1), G'.Adj (f' j.castSucc) (f' j.succ) := by
            intro j; have hj := j.isLt; dsimp only [f']
            by_cases hjl : j.val < L
            · rw [dif_pos (by simp; omega), dif_pos (by simp [Fin.succ]; omega)]; exact hfadj ⟨j.val, hjl⟩
            · rw [dif_pos (by simp; omega), dif_neg (by simp [Fin.succ]; omega)]
              have : (⟨j.castSucc.val, by simp; omega⟩ : Fin (L + 1)) = ⟨L, by omega⟩ := Fin.ext (by simp; omega)
              rw [this]; exact hadj
          have := hLmax (L + 1) ⟨f', hf'inj, by dsimp only [f']; rw [dif_pos (by omega)]; exact hf0H,
            by dsimp only [f']; rw [dif_neg (by omega)]; exact hwH, hf'adj⟩; omega
        let Aset := (Finset.Icc 1 L).filter (fun i => ∃ hi : i ≤ L, G'.Adj (f ⟨0, by omega⟩) (f ⟨i, by omega⟩))
        let Bset := (Finset.Ico 0 L).filter (fun j => ∃ hj : j < L, G'.Adj (f ⟨L, by omega⟩) (f ⟨j, by omega⟩))
        have hAcard : t + 1 ≤ Aset.card := by
          cases h0 : f ⟨0, by omega⟩ with
          | inl x0 =>
            have hdeg := hmdA x0 (by rw [h0] at hf0H; exact hf0H); unfold degA at hdeg
            refine le_trans hdeg (Finset.card_le_card_of_injOn
              (fun y => if h : y ∈ SY ∧ G'.Adj (f ⟨0, by omega⟩) (Sum.inr y) then (hN0_on (Sum.inr y) h.1 h.2).choose.val else 0) ?_ ?_)
            · intro y hy; rw [Finset.mem_coe, Finset.mem_filter] at hy
              have hcond : y ∈ SY ∧ G'.Adj (f ⟨0, by omega⟩) (Sum.inr y) := ⟨hy.1, by rw [h0]; exact hy.2⟩
              simp only [dif_pos hcond]; set idx := (hN0_on (Sum.inr y) hcond.1 hcond.2).choose
              have hidx_eq : f idx = Sum.inr y := (hN0_on (Sum.inr y) hcond.1 hcond.2).choose_spec
              have hpos : 0 < idx.val := by by_contra h0'; have : idx = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega); rw [this, h0] at hidx_eq; cases hidx_eq
              have hlt := idx.isLt
              refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
              have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl; rw [this, hidx_eq]; exact hcond.2
            · intro y1 hy1 y2 hy2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hy1 hy2
              have h1 : y1 ∈ SY ∧ G'.Adj (f ⟨0, by omega⟩) (Sum.inr y1) := ⟨hy1.1, by rw [h0]; exact hy1.2⟩
              have h2 : y2 ∈ SY ∧ G'.Adj (f ⟨0, by omega⟩) (Sum.inr y2) := ⟨hy2.1, by rw [h0]; exact hy2.2⟩
              simp only [dif_pos h1, dif_pos h2] at heq
              have hfeq : f (hN0_on (Sum.inr y1) h1.1 h1.2).choose = f (hN0_on (Sum.inr y2) h2.1 h2.2).choose := by congr 1; exact Fin.ext heq
              rw [(hN0_on (Sum.inr y1) h1.1 h1.2).choose_spec, (hN0_on (Sum.inr y2) h2.1 h2.2).choose_spec] at hfeq; injection hfeq
          | inr y0 =>
            have hdeg := hmdY y0 (by rw [h0] at hf0H; exact hf0H); unfold degY at hdeg
            refine le_trans hdeg (Finset.card_le_card_of_injOn
              (fun x => if h : x ∈ SA ∧ G'.Adj (f ⟨0, by omega⟩) (Sum.inl x) then (hN0_on (Sum.inl x) h.1 h.2).choose.val else 0) ?_ ?_)
            · intro x hx; rw [Finset.mem_coe, Finset.mem_filter] at hx
              have hcond : x ∈ SA ∧ G'.Adj (f ⟨0, by omega⟩) (Sum.inl x) := ⟨hx.1, by rw [h0]; exact hx.2.symm⟩
              simp only [dif_pos hcond]; set idx := (hN0_on (Sum.inl x) hcond.1 hcond.2).choose
              have hidx_eq : f idx = Sum.inl x := (hN0_on (Sum.inl x) hcond.1 hcond.2).choose_spec
              have hpos : 0 < idx.val := by by_contra h0'; have : idx = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega); rw [this, h0] at hidx_eq; cases hidx_eq
              have hlt := idx.isLt
              refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
              have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl; rw [this, hidx_eq]; exact hcond.2
            · intro x1 hx1 x2 hx2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
              have h1 : x1 ∈ SA ∧ G'.Adj (f ⟨0, by omega⟩) (Sum.inl x1) := ⟨hx1.1, by rw [h0]; exact hx1.2.symm⟩
              have h2 : x2 ∈ SA ∧ G'.Adj (f ⟨0, by omega⟩) (Sum.inl x2) := ⟨hx2.1, by rw [h0]; exact hx2.2.symm⟩
              simp only [dif_pos h1, dif_pos h2] at heq
              have hfeq : f (hN0_on (Sum.inl x1) h1.1 h1.2).choose = f (hN0_on (Sum.inl x2) h2.1 h2.2).choose := by congr 1; exact Fin.ext heq
              rw [(hN0_on (Sum.inl x1) h1.1 h1.2).choose_spec, (hN0_on (Sum.inl x2) h2.1 h2.2).choose_spec] at hfeq; injection hfeq
        have hBcard : t + 1 ≤ Bset.card := by
          cases hL : f ⟨L, by omega⟩ with
          | inl xL =>
            have hdeg := hmdA xL (by rw [hL] at hfLH; exact hfLH); unfold degA at hdeg
            refine le_trans hdeg (Finset.card_le_card_of_injOn
              (fun y => if h : y ∈ SY ∧ G'.Adj (f ⟨L, by omega⟩) (Sum.inr y) then (hNL_on (Sum.inr y) h.1 h.2).choose.val else 0) ?_ ?_)
            · intro y hy; rw [Finset.mem_coe, Finset.mem_filter] at hy
              have hcond : y ∈ SY ∧ G'.Adj (f ⟨L, by omega⟩) (Sum.inr y) := ⟨hy.1, by rw [hL]; exact hy.2⟩
              simp only [dif_pos hcond]; set idx := (hNL_on (Sum.inr y) hcond.1 hcond.2).choose
              have hidx_eq : f idx = Sum.inr y := (hNL_on (Sum.inr y) hcond.1 hcond.2).choose_spec
              have hlt : idx.val < L := by have h1 := idx.isLt; by_contra hge; have : idx = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega); rw [this, hL] at hidx_eq; cases hidx_eq
              refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, hlt⟩, hlt, ?_⟩
              have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl; rw [this, hidx_eq]; exact hcond.2
            · intro y1 hy1 y2 hy2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hy1 hy2
              have h1 : y1 ∈ SY ∧ G'.Adj (f ⟨L, by omega⟩) (Sum.inr y1) := ⟨hy1.1, by rw [hL]; exact hy1.2⟩
              have h2 : y2 ∈ SY ∧ G'.Adj (f ⟨L, by omega⟩) (Sum.inr y2) := ⟨hy2.1, by rw [hL]; exact hy2.2⟩
              simp only [dif_pos h1, dif_pos h2] at heq
              have hfeq : f (hNL_on (Sum.inr y1) h1.1 h1.2).choose = f (hNL_on (Sum.inr y2) h2.1 h2.2).choose := by congr 1; exact Fin.ext heq
              rw [(hNL_on (Sum.inr y1) h1.1 h1.2).choose_spec, (hNL_on (Sum.inr y2) h2.1 h2.2).choose_spec] at hfeq; injection hfeq
          | inr yL =>
            have hdeg := hmdY yL (by rw [hL] at hfLH; exact hfLH); unfold degY at hdeg
            refine le_trans hdeg (Finset.card_le_card_of_injOn
              (fun x => if h : x ∈ SA ∧ G'.Adj (f ⟨L, by omega⟩) (Sum.inl x) then (hNL_on (Sum.inl x) h.1 h.2).choose.val else 0) ?_ ?_)
            · intro x hx; rw [Finset.mem_coe, Finset.mem_filter] at hx
              have hcond : x ∈ SA ∧ G'.Adj (f ⟨L, by omega⟩) (Sum.inl x) := ⟨hx.1, by rw [hL]; exact hx.2.symm⟩
              simp only [dif_pos hcond]; set idx := (hNL_on (Sum.inl x) hcond.1 hcond.2).choose
              have hidx_eq : f idx = Sum.inl x := (hNL_on (Sum.inl x) hcond.1 hcond.2).choose_spec
              have hlt : idx.val < L := by have h1 := idx.isLt; by_contra hge; have : idx = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega); rw [this, hL] at hidx_eq; cases hidx_eq
              refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, hlt⟩, hlt, ?_⟩
              have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl; rw [this, hidx_eq]; exact hcond.2
            · intro x1 hx1 x2 hx2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
              have h1 : x1 ∈ SA ∧ G'.Adj (f ⟨L, by omega⟩) (Sum.inl x1) := ⟨hx1.1, by rw [hL]; exact hx1.2.symm⟩
              have h2 : x2 ∈ SA ∧ G'.Adj (f ⟨L, by omega⟩) (Sum.inl x2) := ⟨hx2.1, by rw [hL]; exact hx2.2.symm⟩
              simp only [dif_pos h1, dif_pos h2] at heq
              have hfeq : f (hNL_on (Sum.inl x1) h1.1 h1.2).choose = f (hNL_on (Sum.inl x2) h2.1 h2.2).choose := by congr 1; exact Fin.ext heq
              rw [(hNL_on (Sum.inl x1) h1.1 h1.2).choose_spec, (hNL_on (Sum.inl x2) h2.1 h2.2).choose_spec] at hfeq; injection hfeq
        by_cases hLeven : L % 2 = 0
        · obtain ⟨c, hc, hcyc⟩ := bip_dirac_same G' hbip' h2c' hm hLeven (by omega) f hfinj hfadj Aset Bset
            (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
            (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            (fun i hi => (Finset.mem_filter.mp hi).2) (fun j hj => (Finset.mem_filter.mp hj).2) (by omega)
          exact hno' c hc hcyc
        · obtain ⟨c, hc, hcyc⟩ := bip_dirac_opp G' hbip' h2c' hm (by omega) hLge f hfinj hfadj Aset Bset
            (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
            (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            (fun i hi => (Finset.mem_filter.mp hi).2) (fun j hj => (Finset.mem_filter.mp hj).2) (by omega)
          exact hno' c hc hcyc
    exact bip_complete_core_ge_m2 hm hb_ge hba G' hbip' h2c' hno' hsat' SA SY hcomp
      (by omega) (by omega) (fun x hx => by have := houtA x hx; omega) (fun y hy => by have := houtY y hy; omega)

/-- **JACKSON (1985) THEOREM 9 (`g_EG`) — ALL `m >= 5`, ALL `a, b`!** -/
theorem jackson_bip_eg (m a b : ℕ) (hm : 5 ≤ m) (G : SimpleGraph (Fin a ⊕ Fin b))
    (hbip : IsBip G) (hno : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G)) :
    bipEdges G ≤ gEG m a b :=
  reduce_to_twoConn_branch2 bip_twoConn_branch2 m a b hm G hbip hno


end Erdos556EvenH3H1

end

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H1_R1.H1 :=
  fun m a b hm G hbip hno => Erdos556EvenH3H1.jackson_bip_eg m a b hm G hbip hno
