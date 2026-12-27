import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H1_R1

/-!
# Proof of `Erdos556.erdos_556.R1.H3.R1.H1.R1.H4.R1.H1.R1.H3`

Proves Subsection `|V(C)| >= 2` (`y` has a neighbor outside `Q_1 union Q_2`) of `BipGHLM`
(Gao-Huo-Liu-Ma 2022 Theorem 3.1 / Liu-Ma 2018 Theorem 1.5, bipartite case) for all `k >= 2`,
including direct self-contained closure of `k = 2` and `k >= 3`.
-/

namespace Erdos556BipGHLMH3

open SimpleGraph Finset
open scoped Classical

private def BipGHLMFin (N : ℕ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (col : Fin n → Bool),
    3 ≤ n →
    n + G.edgeFinset.card ≤ N →
    (∀ u v, G.Adj u v → col u ≠ col v) →
    ∀ (x y : Fin n), x ≠ y → ¬ G.Adj x y →
      let Gxy : SimpleGraph (Fin n) := G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
      (Gxy.Connected ∧ ∀ v : Fin n, (Gxy.induce {w | w ≠ v}).Connected) →
      ∀ k : ℕ, 1 ≤ k →
        (∀ v : Fin n, v ≠ x → v ≠ y →
          k + 1 ≤ (Finset.univ.filter fun w : Fin n => G.Adj v w).card) →
        ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k →
          ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j

private def IsMaxCore {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (x y : Fin n) (Q1 Q2 : Finset (Fin n)) : Prop :=
  x ∈ Q2 ∧ y ∉ Q1 ∧ y ∉ Q2 ∧
  Disjoint Q1 Q2 ∧
  2 ≤ Q2.card ∧ Q2.card ≤ Q1.card ∧
  (∀ u ∈ Q1, col u = !col x) ∧
  (∀ u ∈ Q2, col u = col x) ∧
  (∀ u ∈ Q1, ∀ v ∈ Q2, G.Adj u v) ∧
  (∀ v : Fin n, v ∉ Q1 → v ∉ Q2 → v ≠ y →
    (Q1.filter fun w => G.Adj v w).card ≤ Q2.card ∧
    (Q2.filter fun w => G.Adj v w).card ≤ Q2.card - 1)

/- ### Part 1: Reusable Graph, Contraction, Path-Concatenation, and End-Block Primitives -/

private lemma bipGHLM_of_fintype {N : ℕ} (hIH : BipGHLMFin N)
    {V : Type*} [Fintype V]
    (H : SimpleGraph V) (col : V → Bool)
    (hV3 : 3 ≤ Fintype.card V)
    (hN : Fintype.card V + H.edgeFinset.card ≤ N)
    (hcol : ∀ u v, H.Adj u v → col u ≠ col v)
    (x y : V) (hxy : x ≠ y)
    (h2c : (H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Connected ∧
      ∀ v : V, ((H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).induce {w | w ≠ v}).Connected)
    (k : ℕ) (hk : 1 ≤ k)
    (hdeg : ∀ v : V, v ≠ x → v ≠ y →
      k + 1 ≤ (Finset.univ.filter fun w : V => H.Adj v w).card) :
    ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k →
      ∃ P : H.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j := by
  let H0 : SimpleGraph V := H \ SimpleGraph.fromEdgeSet {s(x, y)}
  have hH0_le : H0 ≤ H := sdiff_le
  have hH0_edges : H0.edgeFinset.card ≤ H.edgeFinset.card := by
    refine Finset.card_le_card fun e he => ?_
    rw [mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hH0_le he
  have hH0_sup : H0 ⊔ SimpleGraph.fromEdgeSet {s(x, y)} = H ⊔ SimpleGraph.fromEdgeSet {s(x, y)} := by
    ext u v; simp only [H0, SimpleGraph.sup_adj, SimpleGraph.sdiff_adj]; tauto
  have hH0_nadj : ¬ H0.Adj x y := fun h => h.2 (by simp [SimpleGraph.fromEdgeSet_adj, hxy])
  have hH0_deg : ∀ v : V, v ≠ x → v ≠ y →
      k + 1 ≤ (Finset.univ.filter fun w : V => H0.Adj v w).card := by
    intro v hvx hvy
    have heq : (Finset.univ.filter fun w : V => H0.Adj v w) =
        (Finset.univ.filter fun w : V => H.Adj v w) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, H0,
        SimpleGraph.sdiff_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      constructor
      · exact fun h => h.1
      · intro h; refine ⟨h, ?_⟩
        rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
        · exact hvx rfl
        · exact hvy rfl
    rw [heq]; exact hdeg v hvx hvy
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := H0.comap e.symm
  have hE_eq : G'.edgeFinset.card = H0.edgeFinset.card := by
    refine Finset.card_bij (fun s _ => s.map e.symm) ?_ ?_ ?_
    · intro s hs; induction s using Sym2.ind with
      | _ u v => simp only [Sym2.map_mk, mem_edgeFinset, mem_edgeSet, G', comap_adj] at hs ⊢; exact hs
    · intro s1 _ s2 _ h; exact Sym2.map.injective e.symm.injective h
    · intro s hs; refine ⟨s.map e, ?_, by simp [Sym2.map_map]⟩
      induction s using Sym2.ind with
      | _ u v => simp only [Sym2.map_mk, mem_edgeFinset, mem_edgeSet, G', comap_adj,
          Equiv.symm_apply_apply] at hs ⊢; exact hs
  let Hxy := H0 ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
  let Gxy' := G' ⊔ SimpleGraph.fromEdgeSet {s(e x, e y)}
  have hadj_iff : ∀ u v : V, Hxy.Adj u v ↔ Gxy'.Adj (e u) (e v) := by
    intro u v
    simp only [Hxy, Gxy', G', SimpleGraph.sup_adj, SimpleGraph.comap_adj, Equiv.symm_apply_apply,
      SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff, ne_eq, e.injective.eq_iff]
  let iso : Hxy ≃g Gxy' := ⟨e, fun {u v} => (hadj_iff u v).symm⟩
  have h2cH0 : Hxy.Connected ∧ ∀ v : V, (Hxy.induce {w | w ≠ v}).Connected := by
    simpa only [Hxy, hH0_sup] using h2c
  have h2c' : Gxy'.Connected ∧ ∀ v : Fin (Fintype.card V), (Gxy'.induce {w | w ≠ v}).Connected := by
    refine ⟨?_, ?_⟩
    · haveI : Nonempty (Fin (Fintype.card V)) := ⟨e x⟩
      refine SimpleGraph.Connected.mk fun u v => ?_
      obtain ⟨w⟩ := h2cH0.1.preconnected (e.symm u) (e.symm v)
      have h1 : iso (e.symm u) = u := e.apply_symm_apply u
      have h2' : iso (e.symm v) = v := e.apply_symm_apply v
      rw [← h1, ← h2']; exact (w.map iso.toHom).reachable
    · intro v
      have hv_conn := h2cH0.2 (e.symm v)
      let isoV : (Hxy.induce {w | w ≠ e.symm v}) ≃g (Gxy'.induce {w | w ≠ v}) :=
        { toFun := fun ⟨u, hu⟩ => ⟨e u, fun h => hu (e.injective (by rwa [e.apply_symm_apply]))⟩
          invFun := fun ⟨u, hu⟩ => ⟨e.symm u, fun h => hu (by rw [← e.apply_symm_apply u, h, e.apply_symm_apply])⟩
          left_inv := fun ⟨u, _⟩ => Subtype.ext (e.symm_apply_apply u)
          right_inv := fun ⟨u, _⟩ => Subtype.ext (e.apply_symm_apply u)
          map_rel_iff' := fun {u w} => (hadj_iff u.1 w.1).symm }
      haveI : Nonempty ↑({w : Fin (Fintype.card V) | w ≠ v}) := by
        obtain ⟨u⟩ := hv_conn.nonempty; exact ⟨isoV u⟩
      refine SimpleGraph.Connected.mk fun u w => ?_
      obtain ⟨p⟩ := hv_conn.preconnected (isoV.symm u) (isoV.symm w)
      have h1 : isoV (isoV.symm u) = u := isoV.apply_symm_apply u
      have h2' : isoV (isoV.symm w) = w := isoV.apply_symm_apply w
      rw [← h1, ← h2']; exact (p.map isoV.toHom).reachable
  have hdeg' : ∀ v : Fin (Fintype.card V), v ≠ e x → v ≠ e y →
      k + 1 ≤ (Finset.univ.filter fun w : Fin (Fintype.card V) => G'.Adj v w).card := by
    intro v hvx hvy
    have h1 := hH0_deg (e.symm v) (fun h => hvx (by rw [← e.apply_symm_apply v, h]))
      (fun h => hvy (by rw [← e.apply_symm_apply v, h]))
    have heq : (Finset.univ.filter fun w : V => H0.Adj (e.symm v) w).card =
        (Finset.univ.filter fun w : Fin (Fintype.card V) => G'.Adj v w).card := by
      refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
      · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and, G',
          SimpleGraph.comap_adj, Equiv.symm_apply_apply] at hw ⊢; exact hw
      · intro w1 _ w2 _ h; exact e.injective h
      · intro w hw; refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, G', SimpleGraph.comap_adj] at hw ⊢
        exact hw
    omega
  obtain ⟨ℓ, hℓ2, hP⟩ := hIH (Fintype.card V) G' (fun v => col (e.symm v)) hV3
    (by convert (show Fintype.card V + G'.edgeFinset.card ≤ N by omega))
    (fun u v h => hcol _ _ h.1) (e x) (e y)
    (fun h => hxy (e.injective h)) (by simp [G', hH0_nadj]) h2c' k hk
    (fun v hvx hvy => by convert hdeg' v hvx hvy)
  refine ⟨ℓ, hℓ2, fun j hj => ?_⟩
  obtain ⟨P, hPp, hPl⟩ := hP j hj
  let hom : G' →g H := ⟨e.symm, fun h => hH0_le h⟩
  let Q : H.Walk x y := (P.map hom).copy (e.symm_apply_apply x) (e.symm_apply_apply y)
  have hQp : Q.IsPath := by
    have h1 : (P.map hom).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
      exact hPp.support_nodup.map e.symm.injective
    simpa [Q] using h1
  exact ⟨Q, hQp, by simp [Q, hPl]⟩

private lemma card_edgeFinset_induce_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Set V) [Fintype S] :
    (G.induce S).edgeFinset.card ≤ G.edgeFinset.card := by
  refine Finset.card_le_card_of_injOn (fun e => e.map Subtype.val) ?_ ?_
  · intro e he; induction e using Sym2.ind with
    | _ u v =>
      rw [Finset.mem_coe, mem_edgeFinset, mem_edgeSet] at he
      rw [Finset.mem_coe, mem_edgeFinset]; dsimp only
      rw [Sym2.map_mk, mem_edgeSet]; exact he
  · intro e1 _ e2 _ h; exact Sym2.map.injective Subtype.val_injective h

private def monoContract {n : ℕ} (G : SimpleGraph (Fin n)) (S T : Finset (Fin n)) :
    SimpleGraph (Option {v : Fin n // v ∈ T}) where
  Adj u v := match u, v with
    | none, none => False
    | none, some b => ∃ w ∈ S, G.Adj w b.1
    | some a, none => ∃ w ∈ S, G.Adj a.1 w
    | some a, some b => G.Adj a.1 b.1
  symm := ⟨fun u v h => by
    cases u <;> cases v
    · exact h
    · obtain ⟨w, hw, hadj⟩ := h; exact ⟨w, hw, hadj.symm⟩
    · obtain ⟨w, hw, hadj⟩ := h; exact ⟨w, hw, hadj.symm⟩
    · exact h.symm⟩
  loopless := ⟨fun u h => by
    cases u
    · exact h
    · exact G.loopless.irrefl _ h⟩

private lemma monoContract_bipartite {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
    (S T : Finset (Fin n)) (c : Bool) (hSc : ∀ w ∈ S, col w = c) :
    let col' : Option {v : Fin n // v ∈ T} → Bool := fun | none => c | some a => col a.1
    ∀ u v, (monoContract G S T).Adj u v → col' u ≠ col' v := by
  intro col' u v hadj
  cases u <;> cases v
  · exact False.elim hadj
  · obtain ⟨w, hw, h⟩ := hadj; dsimp only [col']; rw [← hSc w hw]; exact hcol w _ h
  · obtain ⟨w, hw, h⟩ := hadj; dsimp only [col']; rw [← hSc w hw]; exact hcol _ w h
  · exact hcol _ _ hadj

private lemma monoContract_edges_le {n : ℕ} (G : SimpleGraph (Fin n)) (S T : Finset (Fin n))
    (hdisj : Disjoint S T) :
    (monoContract G S T).edgeFinset.card ≤ G.edgeFinset.card := by
  let H := monoContract G S T
  let E_TT := H.edgeFinset.filter fun e => (none : Option {v : Fin n // v ∈ T}) ∉ e
  let E_ST := H.edgeFinset.filter fun e => (none : Option {v : Fin n // v ∈ T}) ∈ e
  have hpart : H.edgeFinset.card = E_TT.card + E_ST.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := H.edgeFinset) (p := fun e => (none : Option {v : Fin n // v ∈ T}) ∉ e)
    have heq : H.edgeFinset.filter (fun e => ¬ (none : Option {v : Fin n // v ∈ T}) ∉ e) = E_ST := by
      ext e; simp [E_ST]
    rw [heq] at h; exact h.symm
  let G_TT := G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ T
  let G_ST := G.edgeFinset.filter fun e => (∃ u ∈ e, u ∈ S) ∧ (∃ v ∈ e, v ∈ T)
  have hG_disj : Disjoint G_TT G_ST := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have hT := (Finset.mem_filter.mp h1).2
    obtain ⟨u, hue, huS⟩ := (Finset.mem_filter.mp h2).2.1
    exact Finset.disjoint_left.mp hdisj huS (hT u hue)
  have hG_sub : G_TT ∪ G_ST ⊆ G.edgeFinset := by
    intro e he; rcases Finset.mem_union.mp he with h | h <;> exact (Finset.mem_filter.mp h).1
  have h1_le : E_TT.card ≤ G_TT.card := by
    let emb : Sym2 {v : Fin n // v ∈ T} → Sym2 (Option {v : Fin n // v ∈ T}) := Sym2.map some
    have hsub : E_TT ⊆ ((G.induce (T : Set (Fin n))).edgeFinset).image emb := by
      intro e he
      have hhe := (Finset.mem_filter.mp he).1
      have hne := (Finset.mem_filter.mp he).2
      induction e using Sym2.ind with
      | _ u v =>
        cases u with
        | none => exact (hne (Sym2.mem_mk_left _ _)).elim
        | some a =>
          cases v with
          | none => exact (hne (Sym2.mem_mk_right _ _)).elim
          | some b =>
            refine Finset.mem_image.mpr ⟨s(a, b), ?_, rfl⟩
            simp only [mem_edgeFinset, mem_edgeSet, comap_adj] at hhe ⊢
            exact hhe
    have hcard1 : E_TT.card ≤ (G.induce (T : Set (Fin n))).edgeFinset.card :=
      le_trans (Finset.card_le_card hsub) Finset.card_image_le
    have hcard2 : (G.induce (T : Set (Fin n))).edgeFinset.card ≤ G_TT.card := by
      refine Finset.card_le_card_of_injOn (fun e => e.map Subtype.val) ?_ ?_
      · intro e he; induction e using Sym2.ind with
        | _ a b =>
          rw [Finset.mem_coe, mem_edgeFinset, mem_edgeSet] at he
          rw [Finset.mem_coe, Finset.mem_filter, mem_edgeFinset]; dsimp only
          rw [Sym2.map_mk, mem_edgeSet]
          refine ⟨he, fun v hv => ?_⟩
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact a.2
          · exact b.2
      · intro e1 _ e2 _ h; exact Sym2.map.injective Subtype.val_injective h
    exact le_trans hcard1 hcard2
  have h2_le : E_ST.card ≤ G_ST.card := by
    let B := (Finset.univ : Finset {v : Fin n // v ∈ T}).filter fun b => ∃ w ∈ S, G.Adj w b.1
    have hE_eq : E_ST.card ≤ B.card := by
      have hsub : E_ST ⊆ B.image (fun b => s((none : Option {v : Fin n // v ∈ T}), some b)) := by
        intro e he
        have hhe := (Finset.mem_filter.mp he).1
        have hin := (Finset.mem_filter.mp he).2
        induction e using Sym2.ind with
        | _ u v =>
          cases u with
          | none =>
            cases v with
            | none => rw [mem_edgeFinset, mem_edgeSet] at hhe; exact False.elim hhe
            | some b =>
              rw [mem_edgeFinset, mem_edgeSet] at hhe
              exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhe⟩, rfl⟩
          | some a =>
            cases v with
            | none =>
              rw [mem_edgeFinset, mem_edgeSet] at hhe
              obtain ⟨w, hw, hadj⟩ := hhe
              exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨w, hw, hadj.symm⟩⟩, Sym2.eq_swap⟩
            | some b => rcases Sym2.mem_iff.mp hin with h | h <;> cases h
      exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
    have hB_le : B.card ≤ G_ST.card := by
      let pick : {v : Fin n // v ∈ T} → Sym2 (Fin n) := fun b =>
        if h : ∃ w ∈ S, G.Adj w b.1 then s(Classical.choose h, b.1) else s(b.1, b.1)
      refine Finset.card_le_card_of_injOn pick ?_ ?_
      · intro b hb
        rw [Finset.mem_coe] at hb ⊢
        have hEx : ∃ w ∈ S, G.Adj w b.1 := (Finset.mem_filter.mp hb).2
        have hspec := Classical.choose_spec hEx
        rw [Finset.mem_filter]
        refine ⟨?_, ⟨Classical.choose hEx, ?_, hspec.1⟩, ⟨b.1, ?_, b.2⟩⟩
        · simp only [pick, dif_pos hEx, mem_edgeFinset, mem_edgeSet]; exact hspec.2
        · simp only [pick, dif_pos hEx]; exact Sym2.mem_mk_left _ _
        · simp only [pick, dif_pos hEx]; exact Sym2.mem_mk_right _ _
      · intro b1 hb1 b2 hb2 heq
        have hEx1 : ∃ w ∈ S, G.Adj w b1.1 := (Finset.mem_filter.mp hb1).2
        have hEx2 : ∃ w ∈ S, G.Adj w b2.1 := (Finset.mem_filter.mp hb2).2
        have hs1 := (Classical.choose_spec hEx1).1
        simp only [pick, dif_pos hEx1, dif_pos hEx2, Sym2.eq_iff] at heq
        rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Subtype.ext h2
        · exact (Finset.disjoint_left.mp hdisj hs1 (h1 ▸ b2.2)).elim
    exact le_trans hE_eq hB_le
  calc H.edgeFinset.card = E_TT.card + E_ST.card := hpart
    _ ≤ G_TT.card + G_ST.card := Nat.add_le_add h1_le h2_le
    _ = (G_TT ∪ G_ST).card := (Finset.card_union_of_disjoint hG_disj).symm
    _ ≤ G.edgeFinset.card := Finset.card_le_card hG_sub

private lemma lift_monoContract_avoid_none {n : ℕ} {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    {u1 u2 : {v : Fin n // v ∈ T}}
    (W : (monoContract G S T).Walk (some u1) (some u2)) (hno : none ∉ W.support) :
    ∃ Q : G.Walk u1.1 u2.1, Q.length = W.length ∧
      (∀ z ∈ Q.support, ∃ z' : {v : Fin n // v ∈ T}, z'.1 = z ∧ some z' ∈ W.support) ∧
      (W.IsPath → Q.IsPath) := by
  have haux : ∀ {a b : Option {v : Fin n // v ∈ T}}
      (W : (monoContract G S T).Walk a b)
      (ua : {v : Fin n // v ∈ T}) (ub : {v : Fin n // v ∈ T}),
      a = some ua → b = some ub → none ∉ W.support →
      ∃ Q : G.Walk ua.1 ub.1, Q.length = W.length ∧
        (∀ z ∈ Q.support, ∃ z' : {v : Fin n // v ∈ T}, z'.1 = z ∧ some z' ∈ W.support) ∧
        (W.IsPath → Q.IsPath) := by
    intro a b W
    induction W with
    | @nil x =>
      intro ua ub ha hb _
      have heq : ua = ub := Option.some.inj (ha.symm.trans hb)
      subst heq
      refine ⟨SimpleGraph.Walk.nil, rfl, ?_, fun _ => SimpleGraph.Walk.IsPath.nil⟩
      intro z hz; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      exact ⟨ua, hz.symm, by simp [ha]⟩
    | @cons x0 x1 x2 h01 r ih =>
      intro ua ub ha hb hno
      subst ha
      cases x1 with
      | none =>
        exfalso; apply hno
        rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support r)
      | some mid =>
        have hno_r : none ∉ r.support := fun hm => hno (List.mem_cons_of_mem _ hm)
        obtain ⟨Q0, hQ0l, hQ0s, hQ0p⟩ := ih mid ub rfl hb hno_r
        have hadjG : G.Adj ua.1 mid.1 := h01
        refine ⟨SimpleGraph.Walk.cons hadjG Q0, by simp [hQ0l], ?_, ?_⟩
        · intro z hz; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hr
          · exact ⟨ua, rfl, List.mem_cons_self⟩
          · obtain ⟨z', hz1, hz2⟩ := hQ0s z hr
            exact ⟨z', hz1, List.mem_cons_of_mem _ hz2⟩
        · intro hWp
          have hnd := hWp.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          refine SimpleGraph.Walk.IsPath.cons (hQ0p hWp.of_cons) ?_
          intro hmem
          obtain ⟨z', hz1, hz2⟩ := hQ0s ua.1 hmem
          have : z' = ua := Subtype.ext hz1
          rw [this] at hz2; exact hnd.1 hz2
  exact haux W u1 u2 rfl rfl hno

private lemma lift_monoContract_path {n : ℕ} {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    (hdisj : Disjoint S T) {y' : {v : Fin n // v ∈ T}}
    (P : (monoContract G S T).Walk none (some y')) (hPp : P.IsPath) :
    ∃ p ∈ S, ∃ Q : G.Walk p y'.1, Q.IsPath ∧ Q.length = P.length ∧
      ∀ v ∈ Q.support, v = p ∨ v ∈ T := by
  cases P with
  | cons hadj rest =>
    rename_i u
    cases u with
    | none => exact False.elim hadj
    | some a =>
      have hnone_not : none ∉ rest.support := by
        have hnd : (SimpleGraph.Walk.cons hadj rest).support.Nodup := hPp.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      obtain ⟨p, hpS, hpa⟩ := hadj
      obtain ⟨Q0, hQ0l, hQ0s, hQ0p⟩ := lift_monoContract_avoid_none rest hnone_not
      have hp_not : p ∉ Q0.support := by
        intro hm
        obtain ⟨z', hz1, _⟩ := hQ0s p hm
        exact Finset.disjoint_left.mp hdisj hpS (hz1 ▸ z'.2)
      refine ⟨p, hpS, SimpleGraph.Walk.cons hpa Q0,
        SimpleGraph.Walk.IsPath.cons (hQ0p hPp.of_cons) hp_not,
        by change Q0.length + 1 = rest.length + 1; rw [hQ0l], ?_⟩
      intro v hv
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hr
      · exact Or.inl rfl
      · obtain ⟨z', hz1, _⟩ := hQ0s v hr
        exact Or.inr (hz1 ▸ z'.2)

private lemma append_isPath_of_disj {V : Type*} {G : SimpleGraph V} {u b v : V}
    (P : G.Walk u b) (Q : G.Walk b v) (hP : P.IsPath) (hQ : Q.IsPath)
    (hdisj : ∀ w ∈ P.support, w ∈ Q.support → w = b) :
    (P.append Q).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
  refine ⟨hP.support_nodup, hQ.support_nodup.sublist (List.tail_sublist _), ?_⟩
  intro w1 hwP w2 hwQt heq
  subst heq
  have hwQ : w1 ∈ Q.support := List.mem_of_mem_tail hwQt
  have hwb : w1 = b := hdisj w1 hwP hwQ
  subst hwb
  cases Q with
  | nil => simp at hwQt
  | cons _ rest =>
    have hnd := hQ.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    rw [SimpleGraph.Walk.support_cons] at hwQt
    exact hnd.1 hwQt

/-- Degree lower bound in `monoContract G S T`: if `v ∈ T` has all its `G`-neighbors inside
`T ∪ S ∪ E_del`, loses at most `d_del` neighbors in `E_del`, and has at most `mS` neighbors in `S`
(which collapse to at most 1 vertex `none`), then `d_G(v) <= d_H(some v) + d_del + (mS - 1)` when
`mS >= 1` (or `d_G(v) <= d_H(some v) + d_del` when `mS = 0`). -/
private lemma monoContract_deg_ge {n : ℕ} {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    (hdisj : Disjoint S T) (v : {w : Fin n // w ∈ T})
    (E_out : Finset (Fin n)) (mS hdrop : ℕ)
    (hcov : ∀ w : Fin n, G.Adj v.1 w → w ∈ T ∨ w ∈ S ∨ w ∈ E_out)
    (hmS : ∀ A : Finset (Fin n), (∀ w ∈ A, w ∈ S ∧ G.Adj v.1 w) → A.card ≤ mS)
    (hdrop_ge : E_out.card + (mS - 1) ≤ hdrop) :
    (Finset.univ.filter fun w : Fin n => G.Adj v.1 w).card ≤
      (Finset.univ.filter fun w : Option {z : Fin n // z ∈ T} =>
        (monoContract G S T).Adj (some v) w).card + hdrop := by
  let N := Finset.univ.filter fun w : Fin n => G.Adj v.1 w
  let NT := N.filter fun w => w ∈ T
  let NS := N.filter fun w => w ∈ S
  have hN_sub : N ⊆ NT ∪ (NS ∪ E_out) := by
    intro w hw
    rcases hcov w (Finset.mem_filter.mp hw).2 with hwT | hwS | hwE
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hwT⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hwS⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ hwE)
  have hN_le : N.card ≤ NT.card + NS.card + E_out.card := by
    calc N.card ≤ (NT ∪ (NS ∪ E_out)).card := Finset.card_le_card hN_sub
      _ ≤ NT.card + (NS ∪ E_out).card := Finset.card_union_le _ _
      _ ≤ NT.card + (NS.card + E_out.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = NT.card + NS.card + E_out.card := by omega
  have hNS_le : NS.card ≤ mS := hmS NS fun w hw =>
    ⟨(Finset.mem_filter.mp hw).2, (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2⟩
  let NH := Finset.univ.filter fun w : Option {z : Fin n // z ∈ T} =>
    (monoContract G S T).Adj (some v) w
  have hNT_le : NT.card ≤ (NH.filter fun w => w ≠ none).card := by
    refine Finset.card_le_card_of_injOn (fun w => if hw : w ∈ T then some ⟨w, hw⟩ else none) ?_ ?_
    · intro w hw
      rw [Finset.mem_coe] at hw ⊢
      have h1 := (Finset.mem_filter.mp hw).1
      have h2 := (Finset.mem_filter.mp hw).2
      have hadj : G.Adj v.1 w := (Finset.mem_filter.mp h1).2
      simp only [dif_pos h2, NH, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hadj, by simp⟩
    · intro w1 hw1 w2 hw2 heq
      have h1 := (Finset.mem_filter.mp hw1).2
      have h2 := (Finset.mem_filter.mp hw2).2
      simp only [dif_pos h1, dif_pos h2] at heq
      exact congrArg Subtype.val (Option.some.inj heq)
  by_cases hNS0 : NS.card = 0
  · have hle : (NH.filter fun w => w ≠ none).card ≤ NH.card := Finset.card_filter_le _ _
    change N.card ≤ NH.card + hdrop
    omega
  · have hNS_pos : 0 < NS.card := by omega
    obtain ⟨s0, hs0⟩ := Finset.card_pos.mp hNS_pos
    have hnone_mem : (none : Option {z : Fin n // z ∈ T}) ∈ NH := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact ⟨s0, (Finset.mem_filter.mp hs0).2, (Finset.mem_filter.mp (Finset.mem_filter.mp hs0).1).2⟩
    have hNH_ge : (NH.filter fun w => w ≠ none).card + 1 ≤ NH.card := by
      have hsub : insert (none : Option {z : Fin n // z ∈ T}) (NH.filter fun w => w ≠ none) ⊆ NH := by
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hnone_mem
        · exact (Finset.mem_filter.mp hw').1
      have hnot : (none : Option {z : Fin n // z ∈ T}) ∉ NH.filter fun w => w ≠ none := by simp
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at hle; exact hle
    change N.card ≤ NH.card + hdrop
    omega

/-- Complete bipartite even-length paths: given disjoint `A, B` with every `a ∈ A` adjacent to
every `b ∈ B`, distinct `u, v ∈ B`, and `1 <= t <= min |A| (|B| - 1)`, there is a simple
`(u, v)`-path of length `2 * t` supported inside `A ∪ B`. -/
private lemma complete_bip_paths_even {n : ℕ} (G : SimpleGraph (Fin n))
    (A B : Finset (Fin n)) (hdisj : Disjoint A B)
    (hadj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (u v : Fin n) (hu : u ∈ B) (hv : v ∈ B) (huv : u ≠ v)
    (t : ℕ) (ht1 : 1 ≤ t) (htA : t ≤ A.card) (htB : t ≤ B.card - 1) :
    ∃ P : G.Walk u v, P.IsPath ∧ P.length = 2 * t ∧ ∀ w ∈ P.support, w ∈ A ∨ w ∈ B := by
  let B' := (B.erase u).erase v
  have hB'_card : t - 1 ≤ B'.card := by
    have h1 : v ∈ B.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem hu]; omega
  obtain ⟨As, hAs_sub, hAs_card⟩ := Finset.exists_subset_card_eq htA
  obtain ⟨Bs, hBs_sub, hBs_card⟩ := Finset.exists_subset_card_eq hB'_card
  let eA : Fin t ≃ {w : Fin n // w ∈ As} := (Finset.equivFinOfCardEq hAs_card).symm
  let eB : Fin (t - 1) ≃ {w : Fin n // w ∈ Bs} := (Finset.equivFinOfCardEq hBs_card).symm
  have hA_mem : ∀ i : Fin t, (eA i).1 ∈ A := fun i => hAs_sub (eA i).2
  have hB_mem : ∀ i : Fin (t - 1), (eB i).1 ∈ B := fun i =>
    (Finset.mem_erase.mp (Finset.mem_erase.mp (hBs_sub (eB i).2)).2).2
  have hB_ne_u : ∀ i : Fin (t - 1), (eB i).1 ≠ u := fun i =>
    (Finset.mem_erase.mp (Finset.mem_erase.mp (hBs_sub (eB i).2)).2).1
  have hB_ne_v : ∀ i : Fin (t - 1), (eB i).1 ≠ v := fun i =>
    (Finset.mem_erase.mp (hBs_sub (eB i).2)).1
  -- Build by downward induction a path from `eA ⟨r, hr⟩` to `v` of length `2 * (t - 1 - r) + 1`
  -- using only `{eA i : r <= i}`, `{eB j : r <= j}`, and `v`.
  have hbuild : ∀ (d : ℕ) (r : ℕ) (hr : r < t), r + d = t - 1 →
      ∃ Q : G.Walk (eA ⟨r, hr⟩).1 v, Q.IsPath ∧ Q.length = 2 * d + 1 ∧
        ∀ w ∈ Q.support, w = v ∨
          (∃ i : Fin t, r ≤ i.val ∧ (eA i).1 = w) ∨
          (∃ j : Fin (t - 1), r ≤ j.val ∧ (eB j).1 = w) := by
    intro d
    induction d with
    | zero =>
      intro r hr hrd
      have hav : G.Adj (eA ⟨r, hr⟩).1 v := hadj _ (hA_mem _) v hv
      have hne : (eA ⟨r, hr⟩).1 ≠ v := fun h => Finset.disjoint_left.mp hdisj (hA_mem _) (h ▸ hv)
      refine ⟨SimpleGraph.Walk.cons hav SimpleGraph.Walk.nil,
        SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hne]), rfl, ?_⟩
      intro w hw
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact Or.inr (Or.inl ⟨⟨r, hr⟩, le_refl _, rfl⟩)
      · exact Or.inl rfl
    | succ d' ih =>
      intro r hr hrd
      have hr1 : r + 1 < t := by omega
      have hrt : r < t - 1 := by omega
      obtain ⟨Q0, hQ0p, hQ0l, hQ0s⟩ := ih (r + 1) hr1 (by omega)
      have hab : G.Adj (eA ⟨r, hr⟩).1 (eB ⟨r, hrt⟩).1 := hadj _ (hA_mem _) _ (hB_mem _)
      have hba : G.Adj (eB ⟨r, hrt⟩).1 (eA ⟨r + 1, hr1⟩).1 := (hadj _ (hA_mem _) _ (hB_mem _)).symm
      have hb_not : (eB ⟨r, hrt⟩).1 ∉ Q0.support := by
        intro hm; rcases hQ0s _ hm with h | ⟨i, _, hi⟩ | ⟨j, hj, hjeq⟩
        · exact hB_ne_v _ h
        · exact Finset.disjoint_left.mp hdisj (hA_mem i) (hi ▸ hB_mem _)
        · have : j = ⟨r, hrt⟩ := eB.injective (Subtype.ext hjeq)
          have : j.val = r := congrArg Fin.val this; omega
      let Q1 := SimpleGraph.Walk.cons hba Q0
      have hQ1p : Q1.IsPath := SimpleGraph.Walk.IsPath.cons hQ0p hb_not
      have ha_not : (eA ⟨r, hr⟩).1 ∉ Q1.support := by
        intro hm; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hm
        rcases hm with h | hm0
        · exact Finset.disjoint_left.mp hdisj (hA_mem _) (h ▸ hB_mem _)
        · rcases hQ0s _ hm0 with h | ⟨i, hi, hieq⟩ | ⟨j, _, hjeq⟩
          · exact Finset.disjoint_left.mp hdisj (hA_mem _) (h ▸ hv)
          · have : i = ⟨r, hr⟩ := eA.injective (Subtype.ext hieq)
            have : i.val = r := congrArg Fin.val this; omega
          · exact Finset.disjoint_left.mp hdisj (hA_mem _) (hjeq ▸ hB_mem j)
      refine ⟨SimpleGraph.Walk.cons hab Q1, SimpleGraph.Walk.IsPath.cons hQ1p ha_not,
        by simp [Q1, hQ0l]; omega, ?_⟩
      intro w hw
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw1
      · exact Or.inr (Or.inl ⟨⟨r, hr⟩, le_refl _, rfl⟩)
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw1
        rcases hw1 with rfl | hw0
        · exact Or.inr (Or.inr ⟨⟨r, hrt⟩, le_refl _, rfl⟩)
        · rcases hQ0s w hw0 with h | ⟨i, hi, hieq⟩ | ⟨j, hj, hjeq⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨i, by omega, hieq⟩)
          · exact Or.inr (Or.inr ⟨j, by omega, hjeq⟩)
  obtain ⟨Q, hQp, hQl, hQs⟩ := hbuild (t - 1) 0 (by omega) (by omega)
  have hua : G.Adj u (eA ⟨0, by omega⟩).1 := (hadj _ (hA_mem _) u hu).symm
  have hu_not : u ∉ Q.support := by
    intro hm; rcases hQs u hm with h | ⟨i, _, hi⟩ | ⟨j, _, hj⟩
    · exact huv h
    · exact Finset.disjoint_left.mp hdisj (hA_mem i) (hi ▸ hu)
    · exact hB_ne_u j hj
  refine ⟨SimpleGraph.Walk.cons hua Q, SimpleGraph.Walk.IsPath.cons hQp hu_not,
    by simp [hQl]; omega, ?_⟩
  intro w hw; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
  rcases hw with rfl | hwQ
  · exact Or.inr hu
  · rcases hQs w hwQ with rfl | ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩
    · exact Or.inr hv
    · exact Or.inl (hA_mem i)
    · exact Or.inr (hB_mem j)

/-- Complete bipartite odd-length paths: given disjoint `A, B` with every `a ∈ A` adjacent to
every `b ∈ B`, `u ∈ B`, `v ∈ A`, and `1 <= t <= min |A| |B|`, there is a simple `(u, v)`-path
of length `2 * t - 1` supported inside `A ∪ B`. -/
private lemma complete_bip_paths_odd {n : ℕ} (G : SimpleGraph (Fin n))
    (A B : Finset (Fin n)) (hdisj : Disjoint A B)
    (hadj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (u v : Fin n) (hu : u ∈ B) (hv : v ∈ A)
    (t : ℕ) (ht1 : 1 ≤ t) (htA : t ≤ A.card) (htB : t ≤ B.card) :
    ∃ P : G.Walk u v, P.IsPath ∧ P.length = 2 * t - 1 ∧ ∀ w ∈ P.support, w ∈ A ∨ w ∈ B := by
  by_cases ht_eq : t = 1
  · subst ht_eq
    have huv : u ≠ v := fun h => Finset.disjoint_left.mp hdisj hv (h ▸ hu)
    refine ⟨SimpleGraph.Walk.cons (hadj v hv u hu).symm SimpleGraph.Walk.nil,
      SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [huv]), rfl, ?_⟩
    intro w hw
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inr hu
    · exact Or.inl hv
  · have ht2 : 2 ≤ t := by omega
    obtain ⟨b', hb'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu]; omega : 0 < (B.erase u).card)
    have hb'B : b' ∈ B := (Finset.mem_erase.mp hb').2
    have hb'u : u ≠ b' := (Finset.mem_erase.mp hb').1.symm
    have hdisj' : Disjoint (A.erase v) B := Disjoint.mono_left (Finset.erase_subset _ _) hdisj
    have hA' : t - 1 ≤ (A.erase v).card := by rw [Finset.card_erase_of_mem hv]; omega
    obtain ⟨P0, hP0p, hP0l, hP0s⟩ := complete_bip_paths_even G (A.erase v) B hdisj'
      (fun a ha b hb => hadj a (Finset.mem_erase.mp ha).2 b hb) u b' hu hb'B hb'u
      (t - 1) (by omega) hA' (by omega)
    have hb'v : G.Adj b' v := (hadj v hv b' hb'B).symm
    have hv_ne_b' : b' ≠ v := fun h => Finset.disjoint_left.mp hdisj hv (h ▸ hb'B)
    let Q := SimpleGraph.Walk.cons hb'v SimpleGraph.Walk.nil
    have hQp : Q.IsPath := SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hv_ne_b'])
    have hdisj_PQ : ∀ w ∈ P0.support, w ∈ Q.support → w = b' := by
      intro w hwP hwQ
      simp only [Q, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hwQ
      rcases hwQ with hw | hw
      · exact hw
      · exfalso; rw [hw] at hwP; rcases hP0s v hwP with h | h
        · exact (Finset.mem_erase.mp h).1 rfl
        · exact Finset.disjoint_left.mp hdisj hv h
    refine ⟨P0.append Q, append_isPath_of_disj P0 Q hP0p hQp hdisj_PQ,
      by simp [Q, SimpleGraph.Walk.length_append, hP0l]; omega, ?_⟩
    intro w hw
    rcases List.mem_append.mp (SimpleGraph.Walk.support_append P0 Q ▸ hw) with hP | hQ
    · rcases hP0s w hP with h | h
      · exact Or.inl (Finset.mem_erase.mp h).2
      · exact Or.inr h
    · have hwQ : w ∈ Q.support := List.mem_of_mem_tail hQ
      simp only [Q, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hwQ
      rcases hwQ with hw | hw
      · exact Or.inr (hw ▸ hb'B)
      · exact Or.inl (hw ▸ hv)

/-- Consecutive-length concatenation (`lemconcatenat` of GHLM): combining `m1` paths of lengths
`ℓ0 + 2*i` (`i < m1`) from `p_i` to `y` with `m2` paths of lengths `c0 + 2*j` (`j < m2`) from
`x` to `p_i` (disjoint except at `p_i`) yields `m1 + m2 - 1` consecutive `(x, y)`-paths. -/
private lemma concat_consecutive {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n}
    (k m1 m2 ℓ0 c0 : ℕ) (hm1 : 1 ≤ m1) (hm2 : 1 ≤ m2) (hsum : k ≤ m1 + m2 - 1) (hmin2 : 2 ≤ ℓ0 + c0)
    (hbuild : ∀ i : ℕ, i < m1 → ∃ p : Fin n, ∃ P : G.Walk p y, P.IsPath ∧ P.length = ℓ0 + 2 * i ∧
      ∀ j : ℕ, j < m2 → ∃ R : G.Walk x p, R.IsPath ∧ R.length = c0 + 2 * j ∧
        ∀ w ∈ R.support, w ∈ P.support → w = p) :
    ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ t : ℕ, t < k → ∃ W : G.Walk x y, W.IsPath ∧ W.length = ℓ + 2 * t := by
  refine ⟨ℓ0 + c0, hmin2, fun t ht => ?_⟩
  by_cases htm : t < m2
  · obtain ⟨p, P, hPp, hPl, hR⟩ := hbuild 0 (by omega)
    obtain ⟨R, hRp, hRl, hdisj⟩ := hR t htm
    exact ⟨R.append P, append_isPath_of_disj R P hRp hPp hdisj,
      by rw [SimpleGraph.Walk.length_append, hRl, hPl]; omega⟩
  · have hi : t - (m2 - 1) < m1 := by omega
    obtain ⟨p, P, hPp, hPl, hR⟩ := hbuild (t - (m2 - 1)) hi
    obtain ⟨R, hRp, hRl, hdisj⟩ := hR (m2 - 1) (by omega)
    exact ⟨R.append P, append_isPath_of_disj R P hRp hPp hdisj,
      by rw [SimpleGraph.Walk.length_append, hRl, hPl]; omega⟩

/-- Strong-induction end-block extractor: in a connected induced subgraph `G[D]` with a cut-vertex
`c ∈ D` and a component `K ⊆ D \ {c}` of `G[D] - c`, `K` contains a separating end-block
`(B_int, b)` (`B_int ⊆ K`, `b ∈ insert c K \ B_int`, `N_D(B_int) ⊆ insert b B_int`) that is either
a single vertex (`|B_int| = 1`) or 2-connected (`G[insert b B_int]` 2-connected). -/
private lemma exists_endblock_in_comp {n : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n))
    (c : Fin n) (hcD : c ∈ D) (K : Finset (Fin n))
    (hKsub : K ⊆ D) (hcnotK : c ∉ K) (hKne : K.Nonempty)
    (hKconn : (G.induce (K : Set (Fin n))).Connected)
    (hKsep : ∀ u ∈ K, ∀ w ∈ D, G.Adj u w → w ∈ K ∨ w = c)
    (hKadjc : ∃ u ∈ K, G.Adj u c) :
    ∃ B_int : Finset (Fin n), ∃ b : Fin n,
      B_int ⊆ K ∧ b ∈ insert c K ∧ b ∉ B_int ∧ B_int.Nonempty ∧
      (G.induce (B_int : Set (Fin n))).Connected ∧
      (∀ u ∈ B_int, ∀ w ∈ D, G.Adj u w → w ∈ B_int ∨ w = b) ∧
      (B_int.card = 1 ∨
        let HB := G.induce ((insert b B_int : Finset (Fin n)) : Set (Fin n))
        HB.Connected ∧ ∀ z : {v : Fin n // v ∈ insert b B_int}, (HB.induce {w | w ≠ z}).Connected) := by
  have hstrong : ∀ m : ℕ, ∀ (c0 : Fin n) (K0 : Finset (Fin n)),
      K0.card ≤ m → c0 ∈ D → K0 ⊆ D → c0 ∉ K0 → K0.Nonempty →
      (G.induce (K0 : Set (Fin n))).Connected →
      (∀ u ∈ K0, ∀ w ∈ D, G.Adj u w → w ∈ K0 ∨ w = c0) →
      (∃ u ∈ K0, G.Adj u c0) →
      ∃ B_int : Finset (Fin n), ∃ b : Fin n,
        B_int ⊆ K0 ∧ b ∈ insert c0 K0 ∧ b ∉ B_int ∧ B_int.Nonempty ∧
        (G.induce (B_int : Set (Fin n))).Connected ∧
        (∀ u ∈ B_int, ∀ w ∈ D, G.Adj u w → w ∈ B_int ∨ w = b) ∧
        (B_int.card = 1 ∨
          let HB := G.induce ((insert b B_int : Finset (Fin n)) : Set (Fin n))
          HB.Connected ∧ ∀ z : {v : Fin n // v ∈ insert b B_int}, (HB.induce {w | w ≠ z}).Connected) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro c0 K0 hK0m hc0D hK0sub hc0notK0 hK0ne hK0conn hK0sep hK0adj
      by_cases h1 : K0.card = 1
      · exact ⟨K0, c0, Subset.refl _, Finset.mem_insert_self _ _, hc0notK0, hK0ne, hK0conn, hK0sep, Or.inl h1⟩
      · let T0 := insert c0 K0
        let H0 := G.induce (T0 : Set (Fin n))
        have hH0_conn : H0.Connected := by
          obtain ⟨u0, hu0K, hu0c⟩ := hK0adj
          haveI : Nonempty {v : Fin n // v ∈ T0} := ⟨⟨c0, Finset.mem_insert_self _ _⟩⟩
          have hto_c : ∀ v : {w : Fin n // w ∈ T0}, H0.Reachable v ⟨c0, Finset.mem_insert_self _ _⟩ := by
            intro v
            rcases Finset.mem_insert.mp v.2 with hv | hvK
            · exact (Subtype.ext hv : v = ⟨c0, Finset.mem_insert_self _ _⟩) ▸ SimpleGraph.Reachable.refl _
            · obtain ⟨W⟩ := hK0conn.preconnected ⟨v.1, hvK⟩ ⟨u0, hu0K⟩
              let hom : G.induce (K0 : Set (Fin n)) →g H0 :=
                ⟨fun z => ⟨z.1, Finset.mem_insert_of_mem z.2⟩, fun h => h⟩
              exact (W.map hom).reachable.trans
                (SimpleGraph.Adj.reachable (show H0.Adj ⟨u0, Finset.mem_insert_of_mem hu0K⟩ ⟨c0, Finset.mem_insert_self _ _⟩ from hu0c))
          exact SimpleGraph.Connected.mk fun a b => (hto_c a).trans (hto_c b).symm
        by_cases h2c : ∀ z : {v : Fin n // v ∈ T0}, (H0.induce {w | w ≠ z}).Connected
        · exact ⟨K0, c0, Subset.refl _, Finset.mem_insert_self _ _, hc0notK0, hK0ne, hK0conn, hK0sep,
            Or.inr ⟨hH0_conn, h2c⟩⟩
        · push_neg at h2c
          obtain ⟨z, hz_disc⟩ := h2c
          have hzc0 : z.1 ≠ c0 := by
            intro heq; apply hz_disc
            let iso : G.induce (K0 : Set (Fin n)) ≃g H0.induce {w | w ≠ z} :=
              { toFun := fun a => ⟨⟨a.1, Finset.mem_insert_of_mem a.2⟩,
                  fun h => hc0notK0 (by have h1 : a.1 = z.1 := congrArg Subtype.val h; rw [← heq, ← h1]; exact a.2)⟩
                invFun := fun a => ⟨a.1.1, (Finset.mem_insert.mp a.1.2).resolve_left
                  (fun h => a.2 (Subtype.ext (h.trans heq.symm)))⟩
                left_inv := fun a => Subtype.ext rfl
                right_inv := fun a => Subtype.ext (Subtype.ext rfl)
                map_rel_iff' := fun {_ _} => Iff.rfl }
            haveI : Nonempty ↑({w : {v : Fin n // v ∈ T0} | w ≠ z}) := by
              obtain ⟨u⟩ := hK0conn.nonempty; exact ⟨iso u⟩
            refine SimpleGraph.Connected.mk fun a b => ?_
            obtain ⟨W⟩ := hK0conn.preconnected (iso.symm a) (iso.symm b)
            have ha : iso (iso.symm a) = a := iso.apply_symm_apply a
            have hb : iso (iso.symm b) = b := iso.apply_symm_apply b
            rw [← ha, ← hb]; exact (W.map iso.toHom).reachable
          have hzK0 : z.1 ∈ K0 := (Finset.mem_insert.mp z.2).resolve_left hzc0
          have hc0_ne_z : (⟨c0, Finset.mem_insert_self _ _⟩ : {v : Fin n // v ∈ T0}) ≠ z :=
            fun h => hzc0 (congrArg Subtype.val h).symm
          let Hz := H0.induce {w | w ≠ z}
          let CompC : Finset {v : Fin n // v ∈ T0} := Finset.univ.filter fun w =>
            ∃ hw : w ≠ z, Hz.Reachable ⟨⟨c0, Finset.mem_insert_self _ _⟩, hc0_ne_z⟩ ⟨w, hw⟩
          have hex_out : ∃ a : {v : Fin n // v ∈ T0}, a ≠ z ∧ a ∉ CompC := by
            by_contra hall; push_neg at hall
            apply hz_disc
            haveI : Nonempty ↑({w : {v : Fin n // v ∈ T0} | w ≠ z}) :=
              ⟨⟨⟨c0, Finset.mem_insert_self _ _⟩, hc0_ne_z⟩⟩
            refine SimpleGraph.Connected.mk fun a b => ?_
            obtain ⟨_, ha⟩ := (Finset.mem_filter.mp (hall a.1 a.2)).2
            obtain ⟨_, hb⟩ := (Finset.mem_filter.mp (hall b.1 b.2)).2
            exact ha.symm.trans hb
          obtain ⟨a0, ha0z, ha0notC⟩ := hex_out
          let K1 : Finset (Fin n) := K0.filter fun w =>
            ∃ hwT : w ∈ T0, ∃ hwz : (⟨w, hwT⟩ : {v : Fin n // v ∈ T0}) ≠ z,
              Hz.Reachable ⟨a0, ha0z⟩ ⟨⟨w, hwT⟩, hwz⟩
          have ha0_ne_c0 : a0.1 ≠ c0 := by
            intro h; apply ha0notC
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0z, ?_⟩
            have heq : (⟨a0, ha0z⟩ : {w : {v : Fin n // v ∈ T0} // w ≠ z}) =
                ⟨⟨c0, Finset.mem_insert_self _ _⟩, hc0_ne_z⟩ := Subtype.ext (Subtype.ext h)
            rw [heq]
          have ha0K0 : a0.1 ∈ K0 := (Finset.mem_insert.mp a0.2).resolve_left ha0_ne_c0
          have ha0K1 : a0.1 ∈ K1 := Finset.mem_filter.mpr ⟨ha0K0, a0.2, ha0z, SimpleGraph.Reachable.refl _⟩
          have hK1_sub_K0 : K1 ⊆ K0 := Finset.filter_subset _ _
          have hz_notK1 : z.1 ∉ K1 := by
            intro h; obtain ⟨_, hwz, _⟩ := (Finset.mem_filter.mp h).2
            exact hwz (Subtype.ext rfl)
          have hK1_lt : K1.card < K0.card := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨hK1_sub_K0, fun h => hz_notK1 (h ▸ hzK0)⟩)
          have hK1_sep : ∀ u ∈ K1, ∀ w ∈ D, G.Adj u w → w ∈ K1 ∨ w = z.1 := by
            intro u hu w hwD hadj
            by_cases hwz : w = z.1
            · exact Or.inr hwz
            · left
              obtain ⟨huK0, huT, huz, hru⟩ := Finset.mem_filter.mp hu
              rcases hK0sep u huK0 w hwD hadj with hwK0 | hwc0
              · have hwT : w ∈ T0 := Finset.mem_insert_of_mem hwK0
                have hwz' : (⟨w, hwT⟩ : {v : Fin n // v ∈ T0}) ≠ z := fun h => hwz (congrArg Subtype.val h)
                refine Finset.mem_filter.mpr ⟨hwK0, hwT, hwz',
                  hru.trans (SimpleGraph.Adj.reachable (show Hz.Adj ⟨⟨u, huT⟩, huz⟩ ⟨⟨w, hwT⟩, hwz'⟩ from hadj))⟩
              · exfalso; apply ha0notC
                have hrc : Hz.Reachable ⟨a0, ha0z⟩ ⟨⟨c0, Finset.mem_insert_self _ _⟩, hc0_ne_z⟩ :=
                  hru.trans (SimpleGraph.Adj.reachable (show Hz.Adj ⟨⟨u, huT⟩, huz⟩
                    ⟨⟨c0, Finset.mem_insert_self _ _⟩, hc0_ne_z⟩ from hwc0 ▸ hadj))
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0z, hrc.symm⟩
          have hK1_conn : (G.induce (K1 : Set (Fin n))).Connected := by
            haveI : Nonempty {v : Fin n // v ∈ K1} := ⟨⟨a0.1, ha0K1⟩⟩
            have hto_a0 : ∀ u : {v : Fin n // v ∈ K1}, (G.induce (K1 : Set (Fin n))).Reachable ⟨a0.1, ha0K1⟩ u := by
              intro u
              obtain ⟨_, huT, huz, hru⟩ := Finset.mem_filter.mp u.2
              obtain ⟨W⟩ := hru
              have hlift : ∀ {p q : {w : {v : Fin n // v ∈ T0} // w ≠ z}} (P : Hz.Walk p q)
                  (hp : p.1.1 ∈ K1) (hq : q.1.1 ∈ K1),
                  (G.induce (K1 : Set (Fin n))).Reachable ⟨p.1.1, hp⟩ ⟨q.1.1, hq⟩ := by
                intro p q P
                induction P with
                | nil => intro hp hq; exact SimpleGraph.Reachable.refl _
                | @cons p1 p2 _ h12 _ ih =>
                  intro hp1 hp3
                  have hp2D : p2.1.1 ∈ D := by
                    rcases Finset.mem_insert.mp p2.1.2 with h | h
                    · exact h ▸ hc0D
                    · exact hK0sub h
                  have hp2K1 : p2.1.1 ∈ K1 := (hK1_sep p1.1.1 hp1 p2.1.1 hp2D h12).resolve_right
                    (fun h => p2.2 (Subtype.ext h))
                  exact (SimpleGraph.Adj.reachable (show (G.induce (K1 : Set (Fin n))).Adj
                    ⟨p1.1.1, hp1⟩ ⟨p2.1.1, hp2K1⟩ from h12)).trans (ih hp2K1 hp3)
              exact hlift W ha0K1 u.2
            exact SimpleGraph.Connected.mk fun u v => (hto_a0 u).symm.trans (hto_a0 v)
          have hK1_adjz : ∃ u ∈ K1, G.Adj u z.1 := by
            obtain ⟨W⟩ := hK0conn.preconnected ⟨a0.1, ha0K0⟩ ⟨z.1, hzK0⟩
            have hfind : ∀ {p q : {v : Fin n // v ∈ K0}} (P : (G.induce (K0 : Set (Fin n))).Walk p q),
                q = ⟨z.1, hzK0⟩ → p.1 ∈ K1 → ∃ u ∈ K1, G.Adj u z.1 := by
              intro p q P
              induction P with
              | nil => intro hq hp; subst hq; exact (hz_notK1 hp).elim
              | @cons p1 p2 _ h12 _ ih =>
                intro hq hp1
                rcases hK1_sep p1.1 hp1 p2.1 (hK0sub p2.2) h12 with hp2K1 | hp2z
                · exact ih hq hp2K1
                · exact ⟨p1.1, hp1, hp2z ▸ h12⟩
            exact hfind W rfl ha0K1
          obtain ⟨B_int, b, hBsub, hbmem, hbnotB, hBne, hBconn, hBsep, hB2c⟩ :=
            ih K1.card (by omega) z.1 K1 (le_refl _) (hK0sub hzK0) (Subset.trans hK1_sub_K0 hK0sub)
              hz_notK1 ⟨a0.1, ha0K1⟩ hK1_conn hK1_sep hK1_adjz
          refine ⟨B_int, b, Subset.trans hBsub hK1_sub_K0, ?_, hbnotB, hBne, hBconn, hBsep, hB2c⟩
          rcases Finset.mem_insert.mp hbmem with rfl | hbK1
          · exact Finset.mem_insert_of_mem hzK0
          · exact Finset.mem_insert_of_mem (hK1_sub_K0 hbK1)
  exact hstrong K.card c K (le_refl _) hcD hKsub hcnotK hKne hKconn hKsep hKadjc

/- ### Part 2: Component Properties & Contractions `G1..G5` -/

/-- Helper: reachability from any vertex `u ∈ D \ {z}` to a target set `A` avoiding `z` in a
2-connected graph `G`, stopping at the first exit from `D`. -/
private lemma first_exit_from_D {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)} {z : Fin n}
    (hG2c : ∀ v : Fin n, (G.induce {w | w ≠ v}).Connected)
    (u tgt : Fin n) (huD : u ∈ D) (huz : u ≠ z) (htgt_notD : tgt ∉ D) (htgt_z : tgt ≠ z) :
    ∃ a ∈ D, ∃ b ∉ D, ∃ haz : a ≠ z, b ≠ z ∧ G.Adj a b ∧
      ∃ W : (G.induce {w | w ≠ z}).Walk ⟨u, huz⟩ ⟨a, haz⟩, ∀ v ∈ W.support, v.1 ∈ D := by
  obtain ⟨W⟩ := (hG2c z).preconnected ⟨u, huz⟩ ⟨tgt, htgt_z⟩
  have haux : ∀ {p q : {w : Fin n // w ≠ z}} (P : (G.induce {w | w ≠ z}).Walk p q),
      p.1 ∈ D → q.1 ∉ D →
      ∃ a ∈ D, ∃ b ∉ D, ∃ haz : a ≠ z, b ≠ z ∧ G.Adj a b ∧
        ∃ R : (G.induce {w | w ≠ z}).Walk p ⟨a, haz⟩, ∀ v ∈ R.support, v.1 ∈ D := by
    intro p q P
    induction P with
    | nil => intro hp hq; exact (hq hp).elim
    | @cons p1 p2 _ h12 _ ih =>
      intro hp1 hq
      by_cases hp2D : p2.1 ∈ D
      · obtain ⟨a, haD, b, hbD, haz, hbz, hab, R, hR⟩ := ih hp2D hq
        refine ⟨a, haD, b, hbD, haz, hbz, hab, SimpleGraph.Walk.cons h12 R, fun v hv => ?_⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hr
        · exact hp1
        · exact hR v hr
      · exact ⟨p1.1, hp1, p2.1, hp2D, p1.2, p2.2, h12, SimpleGraph.Walk.nil,
          fun v hv => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv; exact hv ▸ hp1⟩
  obtain ⟨a, haD, b, hbD, haz, hbz, hab, R, hR⟩ := haux W huD htgt_notD
  exact ⟨a, haD, b, hbD, haz, hbz, hab, R, hR⟩

/-- Step 2-connectivity of `monoContract G S (insert u0 D) ⊔ {none, some u0'}` when `D` is a
connected component of `G - V_out` (`x ∈ V_out`), `N_G(D) ⊆ insert u0 S` (with `u0 ∈ V_out`,
`S ⊆ V_out`, `u0 ∉ S`, `S.Nonempty`, `∃ d ∈ D, G.Adj d u0`, `∃ d ∈ D, ∃ s ∈ S, G.Adj d s`),
and `G` is 2-connected. -/
private lemma contract_comp_2conn {n : ℕ} (G : SimpleGraph (Fin n))
    (hG2c : ∀ v : Fin n, (G.induce {w | w ≠ v}).Connected)
    (D S : Finset (Fin n)) (u0 x : Fin n)
    (hDconn : (G.induce (D : Set (Fin n))).Connected)
    (hu0_notD : u0 ∉ D) (hdisj_SD : Disjoint S D) (hu0_notS : u0 ∉ S)
    (hx_notD : x ∉ D) (hx_notu0 : x ≠ u0) (hx_notS : x ∉ S)
    (hnbrD : ∀ v ∈ D, ∀ w : Fin n, G.Adj v w → w ∈ D ∨ w = u0 ∨ w ∈ S)
    (hadj_u0 : ∃ d ∈ D, G.Adj d u0) (hadj_S : ∃ d ∈ D, ∃ s ∈ S, G.Adj d s) :
    let T := insert u0 D
    let H := monoContract G S T
    let u0' : {v : Fin n // v ∈ T} := ⟨u0, Finset.mem_insert_self _ _⟩
    let He := H ⊔ SimpleGraph.fromEdgeSet {s((none : Option {v : Fin n // v ∈ T}), some u0')}
    He.Connected ∧ ∀ z : Option {v : Fin n // v ∈ T}, (He.induce {w | w ≠ z}).Connected := by
  intro T H u0' He
  obtain ⟨du, hduD, hdu_adj⟩ := hadj_u0
  obtain ⟨ds, hdsD, s0, hs0S, hds_adj⟩ := hadj_S
  have hD_reach : ∀ a b : {w : Fin n // w ∈ T}, a.1 ∈ D → b.1 ∈ D →
      ∃ W : H.Walk (some a) (some b), none ∉ W.support ∧ some u0' ∉ W.support := by
    intro a b ha hb
    obtain ⟨W⟩ := hDconn.preconnected ⟨a.1, ha⟩ ⟨b.1, hb⟩
    have hlift : ∀ {p q : {w : Fin n // w ∈ D}} (P : (G.induce (D : Set (Fin n))).Walk p q),
        ∃ W' : H.Walk (some ⟨p.1, Finset.mem_insert_of_mem p.2⟩) (some ⟨q.1, Finset.mem_insert_of_mem q.2⟩),
          none ∉ W'.support ∧ some u0' ∉ W'.support := by
      intro p q P
      induction P with
      | @nil u =>
        refine ⟨SimpleGraph.Walk.nil, by simp, ?_⟩
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
        intro heq; have hv : u0 = u.1 := congrArg Subtype.val (Option.some.inj heq)
        exact hu0_notD (by rw [hv]; exact u.2)
      | @cons p1 p2 _ h12 _ ih =>
        obtain ⟨W', h1, h2⟩ := ih
        have h12H : H.Adj (some ⟨p1.1, Finset.mem_insert_of_mem p1.2⟩) (some ⟨p2.1, Finset.mem_insert_of_mem p2.2⟩) := h12
        refine ⟨SimpleGraph.Walk.cons h12H W', ?_, ?_⟩
        · rw [SimpleGraph.Walk.support_cons, List.mem_cons]; push_neg; exact ⟨by simp, h1⟩
        · rw [SimpleGraph.Walk.support_cons, List.mem_cons]; push_neg
          exact ⟨fun heq => hu0_notD (by have hv : u0 = p1.1 := congrArg Subtype.val (Option.some.inj heq); rw [hv]; exact p1.2), h2⟩
    exact hlift W
  have hconn : He.Connected := by
    haveI : Nonempty (Option {v : Fin n // v ∈ T}) := ⟨none⟩
    have hto : ∀ z : Option {v : Fin n // v ∈ T}, He.Reachable z (some u0') := by
      intro z; cases z with
      | none => exact SimpleGraph.Adj.reachable (Or.inr (by simp [SimpleGraph.fromEdgeSet_adj]))
      | some w =>
        rcases Finset.mem_insert.mp w.2 with hw | hwD
        · exact (congrArg some (Subtype.ext hw) : some w = some u0') ▸ SimpleGraph.Reachable.refl _
        · obtain ⟨W, _, _⟩ := hD_reach w ⟨du, Finset.mem_insert_of_mem hduD⟩ hwD hduD
          exact (W.map (SimpleGraph.Hom.ofLE le_sup_left)).reachable.trans
            (SimpleGraph.Adj.reachable (Or.inl hdu_adj))
    exact SimpleGraph.Connected.mk fun a b => (hto a).trans (hto b).symm
  refine ⟨hconn, fun z => ?_⟩
  cases z with
  | none =>
    haveI : Nonempty ↑({w : Option {v : Fin n // v ∈ T} | w ≠ none}) := ⟨⟨some u0', by simp⟩⟩
    have hto : ∀ a : {w : Option {v : Fin n // v ∈ T} // w ≠ none},
        (He.induce {w | w ≠ none}).Reachable a ⟨some u0', by simp⟩ := by
      intro a; cases ha : a.1 with
      | none => exact (a.2 ha).elim
      | some w =>
        rcases Finset.mem_insert.mp w.2 with hwu | hwD
        · have : a = ⟨some u0', by simp⟩ := Subtype.ext (ha.trans (congrArg some (Subtype.ext hwu)))
          rw [this]
        · obtain ⟨W, hno, _⟩ := hD_reach w ⟨du, Finset.mem_insert_of_mem hduD⟩ hwD hduD
          have haux : ∀ {p q : Option {v : Fin n // v ∈ T}} (P : H.Walk p q)
              (hp : p ≠ none) (hq : q ≠ none), none ∉ P.support →
              (He.induce {w | w ≠ none}).Reachable ⟨p, hp⟩ ⟨q, hq⟩ := by
            intro p q P
            induction P with
            | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
            | @cons p1 p2 _ h12 rest ih =>
              intro hp1 hp3 hnoP
              have hp2 : p2 ≠ none := fun h => hnoP (List.mem_cons_of_mem _ (h ▸ SimpleGraph.Walk.start_mem_support rest))
              exact (SimpleGraph.Adj.reachable (show (He.induce {w | w ≠ none}).Adj ⟨p1, hp1⟩ ⟨p2, hp2⟩ from Or.inl h12)).trans
                (ih hp2 hp3 (fun hm => hnoP (List.mem_cons_of_mem _ hm)))
          have ha_eq : a = ⟨some w, by simp⟩ := Subtype.ext ha
          rw [ha_eq]
          exact (haux W (by simp) (by simp) hno).trans
            (SimpleGraph.Adj.reachable (show (He.induce {w | w ≠ none}).Adj
              ⟨some ⟨du, Finset.mem_insert_of_mem hduD⟩, by simp⟩ ⟨some u0', by simp⟩ from Or.inl hdu_adj))
    exact SimpleGraph.Connected.mk fun a b => (hto a).trans (hto b).symm
  | some z0 =>
    by_cases hzu : z0 = u0'
    · subst hzu
      haveI : Nonempty ↑({w : Option {v : Fin n // v ∈ T} | w ≠ some u0'}) := ⟨⟨none, by simp⟩⟩
      have hto : ∀ a : {w : Option {v : Fin n // v ∈ T} // w ≠ some u0'},
          (He.induce {w | w ≠ some u0'}).Reachable a ⟨none, by simp⟩ := by
        intro a; cases ha : a.1 with
        | none => have : a = ⟨none, by simp⟩ := Subtype.ext ha; rw [this]
        | some w =>
          have hwD : w.1 ∈ D := (Finset.mem_insert.mp w.2).resolve_left
            (fun h => a.2 (ha.trans (congrArg some (Subtype.ext h))))
          obtain ⟨W, _, hnou⟩ := hD_reach w ⟨ds, Finset.mem_insert_of_mem hdsD⟩ hwD hdsD
          have haux : ∀ {p q : Option {v : Fin n // v ∈ T}} (P : H.Walk p q)
              (hp : p ≠ some u0') (hq : q ≠ some u0'), some u0' ∉ P.support →
              (He.induce {w | w ≠ some u0'}).Reachable ⟨p, hp⟩ ⟨q, hq⟩ := by
            intro p q P
            induction P with
            | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
            | @cons p1 p2 _ h12 rest ih =>
              intro hp1 hp3 hnoP
              have hp2 : p2 ≠ some u0' := fun h => hnoP (List.mem_cons_of_mem _ (h ▸ SimpleGraph.Walk.start_mem_support rest))
              exact (SimpleGraph.Adj.reachable (show (He.induce {w | w ≠ some u0'}).Adj ⟨p1, hp1⟩ ⟨p2, hp2⟩ from Or.inl h12)).trans
                (ih hp2 hp3 (fun hm => hnoP (List.mem_cons_of_mem _ hm)))
          have hds_ne : some ⟨ds, Finset.mem_insert_of_mem hdsD⟩ ≠ some u0' := fun h =>
            hu0_notD (by have hv : ds = u0 := congrArg Subtype.val (Option.some.inj h); rwa [← hv])
          have ha_eq : a = ⟨some w, fun h => hu0_notD (by have hv : w.1 = u0 := congrArg Subtype.val (Option.some.inj h); rwa [← hv])⟩ := Subtype.ext ha
          rw [ha_eq]
          exact (haux W _ hds_ne hnou).trans
            (SimpleGraph.Adj.reachable (show (He.induce {w | w ≠ some u0'}).Adj
              ⟨some ⟨ds, Finset.mem_insert_of_mem hdsD⟩, hds_ne⟩ ⟨none, by simp⟩ from Or.inl ⟨s0, hs0S, hds_adj⟩))
      exact SimpleGraph.Connected.mk fun a b => (hto a).trans (hto b).symm
    · have hzD : z0.1 ∈ D := (Finset.mem_insert.mp z0.2).resolve_left (fun h => hzu (Subtype.ext h))
      haveI : Nonempty ↑({w : Option {v : Fin n // v ∈ T} | w ≠ some z0}) := ⟨⟨none, by simp⟩⟩
      have hto : ∀ a : {w : Option {v : Fin n // v ∈ T} // w ≠ some z0},
          (He.induce {w | w ≠ some z0}).Reachable a ⟨none, by simp⟩ := by
        intro a; cases ha : a.1 with
        | none => have : a = ⟨none, by simp⟩ := Subtype.ext ha; rw [this]
        | some w =>
          by_cases hwu : w = u0'
          · have ha_eq : a = ⟨some u0', fun h => hzu (Option.some.inj h).symm⟩ := Subtype.ext (ha.trans (congrArg some hwu))
            rw [ha_eq]
            exact SimpleGraph.Adj.reachable (Or.inr (by simp [SimpleGraph.fromEdgeSet_adj]))
          · have hwD : w.1 ∈ D := (Finset.mem_insert.mp w.2).resolve_left (fun h => hwu (Subtype.ext h))
            have hwz : w.1 ≠ z0.1 := fun h => a.2 (ha.trans (congrArg some (Subtype.ext h)))
            have hxz : x ≠ z0.1 := fun h => hx_notD (h ▸ hzD)
            obtain ⟨a1, ha1D, b1, hb1notD, ha1z, _, ha1b1, W, hWD⟩ :=
              first_exit_from_D hG2c w.1 x hwD hwz hx_notD hxz
            have hlift : ∀ {p q : {v : Fin n // v ≠ z0.1}} (P : (G.induce {v | v ≠ z0.1}).Walk p q)
                (hp : p.1 ∈ D) (hq : q.1 ∈ D), (∀ v ∈ P.support, v.1 ∈ D) →
                (He.induce {v | v ≠ some z0}).Reachable
                  ⟨some ⟨p.1, Finset.mem_insert_of_mem hp⟩, fun h => p.2 (congrArg Subtype.val (Option.some.inj h))⟩
                  ⟨some ⟨q.1, Finset.mem_insert_of_mem hq⟩, fun h => q.2 (congrArg Subtype.val (Option.some.inj h))⟩ := by
              intro p q P
              induction P with
              | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
              | @cons p1 p2 _ h12 rest ih =>
                intro hp1 hq hall
                have hp2D : p2.1 ∈ D := hall p2 (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest))
                exact (SimpleGraph.Adj.reachable (show (He.induce {v | v ≠ some z0}).Adj
                  ⟨some ⟨p1.1, Finset.mem_insert_of_mem hp1⟩, fun h => p1.2 (congrArg Subtype.val (Option.some.inj h))⟩
                  ⟨some ⟨p2.1, Finset.mem_insert_of_mem hp2D⟩, fun h => p2.2 (congrArg Subtype.val (Option.some.inj h))⟩
                  from Or.inl h12)).trans (ih hp2D hq (fun v hv => hall v (List.mem_cons_of_mem _ hv)))
            have ha_eq : a = ⟨some w, fun h => hwz (congrArg Subtype.val (Option.some.inj h))⟩ := Subtype.ext ha
            rw [ha_eq]
            have hreach1 := hlift W hwD ha1D hWD
            rcases (hnbrD a1 ha1D b1 ha1b1).resolve_left hb1notD with hb1u0 | hb1S
            · have hadj1 : (He.induce {v | v ≠ some z0}).Adj
                  ⟨some ⟨a1, Finset.mem_insert_of_mem ha1D⟩, fun h => ha1z (congrArg Subtype.val (Option.some.inj h))⟩
                  ⟨some u0', fun h => hzu (Option.some.inj h).symm⟩ :=
                Or.inl (by change G.Adj a1 u0; rw [← hb1u0]; exact ha1b1)
              have hadj2 : (He.induce {v | v ≠ some z0}).Adj
                  ⟨some u0', fun h => hzu (Option.some.inj h).symm⟩ ⟨none, by simp⟩ :=
                Or.inr (by simp [SimpleGraph.fromEdgeSet_adj])
              exact hreach1.trans ((SimpleGraph.Adj.reachable hadj1).trans (SimpleGraph.Adj.reachable hadj2))
            · have hadj1 : (He.induce {v | v ≠ some z0}).Adj
                  ⟨some ⟨a1, Finset.mem_insert_of_mem ha1D⟩, fun h => ha1z (congrArg Subtype.val (Option.some.inj h))⟩
                  ⟨none, by simp⟩ := Or.inl ⟨b1, hb1S, ha1b1⟩
              exact hreach1.trans (SimpleGraph.Adj.reachable hadj1)
      exact SimpleGraph.Connected.mk fun a b => (hto a).trans (hto b).symm

/- ### Part 2: Cut-Pairs, End-Blocks, Path-Avoidance, and 2-Vertex Menger -/

private def IsCutPair {n : ℕ} (G : SimpleGraph (Fin n)) (C K : Finset (Fin n)) (c : Fin n) : Prop :=
  K ⊆ C ∧ c ∈ C ∧ c ∉ K ∧ K.Nonempty ∧ (∃ r ∈ C, r ∉ K ∧ r ≠ c) ∧
  (G.induce (K : Set (Fin n))).Connected ∧
  (∀ u ∈ K, ∀ v ∈ C, G.Adj u v → v ∈ K ∨ v = c)

private def IsEndBlock {n : ℕ} (G : SimpleGraph (Fin n)) (C K : Finset (Fin n)) (c : Fin n) : Prop :=
  IsCutPair G C K c ∧ ∀ K' c', IsCutPair G C K' c' → K' ⊆ K → K' = K

private lemma simple_path_avoids_cutpair {n : ℕ} {G : SimpleGraph (Fin n)} {C K : Finset (Fin n)} {c : Fin n}
    (hcp : IsCutPair G C K c)
    {u v : {w : Fin n // w ∈ C}} (P : (G.induce (C : Set (Fin n))).Walk u v) (hP : P.IsPath)
    (hu : u.1 ∉ K) (hv : v.1 ∉ K) :
    ∀ w ∈ P.support, w.1 ∉ K := by
  obtain ⟨_, _, _, _, _, _, hsep⟩ := hcp
  induction P with
  | @nil a =>
    intro w hw
    simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    rw [hw]; exact hu
  | @cons a b d hab rest ih =>
    have hnd := hP.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    have hrest_p : rest.IsPath := by rw [SimpleGraph.Walk.isPath_def]; exact hnd.2
    by_cases hb : b.1 ∈ K
    · exfalso
      have ha_c : a.1 = c := (hsep b.1 hb a.1 a.2 hab.symm).resolve_left hu
      -- Find first exit of `rest` from `K`: it must hit `c = a`, contradicting `a ∉ rest.support`!
      have hexit : ∀ {p q : {w : Fin n // w ∈ C}} (Q : (G.induce (C : Set (Fin n))).Walk p q),
          p.1 ∈ K → q.1 ∉ K → ∃ w ∈ Q.support, w.1 = c := by
        intro p q Q
        induction Q with
        | @nil z => intro hp hq; exact (hq hp).elim
        | @cons p1 p2 p3 h12 restQ ihQ =>
          intro hp1 hq
          by_cases hp2 : p2.1 ∈ K
          · obtain ⟨w, hw, hwc⟩ := ihQ hp2 hq
            exact ⟨w, List.mem_cons_of_mem _ hw, hwc⟩
          · exact ⟨p2, List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _),
              (hsep p1.1 hp1 p2.1 p2.2 h12).resolve_left hp2⟩
      obtain ⟨w, hw_sup, hwc⟩ := hexit rest hb hv
      have hwa : w = a := Subtype.ext (hwc.trans ha_c.symm)
      exact hnd.1 (hwa ▸ hw_sup)
    · intro w hw
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hwr
      · exact hu
      · exact ih hrest_p hb hv w hwr

private lemma cutpair_has_edge_to_c {n : ℕ} {G : SimpleGraph (Fin n)} {C K : Finset (Fin n)} {c : Fin n}
    (hCconn : (G.induce (C : Set (Fin n))).Connected)
    (hcp : IsCutPair G C K c) :
    ∃ u ∈ K, G.Adj u c := by
  obtain ⟨hKC, _, hcK, ⟨u0, hu0⟩, ⟨r, hrC, hrK, hrc⟩, _, hsep⟩ := hcp
  obtain ⟨W⟩ := hCconn.preconnected ⟨u0, hKC hu0⟩ ⟨r, hrC⟩
  have hexit : ∀ {p q : {w : Fin n // w ∈ C}} (Q : (G.induce (C : Set (Fin n))).Walk p q),
      p.1 ∈ K → q.1 ∉ K → ∃ u ∈ K, G.Adj u c := by
    intro p q Q
    induction Q with
    | @nil z => intro hp hq; exact (hq hp).elim
    | @cons p1 p2 p3 h12 rest ih =>
      intro hp1 hq
      by_cases hp2 : p2.1 ∈ K
      · exact ih hp2 hq
      · exact ⟨p1.1, hp1, (hsep p1.1 hp1 p2.1 p2.2 h12).resolve_left hp2 ▸ h12⟩
  exact hexit W hu0 hrK

private lemma endblock_exists_in_cutpair {n : ℕ} {G : SimpleGraph (Fin n)} {C K0 : Finset (Fin n)} {c0 : Fin n}
    (hCconn : (G.induce (C : Set (Fin n))).Connected)
    (hcp0 : IsCutPair G C K0 c0) :
    ∃ K c, IsEndBlock G C K c ∧ K ⊆ K0 ∧ (c ∈ K0 ∨ c = c0) := by
  let fam : Finset (Finset (Fin n)) := K0.powerset.filter fun K => ∃ c, IsCutPair G C K c
  have hne : fam.Nonempty := ⟨K0, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), c0, hcp0⟩⟩
  obtain ⟨K, hKfam, hKmin⟩ := Finset.exists_min_image fam Finset.card hne
  obtain ⟨hKpow, c, hcp⟩ := Finset.mem_filter.mp hKfam
  have hKsub : K ⊆ K0 := Finset.mem_powerset.mp hKpow
  have heb : IsEndBlock G C K c := by
    refine ⟨hcp, fun K' c' hcp' hK'K => ?_⟩
    have hK'fam : K' ∈ fam := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hK'K.trans hKsub), c', hcp'⟩
    exact Finset.eq_of_subset_of_card_le hK'K (hKmin K' hK'fam)
  obtain ⟨u, huK, huc⟩ := cutpair_has_edge_to_c hCconn hcp
  have hc_loc : c ∈ K0 ∨ c = c0 := hcp0.2.2.2.2.2.2 u (hKsub huK) c hcp.2.1 huc
  exact ⟨K, c, heb, hKsub, hc_loc⟩

private lemma endblock_two_conn_or_singleton {n : ℕ} {G : SimpleGraph (Fin n)} {C K : Finset (Fin n)} {c : Fin n}
    (hCconn : (G.induce (C : Set (Fin n))).Connected)
    (heb : IsEndBlock G C K c) :
    K.card = 1 ∨
      ((G.induce ((insert c K : Finset (Fin n)) : Set (Fin n))).Connected ∧
        ∀ z : {v : Fin n // v ∈ insert c K},
          ((G.induce ((insert c K : Finset (Fin n)) : Set (Fin n))).induce {w | w ≠ z}).Connected) := by
  obtain ⟨hcp, hmin⟩ := heb
  obtain ⟨hKC, hcC, hcK, hKne, ⟨r, hrC, hrK, hrc⟩, hKconn, hsep⟩ := hcp
  by_cases hK1 : K.card = 1
  · exact Or.inl hK1
  · right
    have hK2 : 2 ≤ K.card := by have := Finset.card_pos.mpr hKne; omega
    let B : Finset (Fin n) := insert c K
    let GB := G.induce (B : Set (Fin n))
    obtain ⟨u0, hu0K, hu0c⟩ := cutpair_has_edge_to_c hCconn ⟨hKC, hcC, hcK, hKne, ⟨r, hrC, hrK, hrc⟩, hKconn, hsep⟩
    have hGB_conn : GB.Connected := by
      haveI : Nonempty {v : Fin n // v ∈ B} := ⟨⟨c, Finset.mem_insert_self _ _⟩⟩
      let homK : G.induce (K : Set (Fin n)) →g GB := ⟨fun a => ⟨a.1, Finset.mem_insert_of_mem a.2⟩, fun h => h⟩
      have hto : ∀ v : {w : Fin n // w ∈ B}, GB.Reachable v ⟨c, Finset.mem_insert_self _ _⟩ := by
        intro v
        rcases Finset.mem_insert.mp v.2 with hvc | hvK
        · have : v = ⟨c, Finset.mem_insert_self _ _⟩ := Subtype.ext hvc; rw [this]
        · obtain ⟨W⟩ := hKconn.preconnected ⟨v.1, hvK⟩ ⟨u0, hu0K⟩
          exact (W.map homK).reachable.trans (SimpleGraph.Adj.reachable (show GB.Adj (homK ⟨u0, hu0K⟩) ⟨c, Finset.mem_insert_self _ _⟩ from hu0c))
      exact SimpleGraph.Connected.mk fun a b => (hto a).trans (hto b).symm
    refine ⟨hGB_conn, fun z => ?_⟩
    by_cases hzc : z.1 = c
    · -- Removing `c` leaves `K`, which is connected!
      let iso : G.induce (K : Set (Fin n)) ≃g GB.induce {w | w ≠ z} :=
        { toFun := fun a => ⟨⟨a.1, Finset.mem_insert_of_mem a.2⟩, fun h => hcK (by have hv : a.1 = c := (congrArg Subtype.val h).trans hzc; exact hv ▸ a.2)⟩
          invFun := fun a => ⟨a.1.1, (Finset.mem_insert.mp a.1.2).resolve_left (fun h => a.2 (Subtype.ext (h.trans hzc.symm)))⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := fun {_ _} => Iff.rfl }
      haveI : Nonempty ↑({w : {v : Fin n // v ∈ B} | w ≠ z}) := ⟨iso ⟨u0, hu0K⟩⟩
      refine SimpleGraph.Connected.mk fun a b => ?_
      obtain ⟨W⟩ := hKconn.preconnected (iso.symm a) (iso.symm b)
      have h1 : iso (iso.symm a) = a := iso.apply_symm_apply a
      have h2 : iso (iso.symm b) = b := iso.apply_symm_apply b
      rw [← h1, ← h2]; exact (W.map iso.toHom).reachable
    · -- `z ∈ K`: every vertex of `B \ {z}` must reach `c` in `GB - z`, else a non-`c` component contradicts minimality!
      have hzK : z.1 ∈ K := (Finset.mem_insert.mp z.2).resolve_left hzc
      let c' : {w : {v : Fin n // v ∈ B} // w ≠ z} := ⟨⟨c, Finset.mem_insert_self _ _⟩, fun h => hzc (congrArg Subtype.val h).symm⟩
      haveI : Nonempty ↑({w : {v : Fin n // v ∈ B} | w ≠ z}) := ⟨c'⟩
      have hto : ∀ a : {w : {v : Fin n // v ∈ B} // w ≠ z}, (GB.induce {w | w ≠ z}).Reachable a c' := by
        intro a; by_contra hnot
        let K' : Finset (Fin n) := K.filter fun w => ∃ hw : w ∈ B, ∃ hwz : (⟨w, hw⟩ : {v : Fin n // v ∈ B}) ≠ z,
          (GB.induce {v | v ≠ z}).Reachable a ⟨⟨w, hw⟩, hwz⟩
        have haK : a.1.1 ∈ K := (Finset.mem_insert.mp a.1.2).resolve_left
          (fun h => hnot (by have : a = c' := Subtype.ext (Subtype.ext h); rw [this]))
        have haK' : a.1.1 ∈ K' := Finset.mem_filter.mpr ⟨haK, a.1.2, a.2, SimpleGraph.Reachable.refl _⟩
        have hK'sub : K' ⊆ K := Finset.filter_subset _ _
        have hz_notK' : z.1 ∉ K' := fun h => by
          obtain ⟨_, _, hwz, _⟩ := Finset.mem_filter.mp h; exact hwz (Subtype.ext rfl)
        have hK'conn : (G.induce (K' : Set (Fin n))).Connected := by
          haveI : Nonempty {v : Fin n // v ∈ K'} := ⟨⟨a.1.1, haK'⟩⟩
          have hreach_a : ∀ p : {v : Fin n // v ∈ K'}, (G.induce (K' : Set (Fin n))).Reachable ⟨a.1.1, haK'⟩ p := by
            intro p
            obtain ⟨_, hpB, hpz, ⟨W⟩⟩ := Finset.mem_filter.mp p.2
            have hlift : ∀ {u1 u2 : {w : {v : Fin n // v ∈ B} // w ≠ z}} (P : (GB.induce {v | v ≠ z}).Walk u1 u2),
                (GB.induce {v | v ≠ z}).Reachable a u1 →
                ∃ hu1 : u1.1.1 ∈ K', ∃ hu2 : u2.1.1 ∈ K',
                  (G.induce (K' : Set (Fin n))).Reachable ⟨u1.1.1, hu1⟩ ⟨u2.1.1, hu2⟩ := by
              intro u1 u2 P
              induction P with
              | @nil q =>
                intro hq
                have hqK : q.1.1 ∈ K := (Finset.mem_insert.mp q.1.2).resolve_left
                  (fun h => hnot (hq.trans (by have : q = c' := Subtype.ext (Subtype.ext h); rw [this])))
                have hqK' : q.1.1 ∈ K' := Finset.mem_filter.mpr ⟨hqK, q.1.2, q.2, hq⟩
                exact ⟨hqK', hqK', SimpleGraph.Reachable.refl _⟩
              | @cons q1 q2 q3 h12 rest ih =>
                intro hq1
                have hq2 : (GB.induce {v | v ≠ z}).Reachable a q2 := hq1.trans (SimpleGraph.Adj.reachable h12)
                obtain ⟨hq2K', hq3K', hr23⟩ := ih hq2
                have hq1K : q1.1.1 ∈ K := (Finset.mem_insert.mp q1.1.2).resolve_left
                  (fun h => hnot (hq1.trans (by have : q1 = c' := Subtype.ext (Subtype.ext h); rw [this])))
                have hq1K' : q1.1.1 ∈ K' := Finset.mem_filter.mpr ⟨hq1K, q1.1.2, q1.2, hq1⟩
                exact ⟨hq1K', hq3K', (SimpleGraph.Adj.reachable (show (G.induce (K' : Set (Fin n))).Adj ⟨q1.1.1, hq1K'⟩ ⟨q2.1.1, hq2K'⟩ from h12)).trans hr23⟩
            obtain ⟨_, _, hr⟩ := hlift W (SimpleGraph.Reachable.refl _)
            exact hr
          exact SimpleGraph.Connected.mk fun p q => (hreach_a p).symm.trans (hreach_a q)
        have hK'sep : ∀ u ∈ K', ∀ v ∈ C, G.Adj u v → v ∈ K' ∨ v = z.1 := by
          intro u huK' v hvC huv
          by_cases hvz : v = z.1
          · exact Or.inr hvz
          · left
            obtain ⟨huK, huB, huz, hru⟩ := Finset.mem_filter.mp huK'
            have hvB : v ∈ B := by
              rcases hsep u huK v hvC huv with hvK | hvc
              · exact Finset.mem_insert_of_mem hvK
              · exact hvc ▸ Finset.mem_insert_self _ _
            have hvz' : (⟨v, hvB⟩ : {w : Fin n // w ∈ B}) ≠ z := fun h => hvz (congrArg Subtype.val h)
            have hrv : (GB.induce {w | w ≠ z}).Reachable a ⟨⟨v, hvB⟩, hvz'⟩ :=
              hru.trans (SimpleGraph.Adj.reachable (show (GB.induce {w | w ≠ z}).Adj ⟨⟨u, huB⟩, huz⟩ ⟨⟨v, hvB⟩, hvz'⟩ from huv))
            have hvK : v ∈ K := (Finset.mem_insert.mp hvB).resolve_left
              (fun h => hnot (hrv.trans (by have : (⟨⟨v, hvB⟩, hvz'⟩ : {w : {v : Fin n // v ∈ B} // w ≠ z}) = c' := Subtype.ext (Subtype.ext h); rw [this])))
            exact Finset.mem_filter.mpr ⟨hvK, hvB, hvz', hrv⟩
        have hK'cp : IsCutPair G C K' z.1 :=
          ⟨hK'sub.trans hKC, hKC hzK, hz_notK', ⟨a.1.1, haK'⟩, ⟨c, hcC, fun h => hcK (hK'sub h), Ne.symm hzc⟩, hK'conn, hK'sep⟩
        have hEq := hmin K' z.1 hK'cp hK'sub
        exact hz_notK' (by rw [hEq]; exact hzK)
      exact SimpleGraph.Connected.mk fun a b => (hto a).trans (hto b).symm

private lemma endblock_disjoint {n : ℕ} {G : SimpleGraph (Fin n)} {C K1 K2 : Finset (Fin n)} {c1 c2 : Fin n}
    (hCconn : (G.induce (C : Set (Fin n))).Connected)
    (heb1 : IsEndBlock G C K1 c1) (heb2 : IsEndBlock G C K2 c2) (hne : K1 ≠ K2) :
    Disjoint K1 K2 := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  have hcp1 := heb1.1
  have hcp2 := heb2.1
  have ⟨_, hmin1⟩ := heb1
  have ⟨_, hmin2⟩ := heb2
  have ⟨hK1C, hc1C, hc1K1, _, ⟨r1, hr1C, hr1K1, hr1c1⟩, hK1conn, hsep1⟩ := hcp1
  have ⟨hK2C, hc2C, hc2K2, _, ⟨r2, hr2C, hr2K2, hr2c2⟩, hK2conn, hsep2⟩ := hcp2
  have hsub_if_not : ∀ {A B : Finset (Fin n)} {cB : Fin n},
      A ⊆ C → (G.induce (A : Set (Fin n))).Connected →
      (∀ u ∈ B, ∀ w ∈ C, G.Adj u w → w ∈ B ∨ w = cB) →
      cB ∉ A → (∃ w, w ∈ A ∧ w ∈ B) → A ⊆ B := by
    intro A B cB hAC hAconn hsepB hcBA ⟨w0, hw0A, hw0B⟩ u huA
    obtain ⟨W⟩ := hAconn.preconnected ⟨w0, hw0A⟩ ⟨u, huA⟩
    have hwalk : ∀ {p q : {z : Fin n // z ∈ A}} (P : (G.induce (A : Set (Fin n))).Walk p q), p.1 ∈ B → q.1 ∈ B := by
      intro p q P
      induction P with
      | nil => exact id
      | @cons p1 p2 _ h12 _ ih =>
        intro hp1; apply ih
        exact (hsepB p1.1 hp1 p2.1 (hAC p2.2) h12).resolve_right (fun h => hcBA (h ▸ p2.2))
    exact hwalk W hw0B
  by_cases hc2K1 : c2 ∈ K1
  · by_cases hc1K2 : c1 ∈ K2
    · -- Both `c2 ∈ K1` and `c1 ∈ K2`: take the component `M` of `C - c1` containing `r1`!
      let GC1 := (G.induce (C : Set (Fin n))).induce {w | w ≠ ⟨c1, hc1C⟩}
      let M : Finset (Fin n) := C.filter fun w => ∃ hw : w ∈ C, ∃ hwc : (⟨w, hw⟩ : {z : Fin n // z ∈ C}) ≠ ⟨c1, hc1C⟩,
        GC1.Reachable ⟨⟨r1, hr1C⟩, fun h => hr1c1 (congrArg Subtype.val h)⟩ ⟨⟨w, hw⟩, hwc⟩
      have hr1M : r1 ∈ M := Finset.mem_filter.mpr ⟨hr1C, hr1C, fun h => hr1c1 (congrArg Subtype.val h), SimpleGraph.Reachable.refl _⟩
      have hMC : M ⊆ C := Finset.filter_subset _ _
      have hc1M : c1 ∉ M := fun h => by
        obtain ⟨_, _, hwc, _⟩ := Finset.mem_filter.mp h; exact hwc rfl
      have hM_disj_K1 : Disjoint M K1 := by
        rw [Finset.disjoint_left]; intro w hwM hwK1
        obtain ⟨_, hwC, hwc, ⟨W⟩⟩ := Finset.mem_filter.mp hwM
        have hback : ∀ {p q : {z : {a : Fin n // a ∈ C} // z ≠ ⟨c1, hc1C⟩}} (P : GC1.Walk p q),
            q.1.1 ∈ K1 → p.1.1 ∈ K1 := by
          intro p q P
          induction P with
          | nil => exact id
          | @cons p1 p2 _ h12 _ ih =>
            intro hq; have hp2 := ih hq
            exact (hsep1 p2.1.1 hp2 p1.1.1 p1.1.2 h12.symm).resolve_right (fun h => p1.2 (Subtype.ext h))
        exact hr1K1 (hback W hwK1)
      have hMconn : (G.induce (M : Set (Fin n))).Connected := by
        haveI : Nonempty {z : Fin n // z ∈ M} := ⟨⟨r1, hr1M⟩⟩
        have hto : ∀ p : {z : Fin n // z ∈ M}, (G.induce (M : Set (Fin n))).Reachable ⟨r1, hr1M⟩ p := by
          intro p; obtain ⟨_, hpC, hpc, ⟨W⟩⟩ := Finset.mem_filter.mp p.2
          have hlift : ∀ {u1 u2 : {z : {a : Fin n // a ∈ C} // z ≠ ⟨c1, hc1C⟩}} (P : GC1.Walk u1 u2),
              GC1.Reachable ⟨⟨r1, hr1C⟩, fun h => hr1c1 (congrArg Subtype.val h)⟩ u1 →
              ∃ h1 : u1.1.1 ∈ M, ∃ h2 : u2.1.1 ∈ M, (G.induce (M : Set (Fin n))).Reachable ⟨u1.1.1, h1⟩ ⟨u2.1.1, h2⟩ := by
            intro u1 u2 P
            induction P with
            | @nil q =>
              intro hq; exact ⟨Finset.mem_filter.mpr ⟨q.1.2, q.1.2, q.2, hq⟩,
                Finset.mem_filter.mpr ⟨q.1.2, q.1.2, q.2, hq⟩, SimpleGraph.Reachable.refl _⟩
            | @cons q1 q2 _ h12 _ ih =>
              intro hq1
              obtain ⟨hq2M, hq3M, hr⟩ := ih (hq1.trans (SimpleGraph.Adj.reachable h12))
              have hq1M : q1.1.1 ∈ M := Finset.mem_filter.mpr ⟨q1.1.2, q1.1.2, q1.2, hq1⟩
              exact ⟨hq1M, hq3M, (SimpleGraph.Adj.reachable (show (G.induce (M : Set (Fin n))).Adj ⟨q1.1.1, hq1M⟩ ⟨q2.1.1, hq2M⟩ from h12)).trans hr⟩
          obtain ⟨_, _, hr⟩ := hlift W (SimpleGraph.Reachable.refl _)
          exact hr
        exact SimpleGraph.Connected.mk fun a b => (hto a).symm.trans (hto b)
      have hMsep : ∀ u ∈ M, ∀ w ∈ C, G.Adj u w → w ∈ M ∨ w = c1 := by
        intro u huM w hwC huw
        by_cases hwc : w = c1
        · exact Or.inr hwc
        · left; obtain ⟨_, huC, huc, hru⟩ := Finset.mem_filter.mp huM
          have hwc' : (⟨w, hwC⟩ : {z : Fin n // z ∈ C}) ≠ ⟨c1, hc1C⟩ := fun h => hwc (congrArg Subtype.val h)
          exact Finset.mem_filter.mpr ⟨hwC, hwC, hwc', hru.trans (SimpleGraph.Adj.reachable (show GC1.Adj ⟨⟨u, huC⟩, huc⟩ ⟨⟨w, hwC⟩, hwc'⟩ from huw))⟩
      have hMcp : IsCutPair G C M c1 :=
        ⟨hMC, hc1C, hc1M, ⟨r1, hr1M⟩, ⟨v, hK1C hv1, Finset.disjoint_right.mp hM_disj_K1 hv1, fun h => hc1K1 (h ▸ hv1)⟩, hMconn, hMsep⟩
      obtain ⟨u, huM, huc1⟩ := cutpair_has_edge_to_c hCconn hMcp
      have hc2M : c2 ∉ M := Finset.disjoint_right.mp hM_disj_K1 hc2K1
      have huK2 : u ∈ K2 := (hsep2 c1 hc1K2 u (hMC huM) huc1.symm).resolve_right (fun h => hc2M (h ▸ huM))
      have hMK2 : M ⊆ K2 := hsub_if_not hMC hMconn hsep2 hc2M ⟨u, huM, huK2⟩
      have hEq := hmin2 M c1 hMcp hMK2
      exact hc1M (hEq ▸ hc1K2)
    · have hK2K1 : K2 ⊆ K1 := hsub_if_not hK2C hK2conn hsep1 hc1K2 ⟨v, hv2, hv1⟩
      exact hne (hmin1 K2 c2 hcp2 hK2K1).symm
  · have hK1K2 : K1 ⊆ K2 := hsub_if_not hK1C hK1conn hsep2 hc2K1 ⟨v, hv1, hv2⟩
    exact hne (hmin2 K1 c1 hcp1 hK1K2)

/-- Göring's (2000) half-page proof of 2-vertex Menger's theorem by strong induction on `|E(H)|`. -/
private lemma menger2 {V : Type*} [Fintype V] (H : SimpleGraph V) (a1 a2 b1 b2 : V)
    (ha : a1 ≠ a2) (hb : b1 ≠ b2)
    (hno1 : ∀ z : V, ∃ (p q : {w : V // w ≠ z}),
      (p.1 = a1 ∨ p.1 = a2) ∧ (q.1 = b1 ∨ q.1 = b2) ∧ (H.induce {w | w ≠ z}).Reachable p q) :
    (∃ P1 : H.Walk a1 b1, ∃ P2 : H.Walk a2 b2, P1.IsPath ∧ P2.IsPath ∧ ∀ v ∈ P1.support, v ∉ P2.support) ∨
    (∃ P1 : H.Walk a1 b2, ∃ P2 : H.Walk a2 b1, P1.IsPath ∧ P2.IsPath ∧ ∀ v ∈ P1.support, v ∉ P2.support) := by
  suffices hmain : ∀ m : ℕ, ∀ (H : SimpleGraph V), H.edgeFinset.card ≤ m →
      ∀ (a1 a2 b1 b2 : V), a1 ≠ a2 → b1 ≠ b2 →
      (∀ z : V, ∃ (p q : {w : V // w ≠ z}),
        (p.1 = a1 ∨ p.1 = a2) ∧ (q.1 = b1 ∨ q.1 = b2) ∧ (H.induce {w | w ≠ z}).Reachable p q) →
      (∃ P1 : H.Walk a1 b1, ∃ P2 : H.Walk a2 b2, P1.IsPath ∧ P2.IsPath ∧ ∀ v ∈ P1.support, v ∉ P2.support) ∨
      (∃ P1 : H.Walk a1 b2, ∃ P2 : H.Walk a2 b1, P1.IsPath ∧ P2.IsPath ∧ ∀ v ∈ P1.support, v ∉ P2.support) by
    exact hmain H.edgeFinset.card H (le_refl _) a1 a2 b1 b2 ha hb hno1
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro H hm a1 a2 b1 b2 ha hb hno1
    -- Helper: lift a walk in `H - z` to a simple path in `H` avoiding `z`.
    have lift_avoid : ∀ (z u v : V) (huz : u ≠ z) (hvz : v ≠ z),
        (H.induce {w | w ≠ z}).Reachable ⟨u, huz⟩ ⟨v, hvz⟩ →
        ∃ P : H.Walk u v, P.IsPath ∧ z ∉ P.support := by
      intro z u v huz hvz ⟨W⟩
      let hom : H.induce {w | w ≠ z} →g H := ⟨Subtype.val, fun h => h⟩
      let P := (W.toPath.1).map hom
      have hPp : P.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
        exact W.toPath.2.support_nodup.map Subtype.val_injective
      have hzP : z ∉ P.support := by
        intro hz; rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
        obtain ⟨w, _, hwz⟩ := hz; exact w.2 hwz
      exact ⟨P, hPp, hzP⟩
    -- Base overlap cases: any vertex in `{a1, a2} ∩ {b1, b2}` closes immediately via `hno1` at that vertex!
    by_cases h11 : a1 = b1
    · subst h11
      obtain ⟨p, q, hp, hq, hr⟩ := hno1 a1
      have hp2 : p.1 = a2 := hp.resolve_left p.2
      have hq2 : q.1 = b2 := hq.resolve_left q.2
      have hr' : (H.induce {w | w ≠ a1}).Reachable ⟨a2, ha.symm⟩ ⟨b2, hb.symm⟩ := by
        have h1 : p = ⟨a2, ha.symm⟩ := Subtype.ext hp2
        have h2 : q = ⟨b2, hb.symm⟩ := Subtype.ext hq2
        rwa [← h1, ← h2]
      obtain ⟨P2, hP2p, hP2a⟩ := lift_avoid a1 a2 b2 ha.symm hb.symm hr'
      left; refine ⟨SimpleGraph.Walk.nil, P2, SimpleGraph.Walk.IsPath.nil, hP2p, fun v hv => ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
      rwa [hv]
    by_cases h12 : a1 = b2
    · subst h12
      obtain ⟨p, q, hp, hq, hr⟩ := hno1 a1
      have hp2 : p.1 = a2 := hp.resolve_left p.2
      have hq1 : q.1 = b1 := hq.resolve_right q.2
      have hr' : (H.induce {w | w ≠ a1}).Reachable ⟨a2, ha.symm⟩ ⟨b1, hb⟩ := by
        have h1 : p = ⟨a2, ha.symm⟩ := Subtype.ext hp2
        have h2 : q = ⟨b1, hb⟩ := Subtype.ext hq1
        rwa [← h1, ← h2]
      obtain ⟨P2, hP2p, hP2a⟩ := lift_avoid a1 a2 b1 ha.symm hb hr'
      right; refine ⟨SimpleGraph.Walk.nil, P2, SimpleGraph.Walk.IsPath.nil, hP2p, fun v hv => ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
      rwa [hv]
    by_cases h21 : a2 = b1
    · subst h21
      obtain ⟨p, q, hp, hq, hr⟩ := hno1 a2
      have hp1 : p.1 = a1 := hp.resolve_right p.2
      have hq2 : q.1 = b2 := hq.resolve_left q.2
      have hr' : (H.induce {w | w ≠ a2}).Reachable ⟨a1, ha⟩ ⟨b2, hb.symm⟩ := by
        have h1 : p = ⟨a1, ha⟩ := Subtype.ext hp1
        have h2 : q = ⟨b2, hb.symm⟩ := Subtype.ext hq2
        rwa [← h1, ← h2]
      obtain ⟨P1, hP1p, hP1a⟩ := lift_avoid a2 a1 b2 ha hb.symm hr'
      right; refine ⟨P1, SimpleGraph.Walk.nil, hP1p, SimpleGraph.Walk.IsPath.nil, fun v hv h2 => ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
      exact hP1a (h2 ▸ hv)
    by_cases h22 : a2 = b2
    · subst h22
      obtain ⟨p, q, hp, hq, hr⟩ := hno1 a2
      have hp1 : p.1 = a1 := hp.resolve_right p.2
      have hq1 : q.1 = b1 := hq.resolve_right q.2
      have hr' : (H.induce {w | w ≠ a2}).Reachable ⟨a1, ha⟩ ⟨b1, hb⟩ := by
        have h1 : p = ⟨a1, ha⟩ := Subtype.ext hp1
        have h2 : q = ⟨b1, hb⟩ := Subtype.ext hq1
        rwa [← h1, ← h2]
      obtain ⟨P1, hP1p, hP1a⟩ := lift_avoid a2 a1 b1 ha hb hr'
      left; refine ⟨P1, SimpleGraph.Walk.nil, hP1p, SimpleGraph.Walk.IsPath.nil, fun v hv h2 => ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
      exact hP1a (h2 ▸ hv)
    -- Now `{a1, a2}` and `{b1, b2}` are completely disjoint! Hence `H` must have at least one edge.
    have hedge_ex : H.edgeFinset.Nonempty := by
      obtain ⟨p, q, hp, hq, ⟨W⟩⟩ := hno1 a2
      have hp1 : p.1 = a1 := hp.resolve_right p.2
      have hne : p ≠ q := fun h => by
        have heq : p.1 = q.1 := congrArg Subtype.val h
        rcases hq with h1 | h2
        · exact h11 (hp1.symm.trans (heq.trans h1))
        · exact h12 (hp1.symm.trans (heq.trans h2))
      cases W with
      | nil => exact (hne rfl).elim
      | @cons _ p2 _ hadj _ => exact ⟨s(p.1, p2.1), SimpleGraph.mem_edgeFinset.mpr hadj⟩
    obtain ⟨e, heH⟩ := hedge_ex
    induction e using Sym2.ind with
    | _ u0 v0 =>
      have huv0 : H.Adj u0 v0 := SimpleGraph.mem_edgeFinset.mp heH
      let He : SimpleGraph V := H \ SimpleGraph.fromEdgeSet {s(u0, v0)}
      have hHe_lt : He.edgeFinset.card < H.edgeFinset.card := by
        refine Finset.card_lt_card ⟨fun s hs => ?_, fun hsub => ?_⟩
        · rw [SimpleGraph.mem_edgeFinset] at hs ⊢
          exact SimpleGraph.edgeSet_mono sdiff_le hs
        · have hmem := hsub heH
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hmem
          exact hmem.2 (by simp [SimpleGraph.fromEdgeSet_adj, huv0.ne])
      by_cases hHe_ok : ∀ z : V, ∃ (p q : {w : V // w ≠ z}),
          (p.1 = a1 ∨ p.1 = a2) ∧ (q.1 = b1 ∨ q.1 = b2) ∧ (He.induce {w | w ≠ z}).Reachable p q
      · -- `H - e` still has no 1-vertex separator: apply IH directly!
        let hom : He →g H := ⟨id, fun h => h.1⟩
        rcases ih He.edgeFinset.card (by omega) He (le_of_eq (congrArg Finset.card (by ext e; simp))) a1 a2 b1 b2 ha hb hHe_ok with
          ⟨P1, P2, hP1, hP2, hdj⟩ | ⟨P1, P2, hP1, hP2, hdj⟩
        · left; refine ⟨P1.map hom, P2.map hom, ?_, ?_, fun v hv1 hv2 => ?_⟩
          · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact hP1.support_nodup.map Function.injective_id
          · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact hP2.support_nodup.map Function.injective_id
          · rw [SimpleGraph.Walk.support_map, List.mem_map] at hv1 hv2
            obtain ⟨w1, hw1, rfl⟩ := hv1; obtain ⟨w2, hw2, heq⟩ := hv2
            exact hdj w1 hw1 ((show w2 = w1 from heq) ▸ hw2)
        · right; refine ⟨P1.map hom, P2.map hom, ?_, ?_, fun v hv1 hv2 => ?_⟩
          · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact hP1.support_nodup.map Function.injective_id
          · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact hP2.support_nodup.map Function.injective_id
          · rw [SimpleGraph.Walk.support_map, List.mem_map] at hv1 hv2
            obtain ⟨w1, hw1, rfl⟩ := hv1; obtain ⟨w2, hw2, heq⟩ := hv2
            exact hdj w1 hw1 ((show w2 = w1 from heq) ▸ hw2)
      · -- `H - e` has a 1-vertex separator `z`! Split along `A_side` / `B_side` in `(H - e) - z`.
        push_neg at hHe_ok
        obtain ⟨z, hz_sep⟩ := hHe_ok
        let A_side : Finset V := Finset.univ.filter fun w => ∃ hwz : w ≠ z,
          ∃ p : {x : V // x ≠ z}, (p.1 = a1 ∨ p.1 = a2) ∧ (He.induce {x | x ≠ z}).Reachable p ⟨w, hwz⟩
        have hzA : z ∉ A_side := fun h => by
          obtain ⟨_, hwz, _⟩ := Finset.mem_filter.mp h; exact hwz rfl
        have ha1_in : a1 ≠ z → a1 ∈ A_side := fun h =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, ⟨a1, h⟩, Or.inl rfl, SimpleGraph.Reachable.refl _⟩
        have ha2_in : a2 ≠ z → a2 ∈ A_side := fun h =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, ⟨a2, h⟩, Or.inr rfl, SimpleGraph.Reachable.refl _⟩
        have hb1_out : b1 ∉ A_side := fun h => by
          obtain ⟨_, hwz, p, hp, hr⟩ := Finset.mem_filter.mp h
          exact hz_sep p ⟨b1, hwz⟩ hp (Or.inl rfl) hr
        have hb2_out : b2 ∉ A_side := fun h => by
          obtain ⟨_, hwz, p, hp, hr⟩ := Finset.mem_filter.mp h
          exact hz_sep p ⟨b2, hwz⟩ hp (Or.inr rfl) hr
        have hHe_closed : ∀ p q : V, p ∈ A_side → q ≠ z → He.Adj p q → q ∈ A_side := by
          intro p q hp hqz hpq
          obtain ⟨_, hpz, r, hr, hpr⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqz, r, hr,
            hpr.trans (SimpleGraph.Adj.reachable (show (He.induce {x | x ≠ z}).Adj ⟨p, hpz⟩ ⟨q, hqz⟩ from hpq))⟩
        -- `e = s(u0, v0)` MUST cross between `A_side` and `V \ (A_side ∪ {z})`!
        have he_cross : (u0 ∈ A_side ∧ v0 ∉ A_side ∧ v0 ≠ z) ∨ (v0 ∈ A_side ∧ u0 ∉ A_side ∧ u0 ≠ z) := by
          by_contra hnc
          obtain ⟨p, q, hp, hq, ⟨W⟩⟩ := hno1 z
          have hwalk : ∀ {p1 p2 : {x : V // x ≠ z}} (P : (H.induce {x | x ≠ z}).Walk p1 p2),
              p1.1 ∈ A_side → p2.1 ∈ A_side := by
            intro p1 p2 P
            induction P with
            | nil => exact id
            | @cons x1 x2 _ h12 _ ih =>
              intro hx1; apply ih
              by_cases hHe12 : He.Adj x1.1 x2.1
              · exact hHe_closed x1.1 x2.1 hx1 x2.2 hHe12
              · have hEq : (x1.1 = u0 ∧ x2.1 = v0) ∨ (x1.1 = v0 ∧ x2.1 = u0) := by
                  have : (SimpleGraph.fromEdgeSet {s(u0, v0)}).Adj x1.1 x2.1 := by
                    by_contra hnot; exact hHe12 ⟨h12, hnot⟩
                  simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at this
                  exact this.1
                by_contra hx2
                rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hnc (Or.inl ⟨hx1, hx2, x2.2⟩)
                · exact hnc (Or.inr ⟨hx1, hx2, x2.2⟩)
          have hpA : p.1 ∈ A_side := by rcases hp with h | h <;> rw [h] <;> [exact ha1_in (h ▸ p.2); exact ha2_in (h ▸ p.2)]
          have hqA := hwalk W hpA
          rcases hq with h | h
          · exact hb1_out (h ▸ hqA)
          · exact hb2_out (h ▸ hqA)
        -- WLOG pick `(u, v)` with `u ∈ A_side`, `v ∉ A_side`, `v ≠ z`, `H.Adj u v`.
        obtain ⟨u, v, huA, hvA, hvz, huv⟩ : ∃ u v : V, u ∈ A_side ∧ v ∉ A_side ∧ v ≠ z ∧ H.Adj u v := by
          rcases he_cross with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · exact ⟨u0, v0, h1, h2, h3, huv0⟩
          · exact ⟨v0, u0, h1, h2, h3, huv0.symm⟩
        have huz : u ≠ z := fun h => hzA (h ▸ huA)
        have hcross_only : ∀ p q : V, p ∈ A_side → q ∉ A_side → q ≠ z → H.Adj p q → p = u ∧ q = v := by
          intro p q hp hq hqz hpq
          by_cases hHe_pq : He.Adj p q
          · exact (hq (hHe_closed p q hp hqz hHe_pq)).elim
          · have hEq : (p = u0 ∧ q = v0) ∨ (p = v0 ∧ q = u0) := by
              have : (SimpleGraph.fromEdgeSet {s(u0, v0)}).Adj p q := by
                by_contra hnot; exact hHe_pq ⟨hpq, hnot⟩
              simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at this
              exact this.1
            rcases he_cross with ⟨hu0A, hv0A, _⟩ | ⟨hv0A, hu0A, _⟩
            · have huv_eq : u = u0 ∧ v = v0 := by
                by_cases hHe_uv : He.Adj u v
                · exact (hvA (hHe_closed u v huA hvz hHe_uv)).elim
                · have h2 : (u = u0 ∧ v = v0) ∨ (u = v0 ∧ v = u0) := by
                    have : (SimpleGraph.fromEdgeSet {s(u0, v0)}).Adj u v := by
                      by_contra hnot; exact hHe_uv ⟨huv, hnot⟩
                    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at this; exact this.1
                  rcases h2 with h | ⟨rfl, _⟩
                  · exact h
                  · exact (hv0A huA).elim
              rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨huv_eq.1.symm, huv_eq.2.symm⟩
              · exact (hv0A hp).elim
            · have huv_eq : u = v0 ∧ v = u0 := by
                by_cases hHe_uv : He.Adj u v
                · exact (hvA (hHe_closed u v huA hvz hHe_uv)).elim
                · have h2 : (u = u0 ∧ v = v0) ∨ (u = v0 ∧ v = u0) := by
                    have : (SimpleGraph.fromEdgeSet {s(u0, v0)}).Adj u v := by
                      by_contra hnot; exact hHe_uv ⟨huv, hnot⟩
                    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at this; exact this.1
                  rcases h2 with ⟨rfl, _⟩ | h
                  · exact (hu0A huA).elim
                  · exact h
              rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact (hu0A hp).elim
              · exact ⟨huv_eq.1.symm, huv_eq.2.symm⟩
        -- Define `HL` (edges inside `A_side ∪ {z}`) and `HR` (edges inside `(V \ A_side)`) on the SAME type `V`!
        let HL : SimpleGraph V :=
          { Adj := fun p q => H.Adj p q ∧ (p ∈ A_side ∨ p = z) ∧ (q ∈ A_side ∨ q = z)
            symm := ⟨fun _ _ ⟨h, hp, hq⟩ => ⟨h.symm, hq, hp⟩⟩
            loopless := ⟨fun _ ⟨h, _, _⟩ => h.ne rfl⟩ }
        let HR : SimpleGraph V :=
          { Adj := fun p q => H.Adj p q ∧ p ∉ A_side ∧ q ∉ A_side
            symm := ⟨fun _ _ ⟨h, hp, hq⟩ => ⟨h.symm, hq, hp⟩⟩
            loopless := ⟨fun _ ⟨h, _, _⟩ => h.ne rfl⟩ }
        have hHL_lt : HL.edgeFinset.card < H.edgeFinset.card := by
          refine Finset.card_lt_card ⟨fun s hs => ?_, fun hsub => ?_⟩
          · rw [SimpleGraph.mem_edgeFinset] at hs ⊢
            exact SimpleGraph.edgeSet_mono (show HL ≤ H from fun _ _ h => h.1) hs
          · have hmem := hsub (SimpleGraph.mem_edgeFinset.mpr (show s(u, v) ∈ H.edgeSet from huv))
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hmem
            rcases hmem.2.2 with h | h
            · exact hvA h
            · exact hvz h
        have hHR_lt : HR.edgeFinset.card < H.edgeFinset.card := by
          refine Finset.card_lt_card ⟨fun s hs => ?_, fun hsub => ?_⟩
          · rw [SimpleGraph.mem_edgeFinset] at hs ⊢
            exact SimpleGraph.edgeSet_mono (show HR ≤ H from fun _ _ h => h.1) hs
          · have hmem := hsub (SimpleGraph.mem_edgeFinset.mpr (show s(u, v) ∈ H.edgeSet from huv))
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hmem
            exact hmem.2.1 huA
        -- Check `HL` has no 1-vertex separator between `{a1, a2}` and `{u, z}`.
        have hHL_ok : ∀ w : V, ∃ (p q : {x : V // x ≠ w}),
            (p.1 = a1 ∨ p.1 = a2) ∧ (q.1 = u ∨ q.1 = z) ∧ (HL.induce {x | x ≠ w}).Reachable p q := by
          intro w
          obtain ⟨p, q, hp, hq, ⟨W⟩⟩ := hno1 w
          have hpAz : p.1 ∈ A_side ∨ p.1 = z := by
            by_cases hpz : p.1 = z
            · exact Or.inr hpz
            · left; rcases hp with h | h <;> rw [h] <;> [exact ha1_in (h ▸ hpz); exact ha2_in (h ▸ hpz)]
          have hqOut : q.1 ∉ A_side := by rcases hq with h | h <;> rw [h] <;> [exact hb1_out; exact hb2_out]
          have hpref : ∀ {x1 x2 : {x : V // x ≠ w}} (P : (H.induce {x | x ≠ w}).Walk x1 x2),
              (x1.1 ∈ A_side ∨ x1.1 = z) → x2.1 ∉ A_side →
              ∃ t : {x : V // x ≠ w}, (t.1 = u ∨ t.1 = z) ∧ (HL.induce {x | x ≠ w}).Reachable x1 t := by
            intro x1 x2 P
            induction P with
            | @nil y =>
              intro hy1 hy2
              rcases hy1 with h | h
              · exact (hy2 h).elim
              · exact ⟨y, Or.inr h, SimpleGraph.Reachable.refl _⟩
            | @cons y1 y2 _ h12 _ ih =>
              intro hy1 hq'
              rcases hy1 with hy1A | hy1z
              · by_cases hy2A : y2.1 ∈ A_side ∨ y2.1 = z
                · obtain ⟨t, ht, hrt⟩ := ih hy2A hq'
                  exact ⟨t, ht, (SimpleGraph.Adj.reachable (show (HL.induce {x | x ≠ w}).Adj y1 y2 from ⟨h12, Or.inl hy1A, hy2A⟩)).trans hrt⟩
                · push_neg at hy2A
                  have hEq := hcross_only y1.1 y2.1 hy1A hy2A.1 hy2A.2 h12
                  exact ⟨y1, Or.inl hEq.1, SimpleGraph.Reachable.refl _⟩
              · exact ⟨y1, Or.inr hy1z, SimpleGraph.Reachable.refl _⟩
          obtain ⟨t, ht, hrt⟩ := hpref W hpAz hqOut
          exact ⟨p, t, hp, ht, hrt⟩
        -- Check `HR` has no 1-vertex separator between `{v, z}` and `{b1, b2}` via `W.reverse`.
        have hHR_ok : ∀ w : V, ∃ (p q : {x : V // x ≠ w}),
            (p.1 = v ∨ p.1 = z) ∧ (q.1 = b1 ∨ q.1 = b2) ∧ (HR.induce {x | x ≠ w}).Reachable p q := by
          intro w
          obtain ⟨p, q, hp, hq, ⟨W⟩⟩ := hno1 w
          have hpAz : p.1 ∈ A_side ∨ p.1 = z := by
            by_cases hpz : p.1 = z
            · exact Or.inr hpz
            · left; rcases hp with h | h <;> rw [h] <;> [exact ha1_in (h ▸ hpz); exact ha2_in (h ▸ hpz)]
          have hqOut : q.1 ∉ A_side := by rcases hq with h | h <;> rw [h] <;> [exact hb1_out; exact hb2_out]
          have hrev_hit : ∀ {x1 x2 : {x : V // x ≠ w}} (P : (H.induce {x | x ≠ w}).Walk x1 x2),
              x1.1 ∉ A_side → (x2.1 ∈ A_side ∨ x2.1 = z) →
              ∃ t : {x : V // x ≠ w}, (t.1 = v ∨ t.1 = z) ∧ (HR.induce {x | x ≠ w}).Reachable x1 t := by
            intro x1 x2 P
            induction P with
            | @nil y =>
              intro hy1 hy2
              rcases hy2 with h | h
              · exact (hy1 h).elim
              · exact ⟨y, Or.inr h, SimpleGraph.Reachable.refl _⟩
            | @cons y1 y2 _ h12 _ ih =>
              intro hy1 hy3
              by_cases hy1z : y1.1 = z
              · exact ⟨y1, Or.inr hy1z, SimpleGraph.Reachable.refl _⟩
              · by_cases hy2A : y2.1 ∈ A_side
                · have hEq := hcross_only y2.1 y1.1 hy2A hy1 hy1z h12.symm
                  exact ⟨y1, Or.inl hEq.2, SimpleGraph.Reachable.refl _⟩
                · obtain ⟨t, ht, hrt⟩ := ih hy2A hy3
                  exact ⟨t, ht, (SimpleGraph.Adj.reachable (show (HR.induce {x | x ≠ w}).Adj y1 y2 from ⟨h12, hy1, hy2A⟩)).trans hrt⟩
          obtain ⟨t, ht, hrt⟩ := hrev_hit W.reverse hqOut hpAz
          exact ⟨t, q, ht, hq, hrt.symm⟩
        -- Apply IH to `HL` and `HR` and glue!
        have hL := ih HL.edgeFinset.card (by omega) HL (le_of_eq (congrArg Finset.card (by ext e; simp))) a1 a2 u z ha huz hHL_ok
        have hR := ih HR.edgeFinset.card (by omega) HR (le_of_eq (congrArg Finset.card (by ext e; simp))) v z b1 b2 hvz hb hHR_ok
        -- Helper: vertices of a walk in `HL` stay in `A_side ∪ {z}`, and in `HR` stay outside `A_side`.
        have hHL_sup : ∀ {p q : V} (P : HL.Walk p q), (p ∈ A_side ∨ p = z) → ∀ w ∈ P.support, w ∈ A_side ∨ w = z := by
          intro p q P hp
          induction P with
          | nil => intro w hw; simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw; rwa [hw]
          | @cons x1 x2 _ h12 _ ih =>
            intro w hw; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
            rcases hw with rfl | hwr
            · exact h12.2.1
            · exact ih h12.2.2 w hwr
        have hHR_sup : ∀ {p q : V} (P : HR.Walk p q), p ∉ A_side → ∀ w ∈ P.support, w ∉ A_side := by
          intro p q P hp
          induction P with
          | nil => intro w hw; simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw; rwa [hw]
          | @cons x1 x2 _ h12 _ ih =>
            intro w hw; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
            rcases hw with rfl | hwr
            · exact h12.2.1
            · exact ih h12.2.2 w hwr
        let homL : HL →g H := ⟨id, fun h => h.1⟩
        let homR : HR →g H := ⟨id, fun h => h.1⟩
        -- Glue helper: given `(PL_u : HL.Walk x1 u)`, `(PL_z : HL.Walk x2 z)` disjoint,
        -- and `(PR_v : HR.Walk v y1)`, `(PR_z : HR.Walk z y2)` disjoint -> disjoint `(x1 → y1)` and `(x2 → y2)` in `H`!
        have glue : ∀ {x1 x2 y1 y2 : V}
            (PLu : HL.Walk x1 u) (PLz : HL.Walk x2 z) (PRv : HR.Walk v y1) (PRz : HR.Walk z y2),
            PLu.IsPath → PLz.IsPath → PRv.IsPath → PRz.IsPath →
            (∀ w ∈ PLu.support, w ∉ PLz.support) → (∀ w ∈ PRv.support, w ∉ PRz.support) →
            (x1 ∈ A_side ∨ x1 = z) → (x2 ∈ A_side ∨ x2 = z) →
            ∃ Q1 : H.Walk x1 y1, ∃ Q2 : H.Walk x2 y2, Q1.IsPath ∧ Q2.IsPath ∧ ∀ w ∈ Q1.support, w ∉ Q2.support := by
          intro x1 x2 y1 y2 PLu PLz PRv PRz hLu hLz hRv hRz hdjL hdjR hx1 hx2
          have hz_not_Lu : z ∉ PLu.support := fun hz => hdjL z hz (SimpleGraph.Walk.end_mem_support PLz)
          have hz_not_Rv : z ∉ PRv.support := fun hz => hdjR z hz (SimpleGraph.Walk.start_mem_support PRz)
          have hLu_A : ∀ w ∈ PLu.support, w ∈ A_side := fun w hw =>
            (hHL_sup PLu hx1 w hw).resolve_right (fun h => hz_not_Lu (h ▸ hw))
          have hRv_out : ∀ w ∈ PRv.support, w ∉ A_side := hHR_sup PRv hvA
          have hRz_out : ∀ w ∈ PRz.support, w ∉ A_side := hHR_sup PRz hzA
          let Pu : H.Walk x1 u := PLu.map homL
          let PzL : H.Walk x2 z := PLz.map homL
          let Pv : H.Walk v y1 := PRv.map homR
          let PzR : H.Walk z y2 := PRz.map homR
          have hPu_p : Pu.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact hLu.support_nodup.map Function.injective_id
          have hPzL_p : PzL.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact hLz.support_nodup.map Function.injective_id
          have hPv_p : Pv.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact hRv.support_nodup.map Function.injective_id
          have hPzR_p : PzR.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact hRz.support_nodup.map Function.injective_id
          have hPu_sup : Pu.support = PLu.support := by simp [Pu, homL]
          have hPzL_sup : PzL.support = PLz.support := by simp [PzL, homL]
          have hPv_sup : Pv.support = PRv.support := by simp [Pv, homR]
          have hPzR_sup : PzR.support = PRz.support := by simp [PzR, homR]
          let Euv : H.Walk u y1 := SimpleGraph.Walk.cons huv Pv
          have hu_not_Pv : u ∉ Pv.support := fun h => hRv_out u (hPv_sup ▸ h) huA
          have hEuv_p : Euv.IsPath := SimpleGraph.Walk.IsPath.cons hPv_p hu_not_Pv
          have hQ1_p : (Pu.append Euv).IsPath := append_isPath_of_disj Pu Euv hPu_p hEuv_p fun w hw1 hw2 => by
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw2
            rcases hw2 with rfl | hwv
            · rfl
            · exact (hRv_out w (hPv_sup ▸ hwv) (hLu_A w (hPu_sup ▸ hw1))).elim
          have hQ2_p : (PzL.append PzR).IsPath := append_isPath_of_disj PzL PzR hPzL_p hPzR_p fun w hw1 hw2 => by
            rcases hHL_sup PLz hx2 w (hPzL_sup ▸ hw1) with hA | hz
            · exact (hRz_out w (hPzR_sup ▸ hw2) hA).elim
            · exact hz
          refine ⟨Pu.append Euv, PzL.append PzR, hQ1_p, hQ2_p, fun w hw1 hw2 => ?_⟩
          rcases List.mem_append.mp (SimpleGraph.Walk.support_append Pu Euv ▸ hw1) with h1 | h1
          · rcases List.mem_append.mp (SimpleGraph.Walk.support_append PzL PzR ▸ hw2) with h2 | h2
            · exact hdjL w (hPu_sup ▸ h1) (hPzL_sup ▸ h2)
            · exact hRz_out w (hPzR_sup ▸ List.mem_of_mem_tail h2) (hLu_A w (hPu_sup ▸ h1))
          · have hwv : w ∈ Pv.support := by
              have htail : Euv.support.tail = Pv.support := by simp [Euv]
              rwa [htail] at h1
            rcases List.mem_append.mp (SimpleGraph.Walk.support_append PzL PzR ▸ hw2) with h2 | h2
            · rcases hHL_sup PLz hx2 w (hPzL_sup ▸ h2) with hA | hz
              · exact hRv_out w (hPv_sup ▸ hwv) hA
              · exact hz_not_Rv (hz ▸ (hPv_sup ▸ hwv))
            · exact hdjR w (hPv_sup ▸ hwv) (hPzR_sup ▸ List.mem_of_mem_tail h2)
        have ha1Az : a1 ∈ A_side ∨ a1 = z := by
          by_cases h : a1 = z
          · exact Or.inr h
          · exact Or.inl (ha1_in h)
        have ha2Az : a2 ∈ A_side ∨ a2 = z := by
          by_cases h : a2 = z
          · exact Or.inr h
          · exact Or.inl (ha2_in h)
        rcases hL with ⟨PL1, PL2, h1, h2, hdL⟩ | ⟨PL1, PL2, h1, h2, hdL⟩ <;>
          rcases hR with ⟨PR1, PR2, h3, h4, hdR⟩ | ⟨PR1, PR2, h3, h4, hdR⟩
        · left; exact glue PL1 PL2 PR1 PR2 h1 h2 h3 h4 hdL hdR ha1Az ha2Az
        · right; exact glue PL1 PL2 PR1 PR2 h1 h2 h3 h4 hdL hdR ha1Az ha2Az
        · right
          obtain ⟨Q1, Q2, hQ1, hQ2, hdj⟩ := glue PL2 PL1 PR1 PR2 h2 h1 h3 h4 (fun w hw1 hw2 => hdL w hw2 hw1) hdR ha2Az ha1Az
          exact ⟨Q2, Q1, hQ2, hQ1, fun w hw1 hw2 => hdj w hw2 hw1⟩
        · left
          obtain ⟨Q1, Q2, hQ1, hQ2, hdj⟩ := glue PL2 PL1 PR1 PR2 h2 h1 h3 h4 (fun w hw1 hw2 => hdL w hw2 hw1) hdR ha2Az ha1Az
          exact ⟨Q2, Q1, hQ2, hQ1, fun w hw1 hw2 => hdj w hw2 hw1⟩

private lemma two_disj_paths_2conn {V : Type*} [Fintype V] (H : SimpleGraph V)
    (h2c : H.Connected ∧ ∀ z : V, (H.induce {w | w ≠ z}).Connected)
    (a1 a2 b1 b2 : V) (ha : a1 ≠ a2) (hb : b1 ≠ b2) :
    (∃ P1 : H.Walk a1 b1, ∃ P2 : H.Walk a2 b2, P1.IsPath ∧ P2.IsPath ∧ ∀ v ∈ P1.support, v ∉ P2.support) ∨
    (∃ P1 : H.Walk a1 b2, ∃ P2 : H.Walk a2 b1, P1.IsPath ∧ P2.IsPath ∧ ∀ v ∈ P1.support, v ∉ P2.support) := by
  refine menger2 H a1 a2 b1 b2 ha hb fun z => ?_
  have hp : ∃ p : {w : V // w ≠ z}, p.1 = a1 ∨ p.1 = a2 := by
    by_cases h : a1 = z
    · exact ⟨⟨a2, fun h2 => ha (h.trans h2.symm)⟩, Or.inr rfl⟩
    · exact ⟨⟨a1, h⟩, Or.inl rfl⟩
  have hq : ∃ q : {w : V // w ≠ z}, q.1 = b1 ∨ q.1 = b2 := by
    by_cases h : b1 = z
    · exact ⟨⟨b2, fun h2 => hb (h.trans h2.symm)⟩, Or.inr rfl⟩
    · exact ⟨⟨b1, h⟩, Or.inl rfl⟩
  obtain ⟨p, hp'⟩ := hp; obtain ⟨q, hq'⟩ := hq
  exact ⟨p, q, hp', hq', (h2c.2 z).preconnected p q⟩

/- ### Part 3: No Degree-1 in `C - y` and Feasible End-Block Properties -/

private lemma induce_insert_2conn {n : ℕ} (G : SimpleGraph (Fin n))
    (B_int : Finset (Fin n)) (b u : Fin n)
    (hbB : b ∉ B_int) (hu_not : u ∉ insert b B_int)
    (hB2c : (G.induce ((insert b B_int : Finset (Fin n)) : Set (Fin n))).Connected ∧
      ∀ z : {v : Fin n // v ∈ insert b B_int},
        ((G.induce ((insert b B_int : Finset (Fin n)) : Set (Fin n))).induce {w | w ≠ z}).Connected)
    (hu_adj : ∃ v ∈ B_int, G.Adj u v) :
    let T : Finset (Fin n) := insert u (insert b B_int)
    let H := G.induce (T : Set (Fin n))
    let u' : {v : Fin n // v ∈ T} := ⟨u, Finset.mem_insert_self _ _⟩
    let b' : {v : Fin n // v ∈ T} := ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    let He := H ⊔ SimpleGraph.fromEdgeSet {s(u', b')}
    He.Connected ∧ ∀ z : {v : Fin n // v ∈ T}, (He.induce {w | w ≠ z}).Connected := by
  intro T H u' b' He
  obtain ⟨v0, hv0B, huv0⟩ := hu_adj
  have hub' : u' ≠ b' := fun h => by
    have heq : u = b := congrArg Subtype.val h
    exact hu_not (heq ▸ Finset.mem_insert_self _ _)
  have hadj_ub : He.Adj u' b' := Or.inr (by simp [SimpleGraph.fromEdgeSet_adj, hub'])
  let homB : G.induce ((insert b B_int : Finset (Fin n)) : Set (Fin n)) →g He :=
    ⟨fun a => ⟨a.1, Finset.mem_insert_of_mem a.2⟩, fun h => Or.inl h⟩
  have hHe_conn : He.Connected := by
    haveI : Nonempty {v : Fin n // v ∈ T} := ⟨u'⟩
    have hto : ∀ a : {v : Fin n // v ∈ T}, He.Reachable a b' := by
      intro a
      rcases Finset.mem_insert.mp a.2 with hau | haB
      · have : a = u' := Subtype.ext hau; rw [this]; exact SimpleGraph.Adj.reachable hadj_ub
      · obtain ⟨W⟩ := hB2c.1.preconnected ⟨a.1, haB⟩ ⟨b, Finset.mem_insert_self _ _⟩
        have ha_eq : a = homB ⟨a.1, haB⟩ := Subtype.ext rfl
        rw [ha_eq]; exact (W.map homB).reachable
    exact SimpleGraph.Connected.mk fun a c => (hto a).trans (hto c).symm
  refine ⟨hHe_conn, fun z => ?_⟩
  by_cases hzu : z.1 = u
  · have hzu' : z = u' := Subtype.ext hzu
    let homU : G.induce ((insert b B_int : Finset (Fin n)) : Set (Fin n)) →g He.induce {w | w ≠ z} :=
      ⟨fun a => ⟨⟨a.1, Finset.mem_insert_of_mem a.2⟩, fun h => hu_not (by have hv : a.1 = u := (congrArg Subtype.val h).trans hzu; exact hv ▸ a.2)⟩,
        fun h => Or.inl h⟩
    haveI : Nonempty ↑({w : {v : Fin n // v ∈ T} | w ≠ z}) := ⟨homU ⟨b, Finset.mem_insert_self _ _⟩⟩
    refine SimpleGraph.Connected.mk fun a c => ?_
    have haB : a.1.1 ∈ insert b B_int := (Finset.mem_insert.mp a.1.2).resolve_left (fun h => a.2 (Subtype.ext (h.trans hzu.symm)))
    have hcB : c.1.1 ∈ insert b B_int := (Finset.mem_insert.mp c.1.2).resolve_left (fun h => c.2 (Subtype.ext (h.trans hzu.symm)))
    obtain ⟨W⟩ := hB2c.1.preconnected ⟨a.1.1, haB⟩ ⟨c.1.1, hcB⟩
    have h1 : a = homU ⟨a.1.1, haB⟩ := Subtype.ext (Subtype.ext rfl)
    have h2 : c = homU ⟨c.1.1, hcB⟩ := Subtype.ext (Subtype.ext rfl)
    rw [h1, h2]; exact (W.map homU).reachable
  · have hzB : z.1 ∈ insert b B_int := (Finset.mem_insert.mp z.2).resolve_left hzu
    let zB : {v : Fin n // v ∈ insert b B_int} := ⟨z.1, hzB⟩
    have hu_nez : u' ≠ z := fun h => hzu (congrArg Subtype.val h).symm
    haveI : Nonempty ↑({w : {v : Fin n // v ∈ T} | w ≠ z}) := ⟨⟨u', hu_nez⟩⟩
    let homZ : (G.induce ((insert b B_int : Finset (Fin n)) : Set (Fin n))).induce {w | w ≠ zB} →g He.induce {w | w ≠ z} :=
      ⟨fun a => ⟨⟨a.1.1, Finset.mem_insert_of_mem a.1.2⟩, fun h => a.2 (Subtype.ext (congrArg (fun x : {v : Fin n // v ∈ T} => x.1) h))⟩,
        fun h => Or.inl h⟩
    have hto : ∀ a : {w : {v : Fin n // v ∈ T} // w ≠ z}, (He.induce {w | w ≠ z}).Reachable a ⟨u', hu_nez⟩ := by
      intro a
      rcases Finset.mem_insert.mp a.1.2 with hau | haB
      · have : a = ⟨u', hu_nez⟩ := Subtype.ext (Subtype.ext hau); rw [this]
      · have hazB : (⟨a.1.1, haB⟩ : {v : Fin n // v ∈ insert b B_int}) ≠ zB :=
          fun h => a.2 (Subtype.ext (congrArg (fun x : {v : Fin n // v ∈ insert b B_int} => x.1) h))
        have ha_eq : a = homZ ⟨⟨a.1.1, haB⟩, hazB⟩ := Subtype.ext (Subtype.ext rfl)
        rw [ha_eq]
        by_cases hzb : z.1 = b
        · have hv0z : (⟨v0, Finset.mem_insert_of_mem hv0B⟩ : {v : Fin n // v ∈ insert b B_int}) ≠ zB := fun h =>
            hbB (by have hv : v0 = b := (congrArg Subtype.val h).trans hzb; rwa [← hv])
          obtain ⟨W⟩ := (hB2c.2 zB).preconnected ⟨⟨a.1.1, haB⟩, hazB⟩ ⟨⟨v0, Finset.mem_insert_of_mem hv0B⟩, hv0z⟩
          exact (W.map homZ).reachable.trans
            (SimpleGraph.Adj.reachable (show (He.induce {w | w ≠ z}).Adj (homZ ⟨⟨v0, Finset.mem_insert_of_mem hv0B⟩, hv0z⟩) ⟨u', hu_nez⟩ from Or.inl huv0.symm))
        · have hbzB : (⟨b, Finset.mem_insert_self _ _⟩ : {v : Fin n // v ∈ insert b B_int}) ≠ zB :=
            fun h => hzb (congrArg Subtype.val h).symm
          obtain ⟨W⟩ := (hB2c.2 zB).preconnected ⟨⟨a.1.1, haB⟩, hazB⟩ ⟨⟨b, Finset.mem_insert_self _ _⟩, hbzB⟩
          exact (W.map homZ).reachable.trans
            (SimpleGraph.Adj.reachable (show (He.induce {w | w ≠ z}).Adj (homZ ⟨⟨b, Finset.mem_insert_self _ _⟩, hbzB⟩) ⟨u', hu_nez⟩ from hadj_ub.symm))
    exact SimpleGraph.Connected.mk fun a c => (hto a).trans (hto c).symm

private lemma step1_no_deg1 {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
    (x y : Fin n) (k : ℕ) (hk : 2 ≤ k)
    (hdeg : ∀ v : Fin n, v ≠ x → v ≠ y →
      k + 1 ≤ (Finset.univ.filter fun w : Fin n => G.Adj v w).card)
    (Q1 Q2 : Finset (Fin n)) (hQ : IsMaxCore G col x y Q1 Q2)
    (C : Finset (Fin n)) (hyC : y ∈ C)
    (hC_disj1 : Disjoint Q1 C) (hC_disj2 : Disjoint Q2 C)
    (hCconn : (G.induce (C : Set (Fin n))).Connected)
    (hCnbr : ∀ v ∈ C, ∀ w : Fin n, G.Adj v w → w ∈ C ∨ w ∈ Q1 ∨ w ∈ Q2) :
    (∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k →
      ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j) ∨
    (∀ v ∈ C, v ≠ y → 2 ≤ (C.filter fun w => G.Adj v w).card) := by
  by_cases hall : ∀ v ∈ C, v ≠ y → 2 ≤ (C.filter fun w => G.Adj v w).card
  · exact Or.inr hall
  · left
    push_neg at hall
    obtain ⟨v, hvC, hvy, hv_deg1⟩ := hall
    obtain ⟨hxQ2, hyQ1, hyQ2, hdisjQ, hQ2_2, hQ2_Q1, hQ1_col, hQ2_col, hQ_adj, hQ_max⟩ := hQ
    have hvQ1 : v ∉ Q1 := Finset.disjoint_right.mp hC_disj1 hvC
    have hvQ2 : v ∉ Q2 := Finset.disjoint_right.mp hC_disj2 hvC
    have hvx : v ≠ x := fun h => hvQ2 (h ▸ hxQ2)
    have hdv := hdeg v hvx hvy
    -- Simple path `R : v → y` inside `C`.
    obtain ⟨W⟩ := hCconn.preconnected ⟨v, hvC⟩ ⟨y, hyC⟩
    let homC : G.induce (C : Set (Fin n)) →g G := ⟨Subtype.val, fun h => h⟩
    let R : G.Walk v y := W.toPath.1.map homC
    have hRp : R.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
      exact W.toPath.2.support_nodup.map Subtype.val_injective
    have hR_in_C : ∀ z ∈ R.support, z ∈ C := by
      intro z hz; rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
      obtain ⟨w, _, rfl⟩ := hz; exact w.2
    -- Split on `col v = col x` vs `col v = !col x`.
    by_cases hcv : col v = col x
    · have hsub : (Finset.univ.filter fun w => G.Adj v w) ⊆
          (C.filter fun w => G.Adj v w) ∪ (Q1.filter fun w => G.Adj v w) := by
        intro w hw; have hadj := (Finset.mem_filter.mp hw).2
        rcases hCnbr v hvC w hadj with hC | h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hC, hadj⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h1, hadj⟩)
        · exact (hcol v w hadj (hcv.trans (hQ2_col w h2).symm)).elim
      have hcard_u := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have hNQ1_ge : k ≤ (Q1.filter fun w => G.Adj v w).card := by omega
      have hQ2_ge_k : k ≤ Q2.card := le_trans hNQ1_ge (hQ_max v hvQ1 hvQ2 hvy).1
      obtain ⟨q, hq_mem⟩ := Finset.card_pos.mp (by omega : 0 < (Q1.filter fun w => G.Adj v w).card)
      obtain ⟨hqQ1, hvq⟩ := Finset.mem_filter.mp hq_mem
      refine ⟨R.length + 2, by omega, fun j hj => ?_⟩
      obtain ⟨P, hPp, hPl, hPs⟩ := complete_bip_paths_odd G Q1 Q2 hdisjQ hQ_adj x q hxQ2 hqQ1
        (j + 1) (by omega) (by omega) (by omega)
      let P' : G.Walk q y := SimpleGraph.Walk.cons hvq.symm R
      have hq_notR : q ∉ R.support := fun h => Finset.disjoint_left.mp hC_disj1 hqQ1 (hR_in_C q h)
      have hP'p : P'.IsPath := SimpleGraph.Walk.IsPath.cons hRp hq_notR
      have hdisj : ∀ z ∈ P.support, z ∈ P'.support → z = q := by
        intro z hzP hzP'
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hzP'
        rcases hzP' with rfl | hzR
        · rfl
        · exfalso; have hzC := hR_in_C z hzR
          rcases hPs z hzP with h1 | h2
          · exact Finset.disjoint_left.mp hC_disj1 h1 hzC
          · exact Finset.disjoint_left.mp hC_disj2 h2 hzC
      exact ⟨P.append P', append_isPath_of_disj P P' hPp hP'p hdisj,
        by simp [P', SimpleGraph.Walk.length_append, hPl]; omega⟩
    · have hcol_v : col v = !col x := by cases hc : col x <;> cases hv' : col v <;> simp [hc, hv'] at hcv ⊢
      have hsub : (Finset.univ.filter fun w => G.Adj v w) ⊆
          (C.filter fun w => G.Adj v w) ∪ (Q2.filter fun w => G.Adj v w) := by
        intro w hw; have hadj := (Finset.mem_filter.mp hw).2
        rcases hCnbr v hvC w hadj with hC | h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hC, hadj⟩)
        · exact (hcol v w hadj (hcol_v.trans (hQ1_col w h1).symm)).elim
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, hadj⟩)
      have hcard_u := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have hNQ2_ge : k ≤ (Q2.filter fun w => G.Adj v w).card := by omega
      have hQ2_ge_k1 : k + 1 ≤ Q2.card := by have := (hQ_max v hvQ1 hvQ2 hvy).2; omega
      have hNQ2e_pos : 0 < ((Q2.filter fun w => G.Adj v w).erase x).card := by
        have hle := Finset.card_erase_le (s := Q2.filter fun w => G.Adj v w) (a := x)
        by_cases hx_in : x ∈ Q2.filter fun w => G.Adj v w
        · rw [Finset.card_erase_of_mem hx_in]; omega
        · rw [Finset.erase_eq_of_notMem hx_in]; omega
      obtain ⟨q, hq_mem⟩ := Finset.card_pos.mp hNQ2e_pos
      have hqx : q ≠ x := (Finset.mem_erase.mp hq_mem).1
      obtain ⟨hqQ2, hvq⟩ := Finset.mem_filter.mp (Finset.mem_erase.mp hq_mem).2
      refine ⟨R.length + 3, by omega, fun j hj => ?_⟩
      obtain ⟨P, hPp, hPl, hPs⟩ := complete_bip_paths_even G Q1 Q2 hdisjQ hQ_adj x q hxQ2 hqQ2 hqx.symm
        (j + 1) (by omega) (by omega) (by omega)
      let P' : G.Walk q y := SimpleGraph.Walk.cons hvq.symm R
      have hq_notR : q ∉ R.support := fun h => Finset.disjoint_left.mp hC_disj2 hqQ2 (hR_in_C q h)
      have hP'p : P'.IsPath := SimpleGraph.Walk.IsPath.cons hRp hq_notR
      have hdisj : ∀ z ∈ P.support, z ∈ P'.support → z = q := by
        intro z hzP hzP'
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hzP'
        rcases hzP' with rfl | hzR
        · rfl
        · exfalso; have hzC := hR_in_C z hzR
          rcases hPs z hzP with h1 | h2
          · exact Finset.disjoint_left.mp hC_disj1 h1 hzC
          · exact Finset.disjoint_left.mp hC_disj2 h2 hzC
      exact ⟨P.append P', append_isPath_of_disj P P' hPp hP'p hdisj,
        by simp [P', SimpleGraph.Walk.length_append, hPl]; omega⟩

private lemma step2_feasible_block {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (hIH : BipGHLMFin (n + G.edgeFinset.card - 1))
    (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
    (x y : Fin n) (hG2c : G.Connected ∧ ∀ v : Fin n, (G.induce {w | w ≠ v}).Connected)
    (k : ℕ) (hk : 2 ≤ k)
    (hdeg : ∀ v : Fin n, v ≠ x → v ≠ y →
      k + 1 ≤ (Finset.univ.filter fun w : Fin n => G.Adj v w).card)
    (Q1 Q2 : Finset (Fin n)) (hQ : IsMaxCore G col x y Q1 Q2)
    (C : Finset (Fin n)) (hC_disj1 : Disjoint Q1 C) (hC_disj2 : Disjoint Q2 C)
    (hCnbr : ∀ v ∈ C, ∀ w : Fin n, G.Adj v w → w ∈ C ∨ w ∈ Q1 ∨ w ∈ Q2)
    (B_int : Finset (Fin n)) (b : Fin n)
    (hBC : B_int ⊆ C) (hbC : b ∈ C) (hbB : b ∉ B_int) (hBne : B_int.Nonempty) (hyB : y ∉ B_int)
    (hBsep : ∀ u ∈ B_int, ∀ w ∈ C, G.Adj u w → w ∈ B_int ∨ w = b)
    (hB2c : (G.induce ((insert b B_int : Finset (Fin n)) : Set (Fin n))).Connected ∧
      ∀ z : {v : Fin n // v ∈ insert b B_int},
        ((G.induce ((insert b B_int : Finset (Fin n)) : Set (Fin n))).induce {w | w ≠ z}).Connected)
    (R : G.Walk b y) (hRp : R.IsPath) (hR_sup : ∀ z ∈ R.support, z ∈ C ∧ z ∉ B_int) :
    (∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k →
      ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j) ∨
    (Q2.card = 2 ∧
      (∀ u ∈ B_int, ∀ q ∈ Q1, ¬ G.Adj u q) ∧
      (∃ u ∈ B_int, G.Adj u x) ∧
      (∀ a ∈ Q2.erase x, ∃ u ∈ B_int, G.Adj u a)) := by
  obtain ⟨hxQ2, hyQ1, hyQ2, hdisjQ, hQ2_2, hQ2_Q1, hQ1_col, hQ2_col, hQ_adj, hQ_max⟩ := hQ
  set s := Q2.card - 1
  have hs1 : 1 ≤ s := by omega
  let T : Finset (Fin n) := insert b B_int
  have hTC : T ⊆ C := Finset.insert_subset_iff.mpr ⟨hbC, hBC⟩
  have hT_disj1 : Disjoint Q1 T := Disjoint.mono_right hTC hC_disj1
  have hT_disj2 : Disjoint Q2 T := Disjoint.mono_right hTC hC_disj2
  have hB_not_xy : ∀ u ∈ B_int, u ≠ x ∧ u ≠ y := fun u hu =>
    ⟨fun h => Finset.disjoint_left.mp hC_disj2 hxQ2 (h ▸ hBC hu), fun h => hyB (h ▸ hu)⟩
  have hB_card_lt : B_int.card + 2 < n := by
    have hdisj_BT : Disjoint (Q1 ∪ Q2) T := Finset.disjoint_union_left.mpr ⟨hT_disj1, hT_disj2⟩
    have hle : (Q1 ∪ Q2 ∪ T).card ≤ n := by
      have := Finset.card_le_univ (Q1 ∪ Q2 ∪ T); simpa [Fintype.card_fin] using this
    rw [Finset.card_union_of_disjoint hdisj_BT, Finset.card_union_of_disjoint hdisjQ,
      Finset.card_insert_of_notMem hbB] at hle
    omega
  -- Helper: contract a nonempty subset `S` disjoint from `T` with an edge to `B_int` -> `2`-connected with `b'`.
  have hcontract_2c : ∀ (S : Finset (Fin n)), Disjoint S T → (∃ u ∈ B_int, ∃ w ∈ S, G.Adj u w) →
      let Gc := monoContract G S T
      let b' : {v : Fin n // v ∈ T} := ⟨b, Finset.mem_insert_self _ _⟩
      let Gce := Gc ⊔ SimpleGraph.fromEdgeSet {s((none : Option {v : Fin n // v ∈ T}), some b')}
      Gce.Connected ∧ ∀ z : Option {v : Fin n // v ∈ T}, (Gce.induce {w | w ≠ z}).Connected := by
    intro S _ ⟨u0, hu0B, w0, hw0S, hu0w0⟩ Gc b' Gce
    have hadj_nb : Gce.Adj none (some b') := Or.inr (by simp [SimpleGraph.fromEdgeSet_adj])
    let homT : G.induce (T : Set (Fin n)) →g Gce := ⟨fun a => some a, fun h => Or.inl h⟩
    have hconn : Gce.Connected := by
      haveI : Nonempty (Option {v : Fin n // v ∈ T}) := ⟨none⟩
      have hto : ∀ a : Option {v : Fin n // v ∈ T}, Gce.Reachable a (some b') := by
        intro a; cases a with
        | none => exact SimpleGraph.Adj.reachable hadj_nb
        | some a0 =>
          obtain ⟨W⟩ := hB2c.1.preconnected a0 b'
          exact (W.map homT).reachable
      exact SimpleGraph.Connected.mk fun a c => (hto a).trans (hto c).symm
    refine ⟨hconn, fun z => ?_⟩
    cases z with
    | none =>
      let homN : G.induce (T : Set (Fin n)) →g Gce.induce {w | w ≠ none} :=
        ⟨fun a => ⟨some a, by simp⟩, fun h => Or.inl h⟩
      haveI : Nonempty ↑({w : Option {v : Fin n // v ∈ T} | w ≠ none}) := ⟨homN b'⟩
      refine SimpleGraph.Connected.mk fun a c => ?_
      cases ha : a.1 with
      | none => exact (a.2 ha).elim
      | some a0 =>
        cases hc : c.1 with
        | none => exact (c.2 hc).elim
        | some c0 =>
          obtain ⟨W⟩ := hB2c.1.preconnected a0 c0
          have h1 : a = homN a0 := Subtype.ext ha
          have h2 : c = homN c0 := Subtype.ext hc
          rw [h1, h2]; exact (W.map homN).reachable
    | some z0 =>
      haveI : Nonempty ↑({w : Option {v : Fin n // v ∈ T} | w ≠ some z0}) := ⟨⟨none, by simp⟩⟩
      let homZ : (G.induce (T : Set (Fin n))).induce {w | w ≠ z0} →g Gce.induce {w | w ≠ some z0} :=
        ⟨fun a => ⟨some a.1, fun h => a.2 (Option.some.inj h)⟩, fun h => Or.inl h⟩
      have hto : ∀ a : {w : Option {v : Fin n // v ∈ T} // w ≠ some z0},
          (Gce.induce {w | w ≠ some z0}).Reachable a ⟨none, by simp⟩ := by
        intro a; cases ha : a.1 with
        | none => have : a = ⟨none, by simp⟩ := Subtype.ext ha; rw [this]
        | some w =>
          have hwz : w ≠ z0 := fun h => a.2 (ha.trans (congrArg some h))
          have ha_eq : a = homZ ⟨w, hwz⟩ := Subtype.ext ha
          rw [ha_eq]
          by_cases hzb : z0 = b'
          · have hu0z : (⟨u0, Finset.mem_insert_of_mem hu0B⟩ : {v : Fin n // v ∈ T}) ≠ z0 := fun h =>
              hbB (by have hv : u0 = b := congrArg Subtype.val (h.trans hzb); rwa [← hv])
            obtain ⟨W⟩ := (hB2c.2 z0).preconnected ⟨w, hwz⟩ ⟨⟨u0, Finset.mem_insert_of_mem hu0B⟩, hu0z⟩
            exact (W.map homZ).reachable.trans
              (SimpleGraph.Adj.reachable (show (Gce.induce {v | v ≠ some z0}).Adj
                (homZ ⟨⟨u0, Finset.mem_insert_of_mem hu0B⟩, hu0z⟩) ⟨none, by simp⟩ from Or.inl ⟨w0, hw0S, hu0w0⟩))
          · obtain ⟨W⟩ := (hB2c.2 z0).preconnected ⟨w, hwz⟩ ⟨b', fun h => hzb h.symm⟩
            exact (W.map homZ).reachable.trans
              (SimpleGraph.Adj.reachable (show (Gce.induce {v | v ≠ some z0}).Adj
                (homZ ⟨b', fun h => hzb h.symm⟩) ⟨none, by simp⟩ from hadj_nb.symm))
      exact SimpleGraph.Connected.mk fun a c => (hto a).trans (hto c).symm
  -- Step 2a: Prove `N_G(B_int) ∩ Q1 = ∅` (else `G_1` gives `k` paths!).
  by_cases hB_Q1 : ∃ u ∈ B_int, ∃ q ∈ Q1, G.Adj u q
  · left
    obtain ⟨u0, hu0B, q0, hq0Q1, hu0q0⟩ := hB_Q1
    by_cases hs_ge_k : k ≤ s
    · -- Already `s + 1 >= k + 1`: any single path `q0 - u0 -> b -> y` + `k` odd paths in `Q`!
      obtain ⟨W⟩ := hB2c.1.preconnected ⟨u0, Finset.mem_insert_of_mem hu0B⟩ ⟨b, Finset.mem_insert_self _ _⟩
      let homT : G.induce (T : Set (Fin n)) →g G := ⟨Subtype.val, fun h => h⟩
      let P0 : G.Walk u0 b := W.toPath.1.map homT
      have hP0p : P0.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact W.toPath.2.support_nodup.map Subtype.val_injective
      have hP0_sup : ∀ z ∈ P0.support, z ∈ T := by
        intro z hz; rw [SimpleGraph.Walk.support_map, List.mem_map] at hz; obtain ⟨w, _, rfl⟩ := hz; exact w.2
      have hP0R_disj : ∀ z ∈ P0.support, z ∈ R.support → z = b := by
        intro z hz1 hz2
        rcases Finset.mem_insert.mp (hP0_sup z hz1) with rfl | hzB
        · rfl
        · exact ((hR_sup z hz2).2 hzB).elim
      let Tail : G.Walk q0 y := SimpleGraph.Walk.cons hu0q0.symm (P0.append R)
      have hq0_not : q0 ∉ (P0.append R).support := by
        intro hm; rcases List.mem_append.mp (SimpleGraph.Walk.support_append P0 R ▸ hm) with h1 | h2
        · exact Finset.disjoint_left.mp hT_disj1 hq0Q1 (hP0_sup q0 h1)
        · exact Finset.disjoint_left.mp hC_disj1 hq0Q1 (hR_sup q0 (List.mem_of_mem_tail h2)).1
      have hTail_p : Tail.IsPath := SimpleGraph.Walk.IsPath.cons (append_isPath_of_disj P0 R hP0p hRp hP0R_disj) hq0_not
      have hTail_pos : 1 ≤ Tail.length := by simp [Tail]
      refine ⟨Tail.length + 1, by omega, fun j hj => ?_⟩
      obtain ⟨P, hPp, hPl, hPs⟩ := complete_bip_paths_odd G Q1 Q2 hdisjQ hQ_adj x q0 hxQ2 hq0Q1
        (j + 1) (by omega) (by omega) (by omega)
      have hdisj : ∀ z ∈ P.support, z ∈ Tail.support → z = q0 := by
        intro z hzP hzT
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hzT
        rcases hzT with rfl | hzPR
        · rfl
        · exfalso
          have hzC : z ∈ C := by
            rcases List.mem_append.mp (SimpleGraph.Walk.support_append P0 R ▸ hzPR) with h1 | h2
            · exact hTC (hP0_sup z h1)
            · exact (hR_sup z (List.mem_of_mem_tail h2)).1
          rcases hPs z hzP with h1 | h2
          · exact Finset.disjoint_left.mp hC_disj1 h1 hzC
          · exact Finset.disjoint_left.mp hC_disj2 h2 hzC
      exact ⟨P.append Tail, append_isPath_of_disj P Tail hPp hTail_p hdisj,
        by simp [SimpleGraph.Walk.length_append, hPl]; omega⟩
    · -- `s <= k - 1`: contract `S1 = N_G(B_int) ∩ Q1` onto `T = insert b B_int`!
      have hs_lt_k : s ≤ k - 1 := by omega
      let S1 : Finset (Fin n) := Q1.filter fun q => ∃ u ∈ B_int, G.Adj u q
      have hq0S1 : q0 ∈ S1 := Finset.mem_filter.mpr ⟨hq0Q1, u0, hu0B, hu0q0⟩
      have hdisj_S1T : Disjoint S1 T := Disjoint.mono_left (Finset.filter_subset _ _) hT_disj1
      let G1 := monoContract G S1 T
      let b' : {v : Fin n // v ∈ T} := ⟨b, Finset.mem_insert_self _ _⟩
      have hG1_2c := hcontract_2c S1 hdisj_S1T ⟨u0, hu0B, q0, hq0S1, hu0q0⟩
      have hG1_col := monoContract_bipartite G col hcol S1 T (!col x)
        (fun w hw => hQ1_col w (Finset.mem_filter.mp hw).1)
      have hG1_edges := monoContract_edges_le G S1 T hdisj_S1T
      have hG1_deg : ∀ v : Option {w : Fin n // w ∈ T}, v ≠ none → v ≠ some b' →
          (k - s) + 1 ≤ (Finset.univ.filter fun w => G1.Adj v w).card := by
        intro v hvn hvb; cases v with
        | none => exact (hvn rfl).elim
        | some v0 =>
          have hvB : v0.1 ∈ B_int := (Finset.mem_insert.mp v0.2).resolve_left (fun h => hvb (congrArg some (Subtype.ext h)))
          have hvC : v0.1 ∈ C := hBC hvB
          have hdv := hdeg v0.1 (hB_not_xy v0.1 hvB).1 (hB_not_xy v0.1 hvB).2
          by_cases hcv : col v0.1 = col x
          · have hge := monoContract_deg_ge hdisj_S1T v0 ∅ (s + 1) s
              (fun w hadj => by
                rcases hCnbr v0.1 hvC w hadj with hC | h1 | h2
                · rcases hBsep v0.1 hvB w hC hadj with hB | hbeq
                  · exact Or.inl (Finset.mem_insert_of_mem hB)
                  · exact Or.inl (hbeq ▸ Finset.mem_insert_self _ _)
                · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨h1, v0.1, hvB, hadj⟩))
                · exact (hcol v0.1 w hadj (hcv.trans (hQ2_col w h2).symm)).elim)
              (fun A hA => by
                have hsub : A ⊆ Q1.filter fun w => G.Adj v0.1 w := fun w hw =>
                  Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hA w hw).1).1, (hA w hw).2⟩
                have hmax := (hQ_max v0.1 (Finset.disjoint_right.mp hC_disj1 hvC)
                  (Finset.disjoint_right.mp hC_disj2 hvC) (hB_not_xy v0.1 hvB).2).1
                exact le_trans (Finset.card_le_card hsub) (by omega))
              (by simp)
            dsimp only [G1] at hge ⊢; omega
          · have hcol_v : col v0.1 = !col x := by cases hc : col x <;> cases hv' : col v0.1 <;> simp [hc, hv'] at hcv ⊢
            have hge := monoContract_deg_ge hdisj_S1T v0 (Q2.filter fun w => G.Adj v0.1 w) 0 s
              (fun w hadj => by
                rcases hCnbr v0.1 hvC w hadj with hC | h1 | h2
                · rcases hBsep v0.1 hvB w hC hadj with hB | hbeq
                  · exact Or.inl (Finset.mem_insert_of_mem hB)
                  · exact Or.inl (hbeq ▸ Finset.mem_insert_self _ _)
                · exact (hcol v0.1 w hadj (hcol_v.trans (hQ1_col w h1).symm)).elim
                · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨h2, hadj⟩)))
              (fun A hA => by
                have h0 : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw =>
                  hcol v0.1 w (hA w hw).2 (hcol_v.trans (hQ1_col w (Finset.mem_filter.mp (hA w hw).1).1).symm)
                rw [h0]; simp)
              (by
                have hmax := (hQ_max v0.1 (Finset.disjoint_right.mp hC_disj1 hvC)
                  (Finset.disjoint_right.mp hC_disj2 hvC) (hB_not_xy v0.1 hvB).2).2
                omega)
            dsimp only [G1] at hge ⊢; omega
      have hcardG1 : Fintype.card (Option {v : Fin n // v ∈ T}) = B_int.card + 2 := by
        rw [Fintype.card_option, Fintype.card_coe, Finset.card_insert_of_notMem hbB]
      have hB_pos : 1 ≤ B_int.card := Finset.card_pos.mpr hBne
      obtain ⟨ℓ1, hℓ1, hP1⟩ := bipGHLM_of_fintype hIH G1 (fun | none => !col x | some a => col a.1)
        (by rw [hcardG1]; omega)
        (by rw [hcardG1]; exact le_trans (Nat.add_le_add (show B_int.card + 2 ≤ n - 1 by omega) hG1_edges) (by omega))
        hG1_col none (some b') (by simp)
        hG1_2c (k - s) (by omega) hG1_deg
      refine concat_consecutive k (k - s) (s + 1) (ℓ1 + R.length) 1
        (by omega) (by omega) (by omega) (by omega) ?_
      intro i hi
      obtain ⟨P, hPp, hPl⟩ := hP1 i hi
      obtain ⟨p, hpS1, Qp, hQpp, hQpl, hQps⟩ := lift_monoContract_path hdisj_S1T P hPp
      have hpQ1 : p ∈ Q1 := (Finset.mem_filter.mp hpS1).1
      have hdisj_QR : ∀ z ∈ Qp.support, z ∈ R.support → z = b := by
        intro z hzQ hzR
        rcases hQps z hzQ with rfl | hzT
        · exact (Finset.disjoint_left.mp hC_disj1 hpQ1 (hR_sup z hzR).1).elim
        · rcases Finset.mem_insert.mp hzT with rfl | hzB
          · rfl
          · exact ((hR_sup z hzR).2 hzB).elim
      refine ⟨p, Qp.append R, append_isPath_of_disj Qp R hQpp hRp hdisj_QR,
        by simp [SimpleGraph.Walk.length_append, hQpl, hPl]; omega, fun j hj => ?_⟩
      obtain ⟨S, hSp, hSl, hSs⟩ := complete_bip_paths_odd G Q1 Q2 hdisjQ hQ_adj x p hxQ2 hpQ1
        (j + 1) (by omega) (by omega) (by omega)
      refine ⟨S, hSp, by omega, fun z hzS hzPR => ?_⟩
      rcases List.mem_append.mp (SimpleGraph.Walk.support_append Qp R ▸ hzPR) with hQ' | hR'
      · rcases hQps z hQ' with rfl | hzT
        · rfl
        · exfalso; rcases hSs z hzS with h1 | h2
          · exact Finset.disjoint_left.mp hT_disj1 h1 hzT
          · exact Finset.disjoint_left.mp hT_disj2 h2 hzT
      · exfalso; have hzC := (hR_sup z (List.mem_of_mem_tail hR')).1
        rcases hSs z hzS with h1 | h2
        · exact Finset.disjoint_left.mp hC_disj1 h1 hzC
        · exact Finset.disjoint_left.mp hC_disj2 h2 hzC
  -- Now `N_G(B_int) ∩ Q1 = ∅`!
  push_neg at hB_Q1
  -- Step 2b: `N_G(B_int) ∩ (Q2.erase x)` must be nonempty (else `G[insert x T]` gives `k` paths!).
  by_cases hB_Q2e : ∃ u ∈ B_int, ∃ q ∈ Q2.erase x, G.Adj u q
  · -- Step 2c: If `s >= 2` or `∀ u ∈ B_int, ¬ G.Adj u x`, `G_2` gives `k` paths!
    by_cases hbad : 2 ≤ s ∨ ∀ u ∈ B_int, ¬ G.Adj u x
    · left
      obtain ⟨u0, hu0B, q0, hq0e, hu0q0⟩ := hB_Q2e
      have hq0Q2 : q0 ∈ Q2 := (Finset.mem_erase.mp hq0e).2
      have hq0x : q0 ≠ x := (Finset.mem_erase.mp hq0e).1
      by_cases hs_ge_k : k ≤ s
      · obtain ⟨W⟩ := hB2c.1.preconnected ⟨u0, Finset.mem_insert_of_mem hu0B⟩ ⟨b, Finset.mem_insert_self _ _⟩
        let homT : G.induce (T : Set (Fin n)) →g G := ⟨Subtype.val, fun h => h⟩
        let P0 : G.Walk u0 b := W.toPath.1.map homT
        have hP0p : P0.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact W.toPath.2.support_nodup.map Subtype.val_injective
        have hP0_sup : ∀ z ∈ P0.support, z ∈ T := by
          intro z hz; rw [SimpleGraph.Walk.support_map, List.mem_map] at hz; obtain ⟨w, _, rfl⟩ := hz; exact w.2
        have hP0R_disj : ∀ z ∈ P0.support, z ∈ R.support → z = b := by
          intro z hz1 hz2
          rcases Finset.mem_insert.mp (hP0_sup z hz1) with rfl | hzB
          · rfl
          · exact ((hR_sup z hz2).2 hzB).elim
        let Tail : G.Walk q0 y := SimpleGraph.Walk.cons hu0q0.symm (P0.append R)
        have hq0_not : q0 ∉ (P0.append R).support := by
          intro hm; rcases List.mem_append.mp (SimpleGraph.Walk.support_append P0 R ▸ hm) with h1 | h2
          · exact Finset.disjoint_left.mp hT_disj2 hq0Q2 (hP0_sup q0 h1)
          · exact Finset.disjoint_left.mp hC_disj2 hq0Q2 (hR_sup q0 (List.mem_of_mem_tail h2)).1
        have hTail_p : Tail.IsPath := SimpleGraph.Walk.IsPath.cons (append_isPath_of_disj P0 R hP0p hRp hP0R_disj) hq0_not
        refine ⟨Tail.length + 2, by omega, fun j hj => ?_⟩
        obtain ⟨P, hPp, hPl, hPs⟩ := complete_bip_paths_even G Q1 Q2 hdisjQ hQ_adj x q0 hxQ2 hq0Q2 hq0x.symm
          (j + 1) (by omega) (by omega) (by omega)
        have hdisj : ∀ z ∈ P.support, z ∈ Tail.support → z = q0 := by
          intro z hzP hzT
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hzT
          rcases hzT with rfl | hzPR
          · rfl
          · exfalso
            have hzC : z ∈ C := by
              rcases List.mem_append.mp (SimpleGraph.Walk.support_append P0 R ▸ hzPR) with h1 | h2
              · exact hTC (hP0_sup z h1)
              · exact (hR_sup z (List.mem_of_mem_tail h2)).1
            rcases hPs z hzP with h1 | h2
            · exact Finset.disjoint_left.mp hC_disj1 h1 hzC
            · exact Finset.disjoint_left.mp hC_disj2 h2 hzC
        exact ⟨P.append Tail, append_isPath_of_disj P Tail hPp hTail_p hdisj,
          by simp [SimpleGraph.Walk.length_append, hPl]; omega⟩
      · have hs_lt_k : s ≤ k - 1 := by omega
        let S2 : Finset (Fin n) := (Q2.erase x).filter fun q => ∃ u ∈ B_int, G.Adj u q
        have hq0S2 : q0 ∈ S2 := Finset.mem_filter.mpr ⟨hq0e, u0, hu0B, hu0q0⟩
        have hdisj_S2T : Disjoint S2 T :=
          Disjoint.mono_left ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)) hT_disj2
        let G2 := monoContract G S2 T
        let b' : {v : Fin n // v ∈ T} := ⟨b, Finset.mem_insert_self _ _⟩
        have hG2_2c := hcontract_2c S2 hdisj_S2T ⟨u0, hu0B, q0, hq0S2, hu0q0⟩
        have hG2_col := monoContract_bipartite G col hcol S2 T (col x)
          (fun w hw => hQ2_col w (Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).2)
        have hG2_edges := monoContract_edges_le G S2 T hdisj_S2T
        have hG2_deg : ∀ v : Option {w : Fin n // w ∈ T}, v ≠ none → v ≠ some b' →
            (k - s + 1) + 1 ≤ (Finset.univ.filter fun w => G2.Adj v w).card := by
          intro v hvn hvb; cases v with
          | none => exact (hvn rfl).elim
          | some v0 =>
            have hvB : v0.1 ∈ B_int := (Finset.mem_insert.mp v0.2).resolve_left (fun h => hvb (congrArg some (Subtype.ext h)))
            have hvC : v0.1 ∈ C := hBC hvB
            have hdv := hdeg v0.1 (hB_not_xy v0.1 hvB).1 (hB_not_xy v0.1 hvB).2
            have hmax2 := (hQ_max v0.1 (Finset.disjoint_right.mp hC_disj1 hvC)
              (Finset.disjoint_right.mp hC_disj2 hvC) (hB_not_xy v0.1 hvB).2).2
            by_cases hvx_adj : G.Adj v0.1 x
            · have hs2 : 2 ≤ s := hbad.resolve_right (fun h => h v0.1 hvB hvx_adj)
              have hge := monoContract_deg_ge hdisj_S2T v0 {x} (s - 1) (s - 1)
                (fun w hadj => by
                  rcases hCnbr v0.1 hvC w hadj with hC | h1 | h2
                  · rcases hBsep v0.1 hvB w hC hadj with hB | hbeq
                    · exact Or.inl (Finset.mem_insert_of_mem hB)
                    · exact Or.inl (hbeq ▸ Finset.mem_insert_self _ _)
                  · exact (hB_Q1 v0.1 hvB w h1 hadj).elim
                  · by_cases hwx : w = x
                    · exact Or.inr (Or.inr (Finset.mem_singleton.mpr hwx))
                    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwx, h2⟩, v0.1, hvB, hadj⟩)))
                (fun A hA => by
                  have hx_notA : x ∉ A := fun hxA => (Finset.mem_erase.mp (Finset.mem_filter.mp (hA x hxA).1).1).1 rfl
                  have hsub : insert x A ⊆ Q2.filter fun w => G.Adj v0.1 w := by
                    intro w hw; rcases Finset.mem_insert.mp hw with rfl | hwA
                    · exact Finset.mem_filter.mpr ⟨hxQ2, hvx_adj⟩
                    · exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp (hA w hwA).1).1).2, (hA w hwA).2⟩
                  have hle := Finset.card_le_card hsub
                  rw [Finset.card_insert_of_notMem hx_notA] at hle; omega)
                (by simp; omega)
              dsimp only [G2] at hge ⊢; omega
            · have hge := monoContract_deg_ge hdisj_S2T v0 ∅ s (s - 1)
                (fun w hadj => by
                  rcases hCnbr v0.1 hvC w hadj with hC | h1 | h2
                  · rcases hBsep v0.1 hvB w hC hadj with hB | hbeq
                    · exact Or.inl (Finset.mem_insert_of_mem hB)
                    · exact Or.inl (hbeq ▸ Finset.mem_insert_self _ _)
                  · exact (hB_Q1 v0.1 hvB w h1 hadj).elim
                  · have hwx : w ≠ x := fun h => hvx_adj (h ▸ hadj)
                    exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwx, h2⟩, v0.1, hvB, hadj⟩)))
                (fun A hA => by
                  have hsub : A ⊆ Q2.filter fun w => G.Adj v0.1 w := fun w hw =>
                    Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp (hA w hw).1).1).2, (hA w hw).2⟩
                  exact le_trans (Finset.card_le_card hsub) (by omega))
                (by simp)
              dsimp only [G2] at hge ⊢; omega
        have hcardG2 : Fintype.card (Option {v : Fin n // v ∈ T}) = B_int.card + 2 := by
          rw [Fintype.card_option, Fintype.card_coe, Finset.card_insert_of_notMem hbB]
        have hB_pos : 1 ≤ B_int.card := Finset.card_pos.mpr hBne
        obtain ⟨ℓ2, hℓ2, hP2⟩ := bipGHLM_of_fintype hIH G2 (fun | none => col x | some a => col a.1)
          (by rw [hcardG2]; omega)
          (by rw [hcardG2]; exact le_trans (Nat.add_le_add (show B_int.card + 2 ≤ n - 1 by omega) hG2_edges) (by omega))
          hG2_col none (some b') (by simp)
          hG2_2c (k - s + 1) (by omega) hG2_deg
        refine concat_consecutive k (k - s + 1) s (ℓ2 + R.length) 2
          (by omega) (by omega) (by omega) (by omega) ?_
        intro i hi
        obtain ⟨P, hPp, hPl⟩ := hP2 i hi
        obtain ⟨p, hpS2, Qp, hQpp, hQpl, hQps⟩ := lift_monoContract_path hdisj_S2T P hPp
        have hpQ2 : p ∈ Q2 := (Finset.mem_erase.mp (Finset.mem_filter.mp hpS2).1).2
        have hpx : p ≠ x := (Finset.mem_erase.mp (Finset.mem_filter.mp hpS2).1).1
        have hdisj_QR : ∀ z ∈ Qp.support, z ∈ R.support → z = b := by
          intro z hzQ hzR
          rcases hQps z hzQ with rfl | hzT
          · exact (Finset.disjoint_left.mp hC_disj2 hpQ2 (hR_sup z hzR).1).elim
          · rcases Finset.mem_insert.mp hzT with rfl | hzB
            · rfl
            · exact ((hR_sup z hzR).2 hzB).elim
        refine ⟨p, Qp.append R, append_isPath_of_disj Qp R hQpp hRp hdisj_QR,
          by simp [SimpleGraph.Walk.length_append, hQpl, hPl]; omega, fun j hj => ?_⟩
        obtain ⟨S, hSp, hSl, hSs⟩ := complete_bip_paths_even G Q1 Q2 hdisjQ hQ_adj x p hxQ2 hpQ2 hpx.symm
          (j + 1) (by omega) (by omega) (by omega)
        refine ⟨S, hSp, by omega, fun z hzS hzPR => ?_⟩
        rcases List.mem_append.mp (SimpleGraph.Walk.support_append Qp R ▸ hzPR) with hQ' | hR'
        · rcases hQps z hQ' with rfl | hzT
          · rfl
          · exfalso; rcases hSs z hzS with h1 | h2
            · exact Finset.disjoint_left.mp hT_disj1 h1 hzT
            · exact Finset.disjoint_left.mp hT_disj2 h2 hzT
        · exfalso; have hzC := (hR_sup z (List.mem_of_mem_tail hR')).1
          rcases hSs z hzS with h1 | h2
          · exact Finset.disjoint_left.mp hC_disj1 h1 hzC
          · exact Finset.disjoint_left.mp hC_disj2 h2 hzC
    · -- `¬ (2 ≤ s ∨ ∀ u ∈ B_int, ¬ G.Adj u x)`: so `s = 1`, `Q2.card = 2`, and `B_int` touches both `x` and `Q2.erase x`!
      push_neg at hbad
      obtain ⟨hs_lt2, u_x, hu_xB, hu_xx⟩ := hbad
      have hQ2_eq2 : Q2.card = 2 := by omega
      obtain ⟨u_a, hu_aB, a0, ha0e, hu_aa⟩ := hB_Q2e
      have hQ2e_card : (Q2.erase x).card = 1 := by rw [Finset.card_erase_of_mem hxQ2]; omega
      right
      refine ⟨hQ2_eq2, hB_Q1, ⟨u_x, hu_xB, hu_xx⟩, fun a ha => ?_⟩
      obtain ⟨a1, ha1⟩ := Finset.card_eq_one.mp hQ2e_card
      have h1 : a = a1 := Finset.mem_singleton.mp (ha1 ▸ ha)
      have h2 : a0 = a1 := Finset.mem_singleton.mp (ha1 ▸ ha0e)
      exact ⟨u_a, hu_aB, (h1.trans h2.symm) ▸ hu_aa⟩
  · -- `N_G(B_int) ∩ (Q2.erase x) = ∅` (and `N_G(B_int) ∩ Q1 = ∅`): `G[insert x T]` gives `k` paths!
    left
    push_neg at hB_Q2e
    -- Since `G` is 2-connected, `B_int` must have an edge to `x` (removing `b` cannot disconnect `B_int` from `x`).
    have hx_notT : x ∉ T := Finset.disjoint_left.mp hT_disj2 hxQ2
    have hx_adj_B : ∃ u ∈ B_int, G.Adj x u := by
      obtain ⟨u0, hu0B⟩ := hBne
      have hu0b : u0 ≠ b := fun h => hbB (h ▸ hu0B)
      have hxb : x ≠ b := fun h => hx_notT (h ▸ Finset.mem_insert_self _ _)
      obtain ⟨W⟩ := (hG2c.2 b).preconnected ⟨u0, hu0b⟩ ⟨x, hxb⟩
      have hexit : ∀ {p q : {w : Fin n // w ≠ b}} (P : (G.induce {w | w ≠ b}).Walk p q),
          p.1 ∈ B_int → q.1 ∉ B_int → ∃ u ∈ B_int, G.Adj x u := by
        intro p q P
        induction P with
        | @nil z => intro hp hq; exact (hq hp).elim
        | @cons p1 p2 _ h12 _ ih =>
          intro hp1 hq
          by_cases hp2 : p2.1 ∈ B_int
          · exact ih hp2 hq
          · rcases hCnbr p1.1 (hBC hp1) p2.1 h12 with hC | h1 | h2
            · rcases hBsep p1.1 hp1 p2.1 hC h12 with hB | hbeq
              · exact (hp2 hB).elim
              · exact (p2.2 hbeq).elim
            · exact (hB_Q1 p1.1 hp1 p2.1 h1 h12).elim
            · by_cases hpx : p2.1 = x
              · exact ⟨p1.1, hp1, hpx ▸ h12.symm⟩
              · exact (hB_Q2e p1.1 hp1 p2.1 (Finset.mem_erase.mpr ⟨hpx, h2⟩) h12).elim
      exact hexit W hu0B (fun h => hx_notT (Finset.mem_insert_of_mem h))
    let Tx : Finset (Fin n) := insert x T
    let Hx := G.induce (Tx : Set (Fin n))
    let x' : {v : Fin n // v ∈ Tx} := ⟨x, Finset.mem_insert_self _ _⟩
    let b' : {v : Fin n // v ∈ Tx} := ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    have hxb' : x' ≠ b' := fun h => by
      have heq : x = b := congrArg Subtype.val h
      exact hx_notT (heq ▸ Finset.mem_insert_self _ _)
    have hHx_2c := induce_insert_2conn G B_int b x hbB hx_notT hB2c hx_adj_B
    have hHx_edges := card_edgeFinset_induce_le G (Tx : Set (Fin n))
    have hcardHx : Fintype.card (Tx : Set (Fin n)) = B_int.card + 2 := by
      calc Fintype.card (Tx : Set (Fin n))
          = Fintype.card {w : Fin n // w ∈ Tx} :=
            Fintype.card_congr ⟨fun a => ⟨a.1, Finset.mem_coe.mp a.2⟩,
              fun a => ⟨a.1, Finset.mem_coe.mpr a.2⟩, fun _ => rfl, fun _ => rfl⟩
        _ = Tx.card := Fintype.card_coe Tx
        _ = B_int.card + 2 := by rw [Finset.card_insert_of_notMem hx_notT, Finset.card_insert_of_notMem hbB]
    have hHx_deg : ∀ v : {w : Fin n // w ∈ Tx}, v ≠ x' → v ≠ b' →
        k + 1 ≤ (Finset.univ.filter fun w : {w : Fin n // w ∈ Tx} => Hx.Adj v w).card := by
      intro v hvx hvb
      have hvB : v.1 ∈ B_int := by
        have h1 : v.1 ∈ T := (Finset.mem_insert.mp v.2).resolve_left (fun h => hvx (Subtype.ext h))
        exact (Finset.mem_insert.mp h1).resolve_left (fun h => hvb (Subtype.ext h))
      have hdv := hdeg v.1 (hB_not_xy v.1 hvB).1 (hB_not_xy v.1 hvB).2
      have hle : (Finset.univ.filter fun w : Fin n => G.Adj v.1 w).card ≤
          (Finset.univ.filter fun w : {w : Fin n // w ∈ Tx} => Hx.Adj v w).card := by
        refine Finset.card_le_card_of_injOn
          (fun w => if hw : w ∈ Tx then ⟨w, hw⟩ else x') ?_ ?_
        · intro w hw
          have hadj := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
          have hwTx : w ∈ Tx := by
            rcases hCnbr v.1 (hBC hvB) w hadj with hC | h1 | h2
            · rcases hBsep v.1 hvB w hC hadj with hB | hbeq
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hB)
              · exact Finset.mem_insert_of_mem (hbeq ▸ Finset.mem_insert_self _ _)
            · exact (hB_Q1 v.1 hvB w h1 hadj).elim
            · by_cases hwx : w = x
              · exact hwx ▸ Finset.mem_insert_self _ _
              · exact (hB_Q2e v.1 hvB w (Finset.mem_erase.mpr ⟨hwx, h2⟩) hadj).elim
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, dif_pos hwTx]
          exact hadj
        · intro w1 hw1 w2 hw2 heq
          have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hw1)).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hw2)).2
          have hw1Tx : w1 ∈ Tx := by
            rcases hCnbr v.1 (hBC hvB) w1 h1 with hC | hq1 | hq2
            · rcases hBsep v.1 hvB w1 hC h1 with hB | hbeq
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hB)
              · exact Finset.mem_insert_of_mem (hbeq ▸ Finset.mem_insert_self _ _)
            · exact (hB_Q1 v.1 hvB w1 hq1 h1).elim
            · by_cases hwx : w1 = x
              · exact hwx ▸ Finset.mem_insert_self _ _
              · exact (hB_Q2e v.1 hvB w1 (Finset.mem_erase.mpr ⟨hwx, hq2⟩) h1).elim
          have hw2Tx : w2 ∈ Tx := by
            rcases hCnbr v.1 (hBC hvB) w2 h2 with hC | hq1 | hq2
            · rcases hBsep v.1 hvB w2 hC h2 with hB | hbeq
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hB)
              · exact Finset.mem_insert_of_mem (hbeq ▸ Finset.mem_insert_self _ _)
            · exact (hB_Q1 v.1 hvB w2 hq1 h2).elim
            · by_cases hwx : w2 = x
              · exact hwx ▸ Finset.mem_insert_self _ _
              · exact (hB_Q2e v.1 hvB w2 (Finset.mem_erase.mpr ⟨hwx, hq2⟩) h2).elim
          simp only [dif_pos hw1Tx, dif_pos hw2Tx] at heq
          exact congrArg Subtype.val heq
      omega
    have hB_pos : 1 ≤ B_int.card := Finset.card_pos.mpr hBne
    obtain ⟨ℓx, hℓx, hPx⟩ := bipGHLM_of_fintype hIH Hx (fun v => col v.1)
      (by rw [hcardHx]; omega)
      (by rw [hcardHx]; exact le_trans (Nat.add_le_add (show B_int.card + 2 ≤ n - 1 by omega) hHx_edges) (by omega))
      (fun u v h => hcol u.1 v.1 h) x' b' hxb' hHx_2c k (by omega) hHx_deg
    refine ⟨ℓx + R.length, by omega, fun j hj => ?_⟩
    obtain ⟨P, hPp, hPl⟩ := hPx j hj
    let homX : Hx →g G := ⟨Subtype.val, fun h => h⟩
    let Q := P.map homX
    have hQp : Q.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact hPp.support_nodup.map Subtype.val_injective
    have hQ_sup : ∀ z ∈ Q.support, z ∈ Tx := by
      intro z hz; rw [SimpleGraph.Walk.support_map, List.mem_map] at hz; obtain ⟨w, _, rfl⟩ := hz; exact w.2
    have hdisj_QR : ∀ z ∈ Q.support, z ∈ R.support → z = b := by
      intro z hzQ hzR
      rcases Finset.mem_insert.mp (hQ_sup z hzQ) with rfl | hzT
      · exact (Finset.disjoint_left.mp hC_disj2 hxQ2 (hR_sup z hzR).1).elim
      · rcases Finset.mem_insert.mp hzT with rfl | hzB
        · rfl
        · exact ((hR_sup z hzR).2 hzB).elim
    exact ⟨Q.append R, append_isPath_of_disj Q R hQp hRp hdisj_QR,
      by simp [Q, SimpleGraph.Walk.length_append, hPl]; omega⟩

/-- Reusable IH call for `k >= 3`: given `Q2 = {x, a}` and feasible `(B_int, b)`,
extracts `k - 1` consecutive simple `(u, b)`-paths inside `insert u (insert b B_int)` for `u ∈ {x, a}`. -/
private lemma feasible_k_minus_1_paths {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (hIH : BipGHLMFin (n + G.edgeFinset.card - 1))
    (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
    (x y a : Fin n) (k : ℕ) (hk3 : 3 ≤ k)
    (hdeg : ∀ v : Fin n, v ≠ x → v ≠ y →
      k + 1 ≤ (Finset.univ.filter fun w : Fin n => G.Adj v w).card)
    (Q1 Q2 : Finset (Fin n)) (hQ : IsMaxCore G col x y Q1 Q2) (hQ2_xa : Q2 = {x, a})
    (C : Finset (Fin n)) (hC_disj1 : Disjoint Q1 C) (hC_disj2 : Disjoint Q2 C)
    (hCnbr : ∀ v ∈ C, ∀ w : Fin n, G.Adj v w → w ∈ C ∨ w ∈ Q1 ∨ w ∈ Q2)
    (B_int : Finset (Fin n)) (b u : Fin n)
    (hBC : B_int ⊆ C) (hbC : b ∈ C) (hbB : b ∉ B_int) (hBne : B_int.Nonempty) (hyB : y ∉ B_int)
    (hBsep : ∀ v ∈ B_int, ∀ w ∈ C, G.Adj v w → w ∈ B_int ∨ w = b)
    (hB2c : (G.induce ((insert b B_int : Finset (Fin n)) : Set (Fin n))).Connected ∧
      ∀ z : {v : Fin n // v ∈ insert b B_int},
        ((G.induce ((insert b B_int : Finset (Fin n)) : Set (Fin n))).induce {w | w ≠ z}).Connected)
    (hBnoQ1 : ∀ v ∈ B_int, ∀ q ∈ Q1, ¬ G.Adj v q)
    (huQ2 : u ∈ Q2) (hu_adj : ∃ v ∈ B_int, G.Adj u v) :
    ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k - 1 →
      ∃ P : G.Walk u b, P.IsPath ∧ P.length = ℓ + 2 * j ∧
        ∀ z ∈ P.support, z = u ∨ z = b ∨ z ∈ B_int := by
  obtain ⟨hxQ2, _, _, hdisjQ, hQ2_2, hQ2_Q1, _, _, _, _⟩ := hQ
  let T : Finset (Fin n) := insert b B_int
  have hTC : T ⊆ C := Finset.insert_subset_iff.mpr ⟨hbC, hBC⟩
  have hu_notT : u ∉ T := Finset.disjoint_left.mp (Disjoint.mono_right hTC hC_disj2) huQ2
  let Tu : Finset (Fin n) := insert u T
  let Hu := G.induce (Tu : Set (Fin n))
  let u' : {v : Fin n // v ∈ Tu} := ⟨u, Finset.mem_insert_self _ _⟩
  let b' : {v : Fin n // v ∈ Tu} := ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  have hub' : u' ≠ b' := fun h => by
    have heq : u = b := congrArg Subtype.val h
    exact hu_notT (heq ▸ Finset.mem_insert_self _ _)
  have hHu_2c := induce_insert_2conn G B_int b u hbB hu_notT hB2c hu_adj
  have hHu_edges := card_edgeFinset_induce_le G (Tu : Set (Fin n))
  have hB_card_lt : B_int.card + 2 < n := by
    have hdisj_BT : Disjoint (Q1 ∪ Q2) T := Finset.disjoint_union_left.mpr
      ⟨Disjoint.mono_right hTC hC_disj1, Disjoint.mono_right hTC hC_disj2⟩
    have hle : (Q1 ∪ Q2 ∪ T).card ≤ n := by
      have := Finset.card_le_univ (Q1 ∪ Q2 ∪ T); simpa [Fintype.card_fin] using this
    rw [Finset.card_union_of_disjoint hdisj_BT, Finset.card_union_of_disjoint hdisjQ,
      Finset.card_insert_of_notMem hbB] at hle
    omega
  have hcardHu : Fintype.card (Tu : Set (Fin n)) = B_int.card + 2 := by
    calc Fintype.card (Tu : Set (Fin n))
        = Fintype.card {w : Fin n // w ∈ Tu} :=
          Fintype.card_congr ⟨fun v => ⟨v.1, Finset.mem_coe.mp v.2⟩,
            fun v => ⟨v.1, Finset.mem_coe.mpr v.2⟩, fun _ => rfl, fun _ => rfl⟩
      _ = Tu.card := Fintype.card_coe Tu
      _ = B_int.card + 2 := by rw [Finset.card_insert_of_notMem hu_notT, Finset.card_insert_of_notMem hbB]
  have hHu_deg : ∀ v : {w : Fin n // w ∈ Tu}, v ≠ u' → v ≠ b' →
      (k - 1) + 1 ≤ (Finset.univ.filter fun w : {w : Fin n // w ∈ Tu} => Hu.Adj v w).card := by
    intro v hvu hvb
    have hvB : v.1 ∈ B_int := by
      have h1 : v.1 ∈ T := (Finset.mem_insert.mp v.2).resolve_left (fun h => hvu (Subtype.ext h))
      exact (Finset.mem_insert.mp h1).resolve_left (fun h => hvb (Subtype.ext h))
    have hvx : v.1 ≠ x := fun h => Finset.disjoint_left.mp hC_disj2 hxQ2 (h ▸ hBC hvB)
    have hvy : v.1 ≠ y := fun h => hyB (h ▸ hvB)
    have hdv := hdeg v.1 hvx hvy
    -- Only at most ONE neighbor of `v` lies outside `Tu` (the other element of `Q2 = {x, a}` besides `u`).
    have hQ2e_le1 : (Q2.erase u).card ≤ 1 := by
      rw [Finset.card_erase_of_mem huQ2, hQ2_xa]
      have : ({x, a} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      omega
    have hsub : (Finset.univ.filter fun w : Fin n => G.Adj v.1 w) ⊆
        (Tu.filter fun w => G.Adj v.1 w) ∪ (Q2.erase u) := by
      intro w hw; have hadj := (Finset.mem_filter.mp hw).2
      rcases hCnbr v.1 (hBC hvB) w hadj with hC | h1 | h2
      · rcases hBsep v.1 hvB w hC hadj with hB | hbeq
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hB), hadj⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (hbeq ▸ Finset.mem_insert_self _ _), hadj⟩)
      · exact (hBnoQ1 v.1 hvB w h1 hadj).elim
      · by_cases hwu : w = u
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwu ▸ Finset.mem_insert_self _ _, hadj⟩)
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hwu, h2⟩)
    have hcard_u := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hTu_eq : (Tu.filter fun w => G.Adj v.1 w).card =
        (Finset.univ.filter fun w : {w : Fin n // w ∈ Tu} => Hu.Adj v w).card := by
      refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).1⟩) ?_ ?_ ?_
      · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw.2
      · intro w1 _ w2 _ h; exact congrArg Subtype.val h
      · intro w hw; refine ⟨w.1, Finset.mem_filter.mpr ⟨w.2, (Finset.mem_filter.mp hw).2⟩, rfl⟩
    omega
  have hB_pos : 1 ≤ B_int.card := Finset.card_pos.mpr hBne
  obtain ⟨ℓ, hℓ, hP⟩ := bipGHLM_of_fintype hIH Hu (fun v => col v.1)
    (by rw [hcardHu]; omega)
    (by rw [hcardHu]; exact le_trans (Nat.add_le_add (show B_int.card + 2 ≤ n - 1 by omega) hHu_edges) (by omega))
    (fun p q h => hcol p.1 q.1 h) u' b' hub' hHu_2c (k - 1) (by omega) hHu_deg
  refine ⟨ℓ, hℓ, fun j hj => ?_⟩
  obtain ⟨P, hPp, hPl⟩ := hP j hj
  let homU : Hu →g G := ⟨Subtype.val, fun h => h⟩
  let Q := P.map homU
  have hQp : Q.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact hPp.support_nodup.map Subtype.val_injective
  refine ⟨Q, hQp, by simp [Q, hPl], fun z hz => ?_⟩
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
  obtain ⟨w, _, rfl⟩ := hz
  rcases Finset.mem_insert.mp w.2 with h1 | h2
  · exact Or.inl h1
  · rcases Finset.mem_insert.mp h2 with h3 | h4
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr h4)

/- ### Part 4: Case 1 (`N_G(C - y) ∩ Q1 = ∅`, direct `k = 2` and `k >= 3`) -/

private lemma case1_G0_2conn {n : ℕ} (G : SimpleGraph (Fin n))
    (x y a : Fin n) (hG2c : G.Connected ∧ ∀ v : Fin n, (G.induce {w | w ≠ v}).Connected)
    (Q1 Q2 C S_del : Finset (Fin n)) (hQ2_xa : Q2 = {x, a})
    (hxQ2 : x ∈ Q2) (haQ2 : a ∈ Q2) (hxa : x ≠ a)
    (hQ_adj : ∀ u ∈ Q1, ∀ v ∈ Q2, G.Adj u v)
    (hC_disj1 : Disjoint Q1 C) (hC_disj2 : Disjoint Q2 C)
    (hCnbr : ∀ v ∈ C, ∀ w : Fin n, G.Adj v w → w ∈ C ∨ w ∈ Q1 ∨ w ∈ Q2)
    (hS_sub : S_del ⊆ Q1)
    (hS_nbr : ∀ q ∈ S_del, ∀ w : Fin n, w ∉ C → w ∉ S_del → G.Adj q w → w = x ∨ w = a)
    (q0 : Fin n) (hq0Q1 : q0 ∈ Q1) (hq0_notS : q0 ∉ S_del) :
    let V0 : Finset (Fin n) := Finset.univ \ (C ∪ S_del)
    let G0 := G.induce (V0 : Set (Fin n))
    let hxV0 : x ∈ V0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
      simp only [Finset.mem_union, not_or]
      exact ⟨Finset.disjoint_left.mp hC_disj2 hxQ2, fun h => by
        have h1 : x ∈ Q1 := hS_sub h; exact (hQ_adj x h1 x hxQ2).ne rfl⟩⟩
    let haV0 : a ∈ V0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
      simp only [Finset.mem_union, not_or]
      exact ⟨Finset.disjoint_left.mp hC_disj2 haQ2, fun h => by
        have h1 : a ∈ Q1 := hS_sub h; exact (hQ_adj a h1 a haQ2).ne rfl⟩⟩
    let x' : {v : Fin n // v ∈ V0} := ⟨x, hxV0⟩
    let a' : {v : Fin n // v ∈ V0} := ⟨a, haV0⟩
    let G0e := G0 ⊔ SimpleGraph.fromEdgeSet {s(x', a')}
    G0e.Connected ∧ ∀ z : {v : Fin n // v ∈ V0}, (G0e.induce {w | w ≠ z}).Connected := by
  intro V0 G0 hxV0 haV0 x' a' G0e
  have hxa' : x' ≠ a' := fun h => hxa (congrArg Subtype.val h)
  have hadj_xa : G0e.Adj x' a' := Or.inr (by simp [SimpleGraph.fromEdgeSet_adj, hxa'])
  have hq0V0 : q0 ∈ V0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
    simp only [Finset.mem_union, not_or]; exact ⟨Finset.disjoint_left.mp hC_disj1 hq0Q1, hq0_notS⟩⟩
  have hbdry : ∀ u w : Fin n, u ∈ V0 → w ∉ V0 → G.Adj u w → u = x ∨ u = a ∨ u ∈ Q1 := by
    intro u w huV hwV huw
    have hw_in : w ∈ C ∪ S_del := by
      by_contra hnot; exact hwV (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
    rcases Finset.mem_union.mp hw_in with hwC | hwS
    · have hu_notC : u ∉ C := fun h => (Finset.mem_sdiff.mp huV).2 (Finset.mem_union_left _ h)
      rcases hCnbr w hwC u huw.symm with hC | h1 | h2
      · exact (hu_notC hC).elim
      · exact Or.inr (Or.inr h1)
      · rw [hQ2_xa, Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    · have hu_notC : u ∉ C := fun h => (Finset.mem_sdiff.mp huV).2 (Finset.mem_union_left _ h)
      have hu_notS : u ∉ S_del := fun h => (Finset.mem_sdiff.mp huV).2 (Finset.mem_union_right _ h)
      rcases hS_nbr w hwS u hu_notC hu_notS huw.symm with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have hbdry_reach : ∀ (z p q : {v : Fin n // v ∈ V0}) (hpz : p ≠ z) (hqz : q ≠ z),
      (p.1 = x ∨ p.1 = a ∨ p.1 ∈ Q1) → (q.1 = x ∨ q.1 = a ∨ q.1 ∈ Q1) →
      (G0e.induce {w | w ≠ z}).Reachable ⟨p, hpz⟩ ⟨q, hqz⟩ := by
    intro z p q hpz hqz hp hq
    by_cases hzx : z.1 = x
    · have ha_nez : a' ≠ z := fun h => hxa ((congrArg Subtype.val h).trans hzx).symm
      have hto : ∀ r : {v : Fin n // v ∈ V0}, ∀ hrz : r ≠ z, (r.1 = x ∨ r.1 = a ∨ r.1 ∈ Q1) →
          (G0e.induce {w | w ≠ z}).Reachable ⟨r, hrz⟩ ⟨a', ha_nez⟩ := by
        intro r hrz hr
        rcases hr with hr1 | hr2 | hr3
        · exact (hrz (Subtype.ext (hr1.trans hzx.symm))).elim
        · have : (⟨r, hrz⟩ : {w : {v : Fin n // v ∈ V0} // w ≠ z}) = ⟨a', ha_nez⟩ := Subtype.ext (Subtype.ext hr2); rw [this]
        · exact SimpleGraph.Adj.reachable (Or.inl (hQ_adj r.1 hr3 a haQ2))
      exact (hto p hpz hp).trans (hto q hqz hq).symm
    · have hx_nez : x' ≠ z := fun h => hzx (congrArg Subtype.val h).symm
      have hto : ∀ r : {v : Fin n // v ∈ V0}, ∀ hrz : r ≠ z, (r.1 = x ∨ r.1 = a ∨ r.1 ∈ Q1) →
          (G0e.induce {w | w ≠ z}).Reachable ⟨r, hrz⟩ ⟨x', hx_nez⟩ := by
        intro r hrz hr
        rcases hr with hr1 | hr2 | hr3
        · have : (⟨r, hrz⟩ : {w : {v : Fin n // v ∈ V0} // w ≠ z}) = ⟨x', hx_nez⟩ := Subtype.ext (Subtype.ext hr1); rw [this]
        · have hr_eq : (⟨r, hrz⟩ : {w : {v : Fin n // v ∈ V0} // w ≠ z}) = ⟨a', fun h => hrz (by rw [← h]; exact Subtype.ext hr2)⟩ :=
            Subtype.ext (Subtype.ext hr2)
          rw [hr_eq]; exact SimpleGraph.Adj.reachable hadj_xa.symm
        · exact SimpleGraph.Adj.reachable (Or.inl (hQ_adj r.1 hr3 x hxQ2))
      exact (hto p hpz hp).trans (hto q hqz hq).symm
  have hshortcut : ∀ (z u v : {v : Fin n // v ∈ V0}) (huz : u ≠ z) (hvz : v ≠ z),
      (G0e.induce {w | w ≠ z}).Reachable ⟨u, huz⟩ ⟨v, hvz⟩ := by
    intro z u v huz hvz
    have huz' : u.1 ≠ z.1 := fun h => huz (Subtype.ext h)
    have hvz' : v.1 ≠ z.1 := fun h => hvz (Subtype.ext h)
    obtain ⟨W⟩ := (hG2c.2 z.1).preconnected ⟨u.1, huz'⟩ ⟨v.1, hvz'⟩
    have hwalk : ∀ m : ℕ, ∀ {p q : {w : Fin n // w ≠ z.1}} (P : (G.induce {w | w ≠ z.1}).Walk p q)
        (hp : p.1 ∈ V0) (hq : q.1 ∈ V0), P.length ≤ m →
        (G0e.induce {w | w ≠ z}).Reachable
          ⟨⟨p.1, hp⟩, fun h => p.2 (congrArg Subtype.val h)⟩
          ⟨⟨q.1, hq⟩, fun h => q.2 (congrArg Subtype.val h)⟩ := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro p q P
        cases P with
        | nil => intro hp hq _; exact SimpleGraph.Reachable.refl _
        | @cons _ p2 _ h12 rest =>
          intro hp1 hq hlen
          by_cases hp2V : p2.1 ∈ V0
          · have hstep : (G0e.induce {w | w ≠ z}).Adj
                ⟨⟨p.1, hp1⟩, fun h => p.2 (congrArg Subtype.val h)⟩
                ⟨⟨p2.1, hp2V⟩, fun h => p2.2 (congrArg Subtype.val h)⟩ := Or.inl h12
            exact (SimpleGraph.Adj.reachable hstep).trans
              (ih rest.length (by simp at hlen; omega) rest hp2V hq (le_refl _))
          · -- `p` stepped into `C ∪ S_del`; find first re-entry `r ∈ V0` along `rest`!
            have hreentry : ∀ {s1 s2 : {w : Fin n // w ≠ z.1}} (Q : (G.induce {w | w ≠ z.1}).Walk s1 s2),
                s1.1 ∉ V0 → s2.1 ∈ V0 →
                ∃ (r : {w : Fin n // w ≠ z.1}) (hrV : r.1 ∈ V0) (R : (G.induce {w | w ≠ z.1}).Walk r s2),
                  R.length ≤ Q.length ∧ (r.1 = x ∨ r.1 = a ∨ r.1 ∈ Q1) := by
              intro s1 s2 Q
              induction Q with
              | @nil t => intro hs1 hs2; exact (hs1 hs2).elim
              | @cons t1 t2 _ ht12 restQ ihQ =>
                intro ht1 hs2
                by_cases ht2V : t2.1 ∈ V0
                · exact ⟨t2, ht2V, restQ, by simp, hbdry t2.1 t1.1 ht2V ht1 ht12.symm⟩
                · obtain ⟨r, hrV, R, hRlen, hrB⟩ := ihQ ht2V hs2
                  exact ⟨r, hrV, R, by simp; omega, hrB⟩
            obtain ⟨r, hrV, R, hRlen, hrB⟩ := hreentry rest hp2V hq
            have hpB := hbdry p.1 p2.1 hp1 hp2V h12
            have hpr := hbdry_reach z ⟨p.1, hp1⟩ ⟨r.1, hrV⟩
              (fun h => p.2 (congrArg Subtype.val h)) (fun h => r.2 (congrArg Subtype.val h)) hpB hrB
            exact hpr.trans (ih R.length (by simp at hlen; omega) R hrV hq (le_refl _))
    exact hwalk W.length W u.2 v.2 (le_refl _)
  refine ⟨?_, fun z => ?_⟩
  · haveI : Nonempty {v : Fin n // v ∈ V0} := ⟨x'⟩
    have hq0_nex : (⟨q0, hq0V0⟩ : {v : Fin n // v ∈ V0}) ≠ x' := fun h => by
      have heq : q0 = x := congrArg Subtype.val h
      have : x ∈ Q1 := heq ▸ hq0Q1
      exact (hQ_adj x this x hxQ2).ne rfl
    have hto : ∀ u : {v : Fin n // v ∈ V0}, G0e.Reachable u x' := by
      intro u
      by_cases hux : u = x'
      · rw [hux]
      · by_cases huq : u = ⟨q0, hq0V0⟩
        · rw [huq]; exact SimpleGraph.Adj.reachable (Or.inl (hQ_adj q0 hq0Q1 x hxQ2))
        · obtain ⟨W⟩ := hshortcut ⟨q0, hq0V0⟩ u x' huq hq0_nex.symm
          let hom : G0e.induce {w | w ≠ ⟨q0, hq0V0⟩} →g G0e := ⟨Subtype.val, fun h => h⟩
          exact (W.map hom).reachable
    exact SimpleGraph.Connected.mk fun u v => (hto u).trans (hto v).symm
  · haveI : Nonempty ↑({w : {v : Fin n // v ∈ V0} | w ≠ z}) := by
      by_cases h : x' = z
      · exact ⟨⟨a', fun h2 => hxa' (h.trans h2.symm)⟩⟩
      · exact ⟨⟨x', h⟩⟩
    exact SimpleGraph.Connected.mk fun u v => hshortcut z u.1 v.1 u.2 v.2

private lemma case1_no_Q1_nbr {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (hIH : BipGHLMFin (n + G.edgeFinset.card - 1))
    (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
    (x y a : Fin n) (hG2c : G.Connected ∧ ∀ v : Fin n, (G.induce {w | w ≠ v}).Connected)
    (k : ℕ) (hk : 2 ≤ k)
    (hdeg : ∀ v : Fin n, v ≠ x → v ≠ y →
      k + 1 ≤ (Finset.univ.filter fun w : Fin n => G.Adj v w).card)
    (Q1 Q2 : Finset (Fin n)) (hQ : IsMaxCore G col x y Q1 Q2) (hQ2_xa : Q2 = {x, a}) (hxa : x ≠ a)
    (C : Finset (Fin n)) (hyC : y ∈ C) (hC2 : 2 ≤ C.card)
    (hC_disj1 : Disjoint Q1 C) (hC_disj2 : Disjoint Q2 C)
    (hCnbr : ∀ v ∈ C, ∀ w : Fin n, G.Adj v w → w ∈ C ∨ w ∈ Q1 ∨ w ∈ Q2)
    (hCnoQ1 : ∀ v ∈ C, v ≠ y → ∀ q ∈ Q1, ¬ G.Adj v q)
    (B_int : Finset (Fin n)) (b : Fin n)
    (hBC : B_int ⊆ C) (hbC : b ∈ C) (hbB : b ∉ B_int) (hBne : B_int.Nonempty) (hyB : y ∉ B_int)
    (hBsep : ∀ u ∈ B_int, ∀ w ∈ C, G.Adj u w → w ∈ B_int ∨ w = b)
    (hB2c : (G.induce ((insert b B_int : Finset (Fin n)) : Set (Fin n))).Connected ∧
      ∀ z : {v : Fin n // v ∈ insert b B_int},
        ((G.induce ((insert b B_int : Finset (Fin n)) : Set (Fin n))).induce {w | w ≠ z}).Connected)
    (hBa_adj : ∃ u ∈ B_int, G.Adj a u)
    (R : G.Walk b y) (hRp : R.IsPath) (hR_sup : ∀ z ∈ R.support, z ∈ C ∧ z ∉ B_int) :
    ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k →
      ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j := by
  obtain ⟨hxQ2, hyQ1, hyQ2, hdisjQ, hQ2_2, hQ2_Q1, hQ1_col, hQ2_col, hQ_adj, hQ_max⟩ := hQ
  have haQ2 : a ∈ Q2 := hQ2_xa ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have ha_notC : a ∉ C := Finset.disjoint_left.mp hC_disj2 haQ2
  have hx_notC : x ∉ C := Finset.disjoint_left.mp hC_disj2 hxQ2
  by_cases hk2 : k = 2
  · -- Direct self-contained closure for `k = 2`!
    subst hk2
    by_cases hy2Q1 : 2 ≤ (Q1.filter fun q => G.Adj y q).card
    · -- `y` has 2 neighbors `q1 ≠ q2` in `Q1`: paths `x - q1 - y` (len 2) and `x - q1 - a - q2 - y` (len 4)!
      obtain ⟨q1, hq1f, q2, hq2f, hq12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Q1.filter fun q => G.Adj y q).card)
      obtain ⟨hq1Q1, hyq1⟩ := Finset.mem_filter.mp hq1f
      obtain ⟨hq2Q1, hyq2⟩ := Finset.mem_filter.mp hq2f
      have hq1x : q1 ≠ x := fun h => Finset.disjoint_left.mp hdisjQ hq1Q1 (h ▸ hxQ2)
      have hq1y : q1 ≠ y := fun h => hyQ1 (h ▸ hq1Q1)
      have hq1a : q1 ≠ a := fun h => Finset.disjoint_left.mp hdisjQ hq1Q1 (h ▸ haQ2)
      have hq2x : q2 ≠ x := fun h => Finset.disjoint_left.mp hdisjQ hq2Q1 (h ▸ hxQ2)
      have hq2y : q2 ≠ y := fun h => hyQ1 (h ▸ hq2Q1)
      have hq2a : q2 ≠ a := fun h => Finset.disjoint_left.mp hdisjQ hq2Q1 (h ▸ haQ2)
      have hxy : x ≠ y := fun h => hyQ2 (h ▸ hxQ2)
      have hay : a ≠ y := fun h => hyQ2 (h ▸ haQ2)
      refine ⟨2, le_refl 2, fun j hj => ?_⟩
      by_cases hj0 : j = 0
      · subst hj0
        let P : G.Walk x y := SimpleGraph.Walk.cons (hQ_adj q1 hq1Q1 x hxQ2).symm
          (SimpleGraph.Walk.cons hyq1.symm SimpleGraph.Walk.nil)
        refine ⟨P, ?_, rfl⟩
        rw [SimpleGraph.Walk.isPath_def]; simp [P, hq1x.symm, hxy, hq1y]
      · have hj1 : j = 1 := by omega
        subst hj1
        let P : G.Walk x y := SimpleGraph.Walk.cons (hQ_adj q1 hq1Q1 x hxQ2).symm
          (SimpleGraph.Walk.cons (hQ_adj q1 hq1Q1 a haQ2)
            (SimpleGraph.Walk.cons (hQ_adj q2 hq2Q1 a haQ2).symm
              (SimpleGraph.Walk.cons hyq2.symm SimpleGraph.Walk.nil)))
        refine ⟨P, ?_, rfl⟩
        rw [SimpleGraph.Walk.isPath_def]
        simp [P, hq1x.symm, hxa, hq2x.symm, hxy, hq1a, hq12, hq1y, hq2a.symm, hay, hq2y]
    · -- `|{q ∈ Q1 | G.Adj y q}| <= 1`: delete `C ∪ S_y` and apply IH (`k = 2`) from `x` to `a`!
      let S_y : Finset (Fin n) := Q1.filter fun q => G.Adj y q ∧
        (Finset.univ.filter fun w => w ∉ C ∧ G.Adj q w).card = 2
      have hSy_sub : S_y ⊆ Q1 := Finset.filter_subset _ _
      have hSy_le1 : S_y.card ≤ 1 := by
        have hsub : S_y ⊆ Q1.filter fun q => G.Adj y q := fun q hq => by
          obtain ⟨hqQ1, hyq, _⟩ := Finset.mem_filter.mp hq
          exact Finset.mem_filter.mpr ⟨hqQ1, hyq⟩
        have := Finset.card_le_card hsub; omega
      have hSy_nbr : ∀ q ∈ S_y, ∀ w : Fin n, w ∉ C → w ∉ S_y → G.Adj q w → w = x ∨ w = a := by
        intro q hq w hwC _ hqw
        obtain ⟨hqQ1, _, hcard2⟩ := Finset.mem_filter.mp hq
        have hxa_sub : ({x, a} : Finset (Fin n)) ⊆ Finset.univ.filter fun z => z ∉ C ∧ G.Adj q z := by
          intro z hz; rw [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz
          · rw [hz]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_notC, hQ_adj q hqQ1 x hxQ2⟩
          · rw [hz]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_notC, hQ_adj q hqQ1 a haQ2⟩
        have hxa_card : ({x, a} : Finset (Fin n)).card = 2 := Finset.card_pair hxa
        have heq := Finset.eq_of_subset_of_card_le hxa_sub (by omega)
        have hw_in : w ∈ ({x, a} : Finset (Fin n)) := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwC, hqw⟩
        rwa [Finset.mem_insert, Finset.mem_singleton] at hw_in
      obtain ⟨q0, hq0_mem⟩ := Finset.card_pos.mp (by
        rw [Finset.card_sdiff_of_subset hSy_sub]; omega : 0 < (Q1 \ S_y).card)
      obtain ⟨hq0Q1, hq0_notS⟩ := Finset.mem_sdiff.mp hq0_mem
      let V0 : Finset (Fin n) := Finset.univ \ (C ∪ S_y)
      let G0 := G.induce (V0 : Set (Fin n))
      have hxV0 : x ∈ V0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        simp only [Finset.mem_union, not_or]
        exact ⟨hx_notC, fun h => Finset.disjoint_left.mp hdisjQ (hSy_sub h) hxQ2⟩⟩
      have haV0 : a ∈ V0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        simp only [Finset.mem_union, not_or]
        exact ⟨ha_notC, fun h => Finset.disjoint_left.mp hdisjQ (hSy_sub h) haQ2⟩⟩
      have hq0V0 : q0 ∈ V0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        simp only [Finset.mem_union, not_or]; exact ⟨Finset.disjoint_left.mp hC_disj1 hq0Q1, hq0_notS⟩⟩
      let x' : {v : Fin n // v ∈ V0} := ⟨x, hxV0⟩
      let a' : {v : Fin n // v ∈ V0} := ⟨a, haV0⟩
      have hxa' : x' ≠ a' := fun h => hxa (congrArg Subtype.val h)
      have hG0_2c := case1_G0_2conn G x y a hG2c Q1 Q2 C S_y hQ2_xa hxQ2 haQ2 hxa hQ_adj
        hC_disj1 hC_disj2 hCnbr hSy_sub hSy_nbr q0 hq0Q1 hq0_notS
      have hV0_ge3 : 3 ≤ V0.card := by
        have hq0x : q0 ≠ x := fun h => Finset.disjoint_left.mp hdisjQ hq0Q1 (h ▸ hxQ2)
        have hq0a : q0 ≠ a := fun h => Finset.disjoint_left.mp hdisjQ hq0Q1 (h ▸ haQ2)
        have hsub : ({x, a, q0} : Finset (Fin n)) ⊆ V0 := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have hcard3 : ({x, a, q0} : Finset (Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hxa, hq0x.symm]), Finset.card_pair hq0a.symm]
        have := Finset.card_le_card hsub; omega
      have hV0_lt : V0.card < n := by
        have hsub : C ∪ S_y ⊆ Finset.univ := Finset.subset_univ _
        have hcd : V0.card = n - (C ∪ S_y).card := by
          dsimp only [V0]; rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin]
        have hpos : 0 < (C ∪ S_y).card := Finset.card_pos.mpr ⟨y, Finset.mem_union_left _ hyC⟩
        omega
      have hcardG0 : Fintype.card (V0 : Set (Fin n)) = V0.card := by
        calc Fintype.card (V0 : Set (Fin n))
            = Fintype.card {w : Fin n // w ∈ V0} :=
              Fintype.card_congr ⟨fun v => ⟨v.1, Finset.mem_coe.mp v.2⟩,
                fun v => ⟨v.1, Finset.mem_coe.mpr v.2⟩, fun _ => rfl, fun _ => rfl⟩
          _ = V0.card := Fintype.card_coe V0
      have hG0_edges := card_edgeFinset_induce_le G (V0 : Set (Fin n))
      have hG0_deg : ∀ v : {w : Fin n // w ∈ V0}, v ≠ x' → v ≠ a' →
          2 + 1 ≤ (Finset.univ.filter fun w : {w : Fin n // w ∈ V0} => G0.Adj v w).card := by
        intro v hvx hva
        have hvx' : v.1 ≠ x := fun h => hvx (Subtype.ext h)
        have hva' : v.1 ≠ a := fun h => hva (Subtype.ext h)
        have hv_notC : v.1 ∉ C := fun h => (Finset.mem_sdiff.mp v.2).2 (Finset.mem_union_left _ h)
        have hv_notS : v.1 ∉ S_y := fun h => (Finset.mem_sdiff.mp v.2).2 (Finset.mem_union_right _ h)
        have hvy' : v.1 ≠ y := fun h => hv_notC (h ▸ hyC)
        have hV0_eq : (V0.filter fun w => G.Adj v.1 w).card =
            (Finset.univ.filter fun w : {w : Fin n // w ∈ V0} => G0.Adj v w).card := by
          refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).1⟩) ?_ ?_ ?_
          · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw.2
          · intro w1 _ w2 _ h; exact congrArg Subtype.val h
          · intro w hw; refine ⟨w.1, Finset.mem_filter.mpr ⟨w.2, (Finset.mem_filter.mp hw).2⟩, rfl⟩
        rw [← hV0_eq]
        by_cases hvQ1 : v.1 ∈ Q1
        · -- `v ∈ Q1 \ S_y`: no neighbors in `S_y` (same color `!col x`), no neighbors in `C \ {y}`!
          have hsub_C : (Finset.univ.filter fun w => w ∉ C ∧ G.Adj v.1 w) ⊆ V0.filter fun w => G.Adj v.1 w := by
            intro w hw; obtain ⟨_, hwC, hadj⟩ := Finset.mem_filter.mp hw
            have hw_notS : w ∉ S_y := fun hwS =>
              hcol v.1 w hadj ((hQ1_col v.1 hvQ1).trans (hQ1_col w (hSy_sub hwS)).symm)
            exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hwC, hw_notS]⟩, hadj⟩
          have hxa_sub : ({x, a} : Finset (Fin n)) ⊆ Finset.univ.filter fun w => w ∉ C ∧ G.Adj v.1 w := by
            intro w hw; rw [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with hw | hw
            · rw [hw]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_notC, hQ_adj v.1 hvQ1 x hxQ2⟩
            · rw [hw]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_notC, hQ_adj v.1 hvQ1 a haQ2⟩
          have hge2 : 2 ≤ (Finset.univ.filter fun w => w ∉ C ∧ G.Adj v.1 w).card := by
            have := Finset.card_le_card hxa_sub; rw [Finset.card_pair hxa] at this; exact this
          have hle_V0 := Finset.card_le_card hsub_C
          by_cases hvy_adj : G.Adj y v.1
          · have hne2 : (Finset.univ.filter fun w => w ∉ C ∧ G.Adj v.1 w).card ≠ 2 := fun h =>
              hv_notS (Finset.mem_filter.mpr ⟨hvQ1, hvy_adj, h⟩)
            omega
          · have hsub_all : (Finset.univ.filter fun w => G.Adj v.1 w) ⊆
                Finset.univ.filter fun w => w ∉ C ∧ G.Adj v.1 w := by
              intro w hw; have hadj := (Finset.mem_filter.mp hw).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hwC => ?_, hadj⟩
              by_cases hwy : w = y
              · exact hvy_adj (hwy ▸ hadj.symm)
              · exact hCnoQ1 w hwC hwy v.1 hvQ1 hadj.symm
            have hdv := hdeg v.1 hvx' hvy'
            have := Finset.card_le_card hsub_all; omega
        · -- `v ∉ Q1 ∪ {x, a} ∪ C`: zero neighbors in `C` and zero neighbors in `S_y`!
          have hvQ2 : v.1 ∉ Q2 := by rw [hQ2_xa, Finset.mem_insert, Finset.mem_singleton]; push_neg; exact ⟨hvx', hva'⟩
          have hsub_all : (Finset.univ.filter fun w => G.Adj v.1 w) ⊆ V0.filter fun w => G.Adj v.1 w := by
            intro w hw; have hadj := (Finset.mem_filter.mp hw).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, hadj⟩
            simp only [Finset.mem_union, not_or]; refine ⟨fun hwC => ?_, fun hwS => ?_⟩
            · rcases hCnbr w hwC v.1 hadj.symm with hC | h1 | h2
              · exact hv_notC hC
              · exact hvQ1 h1
              · exact hvQ2 h2
            · rcases hSy_nbr w hwS v.1 hv_notC hv_notS hadj.symm with h | h
              · exact hvx' h
              · exact hva' h
          have hdv := hdeg v.1 hvx' hvy'
          have := Finset.card_le_card hsub_all; omega
      obtain ⟨ℓ0, hℓ0, hP0⟩ := bipGHLM_of_fintype hIH G0 (fun v => col v.1)
        (by rw [hcardG0]; omega)
        (by rw [hcardG0]; exact le_trans (Nat.add_le_add (show V0.card ≤ n - 1 by omega) hG0_edges) (by omega))
        (fun u v h => hcol u.1 v.1 h) x' a' hxa' hG0_2c 2 (by omega) hG0_deg
      -- Fixed simple `(a, y)`-path `Tail` inside `{a} ∪ C` via `B_int` and `R`:
      obtain ⟨ua, huaB, haua⟩ := hBa_adj
      obtain ⟨Wab⟩ := hB2c.1.preconnected ⟨ua, Finset.mem_insert_of_mem huaB⟩ ⟨b, Finset.mem_insert_self _ _⟩
      let homB : G.induce ((insert b B_int : Finset (Fin n)) : Set (Fin n)) →g G := ⟨Subtype.val, fun h => h⟩
      let Pab : G.Walk ua b := Wab.toPath.1.map homB
      have hPab_p : Pab.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact Wab.toPath.2.support_nodup.map Subtype.val_injective
      have hPab_sup : ∀ z ∈ Pab.support, z ∈ insert b B_int := by
        intro z hz; rw [SimpleGraph.Walk.support_map, List.mem_map] at hz; obtain ⟨w, _, rfl⟩ := hz; exact w.2
      have hPabR_disj : ∀ z ∈ Pab.support, z ∈ R.support → z = b := by
        intro z hz1 hz2; rcases Finset.mem_insert.mp (hPab_sup z hz1) with rfl | hzB
        · rfl
        · exact ((hR_sup z hz2).2 hzB).elim
      let Tail : G.Walk a y := SimpleGraph.Walk.cons haua (Pab.append R)
      have ha_notPR : a ∉ (Pab.append R).support := by
        intro hm; rcases List.mem_append.mp (SimpleGraph.Walk.support_append Pab R ▸ hm) with h1 | h2
        · exact ha_notC ((Finset.insert_subset_iff.mpr ⟨hbC, hBC⟩) (hPab_sup a h1))
        · exact ha_notC (hR_sup a (List.mem_of_mem_tail h2)).1
      have hTail_p : Tail.IsPath := SimpleGraph.Walk.IsPath.cons (append_isPath_of_disj Pab R hPab_p hRp hPabR_disj) ha_notPR
      refine ⟨ℓ0 + Tail.length, by omega, fun j hj => ?_⟩
      obtain ⟨P, hPp, hPl⟩ := hP0 j hj
      let hom0 : G0 →g G := ⟨Subtype.val, fun h => h⟩
      let Q := P.map hom0
      have hQp : Q.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact hPp.support_nodup.map Subtype.val_injective
      have hQ_notC : ∀ z ∈ Q.support, z ∉ C := by
        intro z hz; rw [SimpleGraph.Walk.support_map, List.mem_map] at hz; obtain ⟨w, _, rfl⟩ := hz
        exact fun h => (Finset.mem_sdiff.mp w.2).2 (Finset.mem_union_left _ h)
      have hdisj_QT : ∀ z ∈ Q.support, z ∈ Tail.support → z = a := by
        intro z hzQ hzT
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hzT
        rcases hzT with rfl | hzPR
        · rfl
        · exfalso; rcases List.mem_append.mp (SimpleGraph.Walk.support_append Pab R ▸ hzPR) with h1 | h2
          · exact hQ_notC z hzQ ((Finset.insert_subset_iff.mpr ⟨hbC, hBC⟩) (hPab_sup z h1))
          · exact hQ_notC z hzQ (hR_sup z (List.mem_of_mem_tail h2)).1
      exact ⟨Q.append Tail, append_isPath_of_disj Q Tail hQp hTail_p hdisj_QT,
        by simp [Q, SimpleGraph.Walk.length_append, hPl]; omega⟩
  · -- `k >= 3`: combine `k - 1` `(x, a)`-paths in `G - C` with `k - 1` `(a, b)`-paths in `G[insert a (insert b B_int)]` + `R`!
    have hk3 : 3 ≤ k := by omega
    obtain ⟨ℓB, hℓB, hPB⟩ := feasible_k_minus_1_paths G col hIH hcol x y a k hk3 hdeg Q1 Q2
      ⟨hxQ2, hyQ1, hyQ2, hdisjQ, hQ2_2, hQ2_Q1, hQ1_col, hQ2_col, hQ_adj, hQ_max⟩ hQ2_xa
      C hC_disj1 hC_disj2 hCnbr B_int b a hBC hbC hbB hBne hyB hBsep hB2c
      (fun v hv q hq => hCnoQ1 v (hBC hv) (fun h => hyB (h ▸ hv)) q hq) haQ2 hBa_adj
    obtain ⟨q0, hq0Q1⟩ := Finset.card_pos.mp (by omega : 0 < Q1.card)
    let V0 : Finset (Fin n) := Finset.univ \ (C ∪ ∅)
    let G0 := G.induce (V0 : Set (Fin n))
    have hxV0 : x ∈ V0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hx_notC]⟩
    have haV0 : a ∈ V0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [ha_notC]⟩
    let x' : {v : Fin n // v ∈ V0} := ⟨x, hxV0⟩
    let a' : {v : Fin n // v ∈ V0} := ⟨a, haV0⟩
    have hxa' : x' ≠ a' := fun h => hxa (congrArg Subtype.val h)
    have hG0_2c := case1_G0_2conn G x y a hG2c Q1 Q2 C ∅ hQ2_xa hxQ2 haQ2 hxa hQ_adj
      hC_disj1 hC_disj2 hCnbr (Finset.empty_subset _) (fun _ h => (Finset.notMem_empty _ h).elim)
      q0 hq0Q1 (Finset.notMem_empty _)
    have hV0_ge3 : 3 ≤ V0.card := by
      have hsub : Q1 ∪ Q2 ⊆ V0 := by
        intro z hz
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [Finset.union_empty]
        rcases Finset.mem_union.mp hz with h1 | h2
        · exact Finset.disjoint_left.mp hC_disj1 h1
        · exact Finset.disjoint_left.mp hC_disj2 h2
      have := Finset.card_le_card hsub; rw [Finset.card_union_of_disjoint hdisjQ] at this; omega
    have hV0_lt : V0.card < n := by
      have hcd : V0.card = n - (C ∪ ∅).card := by
        dsimp only [V0]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      simp only [Finset.union_empty] at hcd; omega
    have hcardG0 : Fintype.card (V0 : Set (Fin n)) = V0.card := by
      calc Fintype.card (V0 : Set (Fin n))
          = Fintype.card {w : Fin n // w ∈ V0} :=
            Fintype.card_congr ⟨fun v => ⟨v.1, Finset.mem_coe.mp v.2⟩,
              fun v => ⟨v.1, Finset.mem_coe.mpr v.2⟩, fun _ => rfl, fun _ => rfl⟩
        _ = V0.card := Fintype.card_coe V0
    have hG0_edges := card_edgeFinset_induce_le G (V0 : Set (Fin n))
    have hG0_deg : ∀ v : {w : Fin n // w ∈ V0}, v ≠ x' → v ≠ a' →
        (k - 1) + 1 ≤ (Finset.univ.filter fun w : {w : Fin n // w ∈ V0} => G0.Adj v w).card := by
      intro v hvx hva
      have hvx' : v.1 ≠ x := fun h => hvx (Subtype.ext h)
      have hva' : v.1 ≠ a := fun h => hva (Subtype.ext h)
      have hv_notC : v.1 ∉ C := fun h => (Finset.mem_sdiff.mp v.2).2 (Finset.mem_union_left _ h)
      have hvy' : v.1 ≠ y := fun h => hv_notC (h ▸ hyC)
      have hdv := hdeg v.1 hvx' hvy'
      have hsub : (Finset.univ.filter fun w : Fin n => G.Adj v.1 w) ⊆
          (V0.filter fun w => G.Adj v.1 w) ∪ {y} := by
        intro w hw; have hadj := (Finset.mem_filter.mp hw).2
        by_cases hwC : w ∈ C
        · refine Finset.mem_union_right _ (Finset.mem_singleton.mpr ?_)
          by_contra hwy
          rcases hCnbr w hwC v.1 hadj.symm with hC | h1 | h2
          · exact hv_notC hC
          · exact hCnoQ1 w hwC hwy v.1 h1 hadj.symm
          · rw [hQ2_xa, Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with h | h
            · exact hvx' h
            · exact hva' h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hwC]⟩, hadj⟩)
      have hcard_u := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have hV0_eq : (V0.filter fun w => G.Adj v.1 w).card =
          (Finset.univ.filter fun w : {w : Fin n // w ∈ V0} => G0.Adj v w).card := by
        refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).1⟩) ?_ ?_ ?_
        · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw.2
        · intro w1 _ w2 _ h; exact congrArg Subtype.val h
        · intro w hw; refine ⟨w.1, Finset.mem_filter.mpr ⟨w.2, (Finset.mem_filter.mp hw).2⟩, rfl⟩
      rw [Finset.card_singleton] at hcard_u; omega
    obtain ⟨ℓ0, hℓ0, hP0⟩ := bipGHLM_of_fintype hIH G0 (fun v => col v.1)
      (by rw [hcardG0]; omega)
      (by rw [hcardG0]; exact le_trans (Nat.add_le_add (show V0.card ≤ n - 1 by omega) hG0_edges) (by omega))
      (fun u v h => hcol u.1 v.1 h) x' a' hxa' hG0_2c (k - 1) (by omega) hG0_deg
    refine concat_consecutive k (k - 1) (k - 1) (ℓB + R.length) ℓ0
      (by omega) (by omega) (by omega) (by omega) ?_
    intro i hi
    obtain ⟨Pb, hPbp, hPbl, hPbs⟩ := hPB i hi
    have hdisj_PR : ∀ z ∈ Pb.support, z ∈ R.support → z = b := by
      intro z hz1 hz2; rcases hPbs z hz1 with rfl | rfl | hzB
      · exact (ha_notC (hR_sup z hz2).1).elim
      · rfl
      · exact ((hR_sup z hz2).2 hzB).elim
    refine ⟨a, Pb.append R, append_isPath_of_disj Pb R hPbp hRp hdisj_PR,
      by simp [SimpleGraph.Walk.length_append, hPbl]; omega, fun j hj => ?_⟩
    obtain ⟨P0, hP0p, hP0l⟩ := hP0 j hj
    let hom0 : G0 →g G := ⟨Subtype.val, fun h => h⟩
    let Q := P0.map hom0
    have hQp : Q.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact hP0p.support_nodup.map Subtype.val_injective
    have hQ_notC : ∀ z ∈ Q.support, z ∉ C := by
      intro z hz; rw [SimpleGraph.Walk.support_map, List.mem_map] at hz; obtain ⟨w, _, rfl⟩ := hz
      exact fun h => (Finset.mem_sdiff.mp w.2).2 (Finset.mem_union_left _ h)
    refine ⟨Q, hQp, by simp [Q, hP0l], fun z hzQ hzPR => ?_⟩
    rcases List.mem_append.mp (SimpleGraph.Walk.support_append Pb R ▸ hzPR) with h1 | h2
    · rcases hPbs z h1 with rfl | rfl | hzB
      · rfl
      · exact (hQ_notC z hzQ hbC).elim
      · exact (hQ_notC z hzQ (hBC hzB)).elim
    · exact (hQ_notC z hzQ (hR_sup z (List.mem_of_mem_tail h2)).1).elim

/- ### Part 5: Hub Closure and Case 2 (`N_G(C - y) ∩ Q1 ≠ ∅`, direct `k = 2` and `k >= 3`) -/

private lemma hub_close {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (hIH : BipGHLMFin (n + G.edgeFinset.card - 1))
    (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
    (x y a : Fin n) (k : ℕ) (hk3 : 3 ≤ k)
    (hdeg : ∀ v : Fin n, v ≠ x → v ≠ y →
      k + 1 ≤ (Finset.univ.filter fun w : Fin n => G.Adj v w).card)
    (Q1 Q2 : Finset (Fin n)) (hQ : IsMaxCore G col x y Q1 Q2) (hQ2_xa : Q2 = {x, a}) (hxa : x ≠ a)
    (C : Finset (Fin n)) (hC_disj1 : Disjoint Q1 C) (hC_disj2 : Disjoint Q2 C)
    (hCnbr : ∀ v ∈ C, ∀ w : Fin n, G.Adj v w → w ∈ C ∨ w ∈ Q1 ∨ w ∈ Q2)
    (K1 : Finset (Fin n)) (b1 : Fin n)
    (hK1C : K1 ⊆ C) (hb1C : b1 ∈ C) (hb1K1 : b1 ∉ K1) (hK1ne : K1.Nonempty) (hyK1 : y ∉ K1)
    (hK1sep : ∀ u ∈ K1, ∀ w ∈ C, G.Adj u w → w ∈ K1 ∨ w = b1)
    (hK1_2c : (G.induce ((insert b1 K1 : Finset (Fin n)) : Set (Fin n))).Connected ∧
      ∀ z : {v : Fin n // v ∈ insert b1 K1},
        ((G.induce ((insert b1 K1 : Finset (Fin n)) : Set (Fin n))).induce {w | w ≠ z}).Connected)
    (hK1_noQ1 : ∀ u ∈ K1, ∀ q ∈ Q1, ¬ G.Adj u q)
    (hK1_x : ∃ u ∈ K1, G.Adj x u) (hK1_a : ∃ u ∈ K1, G.Adj a u)
    (Bstar : Finset (Fin n)) (xstar ystar : Fin n)
    (hBsC : Bstar ⊆ C) (hBs3 : 3 ≤ Bstar.card)
    (hxBs : xstar ∈ Bstar) (hyBs : ystar ∈ Bstar) (hxy_s : xstar ≠ ystar)
    (hBs_disj_K1 : Disjoint K1 Bstar)
    (hBs_2c : (G.induce (Bstar : Set (Fin n))).Connected ∧
      ∀ z : {v : Fin n // v ∈ Bstar},
        ((G.induce (Bstar : Set (Fin n))).induce {w | w ≠ z}).Connected)
    (hBs_int_sep : ∀ v ∈ Bstar, v ≠ xstar → v ≠ ystar → ∀ w ∈ C, G.Adj v w → w ∈ Bstar)
    (hBs_int_noy : ∀ v ∈ Bstar, v ≠ xstar → v ≠ ystar → v ≠ y)
    (Z0 : G.Walk b1 xstar) (hZ0p : Z0.IsPath)
    (hZ0_sup : ∀ z ∈ Z0.support, z ∈ C ∧ z ∉ K1 ∧ (z ∈ Bstar → z = xstar))
    (Z1 : G.Walk ystar y) (hZ1p : Z1.IsPath)
    (hZ1_sup : ∀ z ∈ Z1.support, z ∈ C ∧ z ∉ K1 ∧ (z ∈ Bstar → z = ystar) ∧ z ∉ Z0.support) :
    ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k →
      ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j := by
  obtain ⟨hxQ2, hyQ1, hyQ2, hdisjQ, hQ2_2, hQ2_Q1, hQ1_col, hQ2_col, hQ_adj, hQ_max⟩ := hQ
  have haQ2 : a ∈ Q2 := hQ2_xa ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hQ2_eq2 : Q2.card = 2 := by rw [hQ2_xa, Finset.card_pair hxa]
  by_cases hlow : ∀ v ∈ Bstar, v ≠ xstar → v ≠ ystar →
      (Q1.filter fun q => G.Adj v q).card + (Q2.filter fun q => G.Adj v q).card ≤ 1
  · -- Every internal vertex of `B*` has `<= 1` neighbor in `Q`: IH on `K1 ∪ {x}` and `B*`!
    obtain ⟨ℓ1, hℓ1, hP1⟩ := feasible_k_minus_1_paths G col hIH hcol x y a k hk3 hdeg Q1 Q2
      ⟨hxQ2, hyQ1, hyQ2, hdisjQ, hQ2_2, hQ2_Q1, hQ1_col, hQ2_col, hQ_adj, hQ_max⟩ hQ2_xa
      C hC_disj1 hC_disj2 hCnbr K1 b1 x hK1C hb1C hb1K1 hK1ne hyK1 hK1sep hK1_2c hK1_noQ1 hxQ2 hK1_x
    let HBs := G.induce (Bstar : Set (Fin n))
    let xs' : {v : Fin n // v ∈ Bstar} := ⟨xstar, hxBs⟩
    let ys' : {v : Fin n // v ∈ Bstar} := ⟨ystar, hyBs⟩
    have hxys' : xs' ≠ ys' := fun h => hxy_s (congrArg Subtype.val h)
    have hHBs_2c : (HBs ⊔ SimpleGraph.fromEdgeSet {s(xs', ys')}).Connected ∧
        ∀ z : {v : Fin n // v ∈ Bstar},
          ((HBs ⊔ SimpleGraph.fromEdgeSet {s(xs', ys')}).induce {w | w ≠ z}).Connected := by
      refine ⟨?_, fun z => ?_⟩
      · haveI : Nonempty {v : Fin n // v ∈ Bstar} := ⟨xs'⟩
        exact SimpleGraph.Connected.mk fun u v => by
          obtain ⟨W⟩ := hBs_2c.1.preconnected u v
          exact (W.map ⟨id, fun h => Or.inl h⟩).reachable
      · haveI : Nonempty ↑({w : {v : Fin n // v ∈ Bstar} | w ≠ z}) := by
          obtain ⟨u⟩ := (hBs_2c.2 z).nonempty; exact ⟨u⟩
        exact SimpleGraph.Connected.mk fun u v => by
          obtain ⟨W⟩ := (hBs_2c.2 z).preconnected u v
          exact (W.map ⟨id, fun h => Or.inl h⟩).reachable
    have hBs_lt : Bstar.card < n := by
      have hdisj : Disjoint (Q1 ∪ Q2) Bstar := Finset.disjoint_union_left.mpr
        ⟨Disjoint.mono_right hBsC hC_disj1, Disjoint.mono_right hBsC hC_disj2⟩
      have hle : (Q1 ∪ Q2 ∪ Bstar).card ≤ n := by
        have := Finset.card_le_univ (Q1 ∪ Q2 ∪ Bstar); simpa [Fintype.card_fin] using this
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hdisjQ] at hle; omega
    have hcardBs : Fintype.card (Bstar : Set (Fin n)) = Bstar.card := by
      calc Fintype.card (Bstar : Set (Fin n))
          = Fintype.card {w : Fin n // w ∈ Bstar} :=
            Fintype.card_congr ⟨fun v => ⟨v.1, Finset.mem_coe.mp v.2⟩,
              fun v => ⟨v.1, Finset.mem_coe.mpr v.2⟩, fun _ => rfl, fun _ => rfl⟩
        _ = Bstar.card := Fintype.card_coe Bstar
    have hBs_edges := card_edgeFinset_induce_le G (Bstar : Set (Fin n))
    have hBs_deg : ∀ v : {w : Fin n // w ∈ Bstar}, v ≠ xs' → v ≠ ys' →
        (k - 1) + 1 ≤ (Finset.univ.filter fun w : {w : Fin n // w ∈ Bstar} => HBs.Adj v w).card := by
      intro v hvx hvy
      have hvx' : v.1 ≠ xstar := fun h => hvx (Subtype.ext h)
      have hvy' : v.1 ≠ ystar := fun h => hvy (Subtype.ext h)
      have hv_nex : v.1 ≠ x := fun h => Finset.disjoint_left.mp hC_disj2 hxQ2 (h ▸ hBsC v.2)
      have hv_ney : v.1 ≠ y := hBs_int_noy v.1 v.2 hvx' hvy'
      have hdv := hdeg v.1 hv_nex hv_ney
      have hsub : (Finset.univ.filter fun w : Fin n => G.Adj v.1 w) ⊆
          (Bstar.filter fun w => G.Adj v.1 w) ∪ ((Q1.filter fun q => G.Adj v.1 q) ∪ (Q2.filter fun q => G.Adj v.1 q)) := by
        intro w hw; have hadj := (Finset.mem_filter.mp hw).2
        rcases hCnbr v.1 (hBsC v.2) w hadj with hC | h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hBs_int_sep v.1 v.2 hvx' hvy' w hC hadj, hadj⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, hadj⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, hadj⟩))
      have hcard_u := le_trans (Finset.card_le_card hsub)
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      have hBs_eq : (Bstar.filter fun w => G.Adj v.1 w).card =
          (Finset.univ.filter fun w : {w : Fin n // w ∈ Bstar} => HBs.Adj v w).card := by
        refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).1⟩) ?_ ?_ ?_
        · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw.2
        · intro w1 _ w2 _ h; exact congrArg Subtype.val h
        · intro w hw; refine ⟨w.1, Finset.mem_filter.mpr ⟨w.2, (Finset.mem_filter.mp hw).2⟩, rfl⟩
      have hlv := hlow v.1 v.2 hvx' hvy'
      omega
    obtain ⟨ℓ2, hℓ2, hP2⟩ := bipGHLM_of_fintype hIH HBs (fun v => col v.1)
      (by rw [hcardBs]; omega)
      (by rw [hcardBs]; exact le_trans (Nat.add_le_add (show Bstar.card ≤ n - 1 by omega) hBs_edges) (by omega))
      (fun u v h => hcol u.1 v.1 h) xs' ys' hxys' hHBs_2c (k - 1) (by omega) hBs_deg
    refine concat_consecutive k (k - 1) (k - 1) (ℓ2 + Z1.length) (ℓ1 + Z0.length)
      (by omega) (by omega) (by omega) (by omega) ?_
    intro i hi
    obtain ⟨Rbs, hRbsp, hRbsl⟩ := hP2 i hi
    let homBs : HBs →g G := ⟨Subtype.val, fun h => h⟩
    let Qbs := Rbs.map homBs
    have hQbsp : Qbs.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact hRbsp.support_nodup.map Subtype.val_injective
    have hQbs_sup : ∀ z ∈ Qbs.support, z ∈ Bstar := by
      intro z hz; rw [SimpleGraph.Walk.support_map, List.mem_map] at hz; obtain ⟨w, _, rfl⟩ := hz; exact w.2
    have hdisj_QZ1 : ∀ z ∈ Qbs.support, z ∈ Z1.support → z = ystar := fun z hz1 hz2 => (hZ1_sup z hz2).2.2.1 (hQbs_sup z hz1)
    refine ⟨xstar, Qbs.append Z1, append_isPath_of_disj Qbs Z1 hQbsp hZ1p hdisj_QZ1,
      by simp [Qbs, SimpleGraph.Walk.length_append, hRbsl]; omega, fun j hj => ?_⟩
    obtain ⟨P1, hP1p, hP1l, hP1s⟩ := hP1 j hj
    have hdisj_P1Z0 : ∀ z ∈ P1.support, z ∈ Z0.support → z = b1 := by
      intro z hz1 hz2; rcases hP1s z hz1 with rfl | rfl | hzK1
      · exact (Finset.disjoint_left.mp hC_disj2 hxQ2 (hZ0_sup z hz2).1).elim
      · rfl
      · exact ((hZ0_sup z hz2).2.1 hzK1).elim
    refine ⟨P1.append Z0, append_isPath_of_disj P1 Z0 hP1p hZ0p hdisj_P1Z0,
      by simp [SimpleGraph.Walk.length_append, hP1l]; omega, fun z hzL hzR => ?_⟩
    rcases List.mem_append.mp (SimpleGraph.Walk.support_append P1 Z0 ▸ hzL) with hL1 | hL2
    · rcases List.mem_append.mp (SimpleGraph.Walk.support_append Qbs Z1 ▸ hzR) with hR1 | hR2
      · have hzBs := hQbs_sup z hR1
        rcases hP1s z hL1 with hzx | hzb | hzK1
        · exact (Finset.disjoint_left.mp hC_disj2 hxQ2 (hzx ▸ hBsC hzBs)).elim
        · exact hzb.trans ((hZ0_sup b1 (SimpleGraph.Walk.start_mem_support Z0)).2.2 (hzb ▸ hzBs))
        · exact (Finset.disjoint_left.mp hBs_disj_K1 hzK1 hzBs).elim
      · have hzZ1 := List.mem_of_mem_tail hR2
        rcases hP1s z hL1 with hzx | hzb | hzK1
        · exact (Finset.disjoint_left.mp hC_disj2 hxQ2 (hzx ▸ (hZ1_sup z hzZ1).1)).elim
        · exact ((hZ1_sup b1 (hzb ▸ hzZ1)).2.2.2 (SimpleGraph.Walk.start_mem_support Z0)).elim
        · exact ((hZ1_sup z hzZ1).2.1 hzK1).elim
    · have hzZ0 := List.mem_of_mem_tail hL2
      rcases List.mem_append.mp (SimpleGraph.Walk.support_append Qbs Z1 ▸ hzR) with hR1 | hR2
      · exact (hZ0_sup z hzZ0).2.2 (hQbs_sup z hR1)
      · exact ((hZ1_sup z (List.mem_of_mem_tail hR2)).2.2.2 hzZ0).elim
  · -- Some `v ∈ B* \ {x*, y*}` has `>= 2` neighbors in `Q`: by bipartiteness + `|N(v) ∩ Q2| <= 1`, `{u1, u2} ⊆ Q1`!
    push_neg at hlow
    obtain ⟨v, hvBs, hvxs, hvys, hv_ge2⟩ := hlow
    have hvC : v ∈ C := hBsC hvBs
    have hvQ1 : v ∉ Q1 := Finset.disjoint_right.mp hC_disj1 hvC
    have hvQ2 : v ∉ Q2 := Finset.disjoint_right.mp hC_disj2 hvC
    have hvy : v ≠ y := hBs_int_noy v hvBs hvxs hvys
    have hNQ2_le1 : (Q2.filter fun q => G.Adj v q).card ≤ 1 := by
      have := (hQ_max v hvQ1 hvQ2 hvy).2; omega
    have hNQ1_ge2 : 2 ≤ (Q1.filter fun q => G.Adj v q).card := by
      by_cases hcv : col v = col x
      · have h0 : (Q2.filter fun q => G.Adj v q) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun q hq => by
          obtain ⟨hqQ2, hvq⟩ := Finset.mem_filter.mp hq
          exact hcol v q hvq (hcv.trans (hQ2_col q hqQ2).symm)
        rw [h0, Finset.card_empty] at hv_ge2; omega
      · have hcol_v : col v = !col x := by cases hc : col x <;> cases hv' : col v <;> simp [hc, hv'] at hcv ⊢
        have h0 : (Q1.filter fun q => G.Adj v q) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun q hq => by
          obtain ⟨hqQ1, hvq⟩ := Finset.mem_filter.mp hq
          exact hcol v q hvq (hcol_v.trans (hQ1_col q hqQ1).symm)
        rw [h0, Finset.card_empty] at hv_ge2; omega
    obtain ⟨u1, hu1f, u2, hu2f, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Q1.filter fun q => G.Adj v q).card)
    obtain ⟨hu1Q1, hvu1⟩ := Finset.mem_filter.mp hu1f
    obtain ⟨hu2Q1, hvu2⟩ := Finset.mem_filter.mp hu2f
    -- `k - 1` `(a, b1)`-paths in `K1 ∪ {a}` + `Z0` + path `L' : x* → y*` in `B* - v` + `Z1`, prepended with `L1 = x-u1-a` (len 2) and `L2 = x-u1-v-u2-a` (len 4)!
    obtain ⟨ℓ1, hℓ1, hN⟩ := feasible_k_minus_1_paths G col hIH hcol x y a k hk3 hdeg Q1 Q2
      ⟨hxQ2, hyQ1, hyQ2, hdisjQ, hQ2_2, hQ2_Q1, hQ1_col, hQ2_col, hQ_adj, hQ_max⟩ hQ2_xa
      C hC_disj1 hC_disj2 hCnbr K1 b1 a hK1C hb1C hb1K1 hK1ne hyK1 hK1sep hK1_2c hK1_noQ1 haQ2 hK1_a
    -- Path `L' : x* → y*` in `B* - v` (exists since `B*` is 2-connected!).
    let vB : {w : Fin n // w ∈ Bstar} := ⟨v, hvBs⟩
    have hxs_nev : (⟨xstar, hxBs⟩ : {w : Fin n // w ∈ Bstar}) ≠ vB := fun h => hvxs (congrArg Subtype.val h).symm
    have hys_nev : (⟨ystar, hyBs⟩ : {w : Fin n // w ∈ Bstar}) ≠ vB := fun h => hvys (congrArg Subtype.val h).symm
    obtain ⟨Wbs⟩ := (hBs_2c.2 vB).preconnected ⟨⟨xstar, hxBs⟩, hxs_nev⟩ ⟨⟨ystar, hyBs⟩, hys_nev⟩
    let homBv : ((G.induce (Bstar : Set (Fin n))).induce {w | w ≠ vB}) →g G := ⟨fun w => w.1.1, fun h => h⟩
    let L' : G.Walk xstar ystar := Wbs.toPath.1.map homBv
    have hL'p : L'.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
      exact Wbs.toPath.2.support_nodup.map (fun p1 p2 h => Subtype.ext (Subtype.ext h))
    have hL'_sup : ∀ z ∈ L'.support, z ∈ Bstar ∧ z ≠ v := by
      intro z hz; rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
      obtain ⟨w, _, rfl⟩ := hz; exact ⟨w.1.2, fun h => w.2 (Subtype.ext h)⟩
    have hdisj_Z0L' : ∀ z ∈ Z0.support, z ∈ L'.support → z = xstar := fun z hz1 hz2 => (hZ0_sup z hz1).2.2 (hL'_sup z hz2).1
    have hZ0L'p : (Z0.append L').IsPath := append_isPath_of_disj Z0 L' hZ0p hL'p hdisj_Z0L'
    have hdisj_Z0L'Z1 : ∀ z ∈ (Z0.append L').support, z ∈ Z1.support → z = ystar := by
      intro z hz1 hz2; rcases List.mem_append.mp (SimpleGraph.Walk.support_append Z0 L' ▸ hz1) with h1 | h2
      · exact ((hZ1_sup z hz2).2.2.2 h1).elim
      · exact (hZ1_sup z hz2).2.2.1 (hL'_sup z (List.mem_of_mem_tail h2)).1
    let Tail : G.Walk b1 y := (Z0.append L').append Z1
    have hTail_p : Tail.IsPath := append_isPath_of_disj (Z0.append L') Z1 hZ0L'p hZ1p hdisj_Z0L'Z1
    have hTail_sup : ∀ z ∈ Tail.support, z ∈ C ∧ z ∉ K1 ∧ z ≠ v := by
      intro z hz
      rcases List.mem_append.mp (SimpleGraph.Walk.support_append (Z0.append L') Z1 ▸ hz) with h1 | h2
      · rcases List.mem_append.mp (SimpleGraph.Walk.support_append Z0 L' ▸ h1) with h11 | h12
        · refine ⟨(hZ0_sup z h11).1, (hZ0_sup z h11).2.1, fun h => hvxs ((hZ0_sup z h11).2.2 (h ▸ hvBs) ▸ h.symm)⟩
        · have hl := hL'_sup z (List.mem_of_mem_tail h12)
          exact ⟨hBsC hl.1, Finset.disjoint_right.mp hBs_disj_K1 hl.1, hl.2⟩
      · have hz1 := List.mem_of_mem_tail h2
        refine ⟨(hZ1_sup z hz1).1, (hZ1_sup z hz1).2.1, fun h => hvys ((hZ1_sup z hz1).2.2.1 (h ▸ hvBs) ▸ h.symm)⟩
    refine concat_consecutive k (k - 1) 2 (ℓ1 + Tail.length) 2
      (by omega) (by omega) (by omega) (by omega) ?_
    intro i hi
    obtain ⟨Ni, hNip, hNil, hNis⟩ := hN i hi
    have hdisj_NT : ∀ z ∈ Ni.support, z ∈ Tail.support → z = b1 := by
      intro z hz1 hz2; rcases hNis z hz1 with rfl | rfl | hzK1
      · exact (Finset.disjoint_left.mp hC_disj2 haQ2 (hTail_sup z hz2).1).elim
      · rfl
      · exact ((hTail_sup z hz2).2.1 hzK1).elim
    refine ⟨a, Ni.append Tail, append_isPath_of_disj Ni Tail hNip hTail_p hdisj_NT,
      by simp [SimpleGraph.Walk.length_append, hNil]; omega, fun j hj => ?_⟩
    have hu1x : u1 ≠ x := fun h => Finset.disjoint_left.mp hdisjQ hu1Q1 (h ▸ hxQ2)
    have hu1a : u1 ≠ a := fun h => Finset.disjoint_left.mp hdisjQ hu1Q1 (h ▸ haQ2)
    have hu2x : u2 ≠ x := fun h => Finset.disjoint_left.mp hdisjQ hu2Q1 (h ▸ hxQ2)
    have hu2a : u2 ≠ a := fun h => Finset.disjoint_left.mp hdisjQ hu2Q1 (h ▸ haQ2)
    have hvx : v ≠ x := fun h => Finset.disjoint_left.mp hC_disj2 hxQ2 (h ▸ hvC)
    have hva : v ≠ a := fun h => Finset.disjoint_left.mp hC_disj2 haQ2 (h ▸ hvC)
    have hvu1_ne : v ≠ u1 := fun h => Finset.disjoint_left.mp hC_disj1 hu1Q1 (h ▸ hvC)
    have hvu2_ne : v ≠ u2 := fun h => Finset.disjoint_left.mp hC_disj1 hu2Q1 (h ▸ hvC)
    have hnot_in_NT : ∀ z, (z = x ∨ z = u1 ∨ z = u2 ∨ z = v) → z ∉ (Ni.append Tail).support := by
      intro z hz hm
      rcases List.mem_append.mp (SimpleGraph.Walk.support_append Ni Tail ▸ hm) with h1 | h2
      · rcases hNis z h1 with hza | hzb | hzK1
        · rcases hz with h | h | h | h
          · exact hxa (h.symm.trans hza)
          · exact hu1a (h.symm.trans hza)
          · exact hu2a (h.symm.trans hza)
          · exact hva (h.symm.trans hza)
        · rcases hz with h | h | h | h
          · exact Finset.disjoint_left.mp hC_disj2 hxQ2 ((h.symm.trans hzb) ▸ hb1C)
          · exact Finset.disjoint_left.mp hC_disj1 hu1Q1 ((h.symm.trans hzb) ▸ hb1C)
          · exact Finset.disjoint_left.mp hC_disj1 hu2Q1 ((h.symm.trans hzb) ▸ hb1C)
          · exact (hTail_sup b1 (SimpleGraph.Walk.start_mem_support Tail)).2.2 (hzb.symm.trans h)
        · rcases hz with h | h | h | h
          · exact Finset.disjoint_left.mp hC_disj2 hxQ2 (h ▸ hK1C hzK1)
          · exact Finset.disjoint_left.mp hC_disj1 hu1Q1 (h ▸ hK1C hzK1)
          · exact Finset.disjoint_left.mp hC_disj1 hu2Q1 (h ▸ hK1C hzK1)
          · exact Finset.disjoint_left.mp hBs_disj_K1 hzK1 (h ▸ hvBs)
      · have hts := hTail_sup z (List.mem_of_mem_tail h2)
        rcases hz with h | h | h | h
        · exact Finset.disjoint_left.mp hC_disj2 hxQ2 (h ▸ hts.1)
        · exact Finset.disjoint_left.mp hC_disj1 hu1Q1 (h ▸ hts.1)
        · exact Finset.disjoint_left.mp hC_disj1 hu2Q1 (h ▸ hts.1)
        · exact hts.2.2 h
    by_cases hj0 : j = 0
    · subst hj0
      let L1 : G.Walk x a := SimpleGraph.Walk.cons (hQ_adj u1 hu1Q1 x hxQ2).symm
        (SimpleGraph.Walk.cons (hQ_adj u1 hu1Q1 a haQ2) SimpleGraph.Walk.nil)
      refine ⟨L1, ?_, rfl, fun z hzL hzNT => ?_⟩
      · rw [SimpleGraph.Walk.isPath_def]; simp [L1, hu1x.symm, hxa, hu1a]
      · simp only [L1, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hzL
        rcases hzL with hz | hz | hz
        · exact (hnot_in_NT x (Or.inl rfl) (hz ▸ hzNT)).elim
        · exact (hnot_in_NT u1 (Or.inr (Or.inl rfl)) (hz ▸ hzNT)).elim
        · exact hz
    · have hj1 : j = 1 := by omega
      subst hj1
      let L2 : G.Walk x a := SimpleGraph.Walk.cons (hQ_adj u1 hu1Q1 x hxQ2).symm
        (SimpleGraph.Walk.cons hvu1.symm
          (SimpleGraph.Walk.cons hvu2
            (SimpleGraph.Walk.cons (hQ_adj u2 hu2Q1 a haQ2) SimpleGraph.Walk.nil)))
      refine ⟨L2, ?_, rfl, fun z hzL hzNT => ?_⟩
      · rw [SimpleGraph.Walk.isPath_def]
        simp [L2, hu1x.symm, hvx.symm, hu2x.symm, hxa, hvu1_ne.symm, hu12, hu1a, hvu2_ne, hva, hu2a]
      · simp only [L2, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hzL
        rcases hzL with hz | hz | hz | hz | hz
        · exact (hnot_in_NT x (Or.inl rfl) (hz ▸ hzNT)).elim
        · exact (hnot_in_NT u1 (Or.inr (Or.inl rfl)) (hz ▸ hzNT)).elim
        · exact (hnot_in_NT v (Or.inr (Or.inr (Or.inr rfl))) (hz ▸ hzNT)).elim
        · exact (hnot_in_NT u2 (Or.inr (Or.inr (Or.inl rfl))) (hz ▸ hzNT)).elim
        · exact hz

/-- Helper: finish Branch 2a once we have two disjoint feasible end-blocks `(K1, b1)`, `(K2, b2)`
and disjoint paths `L1 : b1 → w`, `L2 : b2 → y` inside `C \ (K1 ∪ K2)`. -/
private lemma case2_two_endblocks_finish {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (hIH : BipGHLMFin (n + G.edgeFinset.card - 1))
    (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
    (x y a w c : Fin n) (k : ℕ) (hk3 : 3 ≤ k)
    (hdeg : ∀ v : Fin n, v ≠ x → v ≠ y →
      k + 1 ≤ (Finset.univ.filter fun u : Fin n => G.Adj v u).card)
    (Q1 Q2 : Finset (Fin n)) (hQ : IsMaxCore G col x y Q1 Q2) (hQ2_xa : Q2 = {x, a}) (hxa : x ≠ a)
    (C : Finset (Fin n)) (hC_disj1 : Disjoint Q1 C) (hC_disj2 : Disjoint Q2 C)
    (hCnbr : ∀ v ∈ C, ∀ u : Fin n, G.Adj v u → u ∈ C ∨ u ∈ Q1 ∨ u ∈ Q2)
    (hcQ1 : c ∈ Q1) (hwc : G.Adj w c)
    (K1 K2 : Finset (Fin n)) (b1 b2 : Fin n)
    (hK1C : K1 ⊆ C) (hb1C : b1 ∈ C) (hb1K1 : b1 ∉ K1) (hK1ne : K1.Nonempty) (hyK1 : y ∉ K1)
    (hK1sep : ∀ u ∈ K1, ∀ v ∈ C, G.Adj u v → v ∈ K1 ∨ v = b1)
    (hK1_2c : (G.induce ((insert b1 K1 : Finset (Fin n)) : Set (Fin n))).Connected ∧
      ∀ z : {v : Fin n // v ∈ insert b1 K1},
        ((G.induce ((insert b1 K1 : Finset (Fin n)) : Set (Fin n))).induce {u | u ≠ z}).Connected)
    (hK1_noQ1 : ∀ u ∈ K1, ∀ q ∈ Q1, ¬ G.Adj u q) (hK1_x : ∃ u ∈ K1, G.Adj x u)
    (hK2C : K2 ⊆ C) (hb2C : b2 ∈ C) (hb2K2 : b2 ∉ K2) (hK2ne : K2.Nonempty) (hyK2 : y ∉ K2)
    (hK2sep : ∀ u ∈ K2, ∀ v ∈ C, G.Adj u v → v ∈ K2 ∨ v = b2)
    (hK2_2c : (G.induce ((insert b2 K2 : Finset (Fin n)) : Set (Fin n))).Connected ∧
      ∀ z : {v : Fin n // v ∈ insert b2 K2},
        ((G.induce ((insert b2 K2 : Finset (Fin n)) : Set (Fin n))).induce {u | u ≠ z}).Connected)
    (hK2_noQ1 : ∀ u ∈ K2, ∀ q ∈ Q1, ¬ G.Adj u q) (hK2_a : ∃ u ∈ K2, G.Adj a u)
    (hK12_disj : Disjoint K1 K2)
    (L1 : G.Walk b1 w) (hL1p : L1.IsPath) (hL1_sup : ∀ z ∈ L1.support, z ∈ C ∧ z ∉ K1 ∧ z ∉ K2)
    (L2 : G.Walk b2 y) (hL2p : L2.IsPath) (hL2_sup : ∀ z ∈ L2.support, z ∈ C ∧ z ∉ K1 ∧ z ∉ K2 ∧ z ∉ L1.support) :
    ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k →
      ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j := by
  have ⟨hxQ2, _, _, hdisjQ, _, _, _, _, hQ_adj, _⟩ := hQ
  have haQ2 : a ∈ Q2 := hQ2_xa ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨ℓ1, hℓ1, hP1⟩ := feasible_k_minus_1_paths G col hIH hcol x y a k hk3 hdeg Q1 Q2 hQ hQ2_xa
    C hC_disj1 hC_disj2 hCnbr K1 b1 x hK1C hb1C hb1K1 hK1ne hyK1 hK1sep hK1_2c hK1_noQ1 hxQ2 hK1_x
  obtain ⟨ℓ2, hℓ2, hP2⟩ := feasible_k_minus_1_paths G col hIH hcol x y a k hk3 hdeg Q1 Q2 hQ hQ2_xa
    C hC_disj1 hC_disj2 hCnbr K2 b2 a hK2C hb2C hb2K2 hK2ne hyK2 hK2sep hK2_2c hK2_noQ1 haQ2 hK2_a
  have hca : G.Adj c a := hQ_adj c hcQ1 a haQ2
  have hc_notC : c ∉ C := Finset.disjoint_left.mp hC_disj1 hcQ1
  have ha_notC : a ∉ C := Finset.disjoint_left.mp hC_disj2 haQ2
  have hx_notC : x ∉ C := Finset.disjoint_left.mp hC_disj2 hxQ2
  have hca_ne : c ≠ a := fun h => Finset.disjoint_left.mp hdisjQ hcQ1 (h ▸ haQ2)
  have hcx_ne : c ≠ x := fun h => Finset.disjoint_left.mp hdisjQ hcQ1 (h ▸ hxQ2)
  let Bridge : G.Walk w a := SimpleGraph.Walk.cons hwc (SimpleGraph.Walk.cons hca SimpleGraph.Walk.nil)
  have hBridge_p : Bridge.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    have hwC : w ∈ C := (hL1_sup w (SimpleGraph.Walk.end_mem_support L1)).1
    have hwc_ne : w ≠ c := fun h => hc_notC (h ▸ hwC)
    have hwa_ne : w ≠ a := fun h => ha_notC (h ▸ hwC)
    simp [Bridge, hwc_ne, hwa_ne, hca_ne]
  have hdisj_L1B : ∀ z ∈ L1.support, z ∈ Bridge.support → z = w := by
    intro z hz1 hz2
    simp only [Bridge, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hz2
    rcases hz2 with hz | hz | hz
    · exact hz
    · exact (hc_notC (hL1_sup c (hz ▸ hz1)).1).elim
    · exact (ha_notC (hL1_sup a (hz ▸ hz1)).1).elim
  let Mid : G.Walk b1 a := L1.append Bridge
  have hMid_p : Mid.IsPath := append_isPath_of_disj L1 Bridge hL1p hBridge_p hdisj_L1B
  refine concat_consecutive k (k - 1) (k - 1) (ℓ2 + L2.length) (ℓ1 + Mid.length)
    (by omega) (by omega) (by omega) (by omega) ?_
  intro i hi
  obtain ⟨Ri, hRip, hRil, hRis⟩ := hP2 i hi
  have hdisj_RL2 : ∀ z ∈ Ri.support, z ∈ L2.support → z = b2 := by
    intro z hz1 hz2; rcases hRis z hz1 with hz | hz | hzK2
    · exact (ha_notC (hL2_sup a (hz ▸ hz2)).1).elim
    · exact hz
    · exact ((hL2_sup z hz2).2.2.1 hzK2).elim
  refine ⟨a, Ri.append L2, append_isPath_of_disj Ri L2 hRip hL2p hdisj_RL2,
    by simp [SimpleGraph.Walk.length_append, hRil]; omega, fun j hj => ?_⟩
  obtain ⟨Pj, hPjp, hPjl, hPjs⟩ := hP1 j hj
  have hdisj_PM : ∀ z ∈ Pj.support, z ∈ Mid.support → z = b1 := by
    intro z hz1 hz2
    rcases List.mem_append.mp (SimpleGraph.Walk.support_append L1 Bridge ▸ hz2) with hL | hB
    · rcases hPjs z hz1 with hz | hz | hzK1
      · exact (hx_notC (hL1_sup x (hz ▸ hL)).1).elim
      · exact hz
      · exact ((hL1_sup z hL).2.1 hzK1).elim
    · have hzB : z ∈ Bridge.support.tail := hB
      simp only [Bridge, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hzB
      rcases hzB with hz | hz
      · rcases hPjs c (hz ▸ hz1) with h1 | h2 | h3
        · exact (hcx_ne h1).elim
        · exact (hc_notC (h2 ▸ hb1C)).elim
        · exact (hc_notC (hK1C h3)).elim
      · rcases hPjs a (hz ▸ hz1) with h1 | h2 | h3
        · exact (hxa h1.symm).elim
        · exact (ha_notC (h2 ▸ hb1C)).elim
        · exact (ha_notC (hK1C h3)).elim
  refine ⟨Pj.append Mid, append_isPath_of_disj Pj Mid hPjp hMid_p hdisj_PM,
    by simp [SimpleGraph.Walk.length_append, hPjl]; omega, fun z hzL hzR => ?_⟩
  have hnotR_K1 : ∀ u ∈ K1, u ∉ (Ri.append L2).support := by
    intro u huK1 hm
    rcases List.mem_append.mp (SimpleGraph.Walk.support_append Ri L2 ▸ hm) with h1 | h2
    · rcases hRis u h1 with hu | hu | huK2
      · exact ha_notC (hu ▸ hK1C huK1)
      · exact (hL2_sup b2 (SimpleGraph.Walk.start_mem_support L2)).2.1 (hu ▸ huK1)
      · exact Finset.disjoint_left.mp hK12_disj huK1 huK2
    · exact (hL2_sup u (List.mem_of_mem_tail h2)).2.1 huK1
  have hnotR_L1 : ∀ u ∈ L1.support, u ∉ (Ri.append L2).support := by
    intro u huL1 hm
    rcases List.mem_append.mp (SimpleGraph.Walk.support_append Ri L2 ▸ hm) with h1 | h2
    · rcases hRis u h1 with hu | hu | huK2
      · exact ha_notC (hL1_sup a (hu ▸ huL1)).1
      · exact (hL2_sup b2 (SimpleGraph.Walk.start_mem_support L2)).2.2.2 (hu ▸ huL1)
      · exact (hL1_sup u huL1).2.2 huK2
    · exact (hL2_sup u (List.mem_of_mem_tail h2)).2.2.2 huL1
  rcases List.mem_append.mp (SimpleGraph.Walk.support_append Pj Mid ▸ hzL) with hL1 | hL2
  · rcases hPjs z hL1 with hz | hz | hzK1
    · exfalso; rcases List.mem_append.mp (SimpleGraph.Walk.support_append Ri L2 ▸ hzR) with h1 | h2
      · rcases hRis x (hz ▸ h1) with h | h | h
        · exact hxa h
        · exact hx_notC (h ▸ hb2C)
        · exact hx_notC (hK2C h)
      · exact hx_notC (hL2_sup x (hz ▸ List.mem_of_mem_tail h2)).1
    · exact (hnotR_L1 b1 (SimpleGraph.Walk.start_mem_support L1) (hz ▸ hzR)).elim
    · exact (hnotR_K1 z hzK1 hzR).elim
  · have hzM := List.mem_of_mem_tail hL2
    rcases List.mem_append.mp (SimpleGraph.Walk.support_append L1 Bridge ▸ hzM) with h1 | h2
    · exact (hnotR_L1 z h1 hzR).elim
    · simp only [Bridge, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with hz | hz
      · exfalso; rcases List.mem_append.mp (SimpleGraph.Walk.support_append Ri L2 ▸ hzR) with h1 | h2'
        · rcases hRis c (hz ▸ h1) with h | h | h
          · exact hca_ne h
          · exact hc_notC (h ▸ hb2C)
          · exact hc_notC (hK2C h)
        · exact hc_notC (hL2_sup c (hz ▸ List.mem_of_mem_tail h2')).1
      · exact hz

private lemma case2_branch2a {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (hIH : BipGHLMFin (n + G.edgeFinset.card - 1))
    (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
    (x y a w c : Fin n) (hG2c : G.Connected ∧ ∀ v : Fin n, (G.induce {u | u ≠ v}).Connected)
    (k : ℕ) (hk3 : 3 ≤ k)
    (hdeg : ∀ v : Fin n, v ≠ x → v ≠ y →
      k + 1 ≤ (Finset.univ.filter fun u : Fin n => G.Adj v u).card)
    (Q1 Q2 : Finset (Fin n)) (hQ : IsMaxCore G col x y Q1 Q2) (hQ2_xa : Q2 = {x, a}) (hxa : x ≠ a)
    (C : Finset (Fin n)) (hyC : y ∈ C) (hwC : w ∈ C) (hwy : w ≠ y)
    (hC_disj1 : Disjoint Q1 C) (hC_disj2 : Disjoint Q2 C)
    (hCconn : (G.induce (C : Set (Fin n))).Connected)
    (hC_not2c : ∃ z : {v : Fin n // v ∈ C}, ¬ ((G.induce (C : Set (Fin n))).induce {u | u ≠ z}).Connected)
    (hCnbr : ∀ v ∈ C, ∀ u : Fin n, G.Adj v u → u ∈ C ∨ u ∈ Q1 ∨ u ∈ Q2)
    (hC_deg2 : ∀ v ∈ C, v ≠ y → 2 ≤ (C.filter fun u => G.Adj v u).card)
    (hcQ1 : c ∈ Q1) (hwc : G.Adj w c)
    (hy_not_eb : ∀ K b, IsEndBlock G C K b → y ∉ K) :
    ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k →
      ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j := by
  have haQ2 : a ∈ Q2 := hQ2_xa ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  -- Helper: any end-block `(K, b)` of `C` is 2-connected and feasible (`K.card >= 2`, `y ∉ K`),
  -- hence either ALREADY finishes `k` paths or satisfies `noQ1`, `adj_x`, `adj_a`!
  have heb_props : ∀ K b, IsEndBlock G C K b →
      ((G.induce ((insert b K : Finset (Fin n)) : Set (Fin n))).Connected ∧
        ∀ z : {v : Fin n // v ∈ insert b K},
          ((G.induce ((insert b K : Finset (Fin n)) : Set (Fin n))).induce {u | u ≠ z}).Connected) ∧
      ((∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k → ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j) ∨
        ((∀ u ∈ K, ∀ q ∈ Q1, ¬ G.Adj u q) ∧ (∃ u ∈ K, G.Adj x u) ∧ (∃ u ∈ K, G.Adj a u))) := by
    intro K b heb
    have hyK : y ∉ K := hy_not_eb K b heb
    have hK2c : (G.induce ((insert b K : Finset (Fin n)) : Set (Fin n))).Connected ∧
        ∀ z : {v : Fin n // v ∈ insert b K},
          ((G.induce ((insert b K : Finset (Fin n)) : Set (Fin n))).induce {u | u ≠ z}).Connected := by
      rcases endblock_two_conn_or_singleton hCconn heb with h1 | h2
      · exfalso; obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
        have hvK : v ∈ K := hv ▸ Finset.mem_singleton_self _
        have hvy : v ≠ y := fun h => hyK (h ▸ hvK)
        have hsub : (C.filter fun u => G.Adj v u) ⊆ {b} := by
          intro u hu; obtain ⟨huC, hvu⟩ := Finset.mem_filter.mp hu
          rcases heb.1.2.2.2.2.2.2 v hvK u huC hvu with huK | rfl
          · exact (hvu.ne (Finset.mem_singleton.mp (hv ▸ huK)).symm).elim
          · exact Finset.mem_singleton_self _
        have hle := Finset.card_le_card hsub; rw [Finset.card_singleton] at hle
        have := hC_deg2 v (heb.1.1 hvK) hvy; omega
      · exact h2
    refine ⟨hK2c, ?_⟩
    obtain ⟨W⟩ := hCconn.preconnected ⟨b, heb.1.2.1⟩ ⟨y, hyC⟩
    let homC : G.induce (C : Set (Fin n)) →g G := ⟨Subtype.val, fun h => h⟩
    let R : G.Walk b y := W.toPath.1.map homC
    have hRp : R.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact W.toPath.2.support_nodup.map Subtype.val_injective
    have hR_sup : ∀ z ∈ R.support, z ∈ C ∧ z ∉ K := by
      intro z hz; rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
      obtain ⟨v, hv, rfl⟩ := hz
      exact ⟨v.2, simple_path_avoids_cutpair heb.1 W.toPath.1 W.toPath.2 heb.1.2.2.1 hyK v hv⟩
    rcases step2_feasible_block G col hIH hcol x y hG2c k (by omega) hdeg Q1 Q2 hQ C hC_disj1 hC_disj2
        hCnbr K b heb.1.1 heb.1.2.1 heb.1.2.2.1 heb.1.2.2.2.1 hyK heb.1.2.2.2.2.2.2 hK2c R hRp hR_sup with
      hdone | ⟨_, hnoQ1, ⟨ux, huxK, huxx⟩, hQ2e⟩
    · exact Or.inl hdone
    · obtain ⟨ua, huaK, huaa⟩ := hQ2e a (Finset.mem_erase.mpr ⟨hxa.symm, haQ2⟩)
      exact Or.inr ⟨hnoQ1, ⟨ux, huxK, huxx.symm⟩, ⟨ua, huaK, huaa.symm⟩⟩
  -- Check whether ALL end-blocks satisfy the noQ1/adj_x/adj_a property (else one ALREADY finishes!).
  by_cases hall_eb : ∀ K b, IsEndBlock G C K b →
      (∀ u ∈ K, ∀ q ∈ Q1, ¬ G.Adj u q) ∧ (∃ u ∈ K, G.Adj x u) ∧ (∃ u ∈ K, G.Adj a u)
  · -- Now `w ∉ K` for every end-block `(K, b)`!
    have hw_not_eb : ∀ K b, IsEndBlock G C K b → w ∉ K := fun K b heb hwK =>
      (hall_eb K b heb).1 w hwK c hcQ1 hwc
    -- Helper: given a cut-pair `(M, z)` containing neither `w` nor `y`, extract an end-block `(K, b)` inside `M`
    -- and a simple path `P : b → z` in `insert z M` avoiding `K`.
    have hpath_in_cp : ∀ (M : Finset (Fin n)) (z : Fin n), IsCutPair G C M z →
        ∃ K b, IsEndBlock G C K b ∧ K ⊆ M ∧ (b ∈ M ∨ b = z) ∧
          ∃ P : G.Walk b z, P.IsPath ∧ ∀ u ∈ P.support, (u ∈ M ∨ u = z) ∧ u ∉ K := by
      intro M z hMcp
      obtain ⟨K, b, heb, hKM, hbloc⟩ := endblock_exists_in_cutpair hCconn hMcp
      have hbC : b ∈ C := heb.1.2.1
      have hzC : z ∈ C := hMcp.2.1
      have hzK : z ∉ K := fun h => hMcp.2.2.1 (hKM h)
      obtain ⟨W⟩ := hCconn.preconnected ⟨b, hbC⟩ ⟨z, hzC⟩
      let homC : G.induce (C : Set (Fin n)) →g G := ⟨Subtype.val, fun h => h⟩
      let P : G.Walk b z := W.toPath.1.map homC
      have hPp : P.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact W.toPath.2.support_nodup.map Subtype.val_injective
      have hP_sup : ∀ u ∈ P.support, (u ∈ M ∨ u = z) ∧ u ∉ K := by
        intro u hu; rw [SimpleGraph.Walk.support_map, List.mem_map] at hu
        obtain ⟨v, hv, rfl⟩ := hu
        refine ⟨?_, simple_path_avoids_cutpair heb.1 W.toPath.1 W.toPath.2 heb.1.2.2.1 hzK v hv⟩
        -- Since `b ∈ insert z M` and `z ∈ insert z M`, any simple path in `C` from `b` to `z` stays in `insert z M`!
        by_contra hnot; push_neg at hnot
        rcases hbloc with hbM | rfl
        · -- `b ∈ M`, `v ∉ M`, `v ≠ z`: before reaching `v`, path must exit `M` at `z`, contradiction since `z` is the endpoint!
          have hnd := W.toPath.2.support_nodup
          have hfirst : ∀ {p q : {a : Fin n // a ∈ C}} (Q : (G.induce (C : Set (Fin n))).Walk p q),
              Q.IsPath → p.1 ∈ M → q.1 = z → ∀ s ∈ Q.support, s.1 ∈ M ∨ s.1 = z := by
            intro p q Q
            induction Q with
            | @nil t => intro _ ht _ s hs; simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hs; exact Or.inl (hs ▸ ht)
            | @cons p1 p2 p3 h12 rest ih =>
              intro hQp hp1 hq3 s hs
              rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hs
              rcases hs with rfl | hsr
              · exact Or.inl hp1
              · rcases hMcp.2.2.2.2.2.2 p1.1 hp1 p2.1 p2.2 h12 with hp2M | hp2z
                · have hrest_p : rest.IsPath := by
                    rw [SimpleGraph.Walk.isPath_def]; exact (List.nodup_cons.mp (SimpleGraph.Walk.support_cons _ _ ▸ hQp.support_nodup)).2
                  exact ih hrest_p hp2M hq3 s hsr
                · -- `p2 = q` (both equal `z`), so `rest` must be `nil`!
                  have hp2q : p2 = p3 := Subtype.ext (hp2z.trans hq3.symm)
                  cases rest with
                  | nil => simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hsr; exact Or.inr (hsr ▸ hp2z)
                  | @cons _ p4 _ _ rest2 =>
                    exfalso
                    have hnd2 := (List.nodup_cons.mp (SimpleGraph.Walk.support_cons _ _ ▸ hQp.support_nodup)).2
                    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd2
                    exact hnd2.1 (hp2q ▸ SimpleGraph.Walk.end_mem_support rest2)
          rcases hfirst W.toPath.1 W.toPath.2 hbM rfl v hv with h1 | h2
          · exact hnot.1 h1
          · exact hnot.2 h2
        · -- `b = z`: `W.toPath.1` is `nil`!
          have : W.toPath.1 = SimpleGraph.Walk.nil := by
            cases hp : W.toPath.1 with
            | nil => rfl
            | @cons _ _ _ _ rest =>
              exfalso; have hnd := W.toPath.2.support_nodup; rw [hp, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.1 (SimpleGraph.Walk.end_mem_support rest)
          simp only [this, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
          exact hnot.2 (congrArg Subtype.val hv)
      exact ⟨K, b, heb, hKM, hbloc, P, hPp, hP_sup⟩
    -- Now split into Subcase (i) (a cut-vertex separates `w` and `y`) vs Subcase (ii) (2-connected core `B0` + Menger).
    by_cases hsep_wy : ∃ (z : Fin n) (hzC : z ∈ C) (hzw : z ≠ w) (hzy : z ≠ y),
        ¬ ((G.induce (C : Set (Fin n))).induce {v : {s : Fin n // s ∈ C} | v ≠ ⟨z, hzC⟩}).Reachable
          ⟨⟨w, hwC⟩, fun h => hzw (congrArg Subtype.val h).symm⟩
          ⟨⟨y, hyC⟩, fun h => hzy (congrArg Subtype.val h).symm⟩
    · -- Subcase (i): `z ∈ C` separates `w` from `y` into disjoint cut-pairs `Cw` and `Cy`!
      obtain ⟨z, hzC, hzw, hzy, hnot_reach⟩ := hsep_wy
      let GCz := (G.induce (C : Set (Fin n))).induce {v | v ≠ ⟨z, hzC⟩}
      have hwz' : (⟨w, hwC⟩ : {v : Fin n // v ∈ C}) ≠ ⟨z, hzC⟩ := fun h => hzw (congrArg Subtype.val h).symm
      have hyz' : (⟨y, hyC⟩ : {v : Fin n // v ∈ C}) ≠ ⟨z, hzC⟩ := fun h => hzy (congrArg Subtype.val h).symm
      let compOf : ∀ (u : Fin n) (huC : u ∈ C) (huz : (⟨u, huC⟩ : {v : Fin n // v ∈ C}) ≠ ⟨z, hzC⟩), Finset (Fin n) :=
        fun u huC huz => C.filter fun v => ∃ hvC : v ∈ C, ∃ hvz : (⟨v, hvC⟩ : {a : Fin n // a ∈ C}) ≠ ⟨z, hzC⟩,
          GCz.Reachable ⟨⟨u, huC⟩, huz⟩ ⟨⟨v, hvC⟩, hvz⟩
      have hcomp_cp : ∀ (u t : Fin n) (huC : u ∈ C) (htC : t ∈ C)
          (huz : (⟨u, huC⟩ : {v : Fin n // v ∈ C}) ≠ ⟨z, hzC⟩)
          (htz : (⟨t, htC⟩ : {v : Fin n // v ∈ C}) ≠ ⟨z, hzC⟩),
          ¬ GCz.Reachable ⟨⟨u, huC⟩, huz⟩ ⟨⟨t, htC⟩, htz⟩ →
          IsCutPair G C (compOf u huC huz) z := by
        intro u t huC htC huz htz hnr
        let M := compOf u huC huz
        have huM : u ∈ M := Finset.mem_filter.mpr ⟨huC, huC, huz, SimpleGraph.Reachable.refl _⟩
        have htM : t ∉ M := fun h => by obtain ⟨_, _, _, hr⟩ := Finset.mem_filter.mp h; exact hnr hr
        have hzM : z ∉ M := fun h => by obtain ⟨_, _, hvz, _⟩ := Finset.mem_filter.mp h; exact hvz rfl
        have hMconn : (G.induce (M : Set (Fin n))).Connected := by
          haveI : Nonempty {v : Fin n // v ∈ M} := ⟨⟨u, huM⟩⟩
          have hto : ∀ p : {v : Fin n // v ∈ M}, (G.induce (M : Set (Fin n))).Reachable ⟨u, huM⟩ p := by
            intro p; obtain ⟨_, hpC, hpz, ⟨W⟩⟩ := Finset.mem_filter.mp p.2
            have hlift : ∀ {a1 a2 : {v : {s : Fin n // s ∈ C} // v ≠ ⟨z, hzC⟩}} (P : GCz.Walk a1 a2),
                GCz.Reachable ⟨⟨u, huC⟩, huz⟩ a1 →
                ∃ h1 : a1.1.1 ∈ M, ∃ h2 : a2.1.1 ∈ M, (G.induce (M : Set (Fin n))).Reachable ⟨a1.1.1, h1⟩ ⟨a2.1.1, h2⟩ := by
              intro a1 a2 P
              induction P with
              | @nil q => intro hq; exact ⟨Finset.mem_filter.mpr ⟨q.1.2, q.1.2, q.2, hq⟩, Finset.mem_filter.mpr ⟨q.1.2, q.1.2, q.2, hq⟩, SimpleGraph.Reachable.refl _⟩
              | @cons q1 q2 _ h12 _ ih =>
                intro hq1; obtain ⟨h2, h3, hr⟩ := ih (hq1.trans (SimpleGraph.Adj.reachable h12))
                have h1 : q1.1.1 ∈ M := Finset.mem_filter.mpr ⟨q1.1.2, q1.1.2, q1.2, hq1⟩
                exact ⟨h1, h3, (SimpleGraph.Adj.reachable (show (G.induce (M : Set (Fin n))).Adj ⟨q1.1.1, h1⟩ ⟨q2.1.1, h2⟩ from h12)).trans hr⟩
            obtain ⟨_, _, hr⟩ := hlift W (SimpleGraph.Reachable.refl _); exact hr
          exact SimpleGraph.Connected.mk fun p q => (hto p).symm.trans (hto q)
        refine ⟨Finset.filter_subset _ _, hzC, hzM, ⟨u, huM⟩, ⟨t, htC, htM, fun h => htz (Subtype.ext h)⟩, hMconn, ?_⟩
        intro v hvM s hsC hvs
        by_cases hsz : s = z
        · exact Or.inr hsz
        · left; obtain ⟨_, hvC, hvz, hrv⟩ := Finset.mem_filter.mp hvM
          have hsz' : (⟨s, hsC⟩ : {a : Fin n // a ∈ C}) ≠ ⟨z, hzC⟩ := fun h => hsz (congrArg Subtype.val h)
          exact Finset.mem_filter.mpr ⟨hsC, hsC, hsz', hrv.trans (SimpleGraph.Adj.reachable (show GCz.Adj ⟨⟨v, hvC⟩, hvz⟩ ⟨⟨s, hsC⟩, hsz'⟩ from hvs))⟩
      let Cw := compOf w hwC hwz'
      let Cy := compOf y hyC hyz'
      have hCw_cp : IsCutPair G C Cw z := hcomp_cp w y hwC hyC hwz' hyz' hnot_reach
      have hCy_cp : IsCutPair G C Cy z := hcomp_cp y w hyC hwC hyz' hwz' (fun h => hnot_reach h.symm)
      have hCw_Cy_disj : Disjoint Cw Cy := by
        rw [Finset.disjoint_left]; intro v hvw hvy
        obtain ⟨_, hvC, hvz, hr1⟩ := Finset.mem_filter.mp hvw
        obtain ⟨_, _, _, hr2⟩ := Finset.mem_filter.mp hvy
        exact hnot_reach (hr1.trans hr2.symm)
      obtain ⟨K1, b1, heb1, hK1w, hb1_loc⟩ := endblock_exists_in_cutpair hCconn hCw_cp
      obtain ⟨K2, b2, heb2, hK2y, hb2_loc⟩ := endblock_exists_in_cutpair hCconn hCy_cp
      have hwCw : w ∈ Cw := Finset.mem_filter.mpr ⟨hwC, hwC, hwz', SimpleGraph.Reachable.refl _⟩
      have hyCy : y ∈ Cy := Finset.mem_filter.mpr ⟨hyC, hyC, hyz', SimpleGraph.Reachable.refl _⟩
      have hb1w : b1 ∈ Cw := hb1_loc.resolve_right fun hbz => by
        -- If `b1 = z`, `K1` is a component of `C - z` meeting `Cw`, so `K1 = Cw`, contradicting `w ∉ K1`!
        obtain ⟨u0, hu0K1⟩ := heb1.1.2.2.2.1
        obtain ⟨W⟩ := hCw_cp.2.2.2.2.2.1.preconnected ⟨u0, hK1w hu0K1⟩ ⟨w, hwCw⟩
        have hwalk : ∀ {p q : {v : Fin n // v ∈ Cw}} (P : (G.induce (Cw : Set (Fin n))).Walk p q), p.1 ∈ K1 → q.1 ∈ K1 := by
          intro p q P; induction P with
          | nil => exact id
          | @cons p1 p2 _ h12 _ ih =>
            intro hp1; apply ih
            exact (heb1.1.2.2.2.2.2.2 p1.1 hp1 p2.1 (hCw_cp.1 p2.2) h12).resolve_right (fun h => hCw_cp.2.2.1 (hbz ▸ h ▸ p2.2))
        exact hw_not_eb K1 b1 heb1 (hwalk W hu0K1)
      have hb2y : b2 ∈ Cy := hb2_loc.resolve_right fun hbz => by
        obtain ⟨u0, hu0K2⟩ := heb2.1.2.2.2.1
        obtain ⟨W⟩ := hCy_cp.2.2.2.2.2.1.preconnected ⟨u0, hK2y hu0K2⟩ ⟨y, hyCy⟩
        have hwalk : ∀ {p q : {v : Fin n // v ∈ Cy}} (P : (G.induce (Cy : Set (Fin n))).Walk p q), p.1 ∈ K2 → q.1 ∈ K2 := by
          intro p q P; induction P with
          | nil => exact id
          | @cons p1 p2 _ h12 _ ih =>
            intro hp1; apply ih
            exact (heb2.1.2.2.2.2.2.2 p1.1 hp1 p2.1 (hCy_cp.1 p2.2) h12).resolve_right (fun h => hCy_cp.2.2.1 (hbz ▸ h ▸ p2.2))
        exact hy_not_eb K2 b2 heb2 (hwalk W hu0K2)
      -- Simple path `L1 : b1 → w` in `Cw` (avoids `K1` and lies in `Cw`), and `L2 : b2 → y` in `Cy`!
      obtain ⟨W1⟩ := hCw_cp.2.2.2.2.2.1.preconnected ⟨b1, hb1w⟩ ⟨w, hwCw⟩
      let homCw : G.induce (Cw : Set (Fin n)) →g G := ⟨Subtype.val, fun h => h⟩
      let homCwC : G.induce (Cw : Set (Fin n)) →g G.induce (C : Set (Fin n)) := ⟨fun v => ⟨v.1, hCw_cp.1 v.2⟩, fun h => h⟩
      let L1 : G.Walk b1 w := W1.toPath.1.map homCw
      have hL1p : L1.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact W1.toPath.2.support_nodup.map Subtype.val_injective
      have hL1_in_Cw : ∀ u ∈ L1.support, u ∈ Cw := by
        intro u hu; rw [SimpleGraph.Walk.support_map, List.mem_map] at hu; obtain ⟨v, _, rfl⟩ := hu; exact v.2
      have hL1_notK1 : ∀ u ∈ L1.support, u ∉ K1 := by
        intro u hu; rw [SimpleGraph.Walk.support_map, List.mem_map] at hu; obtain ⟨v, hv, rfl⟩ := hu
        let Q1c := W1.toPath.1.map homCwC
        have hQ1cp : Q1c.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact W1.toPath.2.support_nodup.map (fun a b h => Subtype.ext (congrArg (fun x : {s : Fin n // s ∈ C} => x.1) h))
        exact simple_path_avoids_cutpair heb1.1 Q1c hQ1cp heb1.1.2.2.1 (hw_not_eb K1 b1 heb1) (homCwC v) (SimpleGraph.Walk.support_map homCwC W1.toPath.1 ▸ List.mem_map_of_mem hv)
      obtain ⟨W2⟩ := hCy_cp.2.2.2.2.2.1.preconnected ⟨b2, hb2y⟩ ⟨y, hyCy⟩
      let homCy : G.induce (Cy : Set (Fin n)) →g G := ⟨Subtype.val, fun h => h⟩
      let homCyC : G.induce (Cy : Set (Fin n)) →g G.induce (C : Set (Fin n)) := ⟨fun v => ⟨v.1, hCy_cp.1 v.2⟩, fun h => h⟩
      let L2 : G.Walk b2 y := W2.toPath.1.map homCy
      have hL2p : L2.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact W2.toPath.2.support_nodup.map Subtype.val_injective
      have hL2_in_Cy : ∀ u ∈ L2.support, u ∈ Cy := by
        intro u hu; rw [SimpleGraph.Walk.support_map, List.mem_map] at hu; obtain ⟨v, _, rfl⟩ := hu; exact v.2
      have hL2_notK2 : ∀ u ∈ L2.support, u ∉ K2 := by
        intro u hu; rw [SimpleGraph.Walk.support_map, List.mem_map] at hu; obtain ⟨v, hv, rfl⟩ := hu
        let Q2c := W2.toPath.1.map homCyC
        have hQ2cp : Q2c.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact W2.toPath.2.support_nodup.map (fun a b h => Subtype.ext (congrArg (fun x : {s : Fin n // s ∈ C} => x.1) h))
        exact simple_path_avoids_cutpair heb2.1 Q2c hQ2cp heb2.1.2.2.1 (hy_not_eb K2 b2 heb2) (homCyC v) (SimpleGraph.Walk.support_map homCyC W2.toPath.1 ▸ List.mem_map_of_mem hv)
      exact case2_two_endblocks_finish G col hIH hcol x y a w c k hk3 hdeg Q1 Q2 hQ hQ2_xa hxa
        C hC_disj1 hC_disj2 hCnbr hcQ1 hwc K1 K2 b1 b2
        heb1.1.1 heb1.1.2.1 heb1.1.2.2.1 heb1.1.2.2.2.1 (hy_not_eb K1 b1 heb1) heb1.1.2.2.2.2.2.2
        (heb_props K1 b1 heb1).1 (hall_eb K1 b1 heb1).1 (hall_eb K1 b1 heb1).2.1
        heb2.1.1 heb2.1.2.1 heb2.1.2.2.1 heb2.1.2.2.2.1 (hy_not_eb K2 b2 heb2) heb2.1.2.2.2.2.2.2
        (heb_props K2 b2 heb2).1 (hall_eb K2 b2 heb2).1 (hall_eb K2 b2 heb2).2.2
        (Disjoint.mono hK1w hK2y hCw_Cy_disj)
        L1 hL1p (fun u hu => ⟨hCw_cp.1 (hL1_in_Cw u hu), hL1_notK1 u hu, fun h => Finset.disjoint_left.mp hCw_Cy_disj (hL1_in_Cw u hu) (hK2y h)⟩)
        L2 hL2p (fun u hu => ⟨hCy_cp.1 (hL2_in_Cy u hu), fun h => Finset.disjoint_left.mp hCw_Cy_disj (hK1w h) (hL2_in_Cy u hu),
          hL2_notK2 u hu, fun h => Finset.disjoint_left.mp hCw_Cy_disj (hL1_in_Cw u h) (hL2_in_Cy u hu)⟩)
    · -- Subcase (ii): NO vertex separates `w` from `y` in `C`! Build the 2-connected core `B0` and run `two_disj_paths_2conn`!
      push_neg at hsep_wy
      let B0 : Finset (Fin n) := C.filter fun v => ∀ K z, IsCutPair G C K z → w ∉ K → y ∉ K → v ∉ K
      have hB0C : B0 ⊆ C := Finset.filter_subset _ _
      have hwB0 : w ∈ B0 := Finset.mem_filter.mpr ⟨hwC, fun _ _ _ hwK _ => hwK⟩
      have hyB0 : y ∈ B0 := Finset.mem_filter.mpr ⟨hyC, fun _ _ _ _ hyK => hyK⟩
      -- Helper: any simple path in `C` between two vertices of `B0` lies entirely inside `B0`!
      have hpath_in_B0 : ∀ {u v : {s : Fin n // s ∈ C}} (P : (G.induce (C : Set (Fin n))).Walk u v),
          P.IsPath → u.1 ∈ B0 → v.1 ∈ B0 → ∀ s ∈ P.support, s.1 ∈ B0 := by
        intro u v P hPp huB hvB s hs
        refine Finset.mem_filter.mpr ⟨s.2, fun K z hcp hwK hyK => ?_⟩
        exact simple_path_avoids_cutpair hcp P hPp
          ((Finset.mem_filter.mp huB).2 K z hcp hwK hyK)
          ((Finset.mem_filter.mp hvB).2 K z hcp hwK hyK) s hs
      -- `B0` is 2-connected!
      have hB0_2c : (G.induce (B0 : Set (Fin n))).Connected ∧
          ∀ z : {v : Fin n // v ∈ B0}, ((G.induce (B0 : Set (Fin n))).induce {u | u ≠ z}).Connected := by
        have hB0_conn : (G.induce (B0 : Set (Fin n))).Connected := by
          haveI : Nonempty {v : Fin n // v ∈ B0} := ⟨⟨w, hwB0⟩⟩
          have hto : ∀ u : {v : Fin n // v ∈ B0}, (G.induce (B0 : Set (Fin n))).Reachable ⟨w, hwB0⟩ u := by
            intro u; obtain ⟨W⟩ := hCconn.preconnected ⟨w, hwC⟩ ⟨u.1, hB0C u.2⟩
            have hstay := hpath_in_B0 W.toPath.1 W.toPath.2 hwB0 u.2
            have hlift : ∀ {p q : {s : Fin n // s ∈ C}} (P : (G.induce (C : Set (Fin n))).Walk p q),
                (∀ s ∈ P.support, s.1 ∈ B0) →
                ∃ hp : p.1 ∈ B0, ∃ hq : q.1 ∈ B0, (G.induce (B0 : Set (Fin n))).Reachable ⟨p.1, hp⟩ ⟨q.1, hq⟩ := by
              intro p q P; induction P with
              | @nil t => intro ht; have h0 := ht t (SimpleGraph.Walk.start_mem_support _); exact ⟨h0, h0, SimpleGraph.Reachable.refl _⟩
              | @cons p1 p2 _ h12 _ ih =>
                intro hall
                obtain ⟨h2, h3, hr⟩ := ih (fun s hs => hall s (List.mem_cons_of_mem _ hs))
                have h1 := hall p1 (SimpleGraph.Walk.start_mem_support _)
                exact ⟨h1, h3, (SimpleGraph.Adj.reachable (show (G.induce (B0 : Set (Fin n))).Adj ⟨p1.1, h1⟩ ⟨p2.1, h2⟩ from h12)).trans hr⟩
            obtain ⟨_, _, hr⟩ := hlift W.toPath.1 hstay; exact hr
          exact SimpleGraph.Connected.mk fun u v => (hto u).symm.trans (hto v)
        refine ⟨hB0_conn, fun z => ?_⟩
        -- Pick target `t ∈ {w, y} \ {z}`.
        obtain ⟨t, htB0, htz, htwy⟩ : ∃ t : Fin n, t ∈ B0 ∧ t ≠ z.1 ∧ (t = w ∨ t = y) := by
          by_cases hzw : z.1 = w
          · exact ⟨y, hyB0, fun h => hwy (h.trans hzw).symm, Or.inr rfl⟩
          · exact ⟨w, hwB0, fun h => hzw h.symm, Or.inl rfl⟩
        let t' : {u : {v : Fin n // v ∈ B0} // u ≠ z} := ⟨⟨t, htB0⟩, fun h => htz (congrArg Subtype.val h)⟩
        haveI : Nonempty ↑({u : {v : Fin n // v ∈ B0} | u ≠ z}) := ⟨t'⟩
        have hto : ∀ u : {s : {v : Fin n // v ∈ B0} // s ≠ z}, ((G.induce (B0 : Set (Fin n))).induce {s | s ≠ z}).Reachable u t' := by
          intro u
          have huz : u.1.1 ≠ z.1 := fun h => u.2 (Subtype.ext h)
          let GCz := (G.induce (C : Set (Fin n))).induce {s : {v : Fin n // v ∈ C} | s ≠ ⟨z.1, hB0C z.2⟩}
          have hu_nezC : (⟨u.1.1, hB0C u.1.2⟩ : {v : Fin n // v ∈ C}) ≠ ⟨z.1, hB0C z.2⟩ :=
            fun h => huz (congrArg (fun x : {v : Fin n // v ∈ C} => x.1) h)
          have hu_reach_t : GCz.Reachable ⟨⟨u.1.1, hB0C u.1.2⟩, hu_nezC⟩
              ⟨⟨t, hB0C htB0⟩, fun h => htz (congrArg (fun x : {v : Fin n // v ∈ C} => x.1) h)⟩ := by
            by_contra hnr
            let M : Finset (Fin n) := C.filter fun v => ∃ hvC : v ∈ C, ∃ hvz : (⟨v, hvC⟩ : {s : Fin n // s ∈ C}) ≠ ⟨z.1, hB0C z.2⟩,
              GCz.Reachable ⟨⟨u.1.1, hB0C u.1.2⟩, hu_nezC⟩ ⟨⟨v, hvC⟩, hvz⟩
            have huM : u.1.1 ∈ M := Finset.mem_filter.mpr ⟨hB0C u.1.2, hB0C u.1.2, hu_nezC, SimpleGraph.Reachable.refl _⟩
            have htM : t ∉ M := fun h => by obtain ⟨_, _, _, hr⟩ := Finset.mem_filter.mp h; exact hnr hr
            have hzM : z.1 ∉ M := fun h => by obtain ⟨_, _, hvz, _⟩ := Finset.mem_filter.mp h; exact hvz rfl
            have hMconn : (G.induce (M : Set (Fin n))).Connected := by
              haveI : Nonempty {v : Fin n // v ∈ M} := ⟨⟨u.1.1, huM⟩⟩
              have hmto : ∀ p : {v : Fin n // v ∈ M}, (G.induce (M : Set (Fin n))).Reachable ⟨u.1.1, huM⟩ p := by
                intro p; obtain ⟨_, hpC, hpz, ⟨W⟩⟩ := Finset.mem_filter.mp p.2
                have hlift : ∀ {a1 a2 : {v : {s : Fin n // s ∈ C} // v ≠ ⟨z.1, hB0C z.2⟩}} (P : GCz.Walk a1 a2),
                    GCz.Reachable ⟨⟨u.1.1, hB0C u.1.2⟩, hu_nezC⟩ a1 →
                    ∃ h1 : a1.1.1 ∈ M, ∃ h2 : a2.1.1 ∈ M, (G.induce (M : Set (Fin n))).Reachable ⟨a1.1.1, h1⟩ ⟨a2.1.1, h2⟩ := by
                  intro a1 a2 P; induction P with
                  | @nil q => intro hq; exact ⟨Finset.mem_filter.mpr ⟨q.1.2, q.1.2, q.2, hq⟩, Finset.mem_filter.mpr ⟨q.1.2, q.1.2, q.2, hq⟩, SimpleGraph.Reachable.refl _⟩
                  | @cons q1 q2 _ h12 _ ih =>
                    intro hq1; obtain ⟨h2, h3, hr⟩ := ih (hq1.trans (SimpleGraph.Adj.reachable h12))
                    have h1 : q1.1.1 ∈ M := Finset.mem_filter.mpr ⟨q1.1.2, q1.1.2, q1.2, hq1⟩
                    exact ⟨h1, h3, (SimpleGraph.Adj.reachable (show (G.induce (M : Set (Fin n))).Adj ⟨q1.1.1, h1⟩ ⟨q2.1.1, h2⟩ from h12)).trans hr⟩
                obtain ⟨_, _, hr⟩ := hlift W (SimpleGraph.Reachable.refl _); exact hr
              exact SimpleGraph.Connected.mk fun p q => (hmto p).symm.trans (hmto q)
            have hMcp : IsCutPair G C M z.1 := by
              refine ⟨Finset.filter_subset _ _, hB0C z.2, hzM, ⟨u.1.1, huM⟩, ⟨t, hB0C htB0, htM, htz⟩, hMconn, ?_⟩
              intro v hvM s hsC hvs
              by_cases hsz : s = z.1
              · exact Or.inr hsz
              · left; obtain ⟨_, hvC, hvz, hrv⟩ := Finset.mem_filter.mp hvM
                have hsz' : (⟨s, hsC⟩ : {a : Fin n // a ∈ C}) ≠ ⟨z.1, hB0C z.2⟩ := fun h => hsz (congrArg Subtype.val h)
                exact Finset.mem_filter.mpr ⟨hsC, hsC, hsz', hrv.trans (SimpleGraph.Adj.reachable (show GCz.Adj ⟨⟨v, hvC⟩, hvz⟩ ⟨⟨s, hsC⟩, hsz'⟩ from hvs))⟩
            have hw_notM : w ∉ M := by
              rcases htwy with rfl | rfl
              · exact htM
              · by_cases hzw : z.1 = w
                · exact hzw ▸ hzM
                · intro hwM; obtain ⟨_, _, _, hrw⟩ := Finset.mem_filter.mp hwM
                  exact hnr (hrw.trans (hsep_wy z.1 (hB0C z.2) hzw htz.symm))
            have hy_notM : y ∉ M := by
              rcases htwy with rfl | rfl
              · by_cases hzy : z.1 = y
                · exact hzy ▸ hzM
                · intro hyM; obtain ⟨_, _, _, hry⟩ := Finset.mem_filter.mp hyM
                  exact hnr (hry.trans (hsep_wy z.1 (hB0C z.2) htz.symm hzy).symm)
              · exact htM
            exact (Finset.mem_filter.mp u.1.2).2 M z.1 hMcp hw_notM hy_notM huM
          obtain ⟨W⟩ := hu_reach_t
          let homCz : GCz →g G.induce (C : Set (Fin n)) := ⟨Subtype.val, fun h => h⟩
          let Pc := W.toPath.1.map homCz
          have hPcp : Pc.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact W.toPath.2.support_nodup.map Subtype.val_injective
          have hstay := hpath_in_B0 Pc hPcp u.1.2 htB0
          have hlift : ∀ {a1 a2 : {v : {s : Fin n // s ∈ C} // v ≠ ⟨z.1, hB0C z.2⟩}} (P : GCz.Walk a1 a2),
              (∀ s ∈ P.support, s.1.1 ∈ B0) →
              ∃ h1 : a1.1.1 ∈ B0, ∃ h2 : a2.1.1 ∈ B0,
                ((G.induce (B0 : Set (Fin n))).induce {s | s ≠ z}).Reachable
                  ⟨⟨a1.1.1, h1⟩, fun h => a1.2 (Subtype.ext (congrArg (fun x : {v : Fin n // v ∈ B0} => x.1) h))⟩
                  ⟨⟨a2.1.1, h2⟩, fun h => a2.2 (Subtype.ext (congrArg (fun x : {v : Fin n // v ∈ B0} => x.1) h))⟩ := by
            intro a1 a2 P; induction P with
            | @nil q => intro hq; have h0 := hq q (SimpleGraph.Walk.start_mem_support _); exact ⟨h0, h0, SimpleGraph.Reachable.refl _⟩
            | @cons q1 q2 _ h12 _ ih =>
              intro hall
              obtain ⟨h2, h3, hr⟩ := ih (fun s hs => hall s (List.mem_cons_of_mem _ hs))
              have h1 := hall q1 (SimpleGraph.Walk.start_mem_support _)
              exact ⟨h1, h3, (SimpleGraph.Adj.reachable (show ((G.induce (B0 : Set (Fin n))).induce {s | s ≠ z}).Adj
                ⟨⟨q1.1.1, h1⟩, fun h => q1.2 (Subtype.ext (congrArg (fun x : {v : Fin n // v ∈ B0} => x.1) h))⟩
                ⟨⟨q2.1.1, h2⟩, fun h => q2.2 (Subtype.ext (congrArg (fun x : {v : Fin n // v ∈ B0} => x.1) h))⟩ from h12)).trans hr⟩
          obtain ⟨_, _, hr⟩ := hlift W.toPath.1 (fun s hs => hstay (homCz s) (SimpleGraph.Walk.support_map homCz W.toPath.1 ▸ List.mem_map_of_mem hs))
          exact hr
        exact SimpleGraph.Connected.mk fun u v => (hto u).trans (hto v).symm
      -- Helper: any edge `(c0, u0)` with `c0 ∈ B0`, `u0 ∈ C \ B0` yields a cut-pair `(M, c0)` with `w, y ∉ M` and `Disjoint M B0`!
      have hattach : ∀ c0 u0 : Fin n, c0 ∈ B0 → u0 ∈ C → u0 ∉ B0 → G.Adj c0 u0 →
          ∃ M : Finset (Fin n), IsCutPair G C M c0 ∧ u0 ∈ M ∧ w ∉ M ∧ y ∉ M ∧ Disjoint M B0 := by
        intro c0 u0 hc0B hu0C hu0B hadj
        have hnot := mt (fun h => Finset.mem_filter.mpr ⟨hu0C, h⟩) hu0B
        push_neg at hnot
        obtain ⟨M, z0, hMcp, hwM, hyM, hu0M⟩ := hnot
        have hc0_notM : c0 ∉ M := (Finset.mem_filter.mp hc0B).2 M z0 hMcp hwM hyM
        have hz0_eq : z0 = c0 := (hMcp.2.2.2.2.2.2 u0 hu0M c0 (hB0C hc0B) hadj.symm).resolve_left hc0_notM |>.symm
        subst hz0_eq
        refine ⟨M, hMcp, hu0M, hwM, hyM, Finset.disjoint_left.mpr fun v hvM hvB => (Finset.mem_filter.mp hvB).2 M z0 hMcp hwM hyM hvM⟩
      -- First attachment point `c1 ∈ B0` (since `C` is NOT 2-connected, `B0 ≠ C`).
      have hC_ne_B0 : ∃ v0 ∈ C, v0 ∉ B0 := by
        by_contra hsub; push_neg at hsub
        have hEq : B0 = C := Finset.Subset.antisymm hB0C hsub
        obtain ⟨z, hz_disc⟩ := hC_not2c
        have hzB : z.1 ∈ B0 := hEq.symm ▸ z.2
        let iso : (G.induce (B0 : Set (Fin n))).induce {s | s ≠ ⟨z.1, hzB⟩} ≃g
            (G.induce (C : Set (Fin n))).induce {s | s ≠ z} :=
          { toFun := fun a => ⟨⟨a.1.1, hB0C a.1.2⟩, fun h => a.2 (Subtype.ext (congrArg (fun x : {v : Fin n // v ∈ C} => x.1) h))⟩
            invFun := fun a => ⟨⟨a.1.1, hEq.symm ▸ a.1.2⟩, fun h => a.2 (Subtype.ext (congrArg (fun x : {v : Fin n // v ∈ B0} => x.1) h))⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := fun {_ _} => Iff.rfl }
        apply hz_disc
        haveI : Nonempty ↑({s : {v : Fin n // v ∈ C} | s ≠ z}) := by
          obtain ⟨u⟩ := (hB0_2c.2 ⟨z.1, hzB⟩).nonempty; exact ⟨iso u⟩
        refine SimpleGraph.Connected.mk fun a b => ?_
        obtain ⟨W⟩ := (hB0_2c.2 ⟨z.1, hzB⟩).preconnected (iso.symm a) (iso.symm b)
        have h1 : iso (iso.symm a) = a := iso.apply_symm_apply a
        have h2 : iso (iso.symm b) = b := iso.apply_symm_apply b
        rw [← h1, ← h2]; exact (W.map iso.toHom).reachable
      obtain ⟨v0, hv0C, hv0B0⟩ := hC_ne_B0
      obtain ⟨W0⟩ := hCconn.preconnected ⟨w, hwC⟩ ⟨v0, hv0C⟩
      have hfirst_out : ∀ {p q : {s : Fin n // s ∈ C}} (P : (G.induce (C : Set (Fin n))).Walk p q),
          p.1 ∈ B0 → q.1 ∉ B0 → ∃ c1 u1, c1 ∈ B0 ∧ u1 ∈ C ∧ u1 ∉ B0 ∧ G.Adj c1 u1 := by
        intro p q P; induction P with
        | @nil t => intro hp hq; exact (hq hp).elim
        | @cons p1 p2 _ h12 _ ih =>
          intro hp1 hq
          by_cases hp2 : p2.1 ∈ B0
          · exact ih hp2 hq
          · exact ⟨p1.1, p2.1, hp1, p2.2, hp2, h12⟩
      obtain ⟨c1, u1, hc1B0, hu1C, hu1B0, hc1u1⟩ := hfirst_out W0 hwB0 hv0B0
      obtain ⟨M1, hM1cp, hu1M1, hwM1, hyM1, hM1_disjB0⟩ := hattach c1 u1 hc1B0 hu1C hu1B0 hc1u1
      -- Second attachment point `c2 ∈ B0` with `c2 ≠ c1`!
      have hc2_ex : ∃ c2 u2, c2 ∈ B0 ∧ c2 ≠ c1 ∧ u2 ∈ C ∧ u2 ∉ B0 ∧ G.Adj c2 u2 := by
        by_contra hnone; push_neg at hnone
        -- Then `(B0.erase c1, c1)` is an end-block of `C` containing at least one of `w, y`!
        let B0e := B0.erase c1
        have hB0e_sub : B0e ⊆ C := (Finset.erase_subset _ _).trans hB0C
        have hc1_not : c1 ∉ B0e := Finset.notMem_erase _ _
        have hB0e_ne : B0e.Nonempty := by
          by_cases hwc1 : w = c1
          · exact ⟨y, Finset.mem_erase.mpr ⟨fun h => hwy (h.trans hwc1.symm).symm, hyB0⟩⟩
          · exact ⟨w, Finset.mem_erase.mpr ⟨hwc1, hwB0⟩⟩
        have hB0e_conn : (G.induce (B0e : Set (Fin n))).Connected := by
          let iso : (G.induce (B0 : Set (Fin n))).induce {s | s ≠ ⟨c1, hc1B0⟩} ≃g G.induce (B0e : Set (Fin n)) :=
            { toFun := fun a => ⟨a.1.1, Finset.mem_erase.mpr ⟨fun h => a.2 (Subtype.ext h), a.1.2⟩⟩
              invFun := fun a => ⟨⟨a.1, (Finset.mem_erase.mp a.2).2⟩, fun h => (Finset.mem_erase.mp a.2).1 (congrArg Subtype.val h)⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_rel_iff' := fun {_ _} => Iff.rfl }
          haveI : Nonempty {v : Fin n // v ∈ B0e} := by obtain ⟨u, hu⟩ := hB0e_ne; exact ⟨⟨u, hu⟩⟩
          refine SimpleGraph.Connected.mk fun a b => ?_
          obtain ⟨W⟩ := (hB0_2c.2 ⟨c1, hc1B0⟩).preconnected (iso.symm a) (iso.symm b)
          have h1 : iso (iso.symm a) = a := iso.apply_symm_apply a
          have h2 : iso (iso.symm b) = b := iso.apply_symm_apply b
          rw [← h1, ← h2]; exact (W.map iso.toHom).reachable
        have hB0e_sep : ∀ u ∈ B0e, ∀ v ∈ C, G.Adj u v → v ∈ B0e ∨ v = c1 := by
          intro u hu v hvC huv
          by_cases hvc : v = c1
          · exact Or.inr hvc
          · left; have hvB0 : v ∈ B0 := by
              by_contra hvnot
              exact hnone u v (Finset.mem_erase.mp hu).2 (Finset.mem_erase.mp hu).1 hvC hvnot huv
            exact Finset.mem_erase.mpr ⟨hvc, hvB0⟩
        have hB0e_cp : IsCutPair G C B0e c1 :=
          ⟨hB0e_sub, hB0C hc1B0, hc1_not, hB0e_ne, ⟨u1, hu1C, fun h => hu1B0 (Finset.mem_erase.mp h).2, fun h => hu1B0 (h ▸ hc1B0)⟩, hB0e_conn, hB0e_sep⟩
        have hB0e_eb : IsEndBlock G C B0e c1 := by
          refine ⟨hB0e_cp, fun K' c' hK'cp hK'sub => ?_⟩
          by_contra hne
          have hssub : K' ⊂ B0e := Finset.ssubset_iff_subset_ne.mpr ⟨hK'sub, hne⟩
          -- `c' ∈ B0` separates `K'` from `c1` inside `B0`, contradicting `B0` 2-connected!
          obtain ⟨u', hu'K', hu'c'⟩ := cutpair_has_edge_to_c hCconn hK'cp
          have hc'B0 : c' ∈ B0 := by
            rcases hB0e_sep u' (hK'sub hu'K') c' hK'cp.2.1 hu'c' with h1 | h2
            · exact (Finset.mem_erase.mp h1).2
            · exact h2 ▸ hc1B0
          by_cases hc'1 : c' = c1
          · -- `K'` is a component of `B0 - c1` properly contained in `B0e`, contradicting `B0e` connected!
            obtain ⟨v', hv'B0e, hv'K'⟩ := Finset.exists_of_ssubset hssub
            obtain ⟨W⟩ := hB0e_conn.preconnected ⟨u', hK'sub hu'K'⟩ ⟨v', hv'B0e⟩
            have hwalk : ∀ {p q : {s : Fin n // s ∈ B0e}} (P : (G.induce (B0e : Set (Fin n))).Walk p q), p.1 ∈ K' → q.1 ∈ K' := by
              intro p q P; induction P with
              | nil => exact id
              | @cons p1 p2 _ h12 _ ih =>
                intro hp1; apply ih
                exact (hK'cp.2.2.2.2.2.2 p1.1 hp1 p2.1 (hB0e_sub p2.2) h12).resolve_right (fun h => (Finset.mem_erase.mp p2.2).1 (h.trans hc'1))
            exact hv'K' (hwalk W hu'K')
          · let GBc' := (G.induce (B0 : Set (Fin n))).induce {s : {v : Fin n // v ∈ B0} | s ≠ ⟨c', hc'B0⟩}
            obtain ⟨W⟩ := (hB0_2c.2 ⟨c', hc'B0⟩).preconnected
              ⟨⟨u', (Finset.mem_erase.mp (hK'sub hu'K')).2⟩, fun h => hK'cp.2.2.1 (by have heq : u' = c' := congrArg Subtype.val h; exact heq ▸ hu'K')⟩
              ⟨⟨c1, hc1B0⟩, fun h => hc'1 (congrArg Subtype.val h).symm⟩
            have hwalk : ∀ {p q : {s : {v : Fin n // v ∈ B0} // s ≠ ⟨c', hc'B0⟩}}
                (P : GBc'.Walk p q), p.1.1 ∈ K' → q.1.1 ∈ K' := by
              intro p q P; induction P with
              | nil => exact id
              | @cons p1 p2 _ h12 _ ih =>
                intro hp1; apply ih
                exact (hK'cp.2.2.2.2.2.2 p1.1.1 hp1 p2.1.1 (hB0C p2.1.2) h12).resolve_right (fun h => p2.2 (Subtype.ext h))
            exact hc1_not (hK'sub (hwalk W hu'K'))
        by_cases hyc1 : y = c1
        · exact hw_not_eb B0e c1 hB0e_eb (Finset.mem_erase.mpr ⟨fun h => hwy (h.trans hyc1.symm), hwB0⟩)
        · exact hy_not_eb B0e c1 hB0e_eb (Finset.mem_erase.mpr ⟨hyc1, hyB0⟩)
      obtain ⟨c2, u2, hc2B0, hc21, hu2C, hu2B0, hc2u2⟩ := hc2_ex
      obtain ⟨M2, hM2cp, hu2M2, hwM2, hyM2, hM2_disjB0⟩ := hattach c2 u2 hc2B0 hu2C hu2B0 hc2u2
      have hM12_disj : Disjoint M1 M2 := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        -- Since `M1` is connected and avoids `c2 ∈ B0`, `M1 ⊆ M2`! Then `u1 ∈ M2` adj to `c1 ∈ C \ M2`, forcing `c1 = c2`!
        obtain ⟨W⟩ := hM1cp.2.2.2.2.2.1.preconnected ⟨v, hv1⟩ ⟨u1, hu1M1⟩
        have hwalk : ∀ {p q : {s : Fin n // s ∈ M1}} (P : (G.induce (M1 : Set (Fin n))).Walk p q), p.1 ∈ M2 → q.1 ∈ M2 := by
          intro p q P; induction P with
          | nil => exact id
          | @cons p1 p2 _ h12 _ ih =>
            intro hp1; apply ih
            exact (hM2cp.2.2.2.2.2.2 p1.1 hp1 p2.1 (hM1cp.1 p2.2) h12).resolve_right (fun h => Finset.disjoint_left.mp hM1_disjB0 p2.2 (h ▸ hc2B0))
        have hu1M2 : u1 ∈ M2 := hwalk W hv2
        rcases hM2cp.2.2.2.2.2.2 u1 hu1M2 c1 (hB0C hc1B0) hc1u1.symm with h1 | h2
        · exact Finset.disjoint_left.mp hM2_disjB0 h1 hc1B0
        · exact hc21 h2.symm
      obtain ⟨K1, b1, heb1, hK1M1, hb1_loc, P1, hP1p, hP1_sup⟩ := hpath_in_cp M1 c1 hM1cp
      obtain ⟨K2, b2, heb2, hK2M2, hb2_loc, P2, hP2p, hP2_sup⟩ := hpath_in_cp M2 c2 hM2cp
      -- Run `two_disj_paths_2conn` in `B0` between `{c1, c2}` and `{w, y}`!
      let homB0 : G.induce (B0 : Set (Fin n)) →g G := ⟨Subtype.val, fun h => h⟩
      have hdisj_P1B0 : ∀ u ∈ P1.support, u ∈ B0 → u = c1 := fun u hu huB =>
        (hP1_sup u hu).1.resolve_left (fun h => Finset.disjoint_left.mp hM1_disjB0 h huB)
      have hdisj_P2B0 : ∀ u ∈ P2.support, u ∈ B0 → u = c2 := fun u hu huB =>
        (hP2_sup u hu).1.resolve_left (fun h => Finset.disjoint_left.mp hM2_disjB0 h huB)
      have hP1P2_disj : ∀ u ∈ P1.support, u ∉ P2.support := by
        intro u hu1 hu2
        rcases (hP1_sup u hu1).1 with h1 | hu1'
        · rcases (hP2_sup u hu2).1 with h2 | hu2'
          · exact Finset.disjoint_left.mp hM12_disj h1 h2
          · exact Finset.disjoint_left.mp hM1_disjB0 h1 (hu2' ▸ hc2B0)
        · rcases (hP2_sup c1 (hu1' ▸ hu2)).1 with h2 | h2
          · exact Finset.disjoint_left.mp hM2_disjB0 h2 hc1B0
          · exact hc21 h2.symm
      rcases two_disj_paths_2conn (G.induce (B0 : Set (Fin n))) hB0_2c
          ⟨c1, hc1B0⟩ ⟨c2, hc2B0⟩ ⟨w, hwB0⟩ ⟨y, hyB0⟩
          (fun h => hc21 (congrArg Subtype.val h).symm)
          (fun h => hwy (congrArg Subtype.val h)) with
        ⟨Qp1, Qp2, hQ1p, hQ2p, hQdj⟩ | ⟨Qp1, Qp2, hQ1p, hQ2p, hQdj⟩
      · -- `(c1 → w, c2 → y)`: glue `P1 ++ Qp1` and `P2 ++ Qp2`!
        let R1 : G.Walk c1 w := Qp1.map homB0
        let R2 : G.Walk c2 y := Qp2.map homB0
        have hR1p : R1.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact hQ1p.support_nodup.map Subtype.val_injective
        have hR2p : R2.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact hQ2p.support_nodup.map Subtype.val_injective
        have hR1B : ∀ u ∈ R1.support, u ∈ B0 := fun u hu => by rw [SimpleGraph.Walk.support_map, List.mem_map] at hu; obtain ⟨v, _, rfl⟩ := hu; exact v.2
        have hR2B : ∀ u ∈ R2.support, u ∈ B0 := fun u hu => by rw [SimpleGraph.Walk.support_map, List.mem_map] at hu; obtain ⟨v, _, rfl⟩ := hu; exact v.2
        have hR12_dj : ∀ u ∈ R1.support, u ∉ R2.support := by
          intro u hu1 hu2
          rw [SimpleGraph.Walk.support_map, List.mem_map] at hu1 hu2
          obtain ⟨v1, hv1, rfl⟩ := hu1; obtain ⟨v2, hv2, heq⟩ := hu2
          exact hQdj v1 hv1 ((Subtype.ext heq : v2 = v1) ▸ hv2)
        let L1 : G.Walk b1 w := P1.append R1
        let L2 : G.Walk b2 y := P2.append R2
        have hL1p : L1.IsPath := append_isPath_of_disj P1 R1 hP1p hR1p (fun u hu1 hu2 => hdisj_P1B0 u hu1 (hR1B u hu2))
        have hL2p : L2.IsPath := append_isPath_of_disj P2 R2 hP2p hR2p (fun u hu1 hu2 => hdisj_P2B0 u hu1 (hR2B u hu2))
        exact case2_two_endblocks_finish G col hIH hcol x y a w c k hk3 hdeg Q1 Q2 hQ hQ2_xa hxa
          C hC_disj1 hC_disj2 hCnbr hcQ1 hwc K1 K2 b1 b2
          heb1.1.1 heb1.1.2.1 heb1.1.2.2.1 heb1.1.2.2.2.1 (hy_not_eb K1 b1 heb1) heb1.1.2.2.2.2.2.2
          (heb_props K1 b1 heb1).1 (hall_eb K1 b1 heb1).1 (hall_eb K1 b1 heb1).2.1
          heb2.1.1 heb2.1.2.1 heb2.1.2.2.1 heb2.1.2.2.2.1 (hy_not_eb K2 b2 heb2) heb2.1.2.2.2.2.2.2
          (heb_props K2 b2 heb2).1 (hall_eb K2 b2 heb2).1 (hall_eb K2 b2 heb2).2.2
          (Disjoint.mono hK1M1 hK2M2 hM12_disj)
          L1 hL1p (fun u hu => by
            rcases List.mem_append.mp (SimpleGraph.Walk.support_append P1 R1 ▸ hu) with h1 | h2
            · refine ⟨?_, (hP1_sup u h1).2, fun h => ?_⟩
              · rcases (hP1_sup u h1).1 with hm | hu
                · exact hM1cp.1 hm
                · exact hu ▸ hB0C hc1B0
              · rcases (hP1_sup u h1).1 with hm | hu
                · exact Finset.disjoint_left.mp hM12_disj hm (hK2M2 h)
                · exact Finset.disjoint_left.mp hM2_disjB0 (hK2M2 h) (hu ▸ hc1B0)
            · have huB := hR1B u (List.mem_of_mem_tail h2)
              exact ⟨hB0C huB, fun h => Finset.disjoint_left.mp hM1_disjB0 (hK1M1 h) huB, fun h => Finset.disjoint_left.mp hM2_disjB0 (hK2M2 h) huB⟩)
          L2 hL2p (fun u hu => by
            rcases List.mem_append.mp (SimpleGraph.Walk.support_append P2 R2 ▸ hu) with h1 | h2
            · refine ⟨?_, fun h => ?_, (hP2_sup u h1).2, fun hL1 => ?_⟩
              · rcases (hP2_sup u h1).1 with hm | hu
                · exact hM2cp.1 hm
                · exact hu ▸ hB0C hc2B0
              · rcases (hP2_sup u h1).1 with hm | hu
                · exact Finset.disjoint_left.mp hM12_disj (hK1M1 h) hm
                · exact Finset.disjoint_left.mp hM1_disjB0 (hK1M1 h) (hu ▸ hc2B0)
              · rcases List.mem_append.mp (SimpleGraph.Walk.support_append P1 R1 ▸ hL1) with hL1a | hL1b
                · exact hP1P2_disj u hL1a h1
                · have huB := hR1B u (List.mem_of_mem_tail hL1b)
                  have huc2 := hdisj_P2B0 u h1 huB
                  exact hR12_dj c2 (huc2 ▸ List.mem_of_mem_tail hL1b) (SimpleGraph.Walk.start_mem_support R2)
            · have huB := hR2B u (List.mem_of_mem_tail h2)
              refine ⟨hB0C huB, fun h => Finset.disjoint_left.mp hM1_disjB0 (hK1M1 h) huB,
                fun h => Finset.disjoint_left.mp hM2_disjB0 (hK2M2 h) huB, fun hL1 => ?_⟩
              rcases List.mem_append.mp (SimpleGraph.Walk.support_append P1 R1 ▸ hL1) with hL1a | hL1b
              · have huc1 := hdisj_P1B0 u hL1a huB
                exact hR12_dj c1 (SimpleGraph.Walk.start_mem_support R1) (huc1 ▸ List.mem_of_mem_tail h2)
              · exact hR12_dj u (List.mem_of_mem_tail hL1b) (List.mem_of_mem_tail h2))
      · -- `(c1 → y, c2 → w)`: swap roles of `(K1, b1)` and `(K2, b2)`!
        let R2 : G.Walk c1 y := Qp1.map homB0
        let R1 : G.Walk c2 w := Qp2.map homB0
        have hR2p : R2.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact hQ1p.support_nodup.map Subtype.val_injective
        have hR1p : R1.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact hQ2p.support_nodup.map Subtype.val_injective
        have hR2B : ∀ u ∈ R2.support, u ∈ B0 := fun u hu => by rw [SimpleGraph.Walk.support_map, List.mem_map] at hu; obtain ⟨v, _, rfl⟩ := hu; exact v.2
        have hR1B : ∀ u ∈ R1.support, u ∈ B0 := fun u hu => by rw [SimpleGraph.Walk.support_map, List.mem_map] at hu; obtain ⟨v, _, rfl⟩ := hu; exact v.2
        have hR12_dj : ∀ u ∈ R1.support, u ∉ R2.support := by
          intro u hu1 hu2
          rw [SimpleGraph.Walk.support_map, List.mem_map] at hu1 hu2
          obtain ⟨v1, hv1, rfl⟩ := hu1; obtain ⟨v2, hv2, heq⟩ := hu2
          exact hQdj v2 hv2 ((Subtype.ext heq : v2 = v1) ▸ hv1)
        let L1 : G.Walk b2 w := P2.append R1
        let L2 : G.Walk b1 y := P1.append R2
        have hL1p : L1.IsPath := append_isPath_of_disj P2 R1 hP2p hR1p (fun u hu1 hu2 => hdisj_P2B0 u hu1 (hR1B u hu2))
        have hL2p : L2.IsPath := append_isPath_of_disj P1 R2 hP1p hR2p (fun u hu1 hu2 => hdisj_P1B0 u hu1 (hR2B u hu2))
        exact case2_two_endblocks_finish G col hIH hcol x y a w c k hk3 hdeg Q1 Q2 hQ hQ2_xa hxa
          C hC_disj1 hC_disj2 hCnbr hcQ1 hwc K2 K1 b2 b1
          heb2.1.1 heb2.1.2.1 heb2.1.2.2.1 heb2.1.2.2.2.1 (hy_not_eb K2 b2 heb2) heb2.1.2.2.2.2.2.2
          (heb_props K2 b2 heb2).1 (hall_eb K2 b2 heb2).1 (hall_eb K2 b2 heb2).2.1
          heb1.1.1 heb1.1.2.1 heb1.1.2.2.1 heb1.1.2.2.2.1 (hy_not_eb K1 b1 heb1) heb1.1.2.2.2.2.2.2
          (heb_props K1 b1 heb1).1 (hall_eb K1 b1 heb1).1 (hall_eb K1 b1 heb1).2.2
          (Disjoint.mono hK2M2 hK1M1 hM12_disj.symm)
          L1 hL1p (fun u hu => by
            rcases List.mem_append.mp (SimpleGraph.Walk.support_append P2 R1 ▸ hu) with h1 | h2
            · refine ⟨?_, (hP2_sup u h1).2, fun h => ?_⟩
              · rcases (hP2_sup u h1).1 with hm | hu
                · exact hM2cp.1 hm
                · exact hu ▸ hB0C hc2B0
              · rcases (hP2_sup u h1).1 with hm | hu
                · exact Finset.disjoint_left.mp hM12_disj (hK1M1 h) hm
                · exact Finset.disjoint_left.mp hM1_disjB0 (hK1M1 h) (hu ▸ hc2B0)
            · have huB := hR1B u (List.mem_of_mem_tail h2)
              exact ⟨hB0C huB, fun h => Finset.disjoint_left.mp hM2_disjB0 (hK2M2 h) huB, fun h => Finset.disjoint_left.mp hM1_disjB0 (hK1M1 h) huB⟩)
          L2 hL2p (fun u hu => by
            rcases List.mem_append.mp (SimpleGraph.Walk.support_append P1 R2 ▸ hu) with h1 | h2
            · refine ⟨?_, fun h => ?_, (hP1_sup u h1).2, fun hL1 => ?_⟩
              · rcases (hP1_sup u h1).1 with hm | hu
                · exact hM1cp.1 hm
                · exact hu ▸ hB0C hc1B0
              · rcases (hP1_sup u h1).1 with hm | hu
                · exact Finset.disjoint_left.mp hM12_disj hm (hK2M2 h)
                · exact Finset.disjoint_left.mp hM2_disjB0 (hK2M2 h) (hu ▸ hc1B0)
              · rcases List.mem_append.mp (SimpleGraph.Walk.support_append P2 R1 ▸ hL1) with hL1a | hL1b
                · exact hP1P2_disj u h1 hL1a
                · have huB := hR1B u (List.mem_of_mem_tail hL1b)
                  have huc1 := hdisj_P1B0 u h1 huB
                  exact hR12_dj c1 (huc1 ▸ List.mem_of_mem_tail hL1b) (SimpleGraph.Walk.start_mem_support R2)
            · have huB := hR2B u (List.mem_of_mem_tail h2)
              refine ⟨hB0C huB, fun h => Finset.disjoint_left.mp hM2_disjB0 (hK2M2 h) huB,
                fun h => Finset.disjoint_left.mp hM1_disjB0 (hK1M1 h) huB, fun hL1 => ?_⟩
              rcases List.mem_append.mp (SimpleGraph.Walk.support_append P2 R1 ▸ hL1) with hL1a | hL1b
              · have huc2 := hdisj_P2B0 u hL1a huB
                exact hR12_dj c2 (SimpleGraph.Walk.start_mem_support R1) (huc2 ▸ List.mem_of_mem_tail h2)
              · exact hR12_dj u (List.mem_of_mem_tail hL1b) (List.mem_of_mem_tail h2))
  · -- Some end-block `(K, b)` already produces `k` paths via `heb_props`!
    push_neg at hall_eb
    obtain ⟨K, b, heb, hfail⟩ := hall_eb
    rcases (heb_props K b heb).2 with hdone | ⟨h1, h2, ua, huaK, haua⟩
    · exact hdone
    · exact (hfail h1 h2 ua huaK haua).elim

private lemma case2_branch2bc {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (hIH : BipGHLMFin (n + G.edgeFinset.card - 1))
    (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
    (x y a w c : Fin n) (hnadj : ¬ G.Adj x y)
    (hdxdy : (Finset.univ.filter fun u : Fin n => G.Adj x u).card ≤
      (Finset.univ.filter fun u : Fin n => G.Adj y u).card)
    (hG2c : G.Connected ∧ ∀ v : Fin n, (G.induce {u | u ≠ v}).Connected)
    (k : ℕ) (hk3 : 3 ≤ k)
    (hdeg : ∀ v : Fin n, v ≠ x → v ≠ y →
      k + 1 ≤ (Finset.univ.filter fun u : Fin n => G.Adj v u).card)
    (Q1 Q2 : Finset (Fin n)) (hQ : IsMaxCore G col x y Q1 Q2) (hQ2_xa : Q2 = {x, a}) (hxa : x ≠ a)
    (C : Finset (Fin n)) (hyC : y ∈ C) (hwC : w ∈ C) (hwy : w ≠ y)
    (hC_disj1 : Disjoint Q1 C) (hC_disj2 : Disjoint Q2 C)
    (hCconn : (G.induce (C : Set (Fin n))).Connected)
    (hCnbr : ∀ v ∈ C, ∀ u : Fin n, G.Adj v u → u ∈ C ∨ u ∈ Q1 ∨ u ∈ Q2)
    (hC_deg2 : ∀ v ∈ C, v ≠ y → 2 ≤ (C.filter fun u => G.Adj v u).card)
    (hcQ1 : c ∈ Q1) (hwc : G.Adj w c)
    (Ky : Finset (Fin n)) (byv : Fin n) (heby : IsEndBlock G C Ky byv) (hyKy : y ∈ Ky) :
    ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k →
      ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j := by
  obtain ⟨hxQ2, hyQ1, hyQ2, hdisjQ, hQ2_2, hQ2_Q1, hQ1_col, hQ2_col, hQ_adj, hQ_max⟩ := hQ
  have haQ2 : a ∈ Q2 := hQ2_xa ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  -- Helper: any end-block `(K, b)` with `y ∉ K` is 2-connected and either finishes or has `(noQ1, adj_x, adj_a)`.
  have hfeas_eb : ∀ K b, IsEndBlock G C K b → y ∉ K →
      ((G.induce ((insert b K : Finset (Fin n)) : Set (Fin n))).Connected ∧
        ∀ z : {v : Fin n // v ∈ insert b K},
          ((G.induce ((insert b K : Finset (Fin n)) : Set (Fin n))).induce {u | u ≠ z}).Connected) ∧
      ((∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k → ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j) ∨
        ((∀ u ∈ K, ∀ q ∈ Q1, ¬ G.Adj u q) ∧ (∃ u ∈ K, G.Adj x u) ∧ (∃ u ∈ K, G.Adj a u))) := by
    intro K b heb hyK
    have hK2c : (G.induce ((insert b K : Finset (Fin n)) : Set (Fin n))).Connected ∧
        ∀ z : {v : Fin n // v ∈ insert b K},
          ((G.induce ((insert b K : Finset (Fin n)) : Set (Fin n))).induce {u | u ≠ z}).Connected := by
      rcases endblock_two_conn_or_singleton hCconn heb with h1 | h2
      · exfalso; obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
        have hvK : v ∈ K := hv ▸ Finset.mem_singleton_self _
        have hvy : v ≠ y := fun h => hyK (h ▸ hvK)
        have hsub : (C.filter fun u => G.Adj v u) ⊆ {b} := by
          intro u hu; obtain ⟨huC, hvu⟩ := Finset.mem_filter.mp hu
          rcases heb.1.2.2.2.2.2.2 v hvK u huC hvu with huK | rfl
          · exact (hvu.ne (Finset.mem_singleton.mp (hv ▸ huK)).symm).elim
          · exact Finset.mem_singleton_self _
        have hle := Finset.card_le_card hsub; rw [Finset.card_singleton] at hle
        have := hC_deg2 v (heb.1.1 hvK) hvy; omega
      · exact h2
    refine ⟨hK2c, ?_⟩
    obtain ⟨W⟩ := hCconn.preconnected ⟨b, heb.1.2.1⟩ ⟨y, hyC⟩
    let homC : G.induce (C : Set (Fin n)) →g G := ⟨Subtype.val, fun h => h⟩
    let R : G.Walk b y := W.toPath.1.map homC
    have hRp : R.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact W.toPath.2.support_nodup.map Subtype.val_injective
    have hR_sup : ∀ z ∈ R.support, z ∈ C ∧ z ∉ K := by
      intro z hz; rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
      obtain ⟨v, hv, rfl⟩ := hz
      exact ⟨v.2, simple_path_avoids_cutpair heb.1 W.toPath.1 W.toPath.2 heb.1.2.2.1 hyK v hv⟩
    rcases step2_feasible_block G col hIH hcol x y hG2c k (by omega) hdeg Q1 Q2
        ⟨hxQ2, hyQ1, hyQ2, hdisjQ, hQ2_2, hQ2_Q1, hQ1_col, hQ2_col, hQ_adj, hQ_max⟩
        C hC_disj1 hC_disj2 hCnbr K b heb.1.1 heb.1.2.1 heb.1.2.2.1 heb.1.2.2.2.1 hyK heb.1.2.2.2.2.2.2 hK2c R hRp hR_sup with
      hdone | ⟨_, hnoQ1, ⟨ux, huxK, huxx⟩, hQ2e⟩
    · exact Or.inl hdone
    · obtain ⟨ua, huaK, huaa⟩ := hQ2e a (Finset.mem_erase.mpr ⟨hxa.symm, haQ2⟩)
      exact Or.inr ⟨hnoQ1, ⟨ux, huxK, huxx.symm⟩, ⟨ua, huaK, huaa.symm⟩⟩
  -- Extract a feasible end-block `(K1, b1)` outside `insert byv Ky`!
  obtain ⟨r0, hr0C, hr0Ky, hr0by⟩ := heby.1.2.2.2.2.1
  let GCby := (G.induce (C : Set (Fin n))).induce {v | v ≠ ⟨byv, heby.1.2.1⟩}
  let M0 : Finset (Fin n) := C.filter fun v => ∃ hvC : v ∈ C, ∃ hvby : (⟨v, hvC⟩ : {s : Fin n // s ∈ C}) ≠ ⟨byv, heby.1.2.1⟩,
    GCby.Reachable ⟨⟨r0, hr0C⟩, fun h => hr0by (congrArg Subtype.val h)⟩ ⟨⟨v, hvC⟩, hvby⟩
  have hr0M0 : r0 ∈ M0 := Finset.mem_filter.mpr ⟨hr0C, hr0C, fun h => hr0by (congrArg Subtype.val h), SimpleGraph.Reachable.refl _⟩
  have hM0_disj_Ky : Disjoint M0 Ky := by
    rw [Finset.disjoint_left]; intro v hvM hvKy
    obtain ⟨_, hvC, hvby, ⟨W⟩⟩ := Finset.mem_filter.mp hvM
    have hback : ∀ {p q : {s : {u : Fin n // u ∈ C} // s ≠ ⟨byv, heby.1.2.1⟩}} (P : GCby.Walk p q),
        q.1.1 ∈ Ky → p.1.1 ∈ Ky := by
      intro p q P; induction P with
      | nil => exact id
      | @cons p1 p2 _ h12 _ ih =>
        intro hq; have hp2 := ih hq
        exact (heby.1.2.2.2.2.2.2 p2.1.1 hp2 p1.1.1 p1.1.2 h12.symm).resolve_right (fun h => p1.2 (Subtype.ext h))
    exact hr0Ky (hback W hvKy)
  have hM0cp : IsCutPair G C M0 byv := by
    have hbyM0 : byv ∉ M0 := fun h => by obtain ⟨_, _, hvby, _⟩ := Finset.mem_filter.mp h; exact hvby rfl
    have hM0conn : (G.induce (M0 : Set (Fin n))).Connected := by
      haveI : Nonempty {v : Fin n // v ∈ M0} := ⟨⟨r0, hr0M0⟩⟩
      have hto : ∀ p : {v : Fin n // v ∈ M0}, (G.induce (M0 : Set (Fin n))).Reachable ⟨r0, hr0M0⟩ p := by
        intro p; obtain ⟨_, hpC, hpby, ⟨W⟩⟩ := Finset.mem_filter.mp p.2
        have hlift : ∀ {a1 a2 : {s : {u : Fin n // u ∈ C} // s ≠ ⟨byv, heby.1.2.1⟩}} (P : GCby.Walk a1 a2),
            GCby.Reachable ⟨⟨r0, hr0C⟩, fun h => hr0by (congrArg Subtype.val h)⟩ a1 →
            ∃ h1 : a1.1.1 ∈ M0, ∃ h2 : a2.1.1 ∈ M0, (G.induce (M0 : Set (Fin n))).Reachable ⟨a1.1.1, h1⟩ ⟨a2.1.1, h2⟩ := by
          intro a1 a2 P; induction P with
          | @nil q => intro hq; exact ⟨Finset.mem_filter.mpr ⟨q.1.2, q.1.2, q.2, hq⟩, Finset.mem_filter.mpr ⟨q.1.2, q.1.2, q.2, hq⟩, SimpleGraph.Reachable.refl _⟩
          | @cons q1 q2 _ h12 _ ih =>
            intro hq1; obtain ⟨h2, h3, hr⟩ := ih (hq1.trans (SimpleGraph.Adj.reachable h12))
            have h1 : q1.1.1 ∈ M0 := Finset.mem_filter.mpr ⟨q1.1.2, q1.1.2, q1.2, hq1⟩
            exact ⟨h1, h3, (SimpleGraph.Adj.reachable (show (G.induce (M0 : Set (Fin n))).Adj ⟨q1.1.1, h1⟩ ⟨q2.1.1, h2⟩ from h12)).trans hr⟩
        obtain ⟨_, _, hr⟩ := hlift W (SimpleGraph.Reachable.refl _); exact hr
      exact SimpleGraph.Connected.mk fun p q => (hto p).symm.trans (hto q)
    refine ⟨Finset.filter_subset _ _, heby.1.2.1, hbyM0, ⟨r0, hr0M0⟩,
      ⟨y, hyC, Finset.disjoint_right.mp hM0_disj_Ky hyKy, fun h => heby.1.2.2.1 (h ▸ hyKy)⟩, hM0conn, ?_⟩
    intro v hvM s hsC hvs
    by_cases hsby : s = byv
    · exact Or.inr hsby
    · left; obtain ⟨_, hvC, hvby, hrv⟩ := Finset.mem_filter.mp hvM
      have hsby' : (⟨s, hsC⟩ : {u : Fin n // u ∈ C}) ≠ ⟨byv, heby.1.2.1⟩ := fun h => hsby (congrArg Subtype.val h)
      exact Finset.mem_filter.mpr ⟨hsC, hsC, hsby', hrv.trans (SimpleGraph.Adj.reachable (show GCby.Adj ⟨⟨v, hvC⟩, hvby⟩ ⟨⟨s, hsC⟩, hsby'⟩ from hvs))⟩
  obtain ⟨K1, b1, heb1, hK1M0, hb1_loc⟩ := endblock_exists_in_cutpair hCconn hM0cp
  have hyK1 : y ∉ K1 := fun h => Finset.disjoint_left.mp hM0_disj_Ky (hK1M0 h) hyKy
  have hbyK1 : byv ∉ K1 := fun h => hM0cp.2.2.1 (hK1M0 h)
  have hK1_disj_Ky : Disjoint K1 Ky := Disjoint.mono_left hK1M0 hM0_disj_Ky
  rcases (hfeas_eb K1 b1 heb1 hyK1).2 with hdone | ⟨hK1_noQ1, hK1_x, hK1_a⟩
  · exact hdone
  have hK1_2c := (hfeas_eb K1 b1 heb1 hyK1).1
  -- Case A: `2 ≤ Ky.card` -> `Bstar := insert byv Ky` is IMMEDIATELY a hub with `x* = byv`, `y* = y`, `Z1 = nil`!
  by_cases hKy1 : Ky.card = 1
  · -- Case B: `Ky = {y}`, so `N_C(y) = {byv}` (`d_C(y) = 1`)!
    have hKy_eq : Ky = {y} := by
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hKy1
      have hvy : y = v := Finset.mem_singleton.mp (hv ▸ hyKy)
      exact hv.trans (congrArg singleton hvy.symm)
    have hNy_in_C : ∀ u ∈ C, G.Adj y u → u = byv := fun u huC hyu =>
      (heby.1.2.2.2.2.2.2 y hyKy u huC hyu).resolve_left (fun huK => hyu.ne (Finset.mem_singleton.mp (hKy_eq ▸ huK)).symm)
    obtain ⟨ux, huxK1, hxux⟩ := hK1_x
    -- Bound `d_G(x) >= Q1.card + 1` and `d_G(y) <= Q1.card + 1`.
    have hux_notQ1 : ux ∉ Q1 := Finset.disjoint_right.mp hC_disj1 (heb1.1.1 huxK1)
    have hNx_ge : Q1.card + 1 ≤ (Finset.univ.filter fun u => G.Adj x u).card := by
      have hsub : insert ux Q1 ⊆ Finset.univ.filter fun u => G.Adj x u := by
        intro u hu; rcases Finset.mem_insert.mp hu with rfl | huQ1
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxux⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hQ_adj u huQ1 x hxQ2).symm⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hux_notQ1] at hle; exact hle
    have hby_notQ1 : byv ∉ Q1 := Finset.disjoint_right.mp hC_disj1 heby.1.2.1
    have hy_noQ2 : ∀ q ∈ Q2, ¬ G.Adj y q := by
      intro q hqQ2 hyq
      have hcol_y : col y = !col x := by
        have h := hcol y q hyq; rw [hQ2_col q hqQ2] at h
        cases hc : col x <;> cases hyc : col y <;> simp [hc, hyc] at h ⊢
      have hsub : (Finset.univ.filter fun u => G.Adj y u) ⊆ {a, byv} := by
        intro u hu; have hadj := (Finset.mem_filter.mp hu).2
        rcases hCnbr y hyC u hadj with hC | h1 | h2
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hNy_in_C u hC hadj))
        · exact (hcol y u hadj (hcol_y.trans (hQ1_col u h1).symm)).elim
        · rw [hQ2_xa, Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with rfl | rfl
          · exact (hnadj hadj.symm).elim
          · exact Finset.mem_insert_self _ _
      have hle := le_trans (Finset.card_le_card hsub) Finset.card_le_two
      omega
    have hNy_sub : (Finset.univ.filter fun u => G.Adj y u) ⊆ insert byv Q1 := by
      intro u hu; have hadj := (Finset.mem_filter.mp hu).2
      rcases hCnbr y hyC u hadj with hC | h1 | h2
      · exact Finset.mem_insert.mpr (Or.inl (hNy_in_C u hC hadj))
      · exact Finset.mem_insert_of_mem h1
      · exact (hy_noQ2 u h2 hadj).elim
    have hNy_le : (Finset.univ.filter fun u => G.Adj y u).card ≤ Q1.card + 1 := by
      have hle := Finset.card_le_card hNy_sub; rw [Finset.card_insert_of_notMem hby_notQ1] at hle; exact hle
    have hNy_eq : (Finset.univ.filter fun u => G.Adj y u) = insert byv Q1 :=
      Finset.eq_of_subset_of_card_le hNy_sub (by rw [Finset.card_insert_of_notMem hby_notQ1]; omega)
    have hNx_eq : (Finset.univ.filter fun u => G.Adj x u) = insert ux Q1 := by
      have hsub : insert ux Q1 ⊆ Finset.univ.filter fun u => G.Adj x u := by
        intro u hu; rcases Finset.mem_insert.mp hu with rfl | huQ1
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxux⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hQ_adj u huQ1 x hxQ2).symm⟩
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_insert_of_notMem hux_notQ1]; omega)).symm
    have hyby : G.Adj y byv := (Finset.mem_filter.mp (hNy_eq ▸ Finset.mem_insert_self _ _)).2
    obtain ⟨q0, hq0Q1⟩ := Finset.card_pos.mp (by omega : 0 < Q1.card)
    have hyq0 : G.Adj y q0 := (Finset.mem_filter.mp (hNy_eq ▸ Finset.mem_insert_of_mem hq0Q1)).2
    have hcol_y : col y = col x := by
      have h := hcol y q0 hyq0; rw [hQ1_col q0 hq0Q1] at h
      cases hc : col x <;> cases hyc : col y <;> simp [hc, hyc] at h ⊢
    have hcol_by : col byv = !col x := by
      have h := hcol y byv hyby; rw [hcol_y] at h
      cases hc : col x <;> cases hbc : col byv <;> simp [hc, hbc] at h ⊢
    have hby_noQ1 : ∀ q ∈ Q1, ¬ G.Adj byv q := fun q hq hadj =>
      hcol byv q hadj (hcol_by.trans (hQ1_col q hq).symm)
    have hby_nox : ¬ G.Adj x byv := fun hadj => by
      have hm : byv ∈ insert ux Q1 := hNx_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
      rcases Finset.mem_insert.mp hm with rfl | hq
      · exact hbyK1 huxK1
      · exact hby_notQ1 hq
    -- Key weapon: ANY end-block `(K2, b2)` with `y ∉ K2` and `K2 ≠ K1` IMMEDIATELY closes the theorem!
    have hsecond_eb_closes : ∀ K2 b2, IsEndBlock G C K2 b2 → y ∉ K2 → K2 ≠ K1 →
        ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k → ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j := by
      intro K2 b2 heb2 hyK2 hne
      rcases (hfeas_eb K2 b2 heb2 hyK2).2 with hdone | ⟨_, ⟨ux2, hux2K2, hxux2⟩, _⟩
      · exact hdone
      · exfalso
        have hdisj12 : Disjoint K1 K2 := endblock_disjoint hCconn heb1 heb2 hne.symm
        have hm : ux2 ∈ insert ux Q1 := hNx_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxux2⟩
        rcases Finset.mem_insert.mp hm with rfl | hq
        · exact Finset.disjoint_left.mp hdisj12 huxK1 hux2K2
        · exact Finset.disjoint_left.mp hC_disj1 hq (heb2.1.1 hux2K2)
    -- Let `C' := C.erase y` (connected, contains `byv`, `b1`, `K1`, `w`).
    let C' : Finset (Fin n) := C.erase y
    have hC'sub : C' ⊆ C := Finset.erase_subset _ _
    have hbyC' : byv ∈ C' := Finset.mem_erase.mpr ⟨fun h => heby.1.2.2.1 (h ▸ hyKy), heby.1.2.1⟩
    have hb1C' : b1 ∈ C' := Finset.mem_erase.mpr ⟨fun h => by
      rcases hb1_loc with hbM | hby
      · exact Finset.disjoint_left.mp hM0_disj_Ky hbM (h ▸ hyKy)
      · exact heby.1.2.2.1 (hby ▸ h ▸ hyKy), heb1.1.2.1⟩
    have hK1C' : K1 ⊆ C' := fun u hu => Finset.mem_erase.mpr ⟨fun h => hyK1 (h ▸ hu), heb1.1.1 hu⟩
    have hC'conn : (G.induce (C' : Set (Fin n))).Connected := by
      haveI : Nonempty {v : Fin n // v ∈ C'} := ⟨⟨byv, hbyC'⟩⟩
      have hto : ∀ u : {v : Fin n // v ∈ C'}, (G.induce (C' : Set (Fin n))).Reachable ⟨byv, hbyC'⟩ u := by
        intro u; obtain ⟨W⟩ := hCconn.preconnected ⟨byv, heby.1.2.1⟩ ⟨u.1, hC'sub u.2⟩
        have havoid := simple_path_avoids_cutpair heby.1 W.toPath.1 W.toPath.2 heby.1.2.2.1
          (fun h => (Finset.mem_erase.mp u.2).1 (Finset.mem_singleton.mp (hKy_eq ▸ h)))
        have hlift : ∀ {p q : {s : Fin n // s ∈ C}} (P : (G.induce (C : Set (Fin n))).Walk p q),
            (∀ s ∈ P.support, s.1 ∉ Ky) →
            ∃ hp : p.1 ∈ C', ∃ hq : q.1 ∈ C', (G.induce (C' : Set (Fin n))).Reachable ⟨p.1, hp⟩ ⟨q.1, hq⟩ := by
          intro p q P; induction P with
          | @nil t => intro ht; have h0 : t.1 ∈ C' := Finset.mem_erase.mpr ⟨fun h => ht t (SimpleGraph.Walk.start_mem_support _) (h ▸ hyKy), t.2⟩
                      exact ⟨h0, h0, SimpleGraph.Reachable.refl _⟩
          | @cons p1 p2 _ h12 _ ih =>
            intro hall; obtain ⟨h2, h3, hr⟩ := ih (fun s hs => hall s (List.mem_cons_of_mem _ hs))
            have h1 : p1.1 ∈ C' := Finset.mem_erase.mpr ⟨fun h => hall p1 (SimpleGraph.Walk.start_mem_support _) (h ▸ hyKy), p1.2⟩
            exact ⟨h1, h3, (SimpleGraph.Adj.reachable (show (G.induce (C' : Set (Fin n))).Adj ⟨p1.1, h1⟩ ⟨p2.1, h2⟩ from h12)).trans hr⟩
        obtain ⟨_, _, hr⟩ := hlift W.toPath.1 havoid; exact hr
      exact SimpleGraph.Connected.mk fun u v => (hto u).symm.trans (hto v)
    -- Check `byv ≠ b1` (if `byv = b1`, either `w ∈ insert b1 K1` contradiction or another component of `C' - b1` gives `K2`!).
    by_cases hby_eq_b1 : byv = b1
    · have hw_not_in : w ∉ insert b1 K1 := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => hby_noQ1 c hcQ1 ((hby_eq_b1.trans h.symm) ▸ hwc), fun h => hK1_noQ1 w h c hcQ1 hwc⟩
      let GCb1 := (G.induce (C : Set (Fin n))).induce {v | v ≠ ⟨b1, heb1.1.2.1⟩}
      have hwb1 : w ≠ b1 := fun h => hw_not_in (h ▸ Finset.mem_insert_self _ _)
      let M2 : Finset (Fin n) := C.filter fun v => ∃ hvC : v ∈ C, ∃ hvb : (⟨v, hvC⟩ : {s : Fin n // s ∈ C}) ≠ ⟨b1, heb1.1.2.1⟩,
        GCb1.Reachable ⟨⟨w, hwC⟩, fun h => hwb1 (congrArg Subtype.val h)⟩ ⟨⟨v, hvC⟩, hvb⟩
      have hwM2 : w ∈ M2 := Finset.mem_filter.mpr ⟨hwC, hwC, fun h => hwb1 (congrArg Subtype.val h), SimpleGraph.Reachable.refl _⟩
      have hM2_disj_K1 : Disjoint M2 K1 := by
        rw [Finset.disjoint_left]; intro v hvM hvK
        obtain ⟨_, hvC, hvb, ⟨W⟩⟩ := Finset.mem_filter.mp hvM
        have hback : ∀ {p q : {s : {u : Fin n // u ∈ C} // s ≠ ⟨b1, heb1.1.2.1⟩}} (P : GCb1.Walk p q), q.1.1 ∈ K1 → p.1.1 ∈ K1 := by
          intro p q P; induction P with
          | nil => exact id
          | @cons p1 p2 _ h12 _ ih =>
            intro hq; exact (heb1.1.2.2.2.2.2.2 p2.1.1 (ih hq) p1.1.1 p1.1.2 h12.symm).resolve_right (fun h => p1.2 (Subtype.ext h))
        exact hw_not_in (Finset.mem_insert_of_mem (hback W hvK))
      have hy_notM2 : y ∉ M2 := by
        intro hyM; obtain ⟨_, _, _, ⟨W⟩⟩ := Finset.mem_filter.mp hyM
        have hback : ∀ {p q : {s : {u : Fin n // u ∈ C} // s ≠ ⟨b1, heb1.1.2.1⟩}} (P : GCb1.Walk p q), q.1.1 = y → p.1.1 = y := by
          intro p q P; induction P with
          | nil => exact id
          | @cons p1 p2 _ h12 _ ih =>
            intro hq; have hp2y := ih hq
            have h1 := hNy_in_C p1.1.1 p1.1.2 (hp2y ▸ h12.symm)
            exact (p1.2 (Subtype.ext (h1.trans hby_eq_b1))).elim
        exact hwy (hback W rfl)
      have hM2cp : IsCutPair G C M2 b1 := by
        have hb1M2 : b1 ∉ M2 := fun h => by obtain ⟨_, _, hvb, _⟩ := Finset.mem_filter.mp h; exact hvb rfl
        have hM2conn : (G.induce (M2 : Set (Fin n))).Connected := by
          haveI : Nonempty {v : Fin n // v ∈ M2} := ⟨⟨w, hwM2⟩⟩
          have hto : ∀ p : {v : Fin n // v ∈ M2}, (G.induce (M2 : Set (Fin n))).Reachable ⟨w, hwM2⟩ p := by
            intro p; obtain ⟨_, hpC, hpb, ⟨W⟩⟩ := Finset.mem_filter.mp p.2
            have hlift : ∀ {a1 a2 : {s : {u : Fin n // u ∈ C} // s ≠ ⟨b1, heb1.1.2.1⟩}} (P : GCb1.Walk a1 a2),
                GCb1.Reachable ⟨⟨w, hwC⟩, fun h => hwb1 (congrArg Subtype.val h)⟩ a1 →
                ∃ h1 : a1.1.1 ∈ M2, ∃ h2 : a2.1.1 ∈ M2, (G.induce (M2 : Set (Fin n))).Reachable ⟨a1.1.1, h1⟩ ⟨a2.1.1, h2⟩ := by
              intro a1 a2 P; induction P with
              | @nil q => intro hq; exact ⟨Finset.mem_filter.mpr ⟨q.1.2, q.1.2, q.2, hq⟩, Finset.mem_filter.mpr ⟨q.1.2, q.1.2, q.2, hq⟩, SimpleGraph.Reachable.refl _⟩
              | @cons q1 q2 _ h12 _ ih =>
                intro hq1; obtain ⟨h2, h3, hr⟩ := ih (hq1.trans (SimpleGraph.Adj.reachable h12))
                have h1 : q1.1.1 ∈ M2 := Finset.mem_filter.mpr ⟨q1.1.2, q1.1.2, q1.2, hq1⟩
                exact ⟨h1, h3, (SimpleGraph.Adj.reachable (show (G.induce (M2 : Set (Fin n))).Adj ⟨q1.1.1, h1⟩ ⟨q2.1.1, h2⟩ from h12)).trans hr⟩
            obtain ⟨_, _, hr⟩ := hlift W (SimpleGraph.Reachable.refl _); exact hr
          exact SimpleGraph.Connected.mk fun p q => (hto p).symm.trans (hto q)
        refine ⟨Finset.filter_subset _ _, heb1.1.2.1, hb1M2, ⟨w, hwM2⟩, ⟨y, hyC, hy_notM2, fun h => heby.1.2.2.1 ((h.trans hby_eq_b1.symm) ▸ hyKy)⟩, hM2conn, ?_⟩
        intro v hvM s hsC hvs
        by_cases hsb : s = b1
        · exact Or.inr hsb
        · left; obtain ⟨_, hvC, hvb, hrv⟩ := Finset.mem_filter.mp hvM
          have hsb' : (⟨s, hsC⟩ : {u : Fin n // u ∈ C}) ≠ ⟨b1, heb1.1.2.1⟩ := fun h => hsb (congrArg Subtype.val h)
          exact Finset.mem_filter.mpr ⟨hsC, hsC, hsb', hrv.trans (SimpleGraph.Adj.reachable (show GCb1.Adj ⟨⟨v, hvC⟩, hvb⟩ ⟨⟨s, hsC⟩, hsb'⟩ from hvs))⟩
      obtain ⟨K2, b2, heb2, hK2M2, _⟩ := endblock_exists_in_cutpair hCconn hM2cp
      have hyK2 : y ∉ K2 := fun h => hy_notM2 (hK2M2 h)
      have hK2ne : K2 ≠ K1 := fun h => Finset.disjoint_left.mp hM2_disj_K1 (hK2M2 (h ▸ huxK1)) huxK1
      exact hsecond_eb_closes K2 b2 heb2 hyK2 hK2ne
    -- Now `byv ≠ b1`! Check `2 ≤ d_{C'}(byv)`.
    have hby_deg2 : 2 ≤ (C'.filter fun u => G.Adj byv u).card := by
      have hbyx : byv ≠ x := fun h => Finset.disjoint_left.mp hC_disj2 hxQ2 (h ▸ heby.1.2.1)
      have hbyy : byv ≠ y := fun h => heby.1.2.2.1 (h ▸ hyKy)
      have hd := hdeg byv hbyx hbyy
      have hsub : (Finset.univ.filter fun u => G.Adj byv u) ⊆ (C'.filter fun u => G.Adj byv u) ∪ {y, a} := by
        intro u hu; have hadj := (Finset.mem_filter.mp hu).2
        rcases hCnbr byv heby.1.2.1 u hadj with hC | h1 | h2
        · by_cases huy : u = y
          · exact Finset.mem_union_right _ (huy ▸ Finset.mem_insert_self _ _)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨huy, hC⟩, hadj⟩)
        · exact (hby_noQ1 u h1 hadj).elim
        · rw [hQ2_xa, Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with rfl | rfl
          · exact (hby_nox hadj.symm).elim
          · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hle := le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_le_two _))
      omega
    -- For any `z ∈ C' \ {byv}`, define `Kby z` = component of `C' - z` containing `byv`.
    let Kby : Fin n → Finset (Fin n) := fun z =>
      if hz : z ∈ C' ∧ z ≠ byv then
        C'.filter fun v => ∃ hvC : v ∈ C', ∃ hvz : (⟨v, hvC⟩ : {s : Fin n // s ∈ C'}) ≠ ⟨z, hz.1⟩,
          ((G.induce (C' : Set (Fin n))).induce {s : {t : Fin n // t ∈ C'} | s ≠ ⟨z, hz.1⟩}).Reachable
            ⟨⟨byv, hbyC'⟩, fun h => hz.2 (congrArg Subtype.val h).symm⟩ ⟨⟨v, hvC⟩, hvz⟩
      else ∅
    have hKby_spec : ∀ z (hzC : z ∈ C') (hzby : z ≠ byv),
        byv ∈ Kby z ∧ Kby z ⊆ C' ∧ z ∉ Kby z ∧
        (G.induce ((Kby z) : Set (Fin n))).Connected ∧
        (∀ u ∈ Kby z, ∀ v ∈ C', G.Adj u v → v ∈ Kby z ∨ v = z) := by
      intro z hzC hzby
      have hcond : z ∈ C' ∧ z ≠ byv := ⟨hzC, hzby⟩
      have hdef : Kby z = C'.filter fun v => ∃ hvC : v ∈ C', ∃ hvz : (⟨v, hvC⟩ : {s : Fin n // s ∈ C'}) ≠ ⟨z, hzC⟩,
          ((G.induce (C' : Set (Fin n))).induce {s : {t : Fin n // t ∈ C'} | s ≠ ⟨z, hzC⟩}).Reachable
            ⟨⟨byv, hbyC'⟩, fun h => hzby (congrArg Subtype.val h).symm⟩ ⟨⟨v, hvC⟩, hvz⟩ := dif_pos hcond
      have hbyK : byv ∈ Kby z := hdef ▸ Finset.mem_filter.mpr ⟨hbyC', hbyC', fun h => hzby (congrArg Subtype.val h).symm, SimpleGraph.Reachable.refl _⟩
      have hsub : Kby z ⊆ C' := hdef ▸ Finset.filter_subset _ _
      have hznot : z ∉ Kby z := fun h => by rw [hdef] at h; obtain ⟨_, _, hvz, _⟩ := Finset.mem_filter.mp h; exact hvz rfl
      have hconn : (G.induce ((Kby z) : Set (Fin n))).Connected := by
        haveI : Nonempty {v : Fin n // v ∈ Kby z} := ⟨⟨byv, hbyK⟩⟩
        have hto : ∀ p : {v : Fin n // v ∈ Kby z}, (G.induce ((Kby z) : Set (Fin n))).Reachable ⟨byv, hbyK⟩ p := by
          intro p; have hp2 := (Finset.ext_iff.mp hdef p.1).mp p.2; obtain ⟨_, hpC, hpz, ⟨W⟩⟩ := Finset.mem_filter.mp hp2
          let Gz := (G.induce (C' : Set (Fin n))).induce {s : {t : Fin n // t ∈ C'} | s ≠ ⟨z, hzC⟩}
          have hlift : ∀ {a1 a2 : {s : {u : Fin n // u ∈ C'} // s ≠ ⟨z, hzC⟩}} (P : Gz.Walk a1 a2),
              Gz.Reachable ⟨⟨byv, hbyC'⟩, fun h => hzby (congrArg Subtype.val h).symm⟩ a1 →
              ∃ h1 : a1.1.1 ∈ Kby z, ∃ h2 : a2.1.1 ∈ Kby z, (G.induce ((Kby z) : Set (Fin n))).Reachable ⟨a1.1.1, h1⟩ ⟨a2.1.1, h2⟩ := by
            intro a1 a2 P; induction P with
            | @nil q => intro hq; exact ⟨hdef ▸ Finset.mem_filter.mpr ⟨q.1.2, q.1.2, q.2, hq⟩, hdef ▸ Finset.mem_filter.mpr ⟨q.1.2, q.1.2, q.2, hq⟩, SimpleGraph.Reachable.refl _⟩
            | @cons q1 q2 _ h12 _ ih =>
              intro hq1; obtain ⟨h2, h3, hr⟩ := ih (hq1.trans (SimpleGraph.Adj.reachable h12))
              have h1 : q1.1.1 ∈ Kby z := hdef ▸ Finset.mem_filter.mpr ⟨q1.1.2, q1.1.2, q1.2, hq1⟩
              exact ⟨h1, h3, (SimpleGraph.Adj.reachable (show (G.induce ((Kby z) : Set (Fin n))).Adj ⟨q1.1.1, h1⟩ ⟨q2.1.1, h2⟩ from h12)).trans hr⟩
          obtain ⟨_, _, hr⟩ := hlift W (SimpleGraph.Reachable.refl _); exact hr
        exact SimpleGraph.Connected.mk fun p q => (hto p).symm.trans (hto q)
      refine ⟨hbyK, hsub, hznot, hconn, fun u hu v hvC huv => ?_⟩
      by_cases hvz : v = z
      · exact Or.inr hvz
      · left; rw [hdef] at hu ⊢; obtain ⟨_, huC, huz, hru⟩ := Finset.mem_filter.mp hu
        have hvz' : (⟨v, hvC⟩ : {s : Fin n // s ∈ C'}) ≠ ⟨z, hzC⟩ := fun h => hvz (congrArg Subtype.val h)
        exact Finset.mem_filter.mpr ⟨hvC, hvC, hvz', hru.trans (SimpleGraph.Adj.reachable (show ((G.induce (C' : Set (Fin n))).induce {s : {t : Fin n // t ∈ C'} | s ≠ ⟨z, hzC⟩}).Adj ⟨⟨u, huC⟩, huz⟩ ⟨⟨v, hvC⟩, hvz'⟩ from huv))⟩
    -- Minimize `(Kby z).card` over `fam = {z ∈ C' | z ≠ byv ∧ Disjoint K1 (Kby z)}`!
    let fam : Finset (Fin n) := C'.filter fun z => z ≠ byv ∧ Disjoint K1 (Kby z)
    have hb1_fam : b1 ∈ fam := by
      refine Finset.mem_filter.mpr ⟨hb1C', fun h => hby_eq_b1 h.symm, Finset.disjoint_left.mpr fun u huK1 huKb => ?_⟩
      let Gb1 := (G.induce (C' : Set (Fin n))).induce {s : {t : Fin n // t ∈ C'} | s ≠ ⟨b1, hb1C'⟩}
      have hdef : Kby b1 = C'.filter fun v => ∃ hvC : v ∈ C', ∃ hvz : (⟨v, hvC⟩ : {s : Fin n // s ∈ C'}) ≠ ⟨b1, hb1C'⟩,
          Gb1.Reachable ⟨⟨byv, hbyC'⟩, fun h => hby_eq_b1 (congrArg Subtype.val h)⟩ ⟨⟨v, hvC⟩, hvz⟩ := dif_pos ⟨hb1C', fun h => hby_eq_b1 h.symm⟩
      rw [hdef] at huKb; obtain ⟨_, _, _, ⟨W⟩⟩ := Finset.mem_filter.mp huKb
      have hback : ∀ {p q : {s : {u : Fin n // u ∈ C'} // s ≠ ⟨b1, hb1C'⟩}}
          (P : Gb1.Walk p q), q.1.1 ∈ K1 → p.1.1 ∈ K1 := by
        intro p q P; induction P with
        | nil => exact id
        | @cons p1 p2 _ h12 _ ih =>
          intro hq; exact (heb1.1.2.2.2.2.2.2 p2.1.1 (ih hq) p1.1.1 (hC'sub p1.1.2) h12.symm).resolve_right (fun h => p1.2 (Subtype.ext h))
      exact hbyK1 (hback W huK1)
    obtain ⟨xstar, hxstar_fam, hxstar_min⟩ := Finset.exists_min_image fam (fun z => (Kby z).card) ⟨b1, hb1_fam⟩
    obtain ⟨hxsC', hxs_neby, hK1_disj_Kb⟩ := Finset.mem_filter.mp hxstar_fam
    let Kb := Kby xstar
    obtain ⟨hbyKb, hKbC', hxs_notKb, hKbconn, hKbsep⟩ := hKby_spec xstar hxsC' hxs_neby
    -- `xstar ∉ K1` (else `b1 ∈ Kb` -> `Kby b1 ⊂neq Kb`, contradicting minimality!).
    have hxs_notK1 : xstar ∉ K1 := by
      intro hxsK1
      -- `Kb` is a cut-pair of `C'` with cut-vertex `xstar`, so `∃ u ∈ Kb, G.Adj u xstar`.
      obtain ⟨W⟩ := hC'conn.preconnected ⟨byv, hbyKb |> hKbC'⟩ ⟨xstar, hxsC'⟩
      have hexit : ∀ {p q : {s : Fin n // s ∈ C'}} (P : (G.induce (C' : Set (Fin n))).Walk p q),
          p.1 ∈ Kb → q.1 ∉ Kb → ∃ u ∈ Kb, G.Adj u xstar := by
        intro p q P; induction P with
        | @nil t => intro hp hq; exact (hq hp).elim
        | @cons p1 p2 _ h12 _ ih =>
          intro hp1 hq; by_cases hp2 : p2.1 ∈ Kb
          · exact ih hp2 hq
          · exact ⟨p1.1, hp1, (hKbsep p1.1 hp1 p2.1 p2.2 h12).resolve_left hp2 ▸ h12⟩
      obtain ⟨u, huKb, huxs⟩ := hexit W hbyKb hxs_notKb
      have hub1 : u = b1 := (heb1.1.2.2.2.2.2.2 xstar hxsK1 u (hC'sub (hKbC' huKb)) huxs.symm).resolve_left
        (fun huK1 => Finset.disjoint_left.mp hK1_disj_Kb huK1 huKb)
      have hb1Kb : b1 ∈ Kb := hub1 ▸ huKb
      -- Show `Kby b1 ⊆ Kb` (every vertex in `Kby b1` reaches `byv` in `C' - b1` while avoiding `K1` hence avoiding `xstar`!).
      have hsub : Kby b1 ⊆ Kb := by
        intro v hv
        let Gb1 := (G.induce (C' : Set (Fin n))).induce {s : {t : Fin n // t ∈ C'} | s ≠ ⟨b1, hb1C'⟩}
        have hdef1 : Kby b1 = C'.filter fun s => ∃ hsC : s ∈ C', ∃ hsb : (⟨s, hsC⟩ : {t : Fin n // t ∈ C'}) ≠ ⟨b1, hb1C'⟩,
            Gb1.Reachable ⟨⟨byv, hbyC'⟩, fun h => hby_eq_b1 (congrArg Subtype.val h)⟩ ⟨⟨s, hsC⟩, hsb⟩ := dif_pos ⟨hb1C', fun h => hby_eq_b1 h.symm⟩
        rw [hdef1] at hv; obtain ⟨hvC', _, hvb1, ⟨W1⟩⟩ := Finset.mem_filter.mp hv
        have hwalk : ∀ {p q : {s : {t : Fin n // t ∈ C'} // s ≠ ⟨b1, hb1C'⟩}}
            (P : Gb1.Walk p q), p.1.1 ∈ Kb → q.1.1 ∈ Kb := by
          intro p q P; induction P with
          | nil => exact id
          | @cons p1 p2 _ h12 _ ih =>
            intro hp1; apply ih
            rcases hKbsep p1.1.1 hp1 p2.1.1 p2.1.2 h12 with h | h
            · exact h
            · -- `p2 = xstar ∈ K1`, while `p1 ∈ Kb` (so `p1 ∉ K1`) and `p1 ≠ b1`, contradicting `heb1`!
              exfalso
              rcases heb1.1.2.2.2.2.2.2 xstar hxsK1 p1.1.1 (hC'sub p1.1.2) (h ▸ h12.symm) with hK | hb
              · exact Finset.disjoint_left.mp hK1_disj_Kb hK hp1
              · exact p1.2 (Subtype.ext hb)
        exact hwalk W1 hbyKb
      have hb1_notKb1 : b1 ∉ Kby b1 := (hKby_spec b1 hb1C' (fun h => hby_eq_b1 h.symm)).2.2.1
      have hlt : (Kby b1).card < Kb.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hb1_notKb1 (h ▸ hb1Kb)⟩)
      have hmin := hxstar_min b1 hb1_fam
      dsimp only [Kb] at hlt; omega
    -- Let `Bstar := insert xstar Kb`! Check `3 ≤ Bstar.card`, `Disjoint K1 Bstar`, `Bstar` 2-connected (or second end-block!).
    let Bstar : Finset (Fin n) := insert xstar Kb
    have hBsC : Bstar ⊆ C := Finset.insert_subset_iff.mpr ⟨hC'sub hxsC', hKbC'.trans hC'sub⟩
    have hBs_disj_K1 : Disjoint K1 Bstar := Finset.disjoint_insert_right.mpr ⟨hxs_notK1, hK1_disj_Kb⟩
    have hKb_ge2 : 2 ≤ Kb.card := by
      have hsub : (C'.filter fun u => G.Adj byv u) ⊆ insert xstar (Kb.erase byv) := by
        intro u hu; obtain ⟨huC', hbyu⟩ := Finset.mem_filter.mp hu
        rcases hKbsep byv hbyKb u huC' hbyu with huKb | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hbyu.ne.symm, huKb⟩)
        · exact Finset.mem_insert_self _ _
      have hle := Finset.card_le_card hsub
      have hxs_not_e : xstar ∉ Kb.erase byv := fun h => hxs_notKb (Finset.mem_erase.mp h).2
      rw [Finset.card_insert_of_notMem hxs_not_e, Finset.card_erase_of_mem hbyKb] at hle
      have hpos : 1 ≤ Kb.card := Finset.card_pos.mpr ⟨byv, hbyKb⟩
      dsimp only [Kb] at hle hpos ⊢; omega
    have hBs3 : 3 ≤ Bstar.card := by
      dsimp only [Bstar]
      rw [Finset.card_insert_of_notMem hxs_notKb]
      dsimp only [Kb] at hKb_ge2 ⊢; omega
    have hBs_conn : (G.induce (Bstar : Set (Fin n))).Connected := by
      obtain ⟨W⟩ := hC'conn.preconnected ⟨byv, hbyC'⟩ ⟨xstar, hxsC'⟩
      have hexit : ∀ {p q : {s : Fin n // s ∈ C'}} (P : (G.induce (C' : Set (Fin n))).Walk p q),
          p.1 ∈ Kb → q.1 ∉ Kb → ∃ u ∈ Kb, G.Adj u xstar := by
        intro p q P; induction P with
        | @nil t => intro hp hq; exact (hq hp).elim
        | @cons p1 p2 _ h12 _ ih =>
          intro hp1 hq; by_cases hp2 : p2.1 ∈ Kb
          · exact ih hp2 hq
          · exact ⟨p1.1, hp1, (hKbsep p1.1 hp1 p2.1 p2.2 h12).resolve_left hp2 ▸ h12⟩
      obtain ⟨u0, hu0Kb, hu0xs⟩ := hexit W hbyKb hxs_notKb
      haveI : Nonempty {v : Fin n // v ∈ Bstar} := ⟨⟨xstar, Finset.mem_insert_self _ _⟩⟩
      let homKb : G.induce (Kb : Set (Fin n)) →g G.induce (Bstar : Set (Fin n)) := ⟨fun a => ⟨a.1, Finset.mem_insert_of_mem a.2⟩, fun h => h⟩
      have hto : ∀ v : {s : Fin n // s ∈ Bstar}, (G.induce (Bstar : Set (Fin n))).Reachable v ⟨xstar, Finset.mem_insert_self _ _⟩ := by
        intro v; rcases Finset.mem_insert.mp v.2 with hvx | hvKb
        · have : v = ⟨xstar, Finset.mem_insert_self _ _⟩ := Subtype.ext hvx; rw [this]
        · obtain ⟨W0⟩ := hKbconn.preconnected ⟨v.1, hvKb⟩ ⟨u0, hu0Kb⟩
          have hv_eq : v = homKb ⟨v.1, hvKb⟩ := Subtype.ext rfl
          rw [hv_eq]; exact (W0.map homKb).reachable.trans (SimpleGraph.Adj.reachable (show (G.induce (Bstar : Set (Fin n))).Adj (homKb ⟨u0, hu0Kb⟩) ⟨xstar, Finset.mem_insert_self _ _⟩ from hu0xs))
      exact SimpleGraph.Connected.mk fun a b => (hto a).trans (hto b).symm
    -- Check whether `Bstar` is 2-connected; if NOT, a component of `Bstar - z` gives a second end-block `(K2, b2)` -> DONE!
    by_cases hBs_2c_prop : ∀ z : {v : Fin n // v ∈ Bstar}, ((G.induce (Bstar : Set (Fin n))).induce {s | s ≠ z}).Connected
    · -- `Bstar` IS 2-connected! Construct `Z0 : b1 → xstar` in `C' \ (K1 ∪ Kb)` and `Z1 = edge (byv, y)` -> `hub_close`!
      obtain ⟨W0⟩ := hC'conn.preconnected ⟨b1, hb1C'⟩ ⟨xstar, hxsC'⟩
      let homC' : G.induce (C' : Set (Fin n)) →g G := ⟨Subtype.val, fun h => h⟩
      let homC'C : G.induce (C' : Set (Fin n)) →g G.induce (C : Set (Fin n)) := ⟨fun v => ⟨v.1, hC'sub v.2⟩, fun h => h⟩
      let Z0 : G.Walk b1 xstar := W0.toPath.1.map homC'
      have hZ0p : Z0.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact W0.toPath.2.support_nodup.map Subtype.val_injective
      have hKb_cp' : IsCutPair G C' Kb xstar :=
        ⟨hKbC', hxsC', hxs_notKb, ⟨byv, hbyKb⟩, ⟨ux, hK1C' huxK1, Finset.disjoint_left.mp hK1_disj_Kb huxK1, fun h => hxs_notK1 (h ▸ huxK1)⟩, hKbconn, hKbsep⟩
      have hb1_notKb : b1 ∉ Kb := fun hb1Kb => by
        obtain ⟨u, huK1, hub1⟩ := cutpair_has_edge_to_c hCconn heb1.1
        have huKb : u ∈ Kb := (hKbsep b1 hb1Kb u (hK1C' huK1) hub1.symm).resolve_right (fun h => hxs_notK1 (h ▸ huK1))
        exact Finset.disjoint_left.mp hK1_disj_Kb huK1 huKb
      have hZ0_sup : ∀ z ∈ Z0.support, z ∈ C ∧ z ∉ K1 ∧ (z ∈ Bstar → z = xstar) := by
        intro z hz; rw [SimpleGraph.Walk.support_map, List.mem_map] at hz; obtain ⟨v, hv, rfl⟩ := hz
        have hnotKb : v.1 ∉ Kb := simple_path_avoids_cutpair hKb_cp' W0.toPath.1 W0.toPath.2 hb1_notKb hxs_notKb v hv
        have hnotK1 : v.1 ∉ K1 := by
          let Wc := W0.toPath.1.map homC'C
          have hWcp : Wc.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact W0.toPath.2.support_nodup.map (fun a b h => Subtype.ext (congrArg (fun v : {w : Fin n // w ∈ C} => v.1) h))
          exact simple_path_avoids_cutpair heb1.1 Wc hWcp heb1.1.2.2.1 hxs_notK1 (homC'C v) (SimpleGraph.Walk.support_map homC'C W0.toPath.1 ▸ List.mem_map_of_mem hv)
        refine ⟨hC'sub v.2, hnotK1, fun hBs => (Finset.mem_insert.mp hBs).resolve_right hnotKb⟩
      let Z1 : G.Walk byv y := SimpleGraph.Walk.cons hyby.symm SimpleGraph.Walk.nil
      have hbyy : byv ≠ y := fun h => heby.1.2.2.1 (h ▸ hyKy)
      have hZ1p : Z1.IsPath := SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hbyy])
      have hZ1_sup : ∀ z ∈ Z1.support, z ∈ C ∧ z ∉ K1 ∧ (z ∈ Bstar → z = byv) ∧ z ∉ Z0.support := by
        intro z hz
        simp only [Z1, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with hz | hz
        · rw [hz]; refine ⟨heby.1.2.1, hbyK1, fun _ => rfl, fun hZ => hxs_neby ((hZ0_sup byv hZ).2.2 (Finset.mem_insert_of_mem hbyKb)).symm⟩
        · rw [hz]; refine ⟨hyC, hyK1, fun hBs => ?_, fun hZ => ?_⟩
          · exfalso
            rcases Finset.mem_insert.mp hBs with h1 | h2
            · exact (Finset.mem_erase.mp hxsC').1 h1.symm
            · exact (Finset.mem_erase.mp (hKbC' h2)).1 rfl
          · rw [SimpleGraph.Walk.support_map, List.mem_map] at hZ; obtain ⟨v, _, hvy⟩ := hZ
            exact (Finset.mem_erase.mp v.2).1 hvy
      exact hub_close G col hIH hcol x y a k hk3 hdeg Q1 Q2
        ⟨hxQ2, hyQ1, hyQ2, hdisjQ, hQ2_2, hQ2_Q1, hQ1_col, hQ2_col, hQ_adj, hQ_max⟩ hQ2_xa hxa
        C hC_disj1 hC_disj2 hCnbr K1 b1 heb1.1.1 heb1.1.2.1 heb1.1.2.2.1 heb1.1.2.2.2.1 hyK1 heb1.1.2.2.2.2.2.2
        hK1_2c hK1_noQ1 ⟨ux, huxK1, hxux⟩ hK1_a Bstar xstar byv hBsC hBs3 (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem hbyKb) hxs_neby hBs_disj_K1 ⟨hBs_conn, hBs_2c_prop⟩
        (fun v hv hvx hvby u huC huv => by
          have hvKb : v ∈ Kb := (Finset.mem_insert.mp hv).resolve_left hvx
          have huy : u ≠ y := fun h => hvby (hNy_in_C v (hC'sub (hKbC' hvKb)) (h ▸ huv.symm))
          rcases hKbsep v hvKb u (Finset.mem_erase.mpr ⟨huy, huC⟩) huv with h1 | h2
          · exact Finset.mem_insert_of_mem h1
          · exact h2 ▸ Finset.mem_insert_self _ _)
        (fun v hv hvx _ hvy => (Finset.mem_erase.mp (hKbC' ((Finset.mem_insert.mp hv).resolve_left hvx))).1 hvy)
        Z0 hZ0p hZ0_sup Z1 hZ1p hZ1_sup
    · -- `Bstar` is NOT 2-connected: some `z ∈ Kb` disconnects `Bstar`, yielding either `z ∈ fam` with smaller `Kby` (impossible!) or a second end-block `(K2, b2)` -> DONE!
      push_neg at hBs_2c_prop
      obtain ⟨z, hz_disc⟩ := hBs_2c_prop
      have hzx : z.1 ≠ xstar := fun h => by
        apply hz_disc
        let iso : G.induce (Kb : Set (Fin n)) ≃g (G.induce (Bstar : Set (Fin n))).induce {s | s ≠ z} :=
          { toFun := fun v => ⟨⟨v.1, Finset.mem_insert_of_mem v.2⟩, fun heq => hxs_notKb (by
              have hv : v.1 = xstar := (congrArg Subtype.val heq).trans h
              have hvK : v.1 ∈ Kb := v.2
              rw [hv] at hvK; exact hvK)⟩
            invFun := fun v => ⟨v.1.1, (Finset.mem_insert.mp v.1.2).resolve_left (fun heq => v.2 (Subtype.ext (heq.trans h.symm)))⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := fun {_ _} => Iff.rfl }
        haveI : Nonempty ↑({s : {v : Fin n // v ∈ Bstar} | s ≠ z}) := ⟨iso ⟨byv, hbyKb⟩⟩
        refine SimpleGraph.Connected.mk fun p q => ?_
        obtain ⟨W⟩ := hKbconn.preconnected (iso.symm p) (iso.symm q)
        have h1 : iso (iso.symm p) = p := iso.apply_symm_apply p
        have h2 : iso (iso.symm q) = q := iso.apply_symm_apply q
        rw [← h1, ← h2]; exact (W.map iso.toHom).reachable
      have hzKb : z.1 ∈ Kb := (Finset.mem_insert.mp z.2).resolve_left hzx
      let GBz := (G.induce (Bstar : Set (Fin n))).induce {s | s ≠ z}
      let xs' : {s : {v : Fin n // v ∈ Bstar} // s ≠ z} := ⟨⟨xstar, Finset.mem_insert_self _ _⟩, fun h => hzx (congrArg Subtype.val h).symm⟩
      have hnot_all_xs : ∃ a0 : {s : {v : Fin n // v ∈ Bstar} // s ≠ z}, ¬ GBz.Reachable a0 xs' := by
        by_contra hall; push_neg at hall
        apply hz_disc
        haveI : Nonempty ↑({s : {v : Fin n // v ∈ Bstar} | s ≠ z}) := ⟨xs'⟩
        exact SimpleGraph.Connected.mk fun p q => (hall p).trans (hall q).symm
      obtain ⟨a0, ha0_nr⟩ := hnot_all_xs
      -- Component `M` of `Bstar - z` containing `a0`: `M ⊆ Kb.erase z`, `xstar ∉ M`!
      let M : Finset (Fin n) := Kb.filter fun v => ∃ hvB : v ∈ Bstar, ∃ hvz : (⟨v, hvB⟩ : {s : Fin n // s ∈ Bstar}) ≠ z,
        GBz.Reachable a0 ⟨⟨v, hvB⟩, hvz⟩
      have ha0Kb : a0.1.1 ∈ Kb := (Finset.mem_insert.mp a0.1.2).resolve_left
        (fun h => ha0_nr (by have : a0 = xs' := Subtype.ext (Subtype.ext h); rw [this]))
      have ha0M : a0.1.1 ∈ M := Finset.mem_filter.mpr ⟨ha0Kb, a0.1.2, a0.2, SimpleGraph.Reachable.refl _⟩
      have hMKb : M ⊆ Kb := Finset.filter_subset _ _
      have hzM : z.1 ∉ M := fun h => by obtain ⟨_, _, hvz, _⟩ := Finset.mem_filter.mp h; exact hvz (Subtype.ext rfl)
      have hM_sep_C' : ∀ u ∈ M, ∀ v ∈ C', G.Adj u v → v ∈ M ∨ v = z.1 := by
        intro u huM v hvC' huv
        by_cases hvz : v = z.1
        · exact Or.inr hvz
        · left; obtain ⟨huKb, huB, huz, hru⟩ := Finset.mem_filter.mp huM
          have hvB : v ∈ Bstar := by
            rcases hKbsep u huKb v hvC' huv with h1 | h2
            · exact Finset.mem_insert_of_mem h1
            · exact h2 ▸ Finset.mem_insert_self _ _
          have hvz' : (⟨v, hvB⟩ : {s : Fin n // s ∈ Bstar}) ≠ z := fun h => hvz (congrArg Subtype.val h)
          have hrv : GBz.Reachable a0 ⟨⟨v, hvB⟩, hvz'⟩ :=
            hru.trans (SimpleGraph.Adj.reachable (show GBz.Adj ⟨⟨u, huB⟩, huz⟩ ⟨⟨v, hvB⟩, hvz'⟩ from huv))
          have hvKb : v ∈ Kb := (Finset.mem_insert.mp hvB).resolve_left
            (fun h => ha0_nr (hrv.trans (by have : (⟨⟨v, hvB⟩, hvz'⟩ : {s : {u : Fin n // u ∈ Bstar} // s ≠ z}) = xs' := Subtype.ext (Subtype.ext h); rw [this])))
          exact Finset.mem_filter.mpr ⟨hvKb, hvB, hvz', hrv⟩
      by_cases hbyM : byv ∈ M
      · -- `byv ∈ M` (so `z ≠ byv`): then `Kby z ⊆ M ⊂neq Kb`, contradicting minimality of `xstar`!
        exfalso
        have hz_neby : z.1 ≠ byv := fun h => hzM (h ▸ hbyM)
        have hzC' : z.1 ∈ C' := hKbC' hzKb
        have hKby_sub_M : Kby z.1 ⊆ M := by
          intro v hv
          let Gz' := (G.induce (C' : Set (Fin n))).induce {s : {t : Fin n // t ∈ C'} | s ≠ ⟨z.1, hzC'⟩}
          have hdefz : Kby z.1 = C'.filter fun s => ∃ hsC : s ∈ C', ∃ hsz : (⟨s, hsC⟩ : {t : Fin n // t ∈ C'}) ≠ ⟨z.1, hzC'⟩,
              Gz'.Reachable ⟨⟨byv, hbyC'⟩, fun h => hz_neby (congrArg Subtype.val h).symm⟩ ⟨⟨s, hsC⟩, hsz⟩ := dif_pos ⟨hzC', hz_neby⟩
          rw [hdefz] at hv; obtain ⟨_, _, _, ⟨W⟩⟩ := Finset.mem_filter.mp hv
          have hwalk : ∀ {p q : {s : {t : Fin n // t ∈ C'} // s ≠ ⟨z.1, hzC'⟩}}
              (P : Gz'.Walk p q), p.1.1 ∈ M → q.1.1 ∈ M := by
            intro p q P; induction P with
            | nil => exact id
            | @cons p1 p2 _ h12 _ ih =>
              intro hp1; apply ih
              exact (hM_sep_C' p1.1.1 hp1 p2.1.1 p2.1.2 h12).resolve_right (fun h => p2.2 (Subtype.ext h))
          exact hwalk W hbyM
        have hz_fam : z.1 ∈ fam := Finset.mem_filter.mpr ⟨hzC', hz_neby, Disjoint.mono_right (hKby_sub_M.trans hMKb) hK1_disj_Kb⟩
        have hlt : (Kby z.1).card < Kb.card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hKby_sub_M.trans hMKb, fun h => hzM (hKby_sub_M (h ▸ hzKb))⟩)
        have hmin := hxstar_min z.1 hz_fam
        dsimp only [Kb] at hlt; omega
      · -- `byv ∉ M`: `M` is a cut-pair of `C` disjoint from `K1` and avoiding `y` -> gives a second end-block `(K2, b2)` -> DONE!
        have hMconn : (G.induce (M : Set (Fin n))).Connected := by
          haveI : Nonempty {v : Fin n // v ∈ M} := ⟨⟨a0.1.1, ha0M⟩⟩
          have hto : ∀ p : {v : Fin n // v ∈ M}, (G.induce (M : Set (Fin n))).Reachable ⟨a0.1.1, ha0M⟩ p := by
            intro p; obtain ⟨_, hpB, hpz, ⟨W⟩⟩ := Finset.mem_filter.mp p.2
            have hlift : ∀ {q1 q2 : {s : {u : Fin n // u ∈ Bstar} // s ≠ z}} (P : GBz.Walk q1 q2),
                GBz.Reachable a0 q1 →
                ∃ h1 : q1.1.1 ∈ M, ∃ h2 : q2.1.1 ∈ M, (G.induce (M : Set (Fin n))).Reachable ⟨q1.1.1, h1⟩ ⟨q2.1.1, h2⟩ := by
              intro q1 q2 P; induction P with
              | @nil t =>
                intro ht; have htKb : t.1.1 ∈ Kb := (Finset.mem_insert.mp t.1.2).resolve_left
                  (fun h => ha0_nr (ht.trans (by have : t = xs' := Subtype.ext (Subtype.ext h); rw [this])))
                exact ⟨Finset.mem_filter.mpr ⟨htKb, t.1.2, t.2, ht⟩, Finset.mem_filter.mpr ⟨htKb, t.1.2, t.2, ht⟩, SimpleGraph.Reachable.refl _⟩
              | @cons q1 q2 _ h12 _ ih =>
                intro hq1; obtain ⟨h2, h3, hr⟩ := ih (hq1.trans (SimpleGraph.Adj.reachable h12))
                have hq1Kb : q1.1.1 ∈ Kb := (Finset.mem_insert.mp q1.1.2).resolve_left
                  (fun h => ha0_nr (hq1.trans (by have : q1 = xs' := Subtype.ext (Subtype.ext h); rw [this])))
                have h1 : q1.1.1 ∈ M := Finset.mem_filter.mpr ⟨hq1Kb, q1.1.2, q1.2, hq1⟩
                exact ⟨h1, h3, (SimpleGraph.Adj.reachable (show (G.induce (M : Set (Fin n))).Adj ⟨q1.1.1, h1⟩ ⟨q2.1.1, h2⟩ from h12)).trans hr⟩
            obtain ⟨_, _, hr⟩ := hlift W (SimpleGraph.Reachable.refl _); exact hr
          exact SimpleGraph.Connected.mk fun p q => (hto p).symm.trans (hto q)
        have hMcp : IsCutPair G C M z.1 := by
          refine ⟨hMKb.trans (hKbC'.trans hC'sub), hC'sub (hKbC' hzKb), hzM, ⟨a0.1.1, ha0M⟩,
            ⟨xstar, hC'sub hxsC', fun h => hxs_notKb (hMKb h), hzx.symm⟩, hMconn, ?_⟩
          intro u huM v hvC huv
          have hvy : v ≠ y := fun h => hbyM ((hNy_in_C u (hC'sub (hKbC' (hMKb huM))) (h ▸ huv.symm)) ▸ huM)
          exact hM_sep_C' u huM v (Finset.mem_erase.mpr ⟨hvy, hvC⟩) huv
        obtain ⟨K2, b2, heb2, hK2M, _⟩ := endblock_exists_in_cutpair hCconn hMcp
        have hyK2 : y ∉ K2 := fun h => (Finset.mem_erase.mp (hKbC' (hMKb (hK2M h)))).1 rfl
        have hK2ne : K2 ≠ K1 := fun h => Finset.disjoint_left.mp hK1_disj_Kb huxK1 (hMKb (hK2M (h ▸ huxK1)))
        exact hsecond_eb_closes K2 b2 heb2 hyK2 hK2ne
  · -- Case A: `2 ≤ Ky.card` -> `Bstar := insert byv Ky` is 2-connected -> direct `hub_close`!
    have hKy2 : 2 ≤ Ky.card := by have := Finset.card_pos.mpr heby.1.2.2.2.1; omega
    have hBs_2c : (G.induce ((insert byv Ky : Finset (Fin n)) : Set (Fin n))).Connected ∧
        ∀ z : {v : Fin n // v ∈ insert byv Ky},
          ((G.induce ((insert byv Ky : Finset (Fin n)) : Set (Fin n))).induce {u | u ≠ z}).Connected :=
      (endblock_two_conn_or_singleton hCconn heby).resolve_left hKy1
    let Bstar : Finset (Fin n) := insert byv Ky
    have hBsC : Bstar ⊆ C := Finset.insert_subset_iff.mpr ⟨heby.1.2.1, heby.1.1⟩
    have hBs3 : 3 ≤ Bstar.card := by rw [Finset.card_insert_of_notMem heby.1.2.2.1]; omega
    have hBs_disj_K1 : Disjoint K1 Bstar := Finset.disjoint_insert_right.mpr ⟨hbyK1, hK1_disj_Ky⟩
    obtain ⟨W0⟩ := hCconn.preconnected ⟨b1, heb1.1.2.1⟩ ⟨byv, heby.1.2.1⟩
    let homC : G.induce (C : Set (Fin n)) →g G := ⟨Subtype.val, fun h => h⟩
    let Z0 : G.Walk b1 byv := W0.toPath.1.map homC
    have hZ0p : Z0.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact W0.toPath.2.support_nodup.map Subtype.val_injective
    have hb1_notKy : b1 ∉ Ky := by
      rcases hb1_loc with hbM | hby
      · exact Finset.disjoint_left.mp hM0_disj_Ky hbM
      · exact hby ▸ heby.1.2.2.1
    have hZ0_sup : ∀ z ∈ Z0.support, z ∈ C ∧ z ∉ K1 ∧ (z ∈ Bstar → z = byv) := by
      intro z hz; rw [SimpleGraph.Walk.support_map, List.mem_map] at hz; obtain ⟨v, hv, rfl⟩ := hz
      have hnotK1 : v.1 ∉ K1 := simple_path_avoids_cutpair heb1.1 W0.toPath.1 W0.toPath.2 heb1.1.2.2.1 hbyK1 v hv
      have hnotKy : v.1 ∉ Ky := simple_path_avoids_cutpair heby.1 W0.toPath.1 W0.toPath.2 hb1_notKy heby.1.2.2.1 v hv
      exact ⟨v.2, hnotK1, fun hBs => (Finset.mem_insert.mp hBs).resolve_right hnotKy⟩
    exact hub_close G col hIH hcol x y a k hk3 hdeg Q1 Q2
      ⟨hxQ2, hyQ1, hyQ2, hdisjQ, hQ2_2, hQ2_Q1, hQ1_col, hQ2_col, hQ_adj, hQ_max⟩ hQ2_xa hxa
      C hC_disj1 hC_disj2 hCnbr K1 b1 heb1.1.1 heb1.1.2.1 heb1.1.2.2.1 heb1.1.2.2.2.1 hyK1 heb1.1.2.2.2.2.2.2
      hK1_2c hK1_noQ1 hK1_x hK1_a Bstar byv y hBsC hBs3 (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hyKy)
      (fun h => heby.1.2.2.1 (h ▸ hyKy)) hBs_disj_K1 hBs_2c
      (fun v hv hvby _ u huC huv => by
        rcases heby.1.2.2.2.2.2.2 v ((Finset.mem_insert.mp hv).resolve_left hvby) u huC huv with h1 | h2
        · exact Finset.mem_insert_of_mem h1
        · exact h2 ▸ Finset.mem_insert_self _ _)
      (fun _ _ _ hvy => hvy)
      Z0 hZ0p hZ0_sup SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil
      (fun z hz => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
        rw [hz]
        refine ⟨hyC, hyK1, fun _ => rfl, fun hZ => ?_⟩
        exact heby.1.2.2.1 (((hZ0_sup y hZ).2.2 (Finset.mem_insert_of_mem hyKy)) ▸ hyKy))

end Erdos556BipGHLMH3

open SimpleGraph Finset Erdos556BipGHLMH3 in
open scoped Classical in
theorem OMA.solution :
    OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro n G col hn4 hIH hcol x y hxy hnadj hdxdy hG2c k hk hdeg Q1 Q2 hQ hy_out
  obtain ⟨hxQ2, hyQ1, hyQ2, hdisjQ, hQ2_2, hQ2_Q1, hQ1_col, hQ2_col, hQ_adj, hQ_max⟩ := hQ
  have hQ_core : Erdos556BipGHLMH3.IsMaxCore G col x y Q1 Q2 :=
    ⟨hxQ2, hyQ1, hyQ2, hdisjQ, hQ2_2, hQ2_Q1, hQ1_col, hQ2_col, hQ_adj, hQ_max⟩
  -- Build `C` = the connected component of `G - (Q1 ∪ Q2)` containing `y` (`|C| >= 2`).
  let U : Finset (Fin n) := Finset.univ \ (Q1 ∪ Q2)
  have hyU : y ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hyQ1, hyQ2]⟩
  let GU := G.induce (U : Set (Fin n))
  let C : Finset (Fin n) := U.filter fun v => ∃ hv : v ∈ U, GU.Reachable ⟨y, hyU⟩ ⟨v, hv⟩
  have hyC : y ∈ C := Finset.mem_filter.mpr ⟨hyU, hyU, SimpleGraph.Reachable.refl _⟩
  have hCU : C ⊆ U := Finset.filter_subset _ _
  have hC_disj1 : Disjoint Q1 C := Finset.disjoint_left.mpr fun v hv1 hvC =>
    (Finset.mem_sdiff.mp (hCU hvC)).2 (Finset.mem_union_left _ hv1)
  have hC_disj2 : Disjoint Q2 C := Finset.disjoint_left.mpr fun v hv2 hvC =>
    (Finset.mem_sdiff.mp (hCU hvC)).2 (Finset.mem_union_right _ hv2)
  have hCnbr : ∀ v ∈ C, ∀ w : Fin n, G.Adj v w → w ∈ C ∨ w ∈ Q1 ∨ w ∈ Q2 := by
    intro v hvC w hvw
    by_cases hwU : w ∈ U
    · left; obtain ⟨_, hvU, hrv⟩ := Finset.mem_filter.mp hvC
      exact Finset.mem_filter.mpr ⟨hwU, hwU, hrv.trans (SimpleGraph.Adj.reachable (show GU.Adj ⟨v, hvU⟩ ⟨w, hwU⟩ from hvw))⟩
    · have hwQ : w ∈ Q1 ∪ Q2 := by by_contra hnot; exact hwU (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
      rcases Finset.mem_union.mp hwQ with h1 | h2
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
  have hCconn : (G.induce (C : Set (Fin n))).Connected := by
    haveI : Nonempty {v : Fin n // v ∈ C} := ⟨⟨y, hyC⟩⟩
    have hto : ∀ v : {w : Fin n // w ∈ C}, (G.induce (C : Set (Fin n))).Reachable ⟨y, hyC⟩ v := by
      intro v; obtain ⟨_, hvU, ⟨W⟩⟩ := Finset.mem_filter.mp v.2
      have hlift : ∀ {p q : {w : Fin n // w ∈ U}} (P : GU.Walk p q),
          GU.Reachable ⟨y, hyU⟩ p →
          ∃ hp : p.1 ∈ C, ∃ hq : q.1 ∈ C, (G.induce (C : Set (Fin n))).Reachable ⟨p.1, hp⟩ ⟨q.1, hq⟩ := by
        intro p q P; induction P with
        | @nil t => intro ht; exact ⟨Finset.mem_filter.mpr ⟨t.2, t.2, ht⟩, Finset.mem_filter.mpr ⟨t.2, t.2, ht⟩, SimpleGraph.Reachable.refl _⟩
        | @cons p1 p2 _ h12 _ ih =>
          intro hp1; obtain ⟨h2, h3, hr⟩ := ih (hp1.trans (SimpleGraph.Adj.reachable h12))
          have h1 : p1.1 ∈ C := Finset.mem_filter.mpr ⟨p1.2, p1.2, hp1⟩
          exact ⟨h1, h3, (SimpleGraph.Adj.reachable (show (G.induce (C : Set (Fin n))).Adj ⟨p1.1, h1⟩ ⟨p2.1, h2⟩ from h12)).trans hr⟩
      obtain ⟨_, _, hr⟩ := hlift W (SimpleGraph.Reachable.refl _); exact hr
    exact SimpleGraph.Connected.mk fun u v => (hto u).symm.trans (hto v)
  have hC2 : 2 ≤ C.card := by
    obtain ⟨w0, hyw0, hw0Q1, hw0Q2⟩ := hy_out
    have hw0U : w0 ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hw0Q1, hw0Q2]⟩
    have hw0C : w0 ∈ C := Finset.mem_filter.mpr ⟨hw0U, hw0U, SimpleGraph.Adj.reachable (show GU.Adj ⟨y, hyU⟩ ⟨w0, hw0U⟩ from hyw0)⟩
    exact Finset.one_lt_card.mpr ⟨y, hyC, w0, hw0C, hyw0.ne⟩
  -- Step 1: No vertex in `C - y` has degree 1 in `C`.
  rcases step1_no_deg1 G col hcol x y k hk hdeg Q1 Q2 hQ_core C hyC hC_disj1 hC_disj2 hCconn hCnbr with hdone | hC_deg2
  · exact hdone
  -- Extract at least ONE feasible block `(B_int, b)` of `C` with a path `R : b → y` in `C \ B_int`!
  have hfeas_ex : ∃ (B_int : Finset (Fin n)) (b : Fin n),
      B_int ⊆ C ∧ b ∈ C ∧ b ∉ B_int ∧ B_int.Nonempty ∧ y ∉ B_int ∧
      (∀ u ∈ B_int, ∀ w ∈ C, G.Adj u w → w ∈ B_int ∨ w = b) ∧
      ((G.induce ((insert b B_int : Finset (Fin n)) : Set (Fin n))).Connected ∧
        ∀ z : {v : Fin n // v ∈ insert b B_int},
          ((G.induce ((insert b B_int : Finset (Fin n)) : Set (Fin n))).induce {w | w ≠ z}).Connected) ∧
      (∃ R : G.Walk b y, R.IsPath ∧ ∀ z ∈ R.support, z ∈ C ∧ z ∉ B_int) := by
    by_cases hC2c : ∀ z : {v : Fin n // v ∈ C}, ((G.induce (C : Set (Fin n))).induce {w | w ≠ z}).Connected
    · -- `C` is 2-connected: `(C.erase y, y)` is feasible with `R = nil`!
      have hCe_eq : insert y (C.erase y) = C := Finset.insert_erase hyC
      have hCe_ne : (C.erase y).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hyC]; omega)
      refine ⟨C.erase y, y, Finset.erase_subset _ _, hyC, Finset.notMem_erase _ _, hCe_ne, Finset.notMem_erase _ _,
        fun u _ w hwC _ => by
          by_cases hwy : w = y
          · exact Or.inr hwy
          · exact Or.inl (Finset.mem_erase.mpr ⟨hwy, hwC⟩),
        by rw [hCe_eq]; exact ⟨hCconn, hC2c⟩,
        SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, fun z hz => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
          exact ⟨hz ▸ hyC, hz ▸ Finset.notMem_erase _ _⟩⟩
    · -- `C` is NOT 2-connected: pick a cut-vertex `z` and a component `K0` of `C - z` avoiding `y`, then an end-block `(K, b)` inside `K0`!
      push_neg at hC2c
      obtain ⟨z, hz_disc⟩ := hC2c
      let GCz := (G.induce (C : Set (Fin n))).induce {w | w ≠ z}
      have hr0_ex : ∃ u0 : {w : {v : Fin n // v ∈ C} // w ≠ z},
          u0.1.1 ≠ y ∧ ∀ hyz : (⟨y, hyC⟩ : {v : Fin n // v ∈ C}) ≠ z, ¬ GCz.Reachable u0 ⟨⟨y, hyC⟩, hyz⟩ := by
        by_cases hzy : z.1 = y
        · obtain ⟨u0, hu0C, hu0y⟩ := Finset.exists_mem_ne (by omega : 1 < C.card) y
          have hu0z : (⟨u0, hu0C⟩ : {v : Fin n // v ∈ C}) ≠ z := fun h => hu0y ((congrArg Subtype.val h).trans hzy)
          exact ⟨⟨⟨u0, hu0C⟩, hu0z⟩, hu0y, fun hyz => (hyz (Subtype.ext hzy.symm)).elim⟩
        · have hyz : (⟨y, hyC⟩ : {v : Fin n // v ∈ C}) ≠ z := fun h => hzy (congrArg Subtype.val h).symm
          by_contra hall; push_neg at hall
          apply hz_disc
          haveI : Nonempty ↑({w : {v : Fin n // v ∈ C} | w ≠ z}) := ⟨⟨⟨y, hyC⟩, hyz⟩⟩
          have hto : ∀ a : {w : {v : Fin n // v ∈ C} // w ≠ z}, GCz.Reachable a ⟨⟨y, hyC⟩, hyz⟩ := by
            intro a; by_cases hay : a.1.1 = y
            · have : a = ⟨⟨y, hyC⟩, hyz⟩ := Subtype.ext (Subtype.ext hay); rw [this]
            · obtain ⟨_, hr⟩ := hall a hay; exact hr
          exact SimpleGraph.Connected.mk fun a b => (hto a).trans (hto b).symm
      obtain ⟨u0, hu0y, hu0_nr⟩ := hr0_ex
      let K0 : Finset (Fin n) := C.filter fun v => ∃ hvC : v ∈ C, ∃ hvz : (⟨v, hvC⟩ : {s : Fin n // s ∈ C}) ≠ z,
        GCz.Reachable u0 ⟨⟨v, hvC⟩, hvz⟩
      have hu0K0 : u0.1.1 ∈ K0 := Finset.mem_filter.mpr ⟨u0.1.2, u0.1.2, u0.2, SimpleGraph.Reachable.refl _⟩
      have hyK0 : y ∉ K0 := fun hy => by
        obtain ⟨_, _, hyz, hr⟩ := Finset.mem_filter.mp hy; exact hu0_nr hyz hr
      have hzK0 : z.1 ∉ K0 := fun hz => by obtain ⟨_, _, hvz, _⟩ := Finset.mem_filter.mp hz; exact hvz (Subtype.ext rfl)
      have hK0_wit : ∃ r ∈ C, r ∉ K0 ∧ r ≠ z.1 := by
        by_cases hzy : z.1 = y
        · -- `z = y`: since `GCz` is disconnected, pick `r` not reachable from `u0` in `GCz`!
          by_contra hall; push_neg at hall
          apply hz_disc
          haveI : Nonempty ↑({w : {v : Fin n // v ∈ C} | w ≠ z}) := ⟨u0⟩
          have hto : ∀ a : {w : {v : Fin n // v ∈ C} // w ≠ z}, GCz.Reachable u0 a := by
            intro a
            have haK0 : a.1.1 ∈ K0 := by
              by_contra ha; exact a.2 (Subtype.ext (hall a.1.1 a.1.2 ha))
            obtain ⟨_, _, _, hr⟩ := Finset.mem_filter.mp haK0; exact hr
          exact SimpleGraph.Connected.mk fun a b => (hto a).symm.trans (hto b)
        · exact ⟨y, hyC, hyK0, fun h => hzy h.symm⟩
      have hK0conn : (G.induce (K0 : Set (Fin n))).Connected := by
        haveI : Nonempty {v : Fin n // v ∈ K0} := ⟨⟨u0.1.1, hu0K0⟩⟩
        have hto : ∀ p : {v : Fin n // v ∈ K0}, (G.induce (K0 : Set (Fin n))).Reachable ⟨u0.1.1, hu0K0⟩ p := by
          intro p; obtain ⟨_, hpC, hpz, ⟨W⟩⟩ := Finset.mem_filter.mp p.2
          have hlift : ∀ {a1 a2 : {w : {v : Fin n // v ∈ C} // w ≠ z}} (P : GCz.Walk a1 a2),
              GCz.Reachable u0 a1 →
              ∃ h1 : a1.1.1 ∈ K0, ∃ h2 : a2.1.1 ∈ K0, (G.induce (K0 : Set (Fin n))).Reachable ⟨a1.1.1, h1⟩ ⟨a2.1.1, h2⟩ := by
            intro a1 a2 P; induction P with
            | @nil q => intro hq; exact ⟨Finset.mem_filter.mpr ⟨q.1.2, q.1.2, q.2, hq⟩, Finset.mem_filter.mpr ⟨q.1.2, q.1.2, q.2, hq⟩, SimpleGraph.Reachable.refl _⟩
            | @cons q1 q2 _ h12 _ ih =>
              intro hq1; obtain ⟨h2, h3, hr⟩ := ih (hq1.trans (SimpleGraph.Adj.reachable h12))
              have h1 : q1.1.1 ∈ K0 := Finset.mem_filter.mpr ⟨q1.1.2, q1.1.2, q1.2, hq1⟩
              exact ⟨h1, h3, (SimpleGraph.Adj.reachable (show (G.induce (K0 : Set (Fin n))).Adj ⟨q1.1.1, h1⟩ ⟨q2.1.1, h2⟩ from h12)).trans hr⟩
          obtain ⟨_, _, hr⟩ := hlift W (SimpleGraph.Reachable.refl _); exact hr
        exact SimpleGraph.Connected.mk fun p q => (hto p).symm.trans (hto q)
      have hK0cp : IsCutPair G C K0 z.1 := by
        refine ⟨Finset.filter_subset _ _, z.2, hzK0, ⟨u0.1.1, hu0K0⟩, hK0_wit, hK0conn, ?_⟩
        intro v hv s hsC hvs
        by_cases hsz : s = z.1
        · exact Or.inr hsz
        · left; obtain ⟨_, hvC, hvz, hrv⟩ := Finset.mem_filter.mp hv
          have hsz' : (⟨s, hsC⟩ : {w : Fin n // w ∈ C}) ≠ z := fun h => hsz (congrArg Subtype.val h)
          exact Finset.mem_filter.mpr ⟨hsC, hsC, hsz', hrv.trans (SimpleGraph.Adj.reachable (show GCz.Adj ⟨⟨v, hvC⟩, hvz⟩ ⟨⟨s, hsC⟩, hsz'⟩ from hvs))⟩
      obtain ⟨K, b, heb, hKK0, _⟩ := endblock_exists_in_cutpair hCconn hK0cp
      have hyK : y ∉ K := fun h => hyK0 (hKK0 h)
      have hK2c : (G.induce ((insert b K : Finset (Fin n)) : Set (Fin n))).Connected ∧
          ∀ s : {v : Fin n // v ∈ insert b K},
            ((G.induce ((insert b K : Finset (Fin n)) : Set (Fin n))).induce {w | w ≠ s}).Connected := by
        rcases endblock_two_conn_or_singleton hCconn heb with h1 | h2
        · exfalso; obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
          have hvK : v ∈ K := hv ▸ Finset.mem_singleton_self _
          have hsub : (C.filter fun u => G.Adj v u) ⊆ {b} := by
            intro u hu; obtain ⟨huC, hvu⟩ := Finset.mem_filter.mp hu
            rcases heb.1.2.2.2.2.2.2 v hvK u huC hvu with huK | rfl
            · exact (hvu.ne (Finset.mem_singleton.mp (hv ▸ huK)).symm).elim
            · exact Finset.mem_singleton_self _
          have hle := Finset.card_le_card hsub; rw [Finset.card_singleton] at hle
          have := hC_deg2 v (heb.1.1 hvK) (fun h => hyK (h ▸ hvK)); omega
        · exact h2
      obtain ⟨W⟩ := hCconn.preconnected ⟨b, heb.1.2.1⟩ ⟨y, hyC⟩
      let homC : G.induce (C : Set (Fin n)) →g G := ⟨Subtype.val, fun h => h⟩
      let R : G.Walk b y := W.toPath.1.map homC
      have hRp : R.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact W.toPath.2.support_nodup.map Subtype.val_injective
      have hR_sup : ∀ s ∈ R.support, s ∈ C ∧ s ∉ K := by
        intro s hs; rw [SimpleGraph.Walk.support_map, List.mem_map] at hs; obtain ⟨v, hv, rfl⟩ := hs
        exact ⟨v.2, simple_path_avoids_cutpair heb.1 W.toPath.1 W.toPath.2 heb.1.2.2.1 hyK v hv⟩
      exact ⟨K, b, heb.1.1, heb.1.2.1, heb.1.2.2.1, heb.1.2.2.2.1, hyK, heb.1.2.2.2.2.2.2, hK2c, R, hRp, hR_sup⟩
  obtain ⟨B_int, b, hBC, hbC, hbB, hBne, hyB, hBsep, hB2c, R, hRp, hR_sup⟩ := hfeas_ex
  -- Step 2: Apply `step2_feasible_block` to `(B_int, b)` -> gives `Q2 = {x, a}` (`s = 1`) and `B_int` touches both `x, a`!
  rcases step2_feasible_block G col hIH hcol x y hG2c k hk hdeg Q1 Q2 hQ_core C hC_disj1 hC_disj2 hCnbr
      B_int b hBC hbC hbB hBne hyB hBsep hB2c R hRp hR_sup with hdone | ⟨hQ2_2eq, hBnoQ1, ⟨ux, huxB, huxx⟩, hQ2e⟩
  · exact hdone
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hxQ2]; omega : (Q2.erase x).card = 1)
  have hae : a ∈ Q2.erase x := ha_eq ▸ Finset.mem_singleton_self _
  have hxa : x ≠ a := (Finset.mem_erase.mp hae).1.symm
  have haQ2 : a ∈ Q2 := (Finset.mem_erase.mp hae).2
  have hQ2_xa : Q2 = {x, a} := by
    rw [← Finset.insert_erase hxQ2, ha_eq]
  obtain ⟨ua, huaB, huaa⟩ := hQ2e a hae
  -- Split into Case 1 (`N_G(C - y) ∩ Q1 = ∅`) vs Case 2 (`N_G(C - y) ∩ Q1 ≠ ∅`)!
  by_cases hCase1 : ∀ v ∈ C, v ≠ y → ∀ q ∈ Q1, ¬ G.Adj v q
  · exact case1_no_Q1_nbr G col hIH hcol x y a hG2c k hk hdeg Q1 Q2 hQ_core hQ2_xa hxa C hyC hC2
      hC_disj1 hC_disj2 hCnbr hCase1 B_int b hBC hbC hbB hBne hyB hBsep hB2c ⟨ua, huaB, huaa.symm⟩ R hRp hR_sup
  · -- Case 2: `∃ w ∈ C, w ≠ y ∧ ∃ c ∈ Q1, G.Adj w c`!
    push_neg at hCase1
    obtain ⟨w, hwC, hwy, c, hcQ1, hwc⟩ := hCase1
    by_cases hk2 : k = 2
    · -- Direct self-contained closure for Case 2, `k = 2`!
      subst hk2
      obtain ⟨c', hc'e⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hcQ1]; omega : 0 < (Q1.erase c).card)
      have hcc' : c' ≠ c := (Finset.mem_erase.mp hc'e).1
      have hc'Q1 : c' ∈ Q1 := (Finset.mem_erase.mp hc'e).2
      obtain ⟨W⟩ := hCconn.preconnected ⟨w, hwC⟩ ⟨y, hyC⟩
      let homC : G.induce (C : Set (Fin n)) →g G := ⟨Subtype.val, fun h => h⟩
      let Pwy : G.Walk w y := W.toPath.1.map homC
      have hPwyp : Pwy.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact W.toPath.2.support_nodup.map Subtype.val_injective
      have hPwyC : ∀ z ∈ Pwy.support, z ∈ C := fun z hz => by rw [SimpleGraph.Walk.support_map, List.mem_map] at hz; obtain ⟨v, _, rfl⟩ := hz; exact v.2
      have hx_notP : x ∉ Pwy.support := fun h => Finset.disjoint_left.mp hC_disj2 hxQ2 (hPwyC x h)
      have ha_notP : a ∉ Pwy.support := fun h => Finset.disjoint_left.mp hC_disj2 haQ2 (hPwyC a h)
      have hc_notP : c ∉ Pwy.support := fun h => Finset.disjoint_left.mp hC_disj1 hcQ1 (hPwyC c h)
      have hc'_notP : c' ∉ Pwy.support := fun h => Finset.disjoint_left.mp hC_disj1 hc'Q1 (hPwyC c' h)
      have hcx : c ≠ x := fun h => Finset.disjoint_left.mp hdisjQ hcQ1 (h ▸ hxQ2)
      have hca : c ≠ a := fun h => Finset.disjoint_left.mp hdisjQ hcQ1 (h ▸ haQ2)
      have hc'x : c' ≠ x := fun h => Finset.disjoint_left.mp hdisjQ hc'Q1 (h ▸ hxQ2)
      have hc'a : c' ≠ a := fun h => Finset.disjoint_left.mp hdisjQ hc'Q1 (h ▸ haQ2)
      refine ⟨Pwy.length + 2, by omega, fun j hj => ?_⟩
      by_cases hj0 : j = 0
      · subst hj0
        let P1 : G.Walk x y := SimpleGraph.Walk.cons (hQ_adj c hcQ1 x hxQ2).symm (SimpleGraph.Walk.cons hwc.symm Pwy)
        refine ⟨P1, SimpleGraph.Walk.IsPath.cons (SimpleGraph.Walk.IsPath.cons hPwyp hc_notP)
          (by rw [SimpleGraph.Walk.support_cons, List.mem_cons]; push_neg; exact ⟨hcx.symm, hx_notP⟩), by simp [P1]⟩
      · have hj1 : j = 1 := by omega
        subst hj1
        let P2 : G.Walk x y := SimpleGraph.Walk.cons (hQ_adj c' hc'Q1 x hxQ2).symm
          (SimpleGraph.Walk.cons (hQ_adj c' hc'Q1 a haQ2)
            (SimpleGraph.Walk.cons (hQ_adj c hcQ1 a haQ2).symm
              (SimpleGraph.Walk.cons hwc.symm Pwy)))
        have h1 : (SimpleGraph.Walk.cons hwc.symm Pwy).IsPath := SimpleGraph.Walk.IsPath.cons hPwyp hc_notP
        have h2 : (SimpleGraph.Walk.cons (hQ_adj c hcQ1 a haQ2).symm (SimpleGraph.Walk.cons hwc.symm Pwy)).IsPath :=
          SimpleGraph.Walk.IsPath.cons h1 (by rw [SimpleGraph.Walk.support_cons, List.mem_cons]; push_neg; exact ⟨hca.symm, ha_notP⟩)
        have h3 : (SimpleGraph.Walk.cons (hQ_adj c' hc'Q1 a haQ2) (SimpleGraph.Walk.cons (hQ_adj c hcQ1 a haQ2).symm (SimpleGraph.Walk.cons hwc.symm Pwy))).IsPath :=
          SimpleGraph.Walk.IsPath.cons h2 (by simp [SimpleGraph.Walk.support_cons, hc'a, hcc', hc'_notP])
        refine ⟨P2, SimpleGraph.Walk.IsPath.cons h3 (by simp [SimpleGraph.Walk.support_cons, hc'x.symm, hxa, hcx.symm, hx_notP]), by simp [P2]⟩
    · -- Case 2, `k >= 3`: if `C` is 2-connected, `step2_feasible_block` on `(C.erase y, y)` either finishes or contradicts `G.Adj w c`!
      have hk3 : 3 ≤ k := by omega
      by_cases hC2c : ∀ z : {v : Fin n // v ∈ C}, ((G.induce (C : Set (Fin n))).induce {u | u ≠ z}).Connected
      · have hCe_eq : insert y (C.erase y) = C := Finset.insert_erase hyC
        have hCe_ne : (C.erase y).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hyC]; omega)
        rcases step2_feasible_block G col hIH hcol x y hG2c k hk hdeg Q1 Q2 hQ_core C hC_disj1 hC_disj2 hCnbr
            (C.erase y) y (Finset.erase_subset _ _) hyC (Finset.notMem_erase _ _) hCe_ne (Finset.notMem_erase _ _)
            (fun u _ v hvC _ => by
              by_cases hvy : v = y
              · exact Or.inr hvy
              · exact Or.inl (Finset.mem_erase.mpr ⟨hvy, hvC⟩))
            (by rw [hCe_eq]; exact ⟨hCconn, hC2c⟩)
            SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil (fun z hz => by
              simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
              exact ⟨hz ▸ hyC, hz ▸ Finset.notMem_erase _ _⟩) with hdone | ⟨_, hnoQ1, _, _⟩
        · exact hdone
        · exact (hnoQ1 w (Finset.mem_erase.mpr ⟨hwy, hwC⟩) c hcQ1 hwc).elim
      · push_neg at hC2c
        -- Split on Branch 2a (`∀ K b, IsEndBlock G C K b → y ∉ K`) vs Branch 2b/2c (`∃ Ky byv, IsEndBlock G C Ky byv ∧ y ∈ Ky`)!
        by_cases hy_eb : ∃ Ky byv, IsEndBlock G C Ky byv ∧ y ∈ Ky
        · obtain ⟨Ky, byv, heby, hyKy⟩ := hy_eb
          exact case2_branch2bc G col hIH hcol x y a w c hnadj hdxdy hG2c k hk3 hdeg Q1 Q2 hQ_core hQ2_xa hxa
            C hyC hwC hwy hC_disj1 hC_disj2 hCconn hCnbr hC_deg2 hcQ1 hwc Ky byv heby hyKy
        · push_neg at hy_eb
          exact case2_branch2a G col hIH hcol x y a w c hG2c k hk3 hdeg Q1 Q2 hQ_core hQ2_xa hxa
            C hyC hwC hwy hC_disj1 hC_disj2 hCconn hC2c hCnbr hC_deg2 hcQ1 hwc hy_eb
