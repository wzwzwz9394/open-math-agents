import OMAReductions.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of the internally 6-connected core of the Four Color Theorem
(`arxiv-1809.05975.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2`).

* `H1` (triangulation): in a 5-connected edge-maximal graph with no `K_5` and no `K_(3,3)` minor,
  every edge is in at least two triangles.
* `H2` (Birkhoff 1913): a smallest graph that is not 4-colorable has no Birkhoff diamond (four
  vertices of degree five in two triangles that share an edge, inside a 6-ring).
* `H3`: the rest of the core. The graph is now a triangulation (every edge is in exactly two
  triangles) and has no Birkhoff diamond. This is still the deep part of the Four Color Theorem.

This file proves the upper bound (`at_most_two`): three common neighbors of adjacent `v`, `x` and
the rest of the graph give a `K_(3,3)` minor, by 5-connectivity.
-/

namespace OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph
open OMA.S_arxiv_1809_05975

private def HasBipartiteMinor {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (A B : Fin 3 → Set V),
    (∀ i, (A i).Nonempty ∧ (G.induce (A i)).Connected) ∧
    (∀ j, (B j).Nonempty ∧ (G.induce (B j)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i j, Disjoint (A i) (B j)) ∧
    (∀ i j, ∃ u ∈ A i, ∃ v ∈ B j, G.Adj u v)

private def Admissible {V : Type} (G : SimpleGraph V) : Prop :=
  ¬ HasCompleteMinor G 5 ∧ ¬ HasBipartiteMinor G

private def E {V : Type} (G : SimpleGraph V) (P Q : Set V) : Prop := ∃ u ∈ P, ∃ v ∈ Q, G.Adj u v

lemma E.symm {V : Type} {G : SimpleGraph V} {P Q : Set V} (h : E G P Q) : E G Q P := by
  obtain ⟨u, hu, v, hv, e⟩ := h
  exact ⟨v, hv, u, hu, e.symm⟩

lemma E.mono {V : Type} {G : SimpleGraph V} {P Q P' Q' : Set V} (h : E G P Q)
    (h1 : P ⊆ P') (h2 : Q ⊆ Q') : E G P' Q' := by
  obtain ⟨u, hu, v, hv, e⟩ := h
  exact ⟨u, h1 hu, v, h2 hv, e⟩

lemma conn_of_root {V : Type} {G : SimpleGraph V} {S : Set V}
    (r : V) (hr : r ∈ S)
    (h : ∀ x : V, (hx : x ∈ S) → (G.induce S).Reachable ⟨r, hr⟩ ⟨x, hx⟩) :
    (G.induce S).Connected := by
  haveI : Nonempty S := ⟨⟨r, hr⟩⟩
  exact ⟨fun a b => (h a.1 a.2).symm.trans (h b.1 b.2)⟩

lemma conn_singleton {V : Type} (G : SimpleGraph V) (v : V) :
    (G.induce ({v} : Set V)).Connected := by
  refine conn_of_root v rfl (fun x hx => ?_)
  have hx' : x = v := hx
  subst hx'
  exact Reachable.refl _

lemma reach_ind {V : Type} {G : SimpleGraph V} {M : Set V} {a b : V} {ha : a ∈ M} {hb : b ∈ M}
    (h : (G.induce M).Reachable ⟨a, ha⟩ ⟨b, hb⟩) (N : V → Prop) (h0 : N a)
    (hs : ∀ u v, u ∈ M → v ∈ M → N u → G.Adj u v → N v) : N b := by
  have h' := (reachable_iff_reflTransGen _ _).1 h
  have key : ∀ q : M, Relation.ReflTransGen (G.induce M).Adj ⟨a, ha⟩ q → N q.1 := by
    intro q hq
    induction hq with
    | refl => exact h0
    | tail _ e ih => exact hs _ _ (Subtype.prop _) (Subtype.prop _) ih e
  exact key _ h'

private def Comp {V : Type} (G : SimpleGraph V) (M : Set V) (a : V) : Set V :=
  {u | ∃ (ha : a ∈ M) (hu : u ∈ M), (G.induce M).Reachable ⟨a, ha⟩ ⟨u, hu⟩}

lemma comp_self {V : Type} {G : SimpleGraph V} {M : Set V} {a : V} (ha : a ∈ M) :
    a ∈ Comp G M a := ⟨ha, ha, Reachable.refl _⟩

lemma comp_sub {V : Type} {G : SimpleGraph V} {M : Set V} {a : V} : Comp G M a ⊆ M :=
  fun _ h => h.2.1

lemma comp_closed {V : Type} {G : SimpleGraph V} {M : Set V} {a u v : V}
    (hu : u ∈ Comp G M a) (hv : v ∈ M) (e : G.Adj u v) : v ∈ Comp G M a := by
  obtain ⟨ha, hu, r⟩ := hu
  have : (G.induce M).Adj ⟨u, hu⟩ ⟨v, hv⟩ := e
  exact ⟨ha, hv, r.trans this.reachable⟩

lemma comp_conn {V : Type} {G : SimpleGraph V} {M : Set V} {a : V} (ha : a ∈ M) :
    (G.induce (Comp G M a)).Connected := by
  refine conn_of_root a (comp_self ha) (fun x hx => ?_)
  obtain ⟨_, hxM, r⟩ := id hx
  have := reach_ind r (fun u => ∃ hu : u ∈ Comp G M a,
    (G.induce (Comp G M a)).Reachable ⟨a, comp_self ha⟩ ⟨u, hu⟩) ⟨comp_self ha, Reachable.refl _⟩
    (by
      rintro u v _ hv ⟨hu, r⟩ e
      have hv' := comp_closed hu hv e
      have : (G.induce (Comp G M a)).Adj ⟨u, hu⟩ ⟨v, hv'⟩ := e
      exact ⟨hv', r.trans this.reachable⟩)
  exact this.2

lemma no_k33 {V : Type} {G : SimpleGraph V} (hG : Admissible G) (a b c p q r : Set V)
    (ha : (G.induce a).Connected) (hb : (G.induce b).Connected) (hc : (G.induce c).Connected)
    (hp : (G.induce p).Connected) (hq : (G.induce q).Connected) (hr : (G.induce r).Connected)
    (dab : Disjoint a b) (dac : Disjoint a c) (dbc : Disjoint b c)
    (dpq : Disjoint p q) (dpr : Disjoint p r) (dqr : Disjoint q r)
    (dap : Disjoint a p) (daq : Disjoint a q) (dar : Disjoint a r)
    (dbp : Disjoint b p) (dbq : Disjoint b q) (dbr : Disjoint b r)
    (dcp : Disjoint c p) (dcq : Disjoint c q) (dcr : Disjoint c r)
    (eap : E G a p) (eaq : E G a q) (ear : E G a r)
    (ebp : E G b p) (ebq : E G b q) (ebr : E G b r)
    (ecp : E G c p) (ecq : E G c q) (ecr : E G c r) : False := by
  have ne {s : Set V} (h : (G.induce s).Connected) : s.Nonempty := by
    obtain ⟨x⟩ := h.nonempty
    exact ⟨x.1, x.2⟩
  refine hG.2 ⟨![a, b, c], ![p, q, r], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    exacts [⟨ne ha, ha⟩, ⟨ne hb, hb⟩, ⟨ne hc, hc⟩]
  · intro i; fin_cases i
    exacts [⟨ne hp, hp⟩, ⟨ne hq, hq⟩, ⟨ne hr, hr⟩]
  · intro i j hij; fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, dab, dac, dab.symm, absurd rfl hij, dbc, dac.symm, dbc.symm,
      absurd rfl hij]
  · intro i j hij; fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, dpq, dpr, dpq.symm, absurd rfl hij, dqr, dpr.symm, dqr.symm,
      absurd rfl hij]
  · intro i j; fin_cases i <;> fin_cases j
    exacts [dap, daq, dar, dbp, dbq, dbr, dcp, dcq, dcr]
  · intro i j; fin_cases i <;> fin_cases j
    exacts [eap, eaq, ear, ebp, ebq, ebr, ecp, ecq, ecr]
lemma comp_symm {V : Type} {G : SimpleGraph V} {M : Set V} {a b : V} (h : b ∈ Comp G M a) :
    a ∈ Comp G M b := by
  obtain ⟨ha, hb, r⟩ := h
  exact ⟨hb, ha, r.symm⟩

lemma no_small_cut {V : Type} {G : SimpleGraph V} {T : Finset V}
    (hpre : (G.induce (T : Set V)ᶜ).Preconnected) {c v : V} (hc : c ∉ T) (hv : v ∉ T)
    (N : V → Prop) (h0 : N c) (hcl : ∀ u v, N u → v ∉ T → G.Adj u v → N v) : N v :=
  reach_ind (hpre ⟨c, fun h => hc (Finset.mem_coe.1 h)⟩ ⟨v, fun h => hv (Finset.mem_coe.1 h)⟩) N h0
    (fun u v _ hv hu e => hcl u v hu (fun h => hv (Finset.mem_coe.2 h)) e)



lemma at_most_two {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : Admissible G) (h5 : ∀ S : Finset V, S.card ≤ 4 → (G.induce (S : Set V)ᶜ).Preconnected)
    (hdeg : ∀ x, 5 ≤ G.degree x) {v x : V} (e : G.Adj v x) :
    (Finset.univ.filter (fun u => G.Adj v u ∧ G.Adj x u)).card ≤ 2 := by
  classical
  by_contra hlt
  obtain ⟨a, b, c, ha, hb, hc, nab, nac, nbc⟩ := Finset.two_lt_card_iff.1 (not_le.1 hlt)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
  let T : Finset V := {v, x, a, b, c}
  have mT (u : V) : u ∈ T ↔ u = v ∨ u = x ∨ u = a ∨ u = b ∨ u = c := by
    simp only [T, Finset.mem_insert, Finset.mem_singleton]
  obtain ⟨w, hw⟩ : ∃ w, w ∉ T := by
    by_contra hall
    push Not at hall
    have sub : G.neighborFinset v ⊆ ({x, a, b, c} : Finset V) := by
      intro u hu
      have h1 : G.Adj v u := (G.mem_neighborFinset v u).1 hu
      have h2 := (mT u).1 (hall u)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact h2.resolve_left h1.ne.symm
    have := (hdeg v).trans ((Finset.card_le_card sub).trans Finset.card_le_four)
    omega
  have hw' : w ∈ {u : V | u ∉ T} := hw
  let W := Comp G {u : V | u ∉ T} w
  have touch (t : V) (ht : t ∈ T) : E G {t} W := by
    by_contra hno
    have card : (T.erase t).card ≤ 4 := by
      have h1 := Finset.card_erase_of_mem ht
      have h2 : T.card ≤ 5 := Finset.card_le_five
      omega
    have tW := no_small_cut (h5 _ card) (c := w) (v := t)
      (fun h => hw (Finset.mem_of_mem_erase h)) (Finset.notMem_erase t T) (fun u => u ∈ W)
      (comp_self hw') (by
        intro p q hp hq h
        by_cases hqt : q = t
        · exact absurd ⟨t, rfl, p, hp, hqt ▸ h.symm⟩ hno
        · exact comp_closed hp (fun h' => hq (Finset.mem_erase.2 ⟨hqt, h'⟩)) h)
    exact comp_sub tW ht
  have out (t : V) (ht : t ∈ T) : t ∉ W := fun h => comp_sub h ht
  have sd {p q : V} (h : p ≠ q) : Disjoint ({p} : Set V) {q} := Set.disjoint_singleton.2 h
  have sW (t : V) (ht : t ∈ T) : Disjoint ({t} : Set V) W :=
    Set.disjoint_singleton_left.2 (out t ht)
  have ed {p q : V} (h : G.Adj p q) : E G {p} {q} := ⟨p, rfl, q, rfl, h⟩
  have iv := (mT v).2 (by simp)
  have ix := (mT x).2 (by simp)
  have ia := (mT a).2 (by simp)
  have ib := (mT b).2 (by simp)
  have ic := (mT c).2 (by simp)
  exact no_k33 hG {v} {x} W {a} {b} {c} (conn_singleton G v) (conn_singleton G x)
    (comp_conn hw') (conn_singleton G a) (conn_singleton G b) (conn_singleton G c)
    (sd e.ne) (sW v iv) (sW x ix) (sd nab) (sd nac) (sd nbc)
    (sd ha.1.ne) (sd hb.1.ne) (sd hc.1.ne) (sd ha.2.ne) (sd hb.2.ne) (sd hc.2.ne)
    (sW a ia).symm (sW b ib).symm (sW c ic).symm
    (ed ha.1) (ed hb.1) (ed hc.1) (ed ha.2) (ed hb.2) (ed hc.2)
    (touch a ia).symm (touch b ib).symm (touch c ic).symm

/-- In a 5-connected edge-maximal graph with no `K_5` and no `K_(3,3)` minor, every edge is in at
least two triangles. -/
def H1 : Prop :=
  let admissible : {V : Type} → SimpleGraph V → Prop := fun {V} G =>
    (¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G 5) ∧
    ¬ (∃ (A B : Fin 3 → Set V),
      (∀ i, (A i).Nonempty ∧ (G.induce (A i)).Connected) ∧
      (∀ j, (B j).Nonempty ∧ (G.induce (B j)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, Disjoint (A i) (B j)) ∧
      (∀ i j, ∃ u ∈ A i, ∃ v ∈ B j, G.Adj u v))
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Maximal admissible G →
    (∀ S : Finset V, S.card ≤ 4 → (G.induce (S : Set V)ᶜ).Preconnected) →
    (∀ x, 5 ≤ G.degree x) →
    ∀ v x, G.Adj v x → 2 ≤ (Finset.univ.filter (fun u => G.Adj v u ∧ G.Adj x u)).card

/-- Birkhoff (1913): a smallest graph that is not 4-colorable has no Birkhoff diamond. -/
def H2 : Prop :=
  let admissible : {V : Type} → SimpleGraph V → Prop := fun {V} G =>
    (¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G 5) ∧
    ¬ (∃ (A B : Fin 3 → Set V),
      (∀ i, (A i).Nonempty ∧ (G.induce (A i)).Connected) ∧
      (∀ j, (B j).Nonempty ∧ (G.induce (B j)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, Disjoint (A i) (B j)) ∧
      (∀ i j, ∃ u ∈ A i, ∃ v ∈ B j, G.Adj u v))
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    admissible G →
    (∀ (W : Type) [Fintype W] (F : SimpleGraph W),
      Fintype.card W < Fintype.card V → admissible F → F.Colorable 4) →
    ¬ G.Colorable 4 →
    ¬ ∃ (r : Fin 6 → V) (a b x y : V), Function.Injective r ∧
      (∀ i, r i ≠ a ∧ r i ≠ b ∧ r i ≠ x ∧ r i ≠ y) ∧ a ≠ b ∧ (∀ i, G.Adj (r i) (r (i + 1))) ∧
      (∀ u, G.Adj a u ↔ u = x ∨ u = y ∨ u = r 0 ∨ u = r 1 ∨ u = r 2) ∧
      (∀ u, G.Adj b u ↔ u = x ∨ u = y ∨ u = r 3 ∨ u = r 4 ∨ u = r 5) ∧
      (∀ u, G.Adj x u ↔ u = a ∨ u = b ∨ u = y ∨ u = r 5 ∨ u = r 0) ∧
      (∀ u, G.Adj y u ↔ u = a ∨ u = b ∨ u = x ∨ u = r 2 ∨ u = r 3)

/-- The rest of the core: triangulations with no Birkhoff diamond. -/
def H3 : Prop :=
  let admissible : {V : Type} → SimpleGraph V → Prop := fun {V} G =>
    (¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G 5) ∧
    ¬ (∃ (A B : Fin 3 → Set V),
      (∀ i, (A i).Nonempty ∧ (G.induce (A i)).Connected) ∧
      (∀ j, (B j).Nonempty ∧ (G.induce (B j)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, Disjoint (A i) (B j)) ∧
      (∀ i j, ∃ u ∈ A i, ∃ v ∈ B j, G.Adj u v))
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Maximal admissible G →
    (∀ (W : Type) [Fintype W] (F : SimpleGraph W),
      Fintype.card W < Fintype.card V → admissible F → F.Colorable 4) →
    (∀ S : Finset V, S.card ≤ 4 → (G.induce (S : Set V)ᶜ).Preconnected) →
    (¬ ∃ (S : Finset V) (A B : Set V), S.card = 5 ∧ A.Nontrivial ∧ B.Nontrivial ∧ Disjoint A B ∧
      (∀ v, v ∉ S ↔ v ∈ A ∨ v ∈ B) ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) →
    (∀ x, 5 ≤ G.degree x) →
    12 ≤ (Finset.univ.filter (fun x => G.degree x = 5)).card →
    (∀ v x, G.Adj v x → (Finset.univ.filter (fun u => G.Adj v u ∧ G.Adj x u)).card = 2) →
    (¬ ∃ (r : Fin 6 → V) (a b x y : V), Function.Injective r ∧
      (∀ i, r i ≠ a ∧ r i ≠ b ∧ r i ≠ x ∧ r i ≠ y) ∧ a ≠ b ∧ (∀ i, G.Adj (r i) (r (i + 1))) ∧
      (∀ u, G.Adj a u ↔ u = x ∨ u = y ∨ u = r 0 ∨ u = r 1 ∨ u = r 2) ∧
      (∀ u, G.Adj b u ↔ u = x ∨ u = y ∨ u = r 3 ∨ u = r 4 ∨ u = r 5) ∧
      (∀ u, G.Adj x u ↔ u = a ∨ u = b ∨ u = y ∨ u = r 5 ∨ u = r 0) ∧
      (∀ u, G.Adj y u ↔ u = a ∨ u = b ∨ u = x ∨ u = r 2 ∨ u = r 3)) →
    G.Colorable 4

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro tri dia core
  dsimp only [OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2]
  intro V _ G _ hmax hsmall h5 hsix hdeg hcount
  by_contra hnc
  refine hnc (core V G hmax hsmall h5 hsix hdeg hcount (fun v x e => le_antisymm ?_ ?_)
    (dia V G hmax.prop hsmall hnc))
  · exact at_most_two (G := G) hmax.prop h5 hdeg e
  · exact tri V G hmax h5 hdeg v x e

end OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
