import OMAReductions.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Birkhoff's 5-ring theorem, coloring part. Each side of the ring is colored with the other side
contracted to a hub (three ring colors) or onto one ring vertex (that color is used once). Kempe
swaps move between the ten ring patterns, because two crossing chains give a `K_5` minor with the
hub. A finite check shows that the two sides share a pattern, so the colorings glue.
-/

namespace OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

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

private lemma admissible_transfer {V W : Type} {G : SimpleGraph V} {F : SimpleGraph W}
    (lift : Set W → Set V)
    (hconn : ∀ s, s.Nonempty ∧ (F.induce s).Connected →
      (lift s).Nonempty ∧ (G.induce (lift s)).Connected)
    (hdisj : ∀ s t, Disjoint s t → Disjoint (lift s) (lift t))
    (hedge : ∀ s t, (∃ u ∈ s, ∃ v ∈ t, F.Adj u v) →
      ∃ u ∈ lift s, ∃ v ∈ lift t, G.Adj u v)
    (hG : Admissible G) : Admissible F := by
  constructor
  · rintro ⟨B, hc, hd, he⟩
    exact hG.1 ⟨lift ∘ B, fun i => hconn _ (hc i),
      fun i j hij => hdisj _ _ (hd i j hij), fun i j hij => hedge _ _ (he i j hij)⟩
  · rintro ⟨A, B, ha, hb, haa, hbb, hab, he⟩
    exact hG.2 ⟨lift ∘ A, lift ∘ B, fun i => hconn _ (ha i), fun i => hconn _ (hb i),
      fun i j hij => hdisj _ _ (haa i j hij), fun i j hij => hdisj _ _ (hbb i j hij),
      fun i j => hdisj _ _ (hab i j), fun i j => hedge _ _ (he i j)⟩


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

lemma reach_mono {V : Type} {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (hr : (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    (G.induce T).Reachable ⟨u, hST hu⟩ ⟨v, hST hv⟩ := by
  let f : G.induce S →g G.induce T := ⟨fun x => ⟨x.1, hST x.2⟩, fun h => h⟩
  exact hr.map f

lemma conn_union {V : Type} {G : SimpleGraph V} {S T : Set V}
    (hS : (G.induce S).Connected) (hT : (G.induce T).Connected) (h : E G S T) :
    (G.induce (S ∪ T)).Connected := by
  obtain ⟨u, hu, v, hv, huv⟩ := h
  refine conn_of_root u (Or.inl hu) (fun x hx => ?_)
  rcases hx with hxS | hxT
  · exact reach_mono Set.subset_union_left hu hxS (hS ⟨u, hu⟩ ⟨x, hxS⟩)
  · have hstep : (G.induce (S ∪ T)).Adj ⟨u, Or.inl hu⟩ ⟨v, Or.inr hv⟩ := huv
    exact hstep.reachable.trans
      (reach_mono Set.subset_union_right hv hxT (hT ⟨v, hv⟩ ⟨x, hxT⟩))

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

lemma sub_comp {V : Type} {G : SimpleGraph V} {M N : Set V} {a : V} (ha : a ∈ N) (hN : N ⊆ M)
    (hc : (G.induce N).Connected) : N ⊆ Comp G M a :=
  fun x hx => ⟨hN ha, hN hx, reach_mono hN ha hx (hc ⟨a, ha⟩ ⟨x, hx⟩)⟩

/-- A connected set in `M` that contains `x`, avoids `y` and touches `y`. -/
lemma chain_piece {V : Type} {G : SimpleGraph V} {M : Set V} {x y : V} (hx : x ∈ M) (hy : y ∈ M)
    (hne : x ≠ y) (h : (G.induce M).Reachable ⟨x, hx⟩ ⟨y, hy⟩) :
    ∃ P : Set V, x ∈ P ∧ y ∉ P ∧ P ⊆ M ∧ (G.induce P).Connected ∧ E G P {y} := by
  have hx' : x ∈ M \ {y} := ⟨hx, hne⟩
  refine ⟨Comp G (M \ {y}) x, comp_self hx', fun h => (comp_sub h).2 rfl,
    fun u hu => (comp_sub hu).1, comp_conn hx', ?_⟩
  by_contra hno
  have := reach_ind h (fun u => u ∈ Comp G (M \ {y}) x) (comp_self hx') (by
    intro u v _ hv hu e
    refine comp_closed hu ⟨hv, ?_⟩ e
    rintro rfl
    exact hno ⟨u, hu, v, rfl, e⟩)
  exact (comp_sub this).2 rfl

lemma minor_model {V W : Type} {G : SimpleGraph V} {F : SimpleGraph W} (φ : W → Set V)
    (hc : ∀ w, (G.induce (φ w)).Connected) (hd : ∀ w w', w ≠ w' → Disjoint (φ w) (φ w'))
    (he : ∀ w w', F.Adj w w' → E G (φ w) (φ w')) (hG : Admissible G) : Admissible F := by
  refine admissible_transfer (fun s => {v | ∃ w ∈ s, v ∈ φ w}) ?_ ?_ ?_ hG
  · rintro s ⟨⟨w0, hw0⟩, hs⟩
    obtain ⟨⟨r, hr⟩⟩ := (hc w0).nonempty
    refine ⟨⟨r, w0, hw0, hr⟩, conn_of_root r ⟨w0, hw0, hr⟩ ?_⟩
    rintro x ⟨w, hw, hx⟩
    have fib (w : W) (hw : w ∈ s) (x y : V) (hx : x ∈ φ w) (hy : y ∈ φ w) :
        (G.induce {v | ∃ w ∈ s, v ∈ φ w}).Reachable ⟨x, w, hw, hx⟩ ⟨y, w, hw, hy⟩ :=
      reach_mono (S := φ w) (T := {v | ∃ w ∈ s, v ∈ φ w}) (fun z hz => ⟨w, hw, hz⟩) hx hy
        (hc w ⟨x, hx⟩ ⟨y, hy⟩)
    have := reach_ind (hs ⟨w0, hw0⟩ ⟨w, hw⟩) (fun w => ∃ hw : w ∈ s, ∀ x, ∀ hx : x ∈ φ w,
      (G.induce {v | ∃ w ∈ s, v ∈ φ w}).Reachable ⟨r, w0, hw0, hr⟩ ⟨x, w, hw, hx⟩)
      ⟨hw0, fun x hx => fib w0 hw0 r x hr hx⟩ (by
        rintro w1 w2 _ h2 ⟨h1, ih⟩ e
        obtain ⟨u, hu, v, hv, huv⟩ := he _ _ e
        have e' : (G.induce {v | ∃ w ∈ s, v ∈ φ w}).Adj ⟨u, w1, h1, hu⟩ ⟨v, w2, h2, hv⟩ := huv
        exact ⟨h2, fun x hx => (ih u hu).trans (e'.reachable.trans (fib w2 h2 v x hv hx))⟩)
    exact this.2 x hx
  · intro s t hst
    refine Set.disjoint_left.2 ?_
    rintro v ⟨w, hw, hv⟩ ⟨w', hw', hv'⟩
    have : w ≠ w' := fun h => Set.disjoint_left.1 hst hw (h ▸ hw')
    exact Set.disjoint_left.1 (hd _ _ this) hv hv'
  · rintro s t ⟨w, hw, w', hw', e⟩
    obtain ⟨u, hu, v, hv, huv⟩ := he _ _ e
    exact ⟨u, ⟨w, hw, hu⟩, v, ⟨w', hw', hv⟩, huv⟩

private def Smaller (V : Type) [Fintype V] : Prop :=
  ∀ (W : Type) [Fintype W] (F : SimpleGraph W),
    Fintype.card W < Fintype.card V → Admissible F → F.Colorable 4

lemma minor_color {V : Type} [Fintype V] {G : SimpleGraph V} (hG : Admissible G)
    (hs : Smaller V) (U : Set V) (φ : V → Set V) (hU : ∃ v, v ∉ U)
    (hc : ∀ u ∈ U, (G.induce (φ u)).Connected)
    (hd : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → Disjoint (φ u) (φ v)) :
    ∃ f : V → Fin 4, ∀ u ∈ U, ∀ v ∈ U, u ≠ v → E G (φ u) (φ v) → f u ≠ f v := by
  classical
  let F : SimpleGraph U :=
    { Adj := fun u v => u ≠ v ∧ E G (φ u.1) (φ v.1)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hF : Admissible F := minor_model (fun u : U => φ u.1) (fun u => hc u.1 u.2)
    (fun u v h => hd u.1 u.2 v.1 v.2 (fun h' => h (Subtype.ext h'))) (fun _ _ h => h.2) hG
  obtain ⟨v0, hv0⟩ := hU
  have hcard : Fintype.card U < Fintype.card V :=
    Fintype.card_lt_of_injective_of_notMem (b := v0) Subtype.val Subtype.val_injective
      (by rintro ⟨⟨x, hx⟩, rfl⟩; exact hv0 hx)
  obtain ⟨c⟩ := hs U F hcard hF
  refine ⟨fun v => if h : v ∈ U then c ⟨v, h⟩ else 0, fun u hu v hv hne h => ?_⟩
  simp only [hu, hv, ↓reduceDIte]
  exact c.valid (show F.Adj ⟨u, hu⟩ ⟨v, hv⟩ from ⟨fun h => hne (congrArg Subtype.val h), h⟩)

private def Proper {V : Type} (G : SimpleGraph V) (U : Set V) (f : V → Fin 4) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → f u ≠ f v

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

lemma no_k5 {V : Type} {G : SimpleGraph V} (hG : Admissible G) (a b c d e : Set V)
    (ha : (G.induce a).Connected) (hb : (G.induce b).Connected) (hc : (G.induce c).Connected)
    (hd : (G.induce d).Connected) (he : (G.induce e).Connected)
    (dab : Disjoint a b) (dac : Disjoint a c) (dad : Disjoint a d) (dae : Disjoint a e)
    (dbc : Disjoint b c) (dbd : Disjoint b d) (dbe : Disjoint b e)
    (dcd : Disjoint c d) (dce : Disjoint c e) (dde : Disjoint d e)
    (eab : E G a b) (eac : E G a c) (ead : E G a d) (eae : E G a e)
    (ebc : E G b c) (ebd : E G b d) (ebe : E G b e)
    (ecd : E G c d) (ece : E G c e) (ede : E G d e) : False := by
  have ne {s : Set V} (h : (G.induce s).Connected) : s.Nonempty := by
    obtain ⟨x⟩ := h.nonempty
    exact ⟨x.1, x.2⟩
  refine hG.1 ⟨![a, b, c, d, e], ?_, ?_, ?_⟩
  · intro i; fin_cases i
    exacts [⟨ne ha, ha⟩, ⟨ne hb, hb⟩, ⟨ne hc, hc⟩, ⟨ne hd, hd⟩, ⟨ne he, he⟩]
  · intro i j hij; fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, dab, dac, dad, dae, dab.symm, absurd rfl hij, dbc, dbd, dbe,
      dac.symm, dbc.symm, absurd rfl hij, dcd, dce, dad.symm, dbd.symm, dcd.symm, absurd rfl hij,
      dde, dae.symm, dbe.symm, dce.symm, dde.symm, absurd rfl hij]
  · intro i j hij; fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, eab, eac, ead, eae, eab.symm, absurd rfl hij, ebc, ebd, ebe,
      eac.symm, ebc.symm, absurd rfl hij, ecd, ece, ead.symm, ebd.symm, ecd.symm, absurd rfl hij,
      ede, eae.symm, ebe.symm, ece.symm, ede.symm, absurd rfl hij]

/-- Two colorings with the same equality pattern on the separator glue. -/
lemma glue_pattern {V : Type} {G : SimpleGraph V} {S A B : Set V}
    (hcov : ∀ v : V, v ∈ A ∨ v ∈ B ∨ v ∈ S) (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    {f g : V → Fin 4} (hf : Proper G (A ∪ S) f) (hg : Proper G (B ∪ S) g)
    (hpat : ∀ s ∈ S, ∀ t ∈ S, f s = f t ↔ g s = g t) : G.Colorable 4 := by
  classical
  let p : Fin 4 → Prop := fun c => ∃ s ∈ S, g s = c
  let q : Fin 4 → Prop := fun c => ∃ s ∈ S, f s = c
  let m : {c // p c} → {c // q c} := fun c => ⟨f c.2.choose, c.2.choose, c.2.choose_spec.1, rfl⟩
  have hm (s : V) (hs : s ∈ S) : (m ⟨g s, s, hs, rfl⟩).1 = f s := by
    have h : p (g s) := ⟨s, hs, rfl⟩
    exact (hpat _ h.choose_spec.1 _ hs).2 h.choose_spec.2
  have hb : Function.Bijective m := by
    constructor
    · rintro ⟨_, s, hs, rfl⟩ ⟨_, t, ht, rfl⟩ h
      have h' := congrArg Subtype.val h
      rw [hm s hs, hm t ht] at h'
      exact Subtype.ext ((hpat s hs t ht).1 h')
    · rintro ⟨_, s, hs, rfl⟩
      exact ⟨⟨g s, s, hs, rfl⟩, Subtype.ext (hm s hs)⟩
  let e := Equiv.ofBijective m hb
  let π : Equiv.Perm (Fin 4) := e.extendSubtype
  have hπ (s : V) (hs : s ∈ S) : π (g s) = f s := by
    have := e.extendSubtype_apply_of_mem (g s) ⟨s, hs, rfl⟩
    rw [show π (g s) = _ from this]
    exact hm s hs
  let col : V → Fin 4 := fun v => if v ∈ A ∪ S then f v else π (g v)
  have hcol (v : V) (hv : v ∈ B ∪ S) (hvA : v ∈ A ∪ S → v ∈ S) : col v = π (g v) := by
    by_cases h : v ∈ A ∪ S
    · simp only [col, if_pos h]; exact (hπ v (hvA h)).symm
    · simp only [col, if_neg h]
  have hB (v : V) (h : v ∉ A ∪ S) : v ∈ B := by
    rcases hcov v with h' | h' | h'
    exacts [absurd (Or.inl h') h, h', absurd (Or.inr h') h]
  have cross (x y : V) (e : G.Adj x y) (hy : y ∉ A ∪ S) : col x ≠ col y := by
    have hyB := hB y hy
    by_cases hx : x ∈ A ∪ S
    · have hxS : x ∈ S := hx.elim (fun h => absurd e (hno x h y hyB)) id
      rw [hcol x (Or.inr hxS) (fun _ => hxS), hcol y (Or.inl hyB) (fun h => absurd h hy)]
      exact fun h => hg x (Or.inr hxS) y (Or.inl hyB) e (π.injective h)
    · rw [hcol x (Or.inl (hB x hx)) (fun h => absurd h hx),
        hcol y (Or.inl hyB) (fun h => absurd h hy)]
      exact fun h => hg x (Or.inl (hB x hx)) y (Or.inl hyB) e (π.injective h)
  refine ⟨Coloring.mk col ?_⟩
  intro x y e
  by_cases hy : y ∈ A ∪ S
  · by_cases hx : x ∈ A ∪ S
    · simp only [col, if_pos hx, if_pos hy]; exact hf x hx y hy e
    · exact (cross y x e.symm hx).symm
  · exact cross x y e hy

/-- Kempe swap in the component of `x`. -/
lemma kempe_swap {V : Type} {G : SimpleGraph V} {U : Set V} {f : V → Fin 4}
    (hf : Proper G U f) {x y : V} (hx : x ∈ U) (hy : y ∈ U)
    (hn : ¬ (G.induce {u | u ∈ U ∧ (f u = f x ∨ f u = f y)}).Reachable
      ⟨x, hx, Or.inl rfl⟩ ⟨y, hy, Or.inr rfl⟩) :
    ∃ g : V → Fin 4, Proper G U g ∧ g x = f y ∧ g y = f y ∧
      ∀ u, f u ≠ f x → f u ≠ f y → g u = f u := by
  classical
  let M : Set V := {u | u ∈ U ∧ (f u = f x ∨ f u = f y)}
  have hxM : x ∈ M := ⟨hx, Or.inl rfl⟩
  let N := Comp G M x
  let σ := Equiv.swap (f x) (f y)
  have fixed (u : V) (hu : u ∈ U) (h : u ∉ M) : σ (f u) = f u :=
    Equiv.swap_apply_of_ne_of_ne (fun h' => h ⟨hu, Or.inl h'⟩) (fun h' => h ⟨hu, Or.inr h'⟩)
  have half (u v : V) (hu : u ∈ U) (hv : v ∈ U) (e : G.Adj u v) (h1 : u ∈ N) (h2 : v ∉ N) :
      σ (f u) ≠ f v := by
    have hvM : v ∉ M := fun h => h2 (comp_closed h1 h e)
    rw [← fixed v hv hvM]
    exact σ.injective.ne (hf u hu v hv e)
  refine ⟨fun u => if u ∈ N then σ (f u) else f u, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv e
    by_cases h1 : u ∈ N <;> by_cases h2 : v ∈ N
    · simp only [if_pos h1, if_pos h2]; exact σ.injective.ne (hf u hu v hv e)
    · simp only [if_pos h1, if_neg h2]; exact half u v hu hv e h1 h2
    · simp only [if_neg h1, if_pos h2]; exact (half v u hv hu e.symm h2 h1).symm
    · simp only [if_neg h1, if_neg h2]; exact hf u hu v hv e
  · simp only [if_pos (show x ∈ N from comp_self hxM)]
    exact Equiv.swap_apply_left _ _
  · have : y ∉ N := fun h => hn h.2.2
    simp only [if_neg this]
  · intro u h1 h2
    have : u ∉ N := fun h => (comp_sub h).2.elim h1 h2
    simp only [if_neg this]

lemma merge_color {V : Type} [Fintype V] {G : SimpleGraph V} (hG : Admissible G)
    (hs : Smaller V) {U T K : Set V} {t0 : V} (hTU : T ⊆ U) (ht0 : t0 ∈ T)
    (hind : ∀ s ∈ T, ∀ t ∈ T, ¬ G.Adj s t) (hKc : (G.induce K).Connected)
    (hKd : ∀ k ∈ K, k ∉ U) (hKT : ∀ t ∈ T, E G {t} K) :
    ∃ f : V → Fin 4, Proper G U f ∧ (∀ t ∈ T, f t = f t0) ∧
      ∀ s ∈ U, s ∉ T → E G {s} (K ∪ T) → f s ≠ f t0 := by
  classical
  obtain ⟨⟨k0, hk0⟩⟩ := hKc.nonempty
  have hKT' : (G.induce (K ∪ T)).Connected := by
    refine conn_of_root k0 (Or.inl hk0) (fun x hx => ?_)
    rcases id hx with h | h
    · exact reach_mono Set.subset_union_left hk0 h (hKc ⟨k0, hk0⟩ ⟨x, h⟩)
    · obtain ⟨_, rfl, k, hk, e⟩ := hKT x h
      have e' : (G.induce (K ∪ T)).Adj ⟨k, Or.inl hk⟩ ⟨_, hx⟩ := e.symm
      exact (reach_mono Set.subset_union_left hk0 hk (hKc ⟨k0, hk0⟩ ⟨k, hk⟩)).trans e'.reachable
  let U' : Set V := {u | u ∈ U ∧ (u ∈ T → u = t0)}
  let φ : V → Set V := fun u => if u = t0 then K ∪ T else {u}
  have φ0 : φ t0 = K ∪ T := if_pos rfl
  have φ1 (u : V) (h : u ≠ t0) : φ u = {u} := if_neg h
  have d0 (u : V) (hu : u ∈ U') (h : u ≠ t0) : Disjoint (K ∪ T) {u} := by
    rw [Set.disjoint_singleton_right]
    rintro (h' | h')
    · exact hKd u h' hu.1
    · exact h (hu.2 h')
  obtain ⟨f, hf⟩ := minor_color hG hs U' φ ⟨k0, fun h => hKd k0 hk0 h.1⟩ (by
      intro u _
      by_cases h : u = t0
      · rw [h, φ0]; exact hKT'
      · rw [φ1 u h]; exact conn_singleton G u) (by
      intro u hu v hv hne
      by_cases h : u = t0
      · subst h
        rw [φ0, φ1 v hne.symm]; exact d0 v hv hne.symm
      · by_cases h' : v = t0
        · subst h'
          rw [φ0, φ1 u h]; exact (d0 u hu h).symm
        · rw [φ1 u h, φ1 v h']; exact Set.disjoint_singleton.2 hne)
  have h0 : t0 ∈ U' := ⟨hTU ht0, fun _ => rfl⟩
  have far (s : V) (hsU : s ∈ U) (hsT : s ∉ T) (e : E G {s} (K ∪ T)) : f s ≠ f t0 := by
    have hne : s ≠ t0 := fun h => hsT (h ▸ ht0)
    refine hf s ⟨hsU, fun h => absurd h hsT⟩ t0 h0 hne ?_
    rw [φ0, φ1 s hne]; exact e
  refine ⟨fun u => if u ∈ T then f t0 else f u, ?_, ?_, ?_⟩
  · intro u hu v hv e
    by_cases h1 : u ∈ T <;> by_cases h2 : v ∈ T
    · exact absurd e (hind u h1 v h2)
    · simp only [if_pos h1, if_neg h2]
      exact (far v hv h2 ⟨v, rfl, u, Or.inr h1, e.symm⟩).symm
    · simp only [if_neg h1, if_pos h2]
      exact far u hu h1 ⟨u, rfl, v, Or.inr h2, e⟩
    · simp only [if_neg h1, if_neg h2]
      have a1 : u ≠ t0 := fun h => h1 (h ▸ ht0)
      have a2 : v ≠ t0 := fun h => h2 (h ▸ ht0)
      refine hf u ⟨hu, fun h => absurd h h1⟩ v ⟨hv, fun h => absurd h h2⟩ e.ne ?_
      rw [φ1 u a1, φ1 v a2]; exact ⟨u, rfl, v, rfl, e⟩
  · intro t ht; simp only [if_pos ht, if_pos ht0]
  · intro s hsU hsT e
    simp only [if_neg hsT, if_pos ht0]; exact far s hsU hsT e


lemma comp_symm {V : Type} {G : SimpleGraph V} {M : Set V} {a b : V} (h : b ∈ Comp G M a) :
    a ∈ Comp G M b := by
  obtain ⟨ha, hb, r⟩ := h
  exact ⟨hb, ha, r.symm⟩

lemma no_small_cut {V : Type} {G : SimpleGraph V} {T : Finset V}
    (hpre : (G.induce (T : Set V)ᶜ).Preconnected) {c v : V} (hc : c ∉ T) (hv : v ∉ T)
    (N : V → Prop) (h0 : N c) (hcl : ∀ u v, N u → v ∉ T → G.Adj u v → N v) : N v :=
  reach_ind (hpre ⟨c, fun h => hc (Finset.mem_coe.1 h)⟩ ⟨v, fun h => hv (Finset.mem_coe.1 h)⟩) N h0
    (fun u v _ hv hu e => hcl u v hu (fun h => hv (Finset.mem_coe.2 h)) e)


private def Has {V : Type} (G : SimpleGraph V) (U : Set V) (v : Fin 5 → V) (q : Fin 5 → Fin 4) :
    Prop := ∃ f, Proper G U f ∧ ∀ j k, f (v j) = f (v k) ↔ q j = q k

/-- Three colors on the ring; `i` is the vertex with its own color. -/
private def aP (i j : Fin 5) : Fin 4 := (![2, 0, 1, 0, 1] : Fin 5 → Fin 4) (j - i)

/-- Four colors on the ring; the two neighbors of `i` have the same color. -/
private def dP (i j : Fin 5) : Fin 4 := (![1, 0, 2, 3, 0] : Fin 5 → Fin 4) (j - i)

lemma kempe {V : Type} {G : SimpleGraph V} {U : Set V} {f : V → Fin 4}
    (hf : Proper G U f) (x : V) (a b : Fin 4) :
    ∃ g : V → Fin 4, Proper G U g ∧
      (∀ u ∈ Comp G {u | u ∈ U ∧ (f u = a ∨ f u = b)} x, g u = Equiv.swap a b (f u)) ∧
      ∀ u, u ∉ Comp G {u | u ∈ U ∧ (f u = a ∨ f u = b)} x → g u = f u := by
  classical
  let M : Set V := {u | u ∈ U ∧ (f u = a ∨ f u = b)}
  let N := Comp G M x
  let σ := Equiv.swap a b
  have fixed (u : V) (hu : u ∈ U) (h : u ∉ M) : σ (f u) = f u :=
    Equiv.swap_apply_of_ne_of_ne (fun h' => h ⟨hu, Or.inl h'⟩) (fun h' => h ⟨hu, Or.inr h'⟩)
  have half (u v : V) (hu : u ∈ U) (hv : v ∈ U) (e : G.Adj u v) (h1 : u ∈ N) (h2 : v ∉ N) :
      σ (f u) ≠ f v := by
    have hvM : v ∉ M := fun h => h2 (comp_closed h1 h e)
    rw [← fixed v hv hvM]
    exact σ.injective.ne (hf u hu v hv e)
  refine ⟨fun u => if u ∈ N then σ (f u) else f u, ?_, fun u hu => if_pos hu, fun u hu => if_neg hu⟩
  intro u hu v hv e
  by_cases h1 : u ∈ N <;> by_cases h2 : v ∈ N
  · simp only [if_pos h1, if_pos h2]; exact σ.injective.ne (hf u hu v hv e)
  · simp only [if_pos h1, if_neg h2]; exact half u v hu hv e h1 h2
  · simp only [if_neg h1, if_pos h2]; exact (half v u hv hu e.symm h2 h1).symm
  · simp only [if_neg h1, if_neg h2]; exact hf u hu v hv e

lemma comp_touch {V : Type} {G : SimpleGraph V} {M : Set V} {x y : V} (hne : x ≠ y)
    (h : y ∈ Comp G M x) : x ∈ M \ {y} ∧ E G (Comp G (M \ {y}) x) {y} := by
  obtain ⟨hx, hy, r⟩ := h
  have hx' : x ∈ M \ {y} := ⟨hx, hne⟩
  refine ⟨hx', ?_⟩
  by_contra hno
  have := reach_ind r (fun u => u ∈ Comp G (M \ {y}) x) (comp_self hx') (by
    intro u v _ hv hu e
    refine comp_closed hu ⟨hv, ?_⟩ e
    rintro rfl
    exact hno ⟨u, hu, v, rfl, e⟩)
  exact (comp_sub this).2 rfl

/-- Two crossing Kempe chains over the ring `x u z y w` with a hub outside give a `K_5` minor. -/
lemma no_cross {V : Type} {G : SimpleGraph V} (hG : Admissible G) {U Q : Set V}
    (cQ : (G.induce Q).Connected) (hQU : ∀ k ∈ Q, k ∉ U) {f : V → Fin 4} {x u z y w : V}
    (hu : u ∈ U) (exu : G.Adj x u) (euz : G.Adj u z)
    (ezy : G.Adj z y) (eyw : G.Adj y w) (ewx : G.Adj w x) (nxy : x ≠ y) (nzw : z ≠ w)
    (nuy : u ≠ y) (nuw : u ≠ w)
    (qx : E G {x} Q) (qy : E G {y} Q) (qz : E G {z} Q) (qw : E G {w} Q)
    {a b c d : Fin 4} (hcov : ∀ t : Fin 4, (t = a ∨ t = b) ∨ (t = c ∨ t = d))
    (hsep : ∀ t : Fin 4, (t = a ∨ t = b) → (t = c ∨ t = d) → False)
    (h1 : y ∈ Comp G {u | u ∈ U ∧ (f u = a ∨ f u = b)} x)
    (h2 : w ∈ Comp G {u | u ∈ U ∧ (f u = c ∨ f u = d)} z) : False := by
  obtain ⟨xM, tX⟩ := comp_touch nxy h1
  obtain ⟨zM, tZ⟩ := comp_touch nzw h2
  have yM := comp_sub h1
  have wM := comp_sub h2
  have sg {a : V} {s : Set V} (h : a ∈ s) : ({a} : Set V) ⊆ s := Set.singleton_subset_iff.2 h
  refine no_k5 hG (Comp G ({u | u ∈ U ∧ (f u = a ∨ f u = b)} \ {y}) x) {y}
    (Comp G ({u | u ∈ U ∧ (f u = c ∨ f u = d)} \ {w}) z) {w} Q
    (comp_conn xM) (conn_singleton G y) (comp_conn zM) (conn_singleton G w) cQ
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    tX ?_ ⟨x, comp_self xM, w, rfl, ewx.symm⟩ (qx.mono (sg (comp_self xM)) subset_rfl)
    ⟨y, rfl, z, comp_self zM, ezy.symm⟩ ⟨y, rfl, w, rfl, eyw⟩ qy
    tZ (qz.mono (sg (comp_self zM)) subset_rfl) qw
  · exact Set.disjoint_singleton_right.2 (fun h => (comp_sub h).2 rfl)
  · exact Set.disjoint_left.2 (fun k h h' => hsep _ (comp_sub h).1.2 (comp_sub h').1.2)
  · exact Set.disjoint_singleton_right.2 (fun h => hsep _ (comp_sub h).1.2 wM.2)
  · exact Set.disjoint_left.2 (fun k h h' => hQU k h' (comp_sub h).1.1)
  · exact Set.disjoint_singleton_left.2 (fun h => hsep _ yM.2 (comp_sub h).1.2)
  · exact Set.disjoint_singleton.2 eyw.ne
  · exact Set.disjoint_singleton_left.2 (fun h => hQU y h yM.1)
  · exact Set.disjoint_singleton_right.2 (fun h => (comp_sub h).2 rfl)
  · exact Set.disjoint_left.2 (fun k h h' => hQU k h' (comp_sub h).1.1)
  · exact Set.disjoint_singleton_left.2 (fun h => hQU w h wM.1)
  · rcases hcov (f u) with h | h
    · exact ⟨u, comp_closed (comp_self xM) ⟨⟨hu, h⟩, nuy⟩ exu, z, comp_self zM, euz⟩
    · exact ⟨x, comp_self xM, u, comp_closed (comp_self zM) ⟨⟨hu, h⟩, nuw⟩ euz.symm, exu⟩

lemma val_a3 : ∀ c0 c1 c2 c3 : Fin 4, c0 ≠ c1 → c0 ≠ c2 → c0 ≠ c3 → c1 ≠ c2 → c1 ≠ c3 → c2 ≠ c3 →
    ∀ j k : Fin 5, (![c2, c1, c2, c3, c1] : Fin 5 → Fin 4) j = (![c2, c1, c2, c3, c1] : Fin 5 → Fin 4) k ↔
      aP 3 j = aP 3 k := by decide +kernel

lemma val_d2 : ∀ c0 c1 c2 c3 : Fin 4, c0 ≠ c1 → c0 ≠ c2 → c0 ≠ c3 → c1 ≠ c2 → c1 ≠ c3 → c2 ≠ c3 →
    ∀ j k : Fin 5, (![c0, c3, c2, c3, c1] : Fin 5 → Fin 4) j = (![c0, c3, c2, c3, c1] : Fin 5 → Fin 4) k ↔
      dP 2 j = dP 2 k := by decide +kernel

lemma val_a1 : ∀ c0 c1 c2 : Fin 4, c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 →
    ∀ j k : Fin 5, (![c0, c1, c2, c0, c2] : Fin 5 → Fin 4) j = (![c0, c1, c2, c0, c2] : Fin 5 → Fin 4) k ↔
      aP 1 j = aP 1 k := by decide +kernel

lemma cover4 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∀ t : Fin 4, ((t = a ∨ t = b) ∨ (t = c ∨ t = d)) ∧
      ((t = a ∨ t = b) → (t = c ∨ t = d) → False) := by decide +kernel

lemma fourth : ∀ a b c : Fin 4, ∃ d, a ≠ d ∧ b ≠ d ∧ c ≠ d := by decide +kernel

lemma has_of_values {V : Type} {G : SimpleGraph V} {U : Set V} {v : Fin 5 → V} {g : V → Fin 4}
    (hg : Proper G U g) {p : Fin 5 → Fin 4} {q : Fin 5 → Fin 4} (h : ∀ j, g (v j) = p j)
    (hq : ∀ j k, p j = p k ↔ q j = q k) : Has G U v q :=
  ⟨g, hg, fun j k => by rw [h j, h k]; exact hq j k⟩

lemma step_d {V : Type} {G : SimpleGraph V} (hG : Admissible G) {U Q : Set V}
    (cQ : (G.induce Q).Connected) (hQU : ∀ k ∈ Q, k ∉ U) {v : Fin 5 → V}
    (inj : Function.Injective v) (hr : ∀ i, G.Adj (v i) (v (i + 1))) (hU : ∀ i, v i ∈ U)
    (qv : ∀ i, E G {v i} Q) (h : Has G U v (dP 0)) : Has G U v (dP 2) ∨ Has G U v (aP 3) := by
  obtain ⟨f, hf, hp⟩ := h
  have e01 : G.Adj (v 0) (v 1) := hr 0
  have e12 : G.Adj (v 1) (v 2) := hr 1
  have e23 : G.Adj (v 2) (v 3) := hr 2
  have e34 : G.Adj (v 3) (v 4) := hr 3
  have e40 : G.Adj (v 4) (v 0) := hr 4
  have q41 : f (v 4) = f (v 1) := (hp 4 1).2 (by decide)
  have n01 : f (v 0) ≠ f (v 1) := fun h => absurd ((hp 0 1).1 h) (by decide)
  have n02 : f (v 0) ≠ f (v 2) := fun h => absurd ((hp 0 2).1 h) (by decide)
  have n03 : f (v 0) ≠ f (v 3) := fun h => absurd ((hp 0 3).1 h) (by decide)
  have n12 : f (v 1) ≠ f (v 2) := fun h => absurd ((hp 1 2).1 h) (by decide)
  have n13 : f (v 1) ≠ f (v 3) := fun h => absurd ((hp 1 3).1 h) (by decide)
  have n23 : f (v 2) ≠ f (v 3) := fun h => absurd ((hp 2 3).1 h) (by decide)
  by_cases hl : v 2 ∈ Comp G {u | u ∈ U ∧ (f u = f (v 0) ∨ f u = f (v 2))} (v 0)
  · left
    have m1 : v 1 ∈ {u | u ∈ U ∧ (f u = f (v 1) ∨ f u = f (v 3))} := ⟨hU 1, Or.inl rfl⟩
    have m3 : v 3 ∈ {u | u ∈ U ∧ (f u = f (v 1) ∨ f u = f (v 3))} := ⟨hU 3, Or.inr rfl⟩
    have c4 := cover4 _ _ _ _ n13 n01.symm n12 n03.symm n23.symm n02
    have x3 : v 3 ∉ Comp G {u | u ∈ U ∧ (f u = f (v 1) ∨ f u = f (v 3))} (v 1) := fun h =>
      no_cross hG cQ hQU (hU 4) e34 e40 e01 e12 e23 (inj.ne (by decide)) (inj.ne (by decide))
        (inj.ne (by decide)) (inj.ne (by decide)) (qv 3) (qv 1) (qv 0) (qv 2)
        (fun t => (c4 t).1) (fun t => (c4 t).2) (comp_symm h) hl
    have x4 : v 4 ∉ Comp G {u | u ∈ U ∧ (f u = f (v 1) ∨ f u = f (v 3))} (v 1) := fun h =>
      x3 (comp_closed h m3 e34.symm)
    have x0 : v 0 ∉ Comp G {u | u ∈ U ∧ (f u = f (v 1) ∨ f u = f (v 3))} (v 1) := fun h =>
      (comp_sub h).2.elim n01 n03
    have x2 : v 2 ∉ Comp G {u | u ∈ U ∧ (f u = f (v 1) ∨ f u = f (v 3))} (v 1) := fun h =>
      (comp_sub h).2.elim n12.symm n23
    obtain ⟨g, hg, g1, g2⟩ := kempe hf (v 1) (f (v 1)) (f (v 3))
    refine has_of_values hg (p := ![f (v 0), f (v 3), f (v 2), f (v 3), f (v 1)]) ?_
      (val_d2 _ _ _ _ n01 n02 n03 n12 n13 n23)
    intro j
    fin_cases j
    exacts [g2 _ x0, (g1 _ (comp_self m1)).trans (Equiv.swap_apply_left _ _), g2 _ x2, g2 _ x3,
      (g2 _ x4).trans q41]
  · right
    have m0 : v 0 ∈ {u | u ∈ U ∧ (f u = f (v 0) ∨ f u = f (v 2))} := ⟨hU 0, Or.inl rfl⟩
    have x1 : v 1 ∉ Comp G {u | u ∈ U ∧ (f u = f (v 0) ∨ f u = f (v 2))} (v 0) := fun h =>
      (comp_sub h).2.elim n01.symm n12
    have x3 : v 3 ∉ Comp G {u | u ∈ U ∧ (f u = f (v 0) ∨ f u = f (v 2))} (v 0) := fun h =>
      (comp_sub h).2.elim n03.symm n23.symm
    have x4 : v 4 ∉ Comp G {u | u ∈ U ∧ (f u = f (v 0) ∨ f u = f (v 2))} (v 0) := fun h =>
      (comp_sub h).2.elim (fun e => n01.symm (q41.symm.trans e)) (fun e => n12 (q41.symm.trans e))
    obtain ⟨g, hg, g1, g2⟩ := kempe hf (v 0) (f (v 0)) (f (v 2))
    refine has_of_values hg (p := ![f (v 2), f (v 1), f (v 2), f (v 3), f (v 1)]) ?_
      (val_a3 _ _ _ _ n01 n02 n03 n12 n13 n23)
    intro j
    fin_cases j
    exacts [(g1 _ (comp_self m0)).trans (Equiv.swap_apply_left _ _), g2 _ x1, g2 _ hl, g2 _ x3,
      (g2 _ x4).trans q41]

lemma step_a {V : Type} {G : SimpleGraph V} (hG : Admissible G) {U Q : Set V}
    (cQ : (G.induce Q).Connected) (hQU : ∀ k ∈ Q, k ∉ U) {v : Fin 5 → V}
    (inj : Function.Injective v) (hr : ∀ i, G.Adj (v i) (v (i + 1))) (hU : ∀ i, v i ∈ U)
    (qv : ∀ i, E G {v i} Q) (h : Has G U v (aP 0)) : Has G U v (aP 1) ∨ Has G U v (dP 2) := by
  obtain ⟨f, hf, hp⟩ := h
  have e01 : G.Adj (v 0) (v 1) := hr 0
  have e12 : G.Adj (v 1) (v 2) := hr 1
  have e23 : G.Adj (v 2) (v 3) := hr 2
  have e34 : G.Adj (v 3) (v 4) := hr 3
  have e40 : G.Adj (v 4) (v 0) := hr 4
  have q31 : f (v 3) = f (v 1) := (hp 3 1).2 (by decide)
  have q42 : f (v 4) = f (v 2) := (hp 4 2).2 (by decide)
  have n01 : f (v 0) ≠ f (v 1) := fun h => absurd ((hp 0 1).1 h) (by decide)
  have n02 : f (v 0) ≠ f (v 2) := fun h => absurd ((hp 0 2).1 h) (by decide)
  have n12 : f (v 1) ≠ f (v 2) := fun h => absurd ((hp 1 2).1 h) (by decide)
  have m3 : v 3 ∈ {u | u ∈ U ∧ (f u = f (v 0) ∨ f u = f (v 1))} := ⟨hU 3, Or.inr q31⟩
  have m0 : v 0 ∈ {u | u ∈ U ∧ (f u = f (v 0) ∨ f u = f (v 1))} := ⟨hU 0, Or.inl rfl⟩
  by_cases hl : v 0 ∈ Comp G {u | u ∈ U ∧ (f u = f (v 0) ∨ f u = f (v 1))} (v 3)
  · right
    obtain ⟨d, d0, d1, d2⟩ := fourth (f (v 0)) (f (v 1)) (f (v 2))
    have m4 : v 4 ∈ {u | u ∈ U ∧ (f u = f (v 2) ∨ f u = d)} := ⟨hU 4, Or.inl q42⟩
    have c4 := cover4 _ _ _ _ n01 n02 d0 n12 d1 d2
    have x2 : v 2 ∉ Comp G {u | u ∈ U ∧ (f u = f (v 2) ∨ f u = d)} (v 4) := fun h =>
      no_cross hG cQ hQU (hU 1) e01 e12 e23 e34 e40 (inj.ne (by decide)) (inj.ne (by decide))
        (inj.ne (by decide)) (inj.ne (by decide)) (qv 0) (qv 3) (qv 2) (qv 4)
        (fun t => (c4 t).1) (fun t => (c4 t).2) (comp_symm hl) (comp_symm h)
    have x0 : v 0 ∉ Comp G {u | u ∈ U ∧ (f u = f (v 2) ∨ f u = d)} (v 4) := fun h =>
      (comp_sub h).2.elim n02 d0
    have x1 : v 1 ∉ Comp G {u | u ∈ U ∧ (f u = f (v 2) ∨ f u = d)} (v 4) := fun h =>
      (comp_sub h).2.elim n12 d1
    have x3 : v 3 ∉ Comp G {u | u ∈ U ∧ (f u = f (v 2) ∨ f u = d)} (v 4) := fun h =>
      (comp_sub h).2.elim (fun e => n12 (q31.symm.trans e)) (fun e => d1 (q31.symm.trans e))
    obtain ⟨g, hg, g1, g2⟩ := kempe hf (v 4) (f (v 2)) d
    refine has_of_values hg (p := ![f (v 0), f (v 1), f (v 2), f (v 1), d]) ?_
      (val_d2 _ d _ _ d0 n02 n01 d2.symm d1.symm n12.symm)
    intro j
    fin_cases j
    exacts [g2 _ x0, g2 _ x1, g2 _ x2, (g2 _ x3).trans q31,
      (g1 _ (comp_self m4)).trans (by rw [q42]; exact Equiv.swap_apply_left _ _)]
  · left
    have x1 : v 1 ∉ Comp G {u | u ∈ U ∧ (f u = f (v 0) ∨ f u = f (v 1))} (v 3) := fun h =>
      hl (comp_closed h m0 e01.symm)
    have x2 : v 2 ∉ Comp G {u | u ∈ U ∧ (f u = f (v 0) ∨ f u = f (v 1))} (v 3) := fun h =>
      (comp_sub h).2.elim n02.symm n12.symm
    have x4 : v 4 ∉ Comp G {u | u ∈ U ∧ (f u = f (v 0) ∨ f u = f (v 1))} (v 3) := fun h =>
      (comp_sub h).2.elim (fun e => n02 (e.symm.trans q42)) (fun e => n12 (e.symm.trans q42))
    obtain ⟨g, hg, g1, g2⟩ := kempe hf (v 3) (f (v 0)) (f (v 1))
    refine has_of_values hg (p := ![f (v 0), f (v 1), f (v 2), f (v 0), f (v 2)]) ?_
      (val_a1 _ _ _ n01 n02 n12)
    intro j
    fin_cases j
    exacts [g2 _ hl, g2 _ x1, g2 _ x2,
      (g1 _ (comp_self m3)).trans (by rw [q31]; exact Equiv.swap_apply_right _ _),
      (g2 _ x4).trans q42]

lemma has_pull {V : Type} {G : SimpleGraph V} {U : Set V} {v : Fin 5 → V} (τ : Fin 5 → Fin 5)
    {q q' : Fin 5 → Fin 4} (hq : ∀ j k, q (τ j) = q (τ k) ↔ q' j = q' k) (h : Has G U v q) :
    Has G U (fun j => v (τ j)) q' := by
  obtain ⟨f, hf, hp⟩ := h
  exact ⟨f, hf, fun j k => (hp _ _).trans (hq j k)⟩

lemma has_push {V : Type} {G : SimpleGraph V} {U : Set V} {v : Fin 5 → V} (τ τ' : Fin 5 → Fin 5)
    (hτ : ∀ a, τ (τ' a) = a) {q q' : Fin 5 → Fin 4}
    (hq : ∀ a b, q (τ' a) = q (τ' b) ↔ q' a = q' b) (h : Has G U (fun j => v (τ j)) q) :
    Has G U v q' := by
  obtain ⟨f, hf, hp⟩ := h
  refine ⟨f, hf, fun a b => ?_⟩
  have := hp (τ' a) (τ' b)
  simp only [hτ] at this
  exact this.trans (hq a b)

lemma pat_tab : ∀ i : Fin 5,
    ((∀ j k, aP i (i + j) = aP i (i + k) ↔ aP 0 j = aP 0 k) ∧
    (∀ j k, dP i (i + j) = dP i (i + k) ↔ dP 0 j = dP 0 k) ∧
    (∀ a b, aP 1 (a - i) = aP 1 (b - i) ↔ aP (i + 1) a = aP (i + 1) b) ∧
    (∀ a b, dP 2 (a - i) = dP 2 (b - i) ↔ dP (i + 2) a = dP (i + 2) b) ∧
    (∀ a b, aP 3 (a - i) = aP 3 (b - i) ↔ aP (i + 3) a = aP (i + 3) b)) ∧
    ((∀ j k, aP i (i - j) = aP i (i - k) ↔ aP 0 j = aP 0 k) ∧
    (∀ j k, dP i (i - j) = dP i (i - k) ↔ dP 0 j = dP 0 k) ∧
    (∀ a b, aP 1 (i - a) = aP 1 (i - b) ↔ aP (i + 4) a = aP (i + 4) b) ∧
    (∀ a b, dP 2 (i - a) = dP 2 (i - b) ↔ dP (i + 3) a = dP (i + 3) b) ∧
    (∀ a b, aP 3 (i - a) = aP 3 (i - b) ↔ aP (i + 2) a = aP (i + 2) b)) := by decide +kernel

lemma idx : ∀ i j : Fin 5, i + (j - i) = j ∧ i - (i - j) = j ∧ i + (j + 1) = i + j + 1 ∧
    i - (j + 1) + 1 = i - j := by decide +kernel

lemma pat_hub : ∀ p : Fin 5 → Fin 4, (∀ i, p i ≠ p (i + 1)) → ∀ c, (∀ i, p i ≠ c) →
    ∃ i, ∀ j k, p j = p k ↔ aP i j = aP i k := by decide +kernel

lemma pat_spoke : ∀ p : Fin 5 → Fin 4, (∀ i, p i ≠ p (i + 1)) → ∀ i, (∀ j, j ≠ i → p j ≠ p i) →
    (∀ j k, p j = p k ↔ aP i j = aP i k) ∨ (∀ j k, p j = p k ↔ dP i j = dP i k) ∨
    (∀ j k, p j = p k ↔ dP (i + 2) j = dP (i + 2) k) ∨
    (∀ j k, p j = p k ↔ dP (i + 3) j = dP (i + 3) k) := by decide +kernel

lemma fam_one : ∀ A D : Fin 5 → Bool, (∃ i, A i = true) →
    (∀ i, A i = true ∨ D i = true ∨ D (i + 2) = true ∨ D (i + 3) = true) →
    (∀ i, A i = true → (A (i + 1) = true ∨ D (i + 2) = true) ∧
      (A (i + 4) = true ∨ D (i + 3) = true)) →
    (∀ i, D i = true → (D (i + 2) = true ∨ A (i + 3) = true) ∧
      (D (i + 3) = true ∨ A (i + 2) = true)) →
    ∃ s ∈ ([31, 124, 217, 360, 403, 417, 558, 676, 720, 775, 834] : List ℕ), ∀ i : Fin 5,
      (s.testBit i.val = true → A i = true) ∧ (s.testBit (5 + i.val) = true → D i = true) := by
  decide +kernel

lemma fam_two : ∀ s ∈ ([31, 124, 217, 360, 403, 417, 558, 676, 720, 775, 834] : List ℕ), ∀ t ∈ ([31, 124, 217, 360, 403, 417, 558, 676, 720, 775, 834] : List ℕ), ∃ i : Fin 5,
    (s.testBit i.val = true ∧ t.testBit i.val = true) ∨
    (s.testBit (5 + i.val) = true ∧ t.testBit (5 + i.val) = true) := by
  decide +kernel

/-- The patterns that one side of the ring must realize. -/
lemma side_family {V : Type} [Fintype V] {G : SimpleGraph V} (hG : Admissible G) (hs : Smaller V)
    {U Q : Set V} (cQ : (G.induce Q).Connected) (hQU : ∀ k ∈ Q, k ∉ U) {v : Fin 5 → V}
    (inj : Function.Injective v) (hr : ∀ i, G.Adj (v i) (v (i + 1))) (hU : ∀ i, v i ∈ U)
    (qv : ∀ i, E G {v i} Q) (hbig : ∀ q ∈ Q, ∃ b, b ∉ U ∧ b ≠ q) :
    ∃ s ∈ ([31, 124, 217, 360, 403, 417, 558, 676, 720, 775, 834] : List ℕ), ∀ i : Fin 5,
      (s.testBit i.val = true → Has G U v (aP i)) ∧
      (s.testBit (5 + i.val) = true → Has G U v (dP i)) := by
  classical
  have rot (i : Fin 5) : ∀ j, G.Adj (v (i + j)) (v (i + (j + 1))) := fun j => by
    rw [(idx i j).2.2.1]; exact hr _
  have ref (i : Fin 5) : ∀ j, G.Adj (v (i - j)) (v (i - (j + 1))) := fun j => by
    have := hr (i - (j + 1))
    rw [(idx i j).2.2.2] at this
    exact this.symm
  have injr (i : Fin 5) : Function.Injective (fun j => v (i + j)) :=
    fun a b h => add_left_cancel (inj h)
  have injf (i : Fin 5) : Function.Injective (fun j => v (i - j)) :=
    fun a b h => sub_right_injective (inj h)
  have key := fam_one (fun i => decide (Has G U v (aP i))) (fun i => decide (Has G U v (dP i)))
  simp only [decide_eq_true_eq] at key
  refine key ?_ ?_ ?_ ?_
  · obtain ⟨q0, hq0⟩ := cQ.nonempty
    have hq0U := hQU q0 hq0
    let φ : V → Set V := fun u => if u = q0 then Q else {u}
    have φ0 : φ q0 = Q := if_pos rfl
    have φ1 (u : V) (h : u ≠ q0) : φ u = {u} := if_neg h
    obtain ⟨b, hb, hbq⟩ := hbig q0 hq0
    obtain ⟨f, hf⟩ := minor_color hG hs (U ∪ {q0}) φ
      ⟨b, by rintro (h | h); exacts [hb h, hbq h]⟩ (by
        intro u _
        by_cases h : u = q0
        · rw [h, φ0]; exact cQ
        · rw [φ1 u h]; exact conn_singleton G u) (by
        have out (u : V) (hu : u ∈ U ∪ {q0}) (h : u ≠ q0) : Disjoint Q {u} :=
          Set.disjoint_singleton_right.2 (fun h' => hu.elim (hQU u h') h)
        intro u hu w hw hne
        by_cases h : u = q0
        · rw [h, φ0, φ1 w (fun h' => hne (h.trans h'.symm))]
          exact out w hw (fun h' => hne (h.trans h'.symm))
        · by_cases h' : w = q0
          · rw [h', φ0, φ1 u h]; exact (out u hu h).symm
          · rw [φ1 u h, φ1 w h']; exact Set.disjoint_singleton.2 hne)
    have ne0 {u : V} (hu : u ∈ U) : u ≠ q0 := fun h => hq0U (h ▸ hu)
    have hp : Proper G U f := fun u hu w hw e => hf u (Or.inl hu) w (Or.inl hw) e.ne (by
      rw [φ1 u (ne0 hu), φ1 w (ne0 hw)]; exact ⟨u, rfl, w, rfl, e⟩)
    obtain ⟨i, hi⟩ := pat_hub (fun i => f (v i)) (fun i => hp _ (hU i) _ (hU _) (hr i)) (f q0)
      (fun i => hf _ (Or.inl (hU i)) q0 (Or.inr rfl) (ne0 (hU i)) (by
        rw [φ0, φ1 _ (ne0 (hU i))]; exact qv i))
    exact ⟨i, f, hp, hi⟩
  · intro i
    obtain ⟨f, hp, _, hf⟩ := merge_color hG hs (U := U) (T := {v i}) (K := Q) (t0 := v i)
      (Set.singleton_subset_iff.2 (hU i)) rfl (by rintro s rfl t rfl; exact G.irrefl) cQ hQU
      (by rintro t rfl; exact qv i)
    have h := pat_spoke (fun i => f (v i)) (fun i => hp _ (hU i) _ (hU _) (hr i)) i
      (fun j hj => hf (v j) (hU j) (fun h => hj (inj h))
        ((qv j).mono subset_rfl Set.subset_union_left))
    rcases h with h | h | h | h
    exacts [Or.inl ⟨f, hp, h⟩, Or.inr (Or.inl ⟨f, hp, h⟩), Or.inr (Or.inr (Or.inl ⟨f, hp, h⟩)),
      Or.inr (Or.inr (Or.inr ⟨f, hp, h⟩))]
  · intro i h
    obtain ⟨⟨t1, _, t3, t4, _⟩, ⟨s1, _, s3, s4, _⟩⟩ := pat_tab i
    constructor
    · refine (step_a hG cQ hQU (injr i) (rot i) (fun j => hU _) (fun j => qv _)
        (has_pull (fun j => i + j) t1 h)).imp ?_ ?_
      · exact has_push (fun j => i + j) (fun a => a - i) (fun a => (idx i a).1) t3
      · exact has_push (fun j => i + j) (fun a => a - i) (fun a => (idx i a).1) t4
    · refine (step_a hG cQ hQU (injf i) (ref i) (fun j => hU _) (fun j => qv _)
        (has_pull (fun j => i - j) s1 h)).imp ?_ ?_
      · exact has_push (fun j => i - j) (fun a => i - a) (fun a => (idx i a).2.1) s3
      · exact has_push (fun j => i - j) (fun a => i - a) (fun a => (idx i a).2.1) s4
  · intro i h
    obtain ⟨⟨_, t2, _, t4, t5⟩, ⟨_, s2, _, s4, s5⟩⟩ := pat_tab i
    constructor
    · refine (step_d hG cQ hQU (injr i) (rot i) (fun j => hU _) (fun j => qv _)
        (has_pull (fun j => i + j) t2 h)).imp ?_ ?_
      · exact has_push (fun j => i + j) (fun a => a - i) (fun a => (idx i a).1) t4
      · exact has_push (fun j => i + j) (fun a => a - i) (fun a => (idx i a).1) t5
    · refine (step_d hG cQ hQU (injf i) (ref i) (fun j => hU _) (fun j => qv _)
        (has_pull (fun j => i - j) s2 h)).imp ?_ ?_
      · exact has_push (fun j => i - j) (fun a => i - a) (fun a => (idx i a).2.1) s4
      · exact has_push (fun j => i - j) (fun a => i - a) (fun a => (idx i a).2.1) s5

/-- A full component of one side of the ring. -/
lemma full_side {V : Type} {G : SimpleGraph V}
    (h5 : ∀ T : Finset V, T.card ≤ 4 → (G.induce (T : Set V)ᶜ).Preconnected) {v : Fin 5 → V}
    {A B : Set V} (dAB : Disjoint A B) (hAB : ∀ u, u ∉ Set.range v ↔ u ∈ A ∨ u ∈ B)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ P ⊆ A, (G.induce P).Connected ∧ ∀ i, E G {v i} P := by
  classical
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have haS : a ∈ (Set.range v)ᶜ := (hAB a).2 (Or.inl ha)
  have hbS : b ∈ (Set.range v)ᶜ := (hAB b).2 (Or.inr hb)
  have hPA : Comp G (Set.range v)ᶜ a ⊆ A := by
    rintro u ⟨h1, h2, r⟩
    refine reach_ind r (fun u => u ∈ A) ha ?_
    intro p q _ hq hp e
    exact ((hAB q).1 hq).resolve_right (fun h => hno p hp q h e)
  refine ⟨Comp G (Set.range v)ᶜ a, hPA, comp_conn haS, fun i => ?_⟩
  by_contra hE
  let T : Finset V := (Finset.univ.image v).erase (v i)
  have memT (u : V) : u ∈ T ↔ u ≠ v i ∧ u ∈ Set.range v := by
    simp only [T, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
  have hT : T.card ≤ 4 := by
    have h1 : (Finset.univ.image v).card ≤ 5 := Finset.card_image_le.trans (by simp)
    have h2 := Finset.card_erase_of_mem (Finset.mem_image_of_mem v (Finset.mem_univ i))
    change T.card = _ at h2
    omega
  have := no_small_cut (h5 T hT) (c := a) (v := b) (fun h => haS ((memT a).1 h).2)
    (fun h => hbS ((memT b).1 h).2) (fun u => u ∈ Comp G (Set.range v)ᶜ a) (comp_self haS) (by
      intro u w hu hw e
      by_cases h : w ∈ Set.range v
      · have hwi : w = v i := by
          by_contra hne
          exact hw ((memT w).2 ⟨hne, h⟩)
        subst hwi
        exact absurd ⟨_, rfl, u, hu, e.symm⟩ hE
      · exact comp_closed hu h e)
  exact Set.disjoint_left.1 dAB (hPA this) hb

theorem ring_free {V : Type} [Fintype V] {G : SimpleGraph V} (hG : Admissible G) (hs : Smaller V)
    (hnc : ¬ G.Colorable 4)
    (h5 : ∀ T : Finset V, T.card ≤ 4 → (G.induce (T : Set V)ᶜ).Preconnected) {v : Fin 5 → V}
    (inj : Function.Injective v) (hr : ∀ i, G.Adj (v i) (v (i + 1)))
    {A B : Set V} (hA : A.Nontrivial) (hB : B.Nontrivial) (dAB : Disjoint A B)
    (hAB : ∀ u, u ∉ Set.range v ↔ u ∈ A ∨ u ∈ B)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) : False := by
  have hBA : ∀ u, u ∉ Set.range v ↔ u ∈ B ∨ u ∈ A := fun u => (hAB u).trans or_comm
  have hno' : ∀ b ∈ B, ∀ a ∈ A, ¬ G.Adj b a := fun b hb a ha e => hno a ha b hb e.symm
  obtain ⟨P, sP, cP, vP⟩ := full_side h5 dAB hAB hno hA.nonempty hB.nonempty
  obtain ⟨Q, sQ, cQ, vQ⟩ := full_side h5 dAB.symm hBA hno' hB.nonempty hA.nonempty
  have oB {k : V} (hk : k ∈ B) : k ∉ A ∪ Set.range v := by
    rintro (h | h)
    exacts [Set.disjoint_left.1 dAB h hk, (hAB k).2 (Or.inr hk) h]
  have oA {k : V} (hk : k ∈ A) : k ∉ B ∪ Set.range v := by
    rintro (h | h)
    exacts [Set.disjoint_left.1 dAB hk h, (hAB k).2 (Or.inl hk) h]
  obtain ⟨s, hsF, h1⟩ := side_family hG hs (U := A ∪ Set.range v) cQ (fun k h => oB (sQ h)) inj hr
    (fun i => Or.inr ⟨i, rfl⟩) vQ (fun q _ => by
      obtain ⟨b, hb, hne⟩ := hB.exists_ne q
      exact ⟨b, oB hb, hne⟩)
  obtain ⟨t, htF, h2⟩ := side_family hG hs (U := B ∪ Set.range v) cP (fun k h => oA (sP h)) inj hr
    (fun i => Or.inr ⟨i, rfl⟩) vP (fun q _ => by
      obtain ⟨b, hb, hne⟩ := hA.exists_ne q
      exact ⟨b, oA hb, hne⟩)
  have fin {q : Fin 5 → Fin 4} (hf : Has G (A ∪ Set.range v) v q)
      (hg : Has G (B ∪ Set.range v) v q) : False := by
    obtain ⟨f, hf, f1⟩ := hf
    obtain ⟨g, hg, g1⟩ := hg
    refine hnc (glue_pattern (S := Set.range v) (A := A) (B := B) (fun u => ?_) hno hf hg ?_)
    · by_cases h : u ∈ Set.range v
      · exact Or.inr (Or.inr h)
      · exact ((hAB u).1 h).imp id Or.inl
    · rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
      exact (f1 j k).trans (g1 j k).symm
  obtain ⟨i, ⟨a, b⟩ | ⟨a, b⟩⟩ := fam_two s hsF t htF
  · exact fin ((h1 i).1 a) ((h2 i).1 b)
  · exact fin ((h1 i).2 a) ((h2 i).2 b)

end OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro V _ G hG hs hnc h5 v A B inj hr hA hB dAB hAB hno
  exact OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2.ring_free hG hs hnc h5 inj hr hA hB dAB hAB hno
