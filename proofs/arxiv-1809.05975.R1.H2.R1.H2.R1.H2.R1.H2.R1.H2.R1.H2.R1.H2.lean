import OMAReductions.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Birkhoff (1913): the diamond is D-reducible. A coloring of the graph without the four inner
vertices is read on the 6-ring. Kempe swaps move between ring patterns; two crossing chains and the
contracted diamond give a `K_5` minor, so the chains do not cross. A finite table moves each of
the 15 bad patterns to one of the 16 patterns that extend.
-/

namespace OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2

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

lemma comp_symm {V : Type} {G : SimpleGraph V} {M : Set V} {a b : V} (h : b ∈ Comp G M a) :
    a ∈ Comp G M b := by
  obtain ⟨ha, hb, r⟩ := h
  exact ⟨hb, ha, r.symm⟩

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


/-- A chain that reaches a connected set `Y` touches it before it enters `Y`. -/
lemma touch_set {V : Type} {G : SimpleGraph V} {M Y : Set V} {x y : V} (hxY : x ∉ Y) (hyY : y ∈ Y)
    (h : y ∈ Comp G M x) : x ∈ M \ Y ∧ E G (Comp G (M \ Y) x) Y := by
  obtain ⟨hx, hy, r⟩ := h
  have hx' : x ∈ M \ Y := ⟨hx, hxY⟩
  refine ⟨hx', ?_⟩
  by_contra hno
  have := reach_ind r (fun u => u ∈ Comp G (M \ Y) x) (comp_self hx') (by
    intro u v _ hv hu e
    refine comp_closed hu ⟨hv, ?_⟩ e
    intro hvY
    exact hno ⟨u, hu, v, hvY, e⟩)
  exact (comp_sub this).2 hyY

/-- Two crossing chains over a ring that is cut into four arcs `S1 T1 S2 T2`. -/
lemma cross_four {V : Type} {G : SimpleGraph V} (hG : Admissible G) {U Q M N S1 T1 S2 T2 : Set V}
    (cQ : (G.induce Q).Connected) (hQU : ∀ k ∈ Q, k ∉ U) (hMU : M ⊆ U) (hNU : N ⊆ U)
    (hMN : Disjoint M N) (cS1 : (G.induce S1).Connected) (cT1 : (G.induce T1).Connected)
    (cS2 : (G.induce S2).Connected) (cT2 : (G.induce T2).Connected)
    (s1 : S1 ⊆ M) (s2 : S2 ⊆ M) (t1 : T1 ⊆ N) (t2 : T2 ⊆ N)
    (dS : Disjoint S1 S2) (dT : Disjoint T1 T2)
    (e1 : E G S1 T1) (e2 : E G T1 S2) (e3 : E G S2 T2) (e4 : E G T2 S1)
    (q1 : E G S1 Q) (q2 : E G T1 Q) (q3 : E G S2 Q) (q4 : E G T2 Q)
    {x y z w : V} (hx : x ∈ S1) (hy : y ∈ S2) (hz : z ∈ T1) (hw : w ∈ T2)
    (h1 : y ∈ Comp G M x) (h2 : w ∈ Comp G N z) : False := by
  obtain ⟨xM, tX⟩ := touch_set (Set.disjoint_left.1 dS hx) hy h1
  obtain ⟨zN, tZ⟩ := touch_set (Set.disjoint_left.1 dT hz) hw h2
  have iS : S1 ⊆ Comp G (M \ S2) x := sub_comp hx (fun u hu => ⟨s1 hu, Set.disjoint_left.1 dS hu⟩) cS1
  have iT : T1 ⊆ Comp G (N \ T2) z := sub_comp hz (fun u hu => ⟨t1 hu, Set.disjoint_left.1 dT hu⟩) cT1
  have dMQ : Disjoint M Q := Set.disjoint_left.2 (fun k h h' => hQU k h' (hMU h))
  have dNQ : Disjoint N Q := Set.disjoint_left.2 (fun k h h' => hQU k h' (hNU h))
  have jX : Comp G (M \ S2) x ⊆ M := fun u hu => (comp_sub hu).1
  have jZ : Comp G (N \ T2) z ⊆ N := fun u hu => (comp_sub hu).1
  exact no_k5 hG (Comp G (M \ S2) x) S2 (Comp G (N \ T2) z) T2 Q
    (comp_conn xM) cS2 (comp_conn zN) cT2 cQ
    (Set.disjoint_left.2 (fun k h h' => (comp_sub h).2 h')) (hMN.mono jX jZ) (hMN.mono jX t2)
    (dMQ.mono_left jX) (hMN.mono s2 jZ) (hMN.mono s2 t2) (dMQ.mono_left s2)
    (Set.disjoint_left.2 (fun k h h' => (comp_sub h).2 h')) (dNQ.mono_left jZ) (dNQ.mono_left t2)
    tX (e1.mono iS iT) (e4.symm.mono iS subset_rfl) (q1.mono iS subset_rfl)
    (e2.symm.mono subset_rfl iT) e3 q3 tZ (q2.mono iT subset_rfl) q4

/-- Two crossing chains over an alternating ring `x z y w u v`. -/
lemma cross_six {V : Type} {G : SimpleGraph V} (hG : Admissible G) {U Q M N : Set V}
    (cQ : (G.induce Q).Connected) (hQU : ∀ k ∈ Q, k ∉ U) (hMU : M ⊆ U) (hNU : N ⊆ U)
    (hMN : Disjoint M N) {x z y w u v : V}
    (exz : G.Adj x z) (ezy : G.Adj z y) (eyw : G.Adj y w) (ewu : G.Adj w u) (euv : G.Adj u v)
    (evx : G.Adj v x) (nxy : x ≠ y) (nzw : z ≠ w) (nyu : y ≠ u) (nvz : v ≠ z) (nvw : v ≠ w)
    (yM : y ∈ M) (uM : u ∈ M) (wN : w ∈ N) (zN : z ∈ N) (vN : v ∈ N)
    (qx : E G {x} Q) (qz : E G {z} Q) (qy : E G {y} Q) (qw : E G {w} Q)
    (qv : E G {v} Q)
    (h1 : y ∈ Comp G M x) (h2 : w ∈ Comp G N z) : False := by
  have sg {a : V} {s : Set V} (h : a ∈ s) : ({a} : Set V) ⊆ s := Set.singleton_subset_iff.2 h
  have dMQ : Disjoint M Q := Set.disjoint_left.2 (fun k h h' => hQU k h' (hMU h))
  have dNQ : Disjoint N Q := Set.disjoint_left.2 (fun k h h' => hQU k h' (hNU h))
  have nMN {k : V} (h : k ∈ M) (h' : k ∈ N) : False := Set.disjoint_left.1 hMN h h'
  obtain ⟨xM, tX⟩ := touch_set (Y := {y}) nxy rfl h1
  obtain ⟨zN', tZ⟩ := touch_set (Y := {w}) nzw rfl h2
  have jX : Comp G (M \ {y}) x ⊆ M := fun u hu => (comp_sub hu).1
  have jZ : Comp G (N \ {w}) z ⊆ N := fun u hu => (comp_sub hu).1
  have xX := comp_self (G := G) xM
  have zZ := comp_self (G := G) zN'
  have dXy : Disjoint (Comp G (M \ {y}) x) {y} :=
    Set.disjoint_left.2 (fun k h h' => (comp_sub h).2 h')
  have dZw : Disjoint (Comp G (N \ {w}) z) {w} :=
    Set.disjoint_left.2 (fun k h h' => (comp_sub h).2 h')
  by_cases hu : u ∈ Comp G (M \ {y}) x
  · exact no_k5 hG (Comp G (M \ {y}) x) {y} (Comp G (N \ {w}) z) {w} Q
      (comp_conn xM) (conn_singleton G y) (comp_conn zN') (conn_singleton G w) cQ
      dXy (hMN.mono jX jZ) (hMN.mono jX (sg wN))
      (dMQ.mono_left jX) (hMN.mono (sg yM) jZ) (hMN.mono (sg yM) (sg wN)) (dMQ.mono_left (sg yM))
      dZw (dNQ.mono_left jZ) (dNQ.mono_left (sg wN))
      tX ⟨x, xX, z, zZ, exz⟩ ⟨u, hu, w, rfl, ewu.symm⟩ (qx.mono (sg xX) subset_rfl)
      ⟨y, rfl, z, zZ, ezy.symm⟩ ⟨y, rfl, w, rfl, eyw⟩ qy tZ (qz.mono (sg zZ) subset_rfl) qw
  have cwu : (G.induce ({w} ∪ {u} : Set V)).Connected :=
    conn_union (conn_singleton G w) (conn_singleton G u) ⟨w, rfl, u, rfl, ewu⟩
  by_cases hv : v ∈ Comp G (N \ {w}) z
  · -- the chain of `v` avoids `z` or not
    have hzv : z ∈ Comp G N v := by
      obtain ⟨a, b, r⟩ := hv
      exact ⟨vN, zN, (reach_mono (fun k hk => hk.1) a b r).symm⟩
    obtain ⟨vN', tV⟩ := touch_set (Y := {z}) nvz rfl hzv
    have jV : Comp G (N \ {z}) v ⊆ N := fun u hu => (comp_sub hu).1
    have vV := comp_self (G := G) vN'
    have dVz : Disjoint {z} (Comp G (N \ {z}) v) :=
      Set.disjoint_left.2 (fun k h h' => (comp_sub h').2 h)
    by_cases hw : w ∈ Comp G (N \ {z}) v
    · exact no_k5 hG (Comp G (M \ {y}) x) {y} {z} (Comp G (N \ {z}) v) Q
        (comp_conn xM) (conn_singleton G y) (conn_singleton G z) (comp_conn vN') cQ
        dXy (hMN.mono jX (sg zN)) (hMN.mono jX jV) (dMQ.mono_left jX)
        (hMN.mono (sg yM) (sg zN)) (hMN.mono (sg yM) jV) (dMQ.mono_left (sg yM))
        dVz (dNQ.mono_left (sg zN)) (dNQ.mono_left jV)
        tX ⟨x, xX, z, rfl, exz⟩ ⟨x, xX, v, vV, evx.symm⟩ (qx.mono (sg xX) subset_rfl)
        ⟨y, rfl, z, rfl, ezy.symm⟩ ⟨y, rfl, w, hw, eyw⟩ qy tV.symm qz
        (qv.mono (sg vV) subset_rfl)
    · have cY : (G.induce ({y} ∪ ({w} ∪ {u}) : Set V)).Connected :=
        conn_union (conn_singleton G y) cwu ⟨y, rfl, w, Or.inl rfl, eyw⟩
      refine no_k5 hG (Comp G (M \ {y}) x) ({y} ∪ ({w} ∪ {u})) {z} (Comp G (N \ {z}) v) Q
        (comp_conn xM) cY (conn_singleton G z) (comp_conn vN') cQ
        ?_ (hMN.mono jX (sg zN)) (hMN.mono jX jV) (dMQ.mono_left jX)
        ?_ ?_ ?_
        dVz (dNQ.mono_left (sg zN)) (dNQ.mono_left jV)
        (tX.mono subset_rfl Set.subset_union_left) ⟨x, xX, z, rfl, exz⟩ ⟨x, xX, v, vV, evx.symm⟩
        (qx.mono (sg xX) subset_rfl)
        ⟨y, Or.inl rfl, z, rfl, ezy.symm⟩ ⟨u, Or.inr (Or.inr rfl), v, vV, euv⟩
        (qy.mono Set.subset_union_left subset_rfl) tV.symm qz
        (qv.mono (sg vV) subset_rfl)
      · refine Set.disjoint_left.2 ?_
        rintro k h (rfl | rfl | rfl)
        exacts [(comp_sub h).2 rfl, nMN (jX h) wN, hu h]
      · refine Set.disjoint_left.2 ?_
        rintro k (rfl | rfl | rfl) h
        exacts [nMN yM (h ▸ zN), nzw h.symm, nMN uM (h ▸ zN)]
      · refine Set.disjoint_left.2 ?_
        rintro k (rfl | rfl | rfl) h
        exacts [nMN yM (jV h), hw h, nMN uM (jV h)]
      · refine Set.disjoint_left.2 ?_
        rintro k (rfl | rfl | rfl) h
        exacts [hQU _ h (hMU yM), hQU _ h (hNU wN), hQU _ h (hMU uM)]
  · have cW : (G.induce (({w} ∪ {u}) ∪ {v} : Set V)).Connected :=
      conn_union cwu (conn_singleton G v) ⟨u, Or.inr rfl, v, rfl, euv⟩
    refine no_k5 hG (Comp G (M \ {y}) x) {y} (Comp G (N \ {w}) z) (({w} ∪ {u}) ∪ {v}) Q
      (comp_conn xM) (conn_singleton G y) (comp_conn zN') cW cQ
      dXy (hMN.mono jX jZ) ?_
      (dMQ.mono_left jX) (hMN.mono (sg yM) jZ) ?_ (dMQ.mono_left (sg yM))
      ?_ (dNQ.mono_left jZ) ?_
      tX ⟨x, xX, z, zZ, exz⟩ ⟨x, xX, v, Or.inr rfl, evx.symm⟩ (qx.mono (sg xX) subset_rfl)
      ⟨y, rfl, z, zZ, ezy.symm⟩ ⟨y, rfl, w, Or.inl (Or.inl rfl), eyw⟩ qy
      (tZ.mono subset_rfl (fun k hk => Or.inl (Or.inl hk))) (qz.mono (sg zZ) subset_rfl)
      (qw.mono (fun k hk => Or.inl (Or.inl hk)) subset_rfl)
    · refine Set.disjoint_left.2 ?_
      rintro k h ((rfl | rfl) | rfl)
      exacts [nMN (jX h) wN, hu h, nMN (jX h) vN]
    · refine Set.disjoint_left.2 ?_
      rintro k h ((h' | h') | h')
      exacts [nMN yM (h.symm.trans h' ▸ wN), nyu (h.symm.trans h'), nMN yM (h.symm.trans h' ▸ vN)]
    · refine Set.disjoint_left.2 ?_
      rintro k h ((rfl | rfl) | rfl)
      exacts [(comp_sub h).2 rfl, nMN uM (jZ h), hv h]
    · refine Set.disjoint_left.2 ?_
      rintro k ((rfl | rfl) | rfl) h
      exacts [hQU _ h (hNU wN), hQU _ h (hMU uM), hQU _ h (hNU vN)]

private def Real {V : Type} (G : SimpleGraph V) (U : Set V) (r : Fin 6 → V) (c : Fin 6 → Fin 4) :
    Prop := ∃ f, Proper G U f ∧ ∀ i, f (r i) = c i

/-- `Q` is a connected hub outside `U`, and `r` is a 6-ring in `U` that the hub touches. -/
private structure Ring {V : Type} (G : SimpleGraph V) (U Q : Set V) (r : Fin 6 → V) : Prop where
  cQ : (G.induce Q).Connected
  hQU : ∀ k ∈ Q, k ∉ U
  inj : Function.Injective r
  adj : ∀ i, G.Adj (r i) (r (i + 1))
  mem : ∀ i, r i ∈ U
  hub : ∀ i, E G {r i} Q

private def Arc {V : Type} (r : Fin 6 → V) (s : Fin 6) (l : ℕ) : Set V :=
  {u | ∃ i, (i - s).val < l ∧ u = r i}

lemma arc_step : ∀ (l : Fin 6) (s : Fin 6), 1 ≤ l.val → ∃ j : Fin 6, (j - s).val < l.val ∧
    ∀ i : Fin 6, (i - s).val < l.val + 1 ↔ (i - s).val < l.val ∨ i = j + 1 := by decide +kernel

lemma arc_base : ∀ s i : Fin 6, (i - s).val < 1 ↔ i = s := by decide +kernel

lemma conn_arc {V : Type} {G : SimpleGraph V} {r : Fin 6 → V}
    (adj : ∀ i, G.Adj (r i) (r (i + 1))) (s : Fin 6) :
    ∀ l : ℕ, 1 ≤ l → l ≤ 6 → (G.induce (Arc r s l)).Connected := by
  intro l h1
  induction l, h1 using Nat.le_induction with
  | base =>
    intro _
    have : Arc r s 1 = {r s} := by
      ext u
      constructor
      · rintro ⟨i, hi, rfl⟩
        rw [(arc_base s i).1 hi]; rfl
      · rintro rfl
        exact ⟨s, (arc_base s s).2 rfl, rfl⟩
    rw [this]
    exact conn_singleton G _
  | succ l h1 ih =>
    intro h6
    obtain ⟨j, hj, hi⟩ := arc_step ⟨l, h6⟩ s h1
    have : Arc r s (l + 1) = Arc r s l ∪ {r (j + 1)} := by
      ext u
      constructor
      · rintro ⟨i, h, rfl⟩
        rcases (hi i).1 h with h | rfl
        · exact Or.inl ⟨i, h, rfl⟩
        · exact Or.inr rfl
      · rintro (⟨i, h, rfl⟩ | rfl)
        · exact ⟨i, (hi i).2 (Or.inl h), rfl⟩
        · exact ⟨j + 1, (hi _).2 (Or.inr rfl), rfl⟩
    rw [this]
    exact conn_union (ih (Nat.le_of_succ_le h6)) (conn_singleton G _) ⟨r j, ⟨j, hj, rfl⟩, _, rfl, adj j⟩

/-- Kempe swap of the component of `x`, read on the ring. -/
lemma real_swap {V : Type} {G : SimpleGraph V} {U : Set V} {r : Fin 6 → V} {c d : Fin 6 → Fin 4}
    {f : V → Fin 4} (hf : Proper G U f) (hc : ∀ i, f (r i) = c i) (x : V) (a b : Fin 4)
    (h1 : ∀ i, r i ∈ Comp G {u | u ∈ U ∧ (f u = a ∨ f u = b)} x → d i = Equiv.swap a b (c i))
    (h2 : ∀ i, r i ∉ Comp G {u | u ∈ U ∧ (f u = a ∨ f u = b)} x → d i = c i) : Real G U r d := by
  obtain ⟨g, hg, g1, g2⟩ := kempe hf x a b
  refine ⟨g, hg, fun i => ?_⟩
  by_cases h : r i ∈ Comp G {u | u ∈ U ∧ (f u = a ∨ f u = b)} x
  · rw [g1 _ h, h1 i h, hc]
  · rw [g2 _ h, h2 i h, hc]

/-- Four arcs `S1 T1 S2 T2` (start, length) with colors `a b` on `S` and `p q` on `T`. -/
private def FourOK (c d e : Fin 6 → Fin 4) (a b p q : Fin 4) (s1 : Fin 6) (l1 : ℕ) (s2 : Fin 6)
    (l2 : ℕ) (s3 : Fin 6) (l3 : ℕ) (s4 : Fin 6) (l4 : ℕ) : Prop :=
  (∀ t : Fin 4, (t = a ∨ t = b) → (t = p ∨ t = q) → False) ∧
  (1 ≤ l1 ∧ l1 ≤ 6) ∧ (1 ≤ l2 ∧ l2 ≤ 6) ∧ (1 ≤ l3 ∧ l3 ≤ 6) ∧ (1 ≤ l4 ∧ l4 ≤ 6) ∧
  (∀ i : Fin 6, (i - s1).val < l1 ∨ (i - s2).val < l2 ∨ (i - s3).val < l3 ∨ (i - s4).val < l4) ∧
  (∀ i : Fin 6, (i - s1).val < l1 → (c i = a ∨ c i = b) ∧ ¬ (i - s3).val < l3 ∧
    d i = Equiv.swap a b (c i) ∧ e i = c i) ∧
  (∀ i : Fin 6, (i - s2).val < l2 → (c i = p ∨ c i = q) ∧ ¬ (i - s4).val < l4 ∧
    d i = c i ∧ e i = Equiv.swap p q (c i)) ∧
  (∀ i : Fin 6, (i - s3).val < l3 → (c i = a ∨ c i = b) ∧ d i = c i ∧ e i = c i) ∧
  (∀ i : Fin 6, (i - s4).val < l4 → (c i = p ∨ c i = q) ∧ d i = c i ∧ e i = c i) ∧
  (∃ i : Fin 6, (i - s1).val < l1 ∧ (i + 1 - s2).val < l2) ∧
  (∃ i : Fin 6, (i - s2).val < l2 ∧ (i + 1 - s3).val < l3) ∧
  (∃ i : Fin 6, (i - s3).val < l3 ∧ (i + 1 - s4).val < l4) ∧
  (∃ i : Fin 6, (i - s4).val < l4 ∧ (i + 1 - s1).val < l1)

set_option synthInstance.maxSize 4000 in
private instance (c d e : Fin 6 → Fin 4) (a b p q : Fin 4) (s1 : Fin 6) (l1 : ℕ) (s2 : Fin 6)
    (l2 : ℕ) (s3 : Fin 6) (l3 : ℕ) (s4 : Fin 6) (l4 : ℕ) :
    Decidable (FourOK c d e a b p q s1 l1 s2 l2 s3 l3 s4 l4) := by
  unfold FourOK; infer_instance

lemma step_four {V : Type} {G : SimpleGraph V} (hG : Admissible G) {U Q : Set V} {r : Fin 6 → V}
    (R : Ring G U Q r) {c d e : Fin 6 → Fin 4} (a b p q : Fin 4) (s1 : Fin 6) (l1 : ℕ)
    (s2 : Fin 6) (l2 : ℕ) (s3 : Fin 6) (l3 : ℕ) (s4 : Fin 6) (l4 : ℕ)
    (ok : FourOK c d e a b p q s1 l1 s2 l2 s3 l3 s4 l4) (hd : ¬ Real G U r d)
    (he : ¬ Real G U r e) : ¬ Real G U r c := by
  obtain ⟨sep, ⟨L1, L1'⟩, ⟨L2, L2'⟩, ⟨L3, L3'⟩, ⟨L4, L4'⟩, cov, o1, o2, o3, o4, ⟨i1, a1, b1⟩,
    ⟨i2, a2, b2⟩, ⟨i3, a3, b3⟩, ⟨i4, a4, b4⟩⟩ := ok
  rintro ⟨f, hf, hc⟩
  have z (s : Fin 6) {l : ℕ} (h : 1 ≤ l) : r s ∈ Arc r s l :=
    ⟨s, by rw [sub_self]; exact h, rfl⟩
  have col {i : Fin 6} {x y : Fin 4} (h : c i = x ∨ c i = y) :
      r i ∈ {u | u ∈ U ∧ (f u = x ∨ f u = y)} := ⟨R.mem i, by rw [hc]; exact h⟩
  have sub1 : Arc r s1 l1 ⊆ {u | u ∈ U ∧ (f u = a ∨ f u = b)} := by
    rintro _ ⟨i, h, rfl⟩; exact col (o1 i h).1
  have sub2 : Arc r s2 l2 ⊆ {u | u ∈ U ∧ (f u = p ∨ f u = q)} := by
    rintro _ ⟨i, h, rfl⟩; exact col (o2 i h).1
  have sub3 : Arc r s3 l3 ⊆ {u | u ∈ U ∧ (f u = a ∨ f u = b)} := by
    rintro _ ⟨i, h, rfl⟩; exact col (o3 i h).1
  have sub4 : Arc r s4 l4 ⊆ {u | u ∈ U ∧ (f u = p ∨ f u = q)} := by
    rintro _ ⟨i, h, rfl⟩; exact col (o4 i h).1
  have c1 := conn_arc R.adj s1 l1 L1 L1'
  have c2 := conn_arc R.adj s2 l2 L2 L2'
  have c3 := conn_arc R.adj s3 l3 L3 L3'
  have c4 := conn_arc R.adj s4 l4 L4 L4'
  have notS {i : Fin 6} (h : c i = p ∨ c i = q) (x : V) :
      r i ∉ Comp G {u | u ∈ U ∧ (f u = a ∨ f u = b)} x := fun h' =>
    sep (c i) (by have := (comp_sub h').2; rwa [hc] at this) h
  have notT {i : Fin 6} (h : c i = a ∨ c i = b) (x : V) :
      r i ∉ Comp G {u | u ∈ U ∧ (f u = p ∨ f u = q)} x := fun h' =>
    sep (c i) h (by have := (comp_sub h').2; rwa [hc] at this)
  by_cases k1 : ∃ y ∈ Arc r s3 l3, y ∈ Comp G {u | u ∈ U ∧ (f u = a ∨ f u = b)} (r s1)
  · by_cases k2 : ∃ y ∈ Arc r s4 l4, y ∈ Comp G {u | u ∈ U ∧ (f u = p ∨ f u = q)} (r s2)
    · obtain ⟨y, hy, k1⟩ := k1
      obtain ⟨w, hw, k2⟩ := k2
      have hub (s : Fin 6) (l : ℕ) (h : 1 ≤ l) : E G (Arc r s l) Q :=
        (R.hub s).mono (Set.singleton_subset_iff.2 (z s h)) subset_rfl
      refine cross_four hG R.cQ R.hQU (fun _ h => h.1) (fun _ h => h.1)
        (Set.disjoint_left.2 fun k h h' => sep _ h.2 h'.2) c1 c2 c3 c4 sub1 sub3 sub2 sub4 ?_ ?_
        ⟨_, ⟨i1, a1, rfl⟩, _, ⟨_, b1, rfl⟩, R.adj i1⟩ ⟨_, ⟨i2, a2, rfl⟩, _, ⟨_, b2, rfl⟩, R.adj i2⟩
        ⟨_, ⟨i3, a3, rfl⟩, _, ⟨_, b3, rfl⟩, R.adj i3⟩ ⟨_, ⟨i4, a4, rfl⟩, _, ⟨_, b4, rfl⟩, R.adj i4⟩
        (hub _ _ L1) (hub _ _ L2) (hub _ _ L3) (hub _ _ L4) (z s1 L1) hy (z s2 L2) hw k1 k2
      · refine Set.disjoint_left.2 ?_
        rintro _ ⟨i, h, rfl⟩ ⟨j, h', e⟩
        exact (o1 i h).2.1 (R.inj e ▸ h')
      · refine Set.disjoint_left.2 ?_
        rintro _ ⟨i, h, rfl⟩ ⟨j, h', e⟩
        exact (o2 i h).2.1 (R.inj e ▸ h')
    · refine he (real_swap hf hc (r s2) p q (fun i h => ?_) (fun i h => ?_))
      · rcases cov i with h' | h' | h' | h'
        · exact absurd h (notT (o1 i h').1 _)
        · exact (o2 i h').2.2.2
        · exact absurd h (notT (o3 i h').1 _)
        · exact absurd ⟨r i, ⟨i, h', rfl⟩, h⟩ k2
      · rcases cov i with h' | h' | h' | h'
        · exact (o1 i h').2.2.2
        · exact absurd (sub_comp (z s2 L2) sub2 c2 ⟨i, h', rfl⟩) h
        · exact (o3 i h').2.2
        · exact (o4 i h').2.2
  · refine hd (real_swap hf hc (r s1) a b (fun i h => ?_) (fun i h => ?_))
    · rcases cov i with h' | h' | h' | h'
      · exact (o1 i h').2.2.1
      · exact absurd h (notS (o2 i h').1 _)
      · exact absurd ⟨r i, ⟨i, h', rfl⟩, h⟩ k1
      · exact absurd h (notS (o4 i h').1 _)
    · rcases cov i with h' | h' | h' | h'
      · exact absurd (sub_comp (z s1 L1) sub1 c1 ⟨i, h', rfl⟩) h
      · exact (o2 i h').2.2.1
      · exact (o3 i h').2.1
      · exact (o4 i h').2.1

/-- The links between ring vertices of the same parity. -/
private def lk (p02 p04 p24 q13 q15 q35 : Bool) (i j : Fin 6) : Bool :=
  (![![true, false, p02, false, p04, false], ![false, true, false, q13, false, q15],
    ![p02, false, true, false, p24, false], ![false, q13, false, true, false, q35],
    ![p04, false, p24, false, true, false], ![false, q15, false, q35, false, true]] :
    Fin 6 → Fin 6 → Bool) i j

private def Triv (x y z : Bool) : Bool :=
  !(x && y && !z) && !(x && z && !y) && !(y && z && !x)

private def SixOK (c : Fin 6 → Fin 4) (a b p q : Fin 4) (L : List (Fin 6 → Fin 4)) : Prop :=
  (∀ t : Fin 4, (t = a ∨ t = b) → (t = p ∨ t = q) → False) ∧
  (c 0 = a ∨ c 0 = b) ∧ (c 2 = a ∨ c 2 = b) ∧ (c 4 = a ∨ c 4 = b) ∧
  (c 1 = p ∨ c 1 = q) ∧ (c 3 = p ∨ c 3 = q) ∧ (c 5 = p ∨ c 5 = q) ∧
  ∀ p02 p04 p24 q13 q15 q35 : Bool, Triv p02 p04 p24 = true → Triv q13 q15 q35 = true →
    ¬ (p02 = true ∧ q13 = true) → ¬ (q13 = true ∧ p24 = true) → ¬ (p24 = true ∧ q35 = true) →
    ¬ (q35 = true ∧ p04 = true) → ¬ (p04 = true ∧ q15 = true) → ¬ (q15 = true ∧ p02 = true) →
    ∃ i : Fin 6, ∃ d ∈ L, ∀ j, d j = if lk p02 p04 p24 q13 q15 q35 i j = true then
      (if i.val % 2 = 0 then Equiv.swap a b (c j) else Equiv.swap p q (c j)) else c j

set_option synthInstance.maxSize 4000 in
private instance (c : Fin 6 → Fin 4) (a b p q : Fin 4) (L : List (Fin 6 → Fin 4)) :
    Decidable (SixOK c a b p q L) := by
  unfold SixOK; infer_instance

lemma triv_of {V : Type} {G : SimpleGraph V} {M : Set V} {x y z : V} (P Q R : Bool)
    (h1 : P = true ↔ y ∈ Comp G M x) (h2 : Q = true ↔ z ∈ Comp G M x)
    (h3 : R = true ↔ z ∈ Comp G M y) : Triv P Q R = true := by
  have tr {a b c : V} (h : b ∈ Comp G M a) (h' : c ∈ Comp G M b) : c ∈ Comp G M a := by
    obtain ⟨p, q, r⟩ := h
    obtain ⟨p', q', r'⟩ := h'
    exact ⟨p, q', r.trans r'⟩
  have k1 : P = true → Q = true → R = true := fun p q => h3.2 (tr (comp_symm (h1.1 p)) (h2.1 q))
  have k2 : P = true → R = true → Q = true := fun p q => h2.2 (tr (h1.1 p) (h3.1 q))
  have k3 : Q = true → R = true → P = true := fun p q => h1.2 (tr (h2.1 p) (comp_symm (h3.1 q)))
  clear h1 h2 h3 tr
  revert P Q R
  decide +kernel

lemma step_six {V : Type} {G : SimpleGraph V} (hG : Admissible G) {U Q : Set V} {r : Fin 6 → V}
    (R : Ring G U Q r) {c : Fin 6 → Fin 4} (a b p q : Fin 4) (L : List (Fin 6 → Fin 4))
    (ok : SixOK c a b p q L) (hL : ∀ d ∈ L, ¬ Real G U r d) : ¬ Real G U r c := by
  classical
  obtain ⟨sep, c0, c2, c4, c1, c3, c5, chk⟩ := ok
  rintro ⟨f, hf, hc⟩
  let M : Set V := {u | u ∈ U ∧ (f u = a ∨ f u = b)}
  let N : Set V := {u | u ∈ U ∧ (f u = p ∨ f u = q)}
  have m0 : r 0 ∈ M := ⟨R.mem 0, by rw [hc]; exact c0⟩
  have m2 : r 2 ∈ M := ⟨R.mem 2, by rw [hc]; exact c2⟩
  have m4 : r 4 ∈ M := ⟨R.mem 4, by rw [hc]; exact c4⟩
  have n1 : r 1 ∈ N := ⟨R.mem 1, by rw [hc]; exact c1⟩
  have n3 : r 3 ∈ N := ⟨R.mem 3, by rw [hc]; exact c3⟩
  have n5 : r 5 ∈ N := ⟨R.mem 5, by rw [hc]; exact c5⟩
  have hMN : Disjoint M N := Set.disjoint_left.2 fun k h h' => sep _ h.2 h'.2
  have MU : M ⊆ U := fun _ h => h.1
  have NU : N ⊆ U := fun _ h => h.1
  have e01 : G.Adj (r 0) (r 1) := R.adj 0
  have e12 : G.Adj (r 1) (r 2) := R.adj 1
  have e23 : G.Adj (r 2) (r 3) := R.adj 2
  have e34 : G.Adj (r 3) (r 4) := R.adj 3
  have e45 : G.Adj (r 4) (r 5) := R.adj 4
  have e50 : G.Adj (r 5) (r 0) := R.adj 5
  have ne {i j : Fin 6} (h : i ≠ j) : r i ≠ r j := R.inj.ne h
  have h := R.hub
  have x1 : ¬ (r 2 ∈ Comp G M (r 0) ∧ r 3 ∈ Comp G N (r 1)) := fun k =>
    cross_six hG R.cQ R.hQU MU NU hMN e01 e12 e23 e34 e45 e50 (ne (by decide)) (ne (by decide))
      (ne (by decide)) (ne (by decide)) (ne (by decide)) m2 m4 n3 n1 n5 (h _) (h _) (h _) (h _)
      (h _) k.1 k.2
  have x2 : ¬ (r 3 ∈ Comp G N (r 1) ∧ r 4 ∈ Comp G M (r 2)) := fun k =>
    cross_six hG R.cQ R.hQU NU MU hMN.symm e12 e23 e34 e45 e50 e01 (ne (by decide))
      (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide)) n3 n5 m4 m2 m0 (h _)
      (h _) (h _) (h _) (h _) k.1 k.2
  have x3 : ¬ (r 4 ∈ Comp G M (r 2) ∧ r 5 ∈ Comp G N (r 3)) := fun k =>
    cross_six hG R.cQ R.hQU MU NU hMN e23 e34 e45 e50 e01 e12 (ne (by decide)) (ne (by decide))
      (ne (by decide)) (ne (by decide)) (ne (by decide)) m4 m0 n5 n3 n1 (h _) (h _) (h _) (h _)
      (h _) k.1 k.2
  have x4 : ¬ (r 5 ∈ Comp G N (r 3) ∧ r 4 ∈ Comp G M (r 0)) := fun k =>
    cross_six hG R.cQ R.hQU NU MU hMN.symm e34 e45 e50 e01 e12 e23 (ne (by decide))
      (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide)) n5 n1 m0 m4 m2 (h _)
      (h _) (h _) (h _) (h _) k.1 (comp_symm k.2)
  have x5 : ¬ (r 4 ∈ Comp G M (r 0) ∧ r 5 ∈ Comp G N (r 1)) := fun k =>
    cross_six hG R.cQ R.hQU MU NU hMN e45 e50 e01 e12 e23 e34 (ne (by decide)) (ne (by decide))
      (ne (by decide)) (ne (by decide)) (ne (by decide)) m0 m2 n1 n5 n3 (h _) (h _) (h _) (h _)
      (h _) (comp_symm k.1) (comp_symm k.2)
  have x6 : ¬ (r 5 ∈ Comp G N (r 1) ∧ r 2 ∈ Comp G M (r 0)) := fun k =>
    cross_six hG R.cQ R.hQU NU MU hMN.symm e50 e01 e12 e23 e34 e45 (ne (by decide))
      (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide)) n1 n3 m2 m0 m4 (h _)
      (h _) (h _) (h _) (h _) (comp_symm k.1) k.2
  have T {P : Prop} [Decidable P] : decide P = true ↔ P := decide_eq_true_iff
  obtain ⟨i, d, hdL, hd⟩ := chk (decide (r 2 ∈ Comp G M (r 0))) (decide (r 4 ∈ Comp G M (r 0)))
    (decide (r 4 ∈ Comp G M (r 2))) (decide (r 3 ∈ Comp G N (r 1)))
    (decide (r 5 ∈ Comp G N (r 1))) (decide (r 5 ∈ Comp G N (r 3)))
    (triv_of _ _ _ T T T) (triv_of _ _ _ T T T) (by simpa only [T] using x1)
    (by simpa only [T] using x2) (by simpa only [T] using x3) (by simpa only [T] using x4)
    (by simpa only [T] using x5) (by simpa only [T] using x6)
  have nM {x : V} {i : Fin 6} (h : r i ∈ N) : r i ∉ Comp G M x := fun h' =>
    Set.disjoint_left.1 hMN (comp_sub h') h
  have nN {x : V} {i : Fin 6} (h : r i ∈ M) : r i ∉ Comp G N x := fun h' =>
    Set.disjoint_left.1 hMN h (comp_sub h')
  have sy {M : Set V} {x y : V} : x ∈ Comp G M y ↔ y ∈ Comp G M x := ⟨comp_symm, comp_symm⟩
  refine hL d hdL ?_
  have ev (i : Fin 6) (hi : i.val % 2 = 0)
      (hl : ∀ j, lk (decide (r 2 ∈ Comp G M (r 0))) (decide (r 4 ∈ Comp G M (r 0)))
        (decide (r 4 ∈ Comp G M (r 2))) (decide (r 3 ∈ Comp G N (r 1)))
        (decide (r 5 ∈ Comp G N (r 1))) (decide (r 5 ∈ Comp G N (r 3))) i j = true ↔
          r j ∈ Comp G M (r i))
      (hd : ∀ j, d j = if lk (decide (r 2 ∈ Comp G M (r 0))) (decide (r 4 ∈ Comp G M (r 0)))
        (decide (r 4 ∈ Comp G M (r 2))) (decide (r 3 ∈ Comp G N (r 1)))
        (decide (r 5 ∈ Comp G N (r 1))) (decide (r 5 ∈ Comp G N (r 3))) i j = true then
      (if i.val % 2 = 0 then Equiv.swap a b (c j) else Equiv.swap p q (c j)) else c j) :
      Real G U r d :=
    real_swap hf hc (r i) a b (fun j h => by rw [hd j, if_pos ((hl j).2 h), if_pos hi])
      (fun j h => by rw [hd j, if_neg (fun h' => h ((hl j).1 h'))])
  have od (i : Fin 6) (hi : ¬ i.val % 2 = 0)
      (hl : ∀ j, lk (decide (r 2 ∈ Comp G M (r 0))) (decide (r 4 ∈ Comp G M (r 0)))
        (decide (r 4 ∈ Comp G M (r 2))) (decide (r 3 ∈ Comp G N (r 1)))
        (decide (r 5 ∈ Comp G N (r 1))) (decide (r 5 ∈ Comp G N (r 3))) i j = true ↔
          r j ∈ Comp G N (r i))
      (hd : ∀ j, d j = if lk (decide (r 2 ∈ Comp G M (r 0))) (decide (r 4 ∈ Comp G M (r 0)))
        (decide (r 4 ∈ Comp G M (r 2))) (decide (r 3 ∈ Comp G N (r 1)))
        (decide (r 5 ∈ Comp G N (r 1))) (decide (r 5 ∈ Comp G N (r 3))) i j = true then
      (if i.val % 2 = 0 then Equiv.swap a b (c j) else Equiv.swap p q (c j)) else c j) :
      Real G U r d :=
    real_swap hf hc (r i) p q (fun j h => by rw [hd j, if_pos ((hl j).2 h), if_neg hi])
      (fun j h => by rw [hd j, if_neg (fun h' => h ((hl j).1 h'))])
  have ff {P : Prop} (h : ¬ P) : false = true ↔ P := ⟨fun h => Bool.noConfusion h, fun h' => absurd h' h⟩
  have tt {P : Prop} (h : P) : true = true ↔ P := ⟨fun _ => h, fun _ => rfl⟩
  fin_cases i
  · refine ev 0 rfl (fun j => ?_) hd
    fin_cases j
    exacts [tt (comp_self m0), ff (nM n1), T, ff (nM n3), T, ff (nM n5)]
  · refine od 1 (by decide) (fun j => ?_) hd
    fin_cases j
    exacts [ff (nN m0), tt (comp_self n1), ff (nN m2), T, ff (nN m4), T]
  · refine ev 2 rfl (fun j => ?_) hd
    fin_cases j
    exacts [T.trans sy, ff (nM n1), tt (comp_self m2), ff (nM n3), T, ff (nM n5)]
  · refine od 3 (by decide) (fun j => ?_) hd
    fin_cases j
    exacts [ff (nN m0), T.trans sy, ff (nN m2), tt (comp_self n3), ff (nN m4), T]
  · refine ev 4 rfl (fun j => ?_) hd
    fin_cases j
    exacts [T.trans sy, ff (nM n1), T.trans sy, ff (nM n3), tt (comp_self m4), ff (nM n5)]
  · refine od 5 (by decide) (fun j => ?_) hd
    fin_cases j
    exacts [ff (nN m0), T.trans sy, ff (nN m2), T.trans sy, ff (nN m4), tt (comp_self n5)]

lemma dead_perm {V : Type} {G : SimpleGraph V} {U : Set V} {r : Fin 6 → V} {d e : Fin 6 → Fin 4}
    (he : ¬ Real G U r e) (π : Fin 4 → Fin 4)
    (h : (∀ s t, π s = π t → s = t) ∧ ∀ i, e i = π (d i)) : ¬ Real G U r d := by
  rintro ⟨f, hf, hd⟩
  exact he ⟨fun v => π (f v), fun u hu v hv a k => hf u hu v hv a (h.1 _ _ k),
    fun i => by rw [h.2 i, ← hd i]⟩

/-- The ring colorings that extend to the four inner vertices of the diamond. -/
private def Ext (c : Fin 6 → Fin 4) : Prop :=
  ∃ x y : Fin 4, x ≠ y ∧ x ≠ c 5 ∧ x ≠ c 0 ∧ y ≠ c 2 ∧ y ≠ c 3 ∧
    (∃ a : Fin 4, a ≠ x ∧ a ≠ y ∧ a ≠ c 0 ∧ a ≠ c 1 ∧ a ≠ c 2) ∧
    ∃ b : Fin 4, b ≠ x ∧ b ≠ y ∧ b ≠ c 3 ∧ b ≠ c 4 ∧ b ≠ c 5

private instance (c : Fin 6 → Fin 4) : Decidable (Ext c) := by unfold Ext; infer_instance

private def bad : List (Fin 6 → Fin 4) :=
  [![0, 1, 0, 1, 2, 1],
    ![0, 1, 0, 2, 0, 2],
    ![0, 1, 2, 1, 2, 3],
    ![0, 1, 2, 3, 0, 1],
    ![0, 1, 0, 1, 0, 1],
    ![0, 1, 0, 2, 0, 3],
    ![0, 1, 2, 1, 3, 1],
    ![0, 1, 2, 0, 2, 3],
    ![0, 1, 2, 0, 3, 1],
    ![0, 1, 2, 1, 3, 2],
    ![0, 1, 2, 3, 0, 2],
    ![0, 1, 2, 0, 1, 3],
    ![0, 1, 2, 0, 3, 2],
    ![0, 1, 2, 3, 1, 2],
    ![0, 1, 2, 0, 1, 2]]

lemma norm_two : ∀ a b : Fin 4, a ≠ b → ∃ π : Fin 4 → Fin 4,
    (∀ s t, π s = π t → s = t) ∧ π a = 0 ∧ π b = 1 := by
  intro a b h
  refine ⟨fun t => Equiv.swap (Equiv.swap a 0 b) 1 (Equiv.swap a 0 t),
    fun s t e => (Equiv.swap a 0).injective ((Equiv.swap _ 1).injective e), ?_, ?_⟩
  · revert a b; decide +kernel
  · revert a b; decide +kernel

set_option synthInstance.maxSize 4000 in
lemma cases_ring : ∀ c2 : Fin 4, 1 ≠ c2 → ∀ c3, c2 ≠ c3 → ∀ c4, c3 ≠ c4 → ∀ c5, c4 ≠ c5 → c5 ≠ 0 →
    Ext ![0, 1, c2, c3, c4, c5] ∨ ![0, 1, c2, c3, c4, c5] ∈ bad ∨
      (fun i => Equiv.swap 2 3 ((![0, 1, c2, c3, c4, c5] : Fin 6 → Fin 4) i)) ∈ bad := by
  decide +kernel

/-- The Birkhoff diamond is D-reducible: no ring coloring is realized. -/
lemma all_dead {V : Type} {G : SimpleGraph V} (hG : Admissible G) {U Q : Set V} {r : Fin 6 → V}
    (R : Ring G U Q r) (X : ∀ c, Ext c → ¬ Real G U r c) (c : Fin 6 → Fin 4)
    (hc : ∀ i, c i ≠ c (i + 1)) : ¬ Real G U r c := by
  have d010121 : ¬ Real G U r ![0, 1, 0, 1, 2, 1] := by
    refine step_six hG R 0 2 1 3 [![0, 3, 0, 1, 2, 1], ![2, 1, 0, 1, 0, 1], ![2, 1, 0, 1, 2, 1]] (by decide +kernel) ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨(X ![0, 3, 0, 1, 2, 1] (by decide +kernel)),
      (X ![2, 1, 0, 1, 0, 1] (by decide +kernel)),
      (X ![2, 1, 0, 1, 2, 1] (by decide +kernel))⟩
  have d010202 : ¬ Real G U r ![0, 1, 0, 2, 0, 2] := by
    refine step_six hG R 0 3 1 2 [![0, 1, 0, 1, 0, 2], ![3, 1, 0, 2, 0, 2], ![3, 1, 0, 2, 3, 2], ![3, 1, 3, 2, 0, 2]] (by decide +kernel) ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨(X ![0, 1, 0, 1, 0, 2] (by decide +kernel)),
      (X ![3, 1, 0, 2, 0, 2] (by decide +kernel)),
      (X ![3, 1, 0, 2, 3, 2] (by decide +kernel)),
      (X ![3, 1, 3, 2, 0, 2] (by decide +kernel))⟩
  have d012123 : ¬ Real G U r ![0, 1, 2, 1, 2, 3] := by
    refine step_six hG R 0 2 1 3 [![0, 3, 2, 1, 2, 3], ![2, 1, 0, 1, 2, 3], ![2, 1, 2, 1, 0, 3], ![2, 1, 2, 1, 2, 3]] (by decide +kernel) ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨(X ![0, 3, 2, 1, 2, 3] (by decide +kernel)),
      (X ![2, 1, 0, 1, 2, 3] (by decide +kernel)),
      (X ![2, 1, 2, 1, 0, 3] (by decide +kernel)),
      (X ![2, 1, 2, 1, 2, 3] (by decide +kernel))⟩
  have d012301 : ¬ Real G U r ![0, 1, 2, 3, 0, 1] := by
    refine step_six hG R 0 2 1 3 [![0, 3, 2, 3, 0, 1], ![2, 1, 0, 3, 0, 1], ![2, 1, 2, 3, 0, 1], ![2, 1, 2, 3, 2, 1]] (by decide +kernel) ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨(X ![0, 3, 2, 3, 0, 1] (by decide +kernel)),
      (X ![2, 1, 0, 3, 0, 1] (by decide +kernel)),
      (X ![2, 1, 2, 3, 0, 1] (by decide +kernel)),
      (X ![2, 1, 2, 3, 2, 1] (by decide +kernel))⟩
  have d010101 : ¬ Real G U r ![0, 1, 0, 1, 0, 1] := by
    refine step_six hG R 0 2 1 3 [![0, 3, 0, 1, 0, 1], ![2, 1, 0, 1, 0, 1], ![2, 1, 0, 1, 2, 1], ![2, 1, 2, 1, 0, 1]] (by decide +kernel) ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨(dead_perm (d := ![0, 3, 0, 1, 0, 1]) d010202 ![0, 2, 3, 1] (by decide +kernel)),
      (X ![2, 1, 0, 1, 0, 1] (by decide +kernel)),
      (X ![2, 1, 0, 1, 2, 1] (by decide +kernel)),
      (dead_perm (d := ![2, 1, 2, 1, 0, 1]) d010121 ![2, 1, 0, 3] (by decide +kernel))⟩
  have d010203 : ¬ Real G U r ![0, 1, 0, 2, 0, 3] :=
    step_four hG R (d := ![1, 0, 1, 2, 0, 3]) (e := ![0, 1, 0, 3, 0, 3]) 0 1 2 3 0 3 3 1 4 1 5 1 (by decide +kernel)
      (X ![1, 0, 1, 2, 0, 3] (by decide +kernel))
      (dead_perm (d := ![0, 1, 0, 3, 0, 3]) d010202 ![0, 1, 3, 2] (by decide +kernel))
  have d012131 : ¬ Real G U r ![0, 1, 2, 1, 3, 1] :=
    step_four hG R (d := ![2, 1, 2, 1, 3, 1]) (e := ![0, 3, 2, 1, 3, 1]) 0 2 1 3 0 1 1 1 2 1 3 3 (by decide +kernel)
      (dead_perm (d := ![2, 1, 2, 1, 3, 1]) d010121 ![3, 1, 0, 2] (by decide +kernel))
      (X ![0, 3, 2, 1, 3, 1] (by decide +kernel))
  have d012023 : ¬ Real G U r ![0, 1, 2, 0, 2, 3] :=
    step_four hG R (d := ![2, 1, 2, 0, 2, 3]) (e := ![0, 3, 2, 0, 2, 3]) 0 2 1 3 0 1 1 1 2 3 5 1 (by decide +kernel)
      (dead_perm (d := ![2, 1, 2, 0, 2, 3]) d010203 ![2, 1, 0, 3] (by decide +kernel))
      (X ![0, 3, 2, 0, 2, 3] (by decide +kernel))
  have d012031 : ¬ Real G U r ![0, 1, 2, 0, 3, 1] :=
    step_four hG R (d := ![0, 1, 3, 0, 3, 1]) (e := ![0, 1, 2, 1, 3, 1]) 2 3 0 1 2 1 3 1 4 1 5 3 (by decide +kernel)
      (X ![0, 1, 3, 0, 3, 1] (by decide +kernel))
      d012131
  have d012132 : ¬ Real G U r ![0, 1, 2, 1, 3, 2] :=
    step_four hG R (d := ![3, 1, 2, 1, 3, 2]) (e := ![0, 2, 1, 2, 3, 2]) 0 3 1 2 0 1 1 3 4 1 5 1 (by decide +kernel)
      (X ![3, 1, 2, 1, 3, 2] (by decide +kernel))
      (dead_perm (d := ![0, 2, 1, 2, 3, 2]) d012131 ![0, 2, 1, 3] (by decide +kernel))
  have d012302 : ¬ Real G U r ![0, 1, 2, 3, 0, 2] :=
    step_four hG R (d := ![0, 3, 2, 3, 0, 2]) (e := ![0, 1, 0, 3, 0, 2]) 1 3 0 2 1 1 2 1 3 1 4 3 (by decide +kernel)
      (X ![0, 3, 2, 3, 0, 2] (by decide +kernel))
      (dead_perm (d := ![0, 1, 0, 3, 0, 2]) d010203 ![0, 1, 3, 2] (by decide +kernel))
  have d012013 : ¬ Real G U r ![0, 1, 2, 0, 1, 3] :=
    step_four hG R (d := ![2, 1, 2, 0, 1, 3]) (e := ![0, 3, 2, 0, 1, 3]) 0 2 1 3 0 1 1 1 2 2 4 2 (by decide +kernel)
      (X ![2, 1, 2, 0, 1, 3] (by decide +kernel))
      (dead_perm (d := ![0, 3, 2, 0, 1, 3]) d012031 ![0, 3, 2, 1] (by decide +kernel))
  have d012032 : ¬ Real G U r ![0, 1, 2, 0, 3, 2] :=
    step_four hG R (d := ![1, 0, 2, 0, 3, 2]) (e := ![0, 1, 3, 0, 3, 2]) 0 1 2 3 0 2 2 1 3 1 4 2 (by decide +kernel)
      (dead_perm (d := ![1, 0, 2, 0, 3, 2]) d012132 ![1, 0, 2, 3] (by decide +kernel))
      (dead_perm (d := ![0, 1, 3, 0, 3, 2]) d012023 ![0, 1, 3, 2] (by decide +kernel))
  have d012312 : ¬ Real G U r ![0, 1, 2, 3, 1, 2] :=
    step_four hG R (d := ![1, 0, 2, 3, 1, 2]) (e := ![0, 1, 3, 2, 1, 2]) 0 1 2 3 0 2 2 2 4 1 5 1 (by decide +kernel)
      (dead_perm (d := ![1, 0, 2, 3, 1, 2]) d012302 ![1, 0, 2, 3] (by decide +kernel))
      (X ![0, 1, 3, 2, 1, 2] (by decide +kernel))
  have d012012 : ¬ Real G U r ![0, 1, 2, 0, 1, 2] :=
    step_four hG R (d := ![1, 0, 2, 0, 1, 2]) (e := ![0, 1, 3, 0, 1, 2]) 0 1 2 3 0 2 2 1 3 2 5 1 (by decide +kernel)
      (X ![1, 0, 2, 0, 1, 2] (by decide +kernel))
      (dead_perm (d := ![0, 1, 3, 0, 1, 2]) d012013 ![0, 1, 3, 2] (by decide +kernel))
  have hbad : ∀ e ∈ bad, ¬ Real G U r e := by
    simp only [bad, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨d010121, d010202, d012123, d012301, d010101, d010203, d012131, d012023, d012031, d012132, d012302, d012013, d012032, d012312, d012012⟩
  obtain ⟨π, inj, h0, h1⟩ := norm_two (c 0) (c 1) (hc 0)
  refine dead_perm (e := fun i => π (c i)) ?_ π ⟨inj, fun _ => rfl⟩
  have hc' (i : Fin 6) : π (c i) ≠ π (c (i + 1)) := fun h => hc i (inj _ _ h)
  have eta : ![0, 1, π (c 2), π (c 3), π (c 4), π (c 5)] = fun i => π (c i) := by
    funext i; fin_cases i
    exacts [h0.symm, h1.symm, rfl, rfl, rfl, rfl]
  have key := cases_ring (π (c 2)) (h1 ▸ hc' 1) (π (c 3)) (hc' 2) (π (c 4)) (hc' 3) (π (c 5)) (hc' 4)
    (h0 ▸ hc' 5)
  rw [eta] at key
  rcases key with h | h | h
  · exact X _ h
  · exact hbad _ h
  · exact dead_perm (hbad _ h) (fun t => Equiv.swap 2 3 t)
      ⟨fun _ _ e => (Equiv.swap (2 : Fin 4) 3).injective e, fun _ => rfl⟩
/-- A smallest graph that is not 4-colorable has no Birkhoff diamond. -/
theorem no_diamond {V : Type} [Fintype V] {G : SimpleGraph V} (hG : Admissible G) (hs : Smaller V)
    (hnc : ¬ G.Colorable 4) (r : Fin 6 → V) (a b x y : V) (inj : Function.Injective r)
    (hr : ∀ i, r i ≠ a ∧ r i ≠ b ∧ r i ≠ x ∧ r i ≠ y) (nab : a ≠ b)
    (adj : ∀ i, G.Adj (r i) (r (i + 1)))
    (ha : ∀ u, G.Adj a u ↔ u = x ∨ u = y ∨ u = r 0 ∨ u = r 1 ∨ u = r 2)
    (hb : ∀ u, G.Adj b u ↔ u = x ∨ u = y ∨ u = r 3 ∨ u = r 4 ∨ u = r 5)
    (hx : ∀ u, G.Adj x u ↔ u = a ∨ u = b ∨ u = y ∨ u = r 5 ∨ u = r 0)
    (hy : ∀ u, G.Adj y u ↔ u = a ∨ u = b ∨ u = x ∨ u = r 2 ∨ u = r 3) : False := by
  classical
  let Q : Set V := (({x} ∪ {a}) ∪ {b}) ∪ {y}
  have memQ (u : V) : u ∈ Q ↔ u = a ∨ u = b ∨ u = x ∨ u = y := by
    simp only [Q, Set.mem_union, Set.mem_singleton_iff]; tauto
  have xa : G.Adj x a := (hx a).2 (by simp)
  have xb : G.Adj x b := (hx b).2 (by simp)
  have xy : G.Adj x y := (hx y).2 (by simp)
  have ya : G.Adj y a := (hy a).2 (by simp)
  have yb : G.Adj y b := (hy b).2 (by simp)
  have cQ : (G.induce Q).Connected :=
    conn_union (conn_union (conn_union (conn_singleton G x) (conn_singleton G a)
      ⟨x, rfl, a, rfl, xa⟩) (conn_singleton G b) ⟨x, Or.inl rfl, b, rfl, xb⟩)
      (conn_singleton G y) ⟨x, Or.inl (Or.inl rfl), y, rfl, xy⟩
  have t (i : Fin 6) (k : V) (hk : k ∈ Q) (e : G.Adj k (r i)) : E G {r i} Q :=
    ⟨r i, rfl, k, hk, e.symm⟩
  have R : Ring G Qᶜ Q r := by
    refine ⟨cQ, fun k hk h => h hk, inj, adj, fun i h => ?_, fun i => ?_⟩
    · have := (memQ _).1 h
      have := hr i
      tauto
    · fin_cases i
      · exact t 0 a ((memQ a).2 (by simp)) ((ha _).2 (by simp))
      · exact t 1 a ((memQ a).2 (by simp)) ((ha _).2 (by simp))
      · exact t 2 a ((memQ a).2 (by simp)) ((ha _).2 (by simp))
      · exact t 3 b ((memQ b).2 (by simp)) ((hb _).2 (by simp))
      · exact t 4 b ((memQ b).2 (by simp)) ((hb _).2 (by simp))
      · exact t 5 b ((memQ b).2 (by simp)) ((hb _).2 (by simp))
  have X : ∀ c, Ext c → ¬ Real G Qᶜ r c := by
    rintro c ⟨cx, cy, n1, n2, n3, n4, n5, ⟨ca, a1, a2, a3, a4, a5⟩, cb, b1, b2, b3, b4, b5⟩ ⟨f, hf, hc⟩
    refine hnc ⟨Coloring.mk (fun u => if u = a then ca else if u = b then cb else
      if u = x then cx else if u = y then cy else f u) ?_⟩
    have nax : a ≠ x := xa.ne.symm
    have nay : a ≠ y := ya.ne.symm
    have nbx : b ≠ x := xb.ne.symm
    have nby : b ≠ y := yb.ne.symm
    have nxy : x ≠ y := xy.ne
    let g : V → Fin 4 := fun u => if u = a then ca else if u = b then cb else
      if u = x then cx else if u = y then cy else f u
    have ga : g a = ca := if_pos rfl
    have gb : g b = cb := by simp only [g, if_neg nab.symm, if_true]
    have gx : g x = cx := by simp only [g, if_neg nax.symm, if_neg nbx.symm, if_true]
    have gy : g y = cy := by
      simp only [g, if_neg nay.symm, if_neg nby.symm, if_neg nxy.symm, if_true]
    have gr (i : Fin 6) : g (r i) = c i := by
      obtain ⟨h1, h2, h3, h4⟩ := hr i
      simp only [g, if_neg h1, if_neg h2, if_neg h3, if_neg h4, hc]
    have ka : ∀ v, G.Adj a v → g a ≠ g v := by
      intro v e
      rcases (ha v).1 e with rfl | rfl | rfl | rfl | rfl <;> simp only [ga, gx, gy, gr] <;> assumption
    have kb : ∀ v, G.Adj b v → g b ≠ g v := by
      intro v e
      rcases (hb v).1 e with rfl | rfl | rfl | rfl | rfl <;> simp only [gb, gx, gy, gr] <;> assumption
    have kx : ∀ v, G.Adj x v → g x ≠ g v := by
      intro v e
      rcases (hx v).1 e with rfl | rfl | rfl | rfl | rfl <;> simp only [ga, gb, gx, gy, gr]
      exacts [a1.symm, b1.symm, n1, n2, n3]
    have ky : ∀ v, G.Adj y v → g y ≠ g v := by
      intro v e
      rcases (hy v).1 e with rfl | rfl | rfl | rfl | rfl <;> simp only [ga, gb, gx, gy, gr]
      exacts [a2.symm, b2.symm, n1.symm, n4, n5]
    have out {u : V} (h1 : u ≠ a) (h2 : u ≠ b) (h3 : u ≠ x) (h4 : u ≠ y) : u ∈ Qᶜ ∧ g u = f u :=
      ⟨fun h => by have := (memQ u).1 h; tauto,
        by simp only [g, if_neg h1, if_neg h2, if_neg h3, if_neg h4]⟩
    intro u v e
    change g u ≠ g v
    by_cases h1 : u = a
    · subst h1; exact ka v e
    by_cases h2 : u = b
    · subst h2; exact kb v e
    by_cases h3 : u = x
    · subst h3; exact kx v e
    by_cases h4 : u = y
    · subst h4; exact ky v e
    by_cases k1 : v = a
    · subst k1; exact (ka u e.symm).symm
    by_cases k2 : v = b
    · subst k2; exact (kb u e.symm).symm
    by_cases k3 : v = x
    · subst k3; exact (kx u e.symm).symm
    by_cases k4 : v = y
    · subst k4; exact (ky u e.symm).symm
    obtain ⟨u1, u2⟩ := out h1 h2 h3 h4
    obtain ⟨v1, v2⟩ := out k1 k2 k3 k4
    rw [u2, v2]
    exact hf u u1 v v1 e
  obtain ⟨f, hf⟩ := minor_color hG hs Qᶜ (fun v => {v}) ⟨a, fun h => h ((memQ a).2 (by simp))⟩
    (fun u _ => conn_singleton G u) (fun u _ v _ h => Set.disjoint_singleton.2 h)
  have hf' : Proper G Qᶜ f := fun u hu v hv e => hf u hu v hv e.ne ⟨u, rfl, v, rfl, e⟩
  exact all_dead hG R X (fun i => f (r i)) (fun i => hf' _ (R.mem i) _ (R.mem _) (adj i))
    ⟨f, hf', fun _ => rfl⟩

end OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro V _ G hG hs hnc
  rintro ⟨r, a, b, x, y, inj, hr, nab, adj, ha, hb, hx, hy⟩
  exact OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2.no_diamond hG hs hnc r a b x y inj hr nab adj ha hb hx hy
