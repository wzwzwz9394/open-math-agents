import OMAReductions.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2

open SimpleGraph
open OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

open OMA.S_arxiv_1809_05975

private abbrev Away {V : Type} (v : V) := {u : V // u ≠ v}

private abbrev Exterior {V : Type} (G : SimpleGraph V) (v : V) :=
  G.induce {u | u ≠ v}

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

private def IdentifiesPairs {V : Type} (G : SimpleGraph V) (v : V) : Prop :=
  ∀ (a b : Away v), G.Adj v a.val → G.Adj v b.val → a ≠ b → ¬ G.Adj a.val b.val →
    ∃ c : (Exterior G v).Coloring (Fin 4), c a = c b

private theorem liftConnected {V W : Type} {G : SimpleGraph V} {F : SimpleGraph W}
    (f : V → W) (fibers : ∀ w : W, (G.induce {u | f u = w}).Connected)
    (edges : ∀ ⦃w z⦄, F.Adj w z → ∃ x y, f x = w ∧ f y = z ∧ G.Adj x y)
    {S : Set W} (hc : (F.induce S).Connected) :
    (G.induce (f ⁻¹' S)).Connected := by
  let H := G.induce (f ⁻¹' S)
  have within (w : S) (a b : f ⁻¹' S) (ha : f a.val = w.val) (hb : f b.val = w.val) :
      H.Reachable a b := by
    let incl : (G.induce {u | f u = w.val}) →g H :=
      ⟨fun u => ⟨u.val, show f u.val ∈ S from u.prop.symm ▸ w.prop⟩, fun h => h⟩
    exact ((fibers w.val) ⟨a.val, ha⟩ ⟨b.val, hb⟩).map incl
  have lift {w z : S} (p : (F.induce S).Walk w z) :
      ∀ (a b : f ⁻¹' S), f a.val = w.val → f b.val = z.val → H.Reachable a b := by
    induction p with
    | nil => exact within _
    | @cons w x z h _ ih =>
      intro a b ha hb
      obtain ⟨u, t, hu, ht, e⟩ := edges (show F.Adj w.val x.val from h)
      let u' : f ⁻¹' S := ⟨u, show f u ∈ S from hu.symm ▸ w.prop⟩
      let t' : f ⁻¹' S := ⟨t, show f t ∈ S from ht.symm ▸ x.prop⟩
      have step : H.Adj u' t' := e
      exact (within w a u' ha hu).trans (step.reachable.trans (ih t' b ht hb))
  obtain ⟨w⟩ := hc.nonempty
  obtain ⟨a⟩ := (fibers w.val).nonempty
  have : Nonempty (f ⁻¹' S) := ⟨⟨a.val, show f a.val ∈ S from a.prop.symm ▸ w.prop⟩⟩
  refine ⟨fun x y => ?_⟩
  exact lift (hc ⟨f x.val, x.prop⟩ ⟨f y.val, y.prop⟩).some x y rfl rfl

private def QuotientGraph {V W : Type} (G : SimpleGraph V) (f : V → W) :
    SimpleGraph W where
  Adj w z := w ≠ z ∧ ∃ x y, f x = w ∧ f y = z ∧ G.Adj x y
  symm := ⟨by
    rintro w z ⟨hne, x, y, hx, hy, e⟩
    exact ⟨hne.symm, y, x, hy, hx, e.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem lift_branches {V W I J : Type} {G : SimpleGraph V}
    (f : V → W) (fibers : ∀ w : W, (G.induce {u | f u = w}).Connected)
    (A : I → Set W) (B : J → Set W)
    (hA : ∀ i, ((QuotientGraph G f).induce (A i)).Connected)
    (hB : ∀ j, ((QuotientGraph G f).induce (B j)).Connected)
    (R : I → J → Prop)
    (hE : ∀ i j, R i j → ∃ w ∈ A i, ∃ z ∈ B j, (QuotientGraph G f).Adj w z) :
    (∀ i, (f ⁻¹' A i).Nonempty ∧ (G.induce (f ⁻¹' A i)).Connected) ∧
    (∀ j, (f ⁻¹' B j).Nonempty ∧ (G.induce (f ⁻¹' B j)).Connected) ∧
    (∀ i j, R i j → ∃ x ∈ f ⁻¹' A i, ∃ y ∈ f ⁻¹' B j, G.Adj x y) := by
  have one {S : Set W} (h : ((QuotientGraph G f).induce S).Connected) :
      (f ⁻¹' S).Nonempty ∧ (G.induce (f ⁻¹' S)).Connected := by
    have h' := liftConnected (F := QuotientGraph G f) f fibers (fun {_ _} h => h.2) h
    obtain ⟨u⟩ := h'.nonempty
    exact ⟨⟨u.val, u.prop⟩, h'⟩
  refine ⟨fun i => one (hA i), fun j => one (hB j), ?_⟩
  intro i j hij
  obtain ⟨w, hw, z, hz, _, x, y, hx, hy, e⟩ := hE i j hij
  exact ⟨x, show f x ∈ A i from hx.symm ▸ hw, y, show f y ∈ B j from hy.symm ▸ hz, e⟩

private theorem pull_disjoint {V W : Type} (f : V → W) {S T : Set W} (h : Disjoint S T) :
    Disjoint (f ⁻¹' S) (f ⁻¹' T) :=
  Set.disjoint_left.mpr fun _ hu hv => Set.disjoint_left.mp h hu hv

private theorem fold_pair {V : Type} [Fintype V] (G : SimpleGraph V) (v a b : V)
    (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) (hn : ¬ G.Adj a b) :
    ∃ (W : Type) (_ : Fintype W) (f : V → W),
      Fintype.card W < Fintype.card V ∧
      (∀ w : W, (G.induce {u | f u = w}).Connected) ∧
      ∀ _c : (QuotientGraph G f).Coloring (Fin 4),
        ∃ c' : (G.induce {u | u ≠ v}).Coloring (Fin 4),
          c' ⟨a, ha.ne.symm⟩ = c' ⟨b, hb.ne.symm⟩ := by
  classical
  let W := {u : V // u ≠ v ∧ u ≠ b}
  let a' : W := ⟨a, ha.ne.symm, hab⟩
  let f (u : V) : W := if hu : u ≠ v ∧ u ≠ b then ⟨u, hu⟩ else a'
  have fa : f a = a' := dif_pos a'.prop
  have fb : f b = a' := dif_neg (fun h => h.2 rfl)
  have fv : f v = a' := dif_neg (fun h => h.1 rfl)
  have fiber (w : W) (u : V) : f u = w ↔
      u = w.val ∨ (w = a' ∧ (u = v ∨ u = b)) := by
    by_cases h : u ≠ v ∧ u ≠ b
    · rw [show f u = ⟨u, h⟩ from dif_pos h]
      change (⟨u, h⟩ : W) = w ↔ _
      refine ⟨fun e => Or.inl (congrArg Subtype.val e), ?_⟩
      rintro (h' | ⟨_, h' | h'⟩)
      · exact Subtype.ext h'
      · exact (h.1 h').elim
      · exact (h.2 h').elim
    · have h' : u = v ∨ u = b := by by_cases hv : u = v <;> grind
      have hf : f u = a' := h'.elim (fun e => e ▸ fv) (fun e => e ▸ fb)
      rw [hf]
      constructor
      · exact fun e => Or.inr ⟨e.symm, h'⟩
      · rintro (e | ⟨e, _⟩)
        · exact (h'.elim (fun e' => w.prop.1 (e.symm.trans e')) (fun e' => w.prop.2 (e.symm.trans e'))).elim
        · exact e.symm
  refine ⟨W, inferInstance, f, ?_, ?_, ?_⟩
  · exact Fintype.card_lt_of_injective_of_notMem (b := v) Subtype.val Subtype.val_injective
      (by rintro ⟨⟨u, hu⟩, e⟩; exact hu.1 e)
  · intro w
    let S : Set V := {u | f u = w}
    let root : S := ⟨w.val, (fiber w w.val).mpr (Or.inl rfl)⟩
    have : Nonempty S := ⟨root⟩
    have reaches (x : S) : (G.induce S).Reachable root x := by
      rcases (fiber w x.val).mp x.prop with hx | ⟨hw, hv | hh⟩
      · have e : root = x := Subtype.ext hx.symm
        rw [← e]
      · have e : (G.induce S).Adj root x := by
          change G.Adj w.val x.val
          rw [hw, hv]
          exact ha.symm
        exact e.reachable
      · let mid : S := ⟨v, fv.trans hw.symm⟩
        have e₁ : (G.induce S).Adj root mid := by
          change G.Adj w.val v
          rw [hw]
          exact ha.symm
        have e₂ : (G.induce S).Adj mid x := by
          change G.Adj v x.val
          rw [hh]
          exact hb
        exact e₁.reachable.trans e₂.reachable
    exact ⟨fun x y => (reaches x).symm.trans (reaches y)⟩
  · intro c
    refine ⟨Coloring.mk (fun u => c (f u.val)) ?_, ?_⟩
    · intro u t e
      have edge : G.Adj u.val t.val := e
      apply c.valid
      refine ⟨fun eq => ?_, u.val, t.val, rfl, rfl, edge⟩
      rcases (fiber (f t.val) u.val).mp eq with hu | ⟨_, hv | hu⟩
      · rcases (fiber (f t.val) t.val).mp rfl with ht | ⟨ht, hv | hh⟩
        · exact edge.ne (hu.trans ht.symm)
        · exact t.prop hv
        · apply hn
          have ua : u.val = a := hu.trans (congrArg Subtype.val ht)
          simpa only [ua, hh] using edge
      · exact u.prop hv
      · rcases (fiber (f t.val) t.val).mp rfl with ht | ⟨_, hv | hh⟩
        · apply hn
          have ta : t.val = a := ht.trans (congrArg Subtype.val (eq.symm.trans (hu ▸ fb)))
          simpa only [ta, hu] using edge.symm
        · exact t.prop hv
        · exact edge.ne (hu.trans hh.symm)
    · change c (f a) = c (f b)
      rw [fa, fb]

private theorem quotient_admissible {V W : Type} {G : SimpleGraph V} (h : Admissible G)
    (f : V → W) (fibers : ∀ w : W, (G.induce {u | f u = w}).Connected) :
    Admissible (QuotientGraph G f) := by
  constructor
  · rintro ⟨B, hB, hd, he⟩
    have lifted := lift_branches f fibers B B (fun i => (hB i).2) (fun i => (hB i).2)
      (fun i j => i ≠ j) he
    exact h.1 ⟨fun i => f ⁻¹' B i, lifted.1, fun i j hij => pull_disjoint f (hd i j hij),
      lifted.2.2⟩
  · rintro ⟨A, B, hA, hB, hAA, hBB, hAB, he⟩
    have lifted := lift_branches f fibers A B (fun i => (hA i).2) (fun j => (hB j).2)
      (fun _ _ => True) (fun i j _ => he i j)
    exact h.2 ⟨fun i => f ⁻¹' A i, fun j => f ⁻¹' B j, lifted.1, lifted.2.1,
      fun i j hij => pull_disjoint f (hAA i j hij),
      fun i j hij => pull_disjoint f (hBB i j hij),
      fun i j => pull_disjoint f (hAB i j), fun i j => lifted.2.2 i j trivial⟩

private theorem choosePair {V : Type} [Fintype V] (G : SimpleGraph V) (hg : Admissible G)
    (hsmall : ∀ (W : Type) [Fintype W] (F : SimpleGraph W),
      Fintype.card W < Fintype.card V → Admissible F → F.Colorable 4)
    (v : V) : IdentifiesPairs G v := by
  intro a b ha hb hab hn
  obtain ⟨W, inst, f, hcard, fibers, hcolor⟩ := fold_pair G v a.val b.val ha hb
    (fun h => hab (Subtype.ext h)) hn
  obtain ⟨c⟩ := hsmall W (QuotientGraph G f) hcard (quotient_admissible hg f fibers)
  exact hcolor c

end OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro V _ G hg hsmall v
  exact OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2.choosePair G hg hsmall v
