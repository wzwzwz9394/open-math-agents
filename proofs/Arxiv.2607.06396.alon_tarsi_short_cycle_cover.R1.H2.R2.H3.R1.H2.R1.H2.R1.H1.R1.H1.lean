import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Degree-two chains give the incidence data for the cubic reduction. -/
open Finset SimpleGraph
open scoped Classical

namespace ChainCompression
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def chains : SimpleGraph G.edgeSet where
  Adj e f := e ≠ f ∧ ∃ v : V, G.degree v = 2 ∧ v ∈ e.val ∧ v ∈ f.val
  symm := ⟨by
    intro e f h
    obtain ⟨hn, v, hd, he, hf⟩ := h
    exact ⟨hn.symm, v, hd, hf, he⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

abbrev Class := (chains G).ConnectedComponent
abbrev chainOf (e : G.edgeSet) : Class G := (chains G).connectedComponentMk e

def incident (v : V) : Finset G.edgeSet := univ.filter (fun e => v ∈ e.val)

def incidence (v : V) (c : Class G) : ℕ :=
  ((incident G v).filter (fun e => chainOf G e = c)).card

lemma card_incident (v : V) : (incident G v).card = G.degree v := by
  rw [← G.card_incidenceFinset_eq_degree]
  refine Finset.card_bij (fun e _ => e.val) ?_ ?_ ?_
  · intro e he
    rw [incidenceFinset_eq_filter, mem_filter]
    exact ⟨G.mem_edgeFinset.mpr e.property, (mem_filter.mp he).2⟩
  · intro e _ f _ hef
    exact Subtype.ext hef
  · intro e he
    rw [incidenceFinset_eq_filter, mem_filter] at he
    exact ⟨⟨e, G.mem_edgeFinset.mp he.1⟩, by simpa [incident] using he.2, rfl⟩

lemma incidence_sum (v : V) (p : Class G → Prop) [DecidablePred p] :
    (∑ c ∈ univ.filter p, incidence G v c) =
      ((incident G v).filter (fun e => p (chainOf G e))).card := by
  simpa only [incidence, mem_filter, mem_univ, true_and] using
    (Finset.sum_card_fiberwise_eq_card_filter (incident G v) (univ.filter p) (chainOf G))

lemma incidence_sum_univ (v : V) : (∑ c, incidence G v c) = G.degree v := by
  simpa [card_incident] using incidence_sum G v (fun _ => True)

lemma incident_filter_two (v : V) (p : G.edgeSet → Prop) [DecidablePred p]
    (h : Even ((incident G v).filter p).card) (hv : G.degree v = 2)
    {e f : G.edgeSet} (he : e ∈ incident G v) (hf : f ∈ incident G v)
    (hep : p e) : p f := by
  have hsize : (incident G v).card = 2 := (card_incident G v).trans hv
  have hpos : 0 < ((incident G v).filter p).card := card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hep⟩⟩
  have hle := card_le_card (filter_subset p (incident G v))
  have heq : ((incident G v).filter p).card = (incident G v).card := by
    obtain ⟨k, hk⟩ := h
    omega
  have hy := eq_of_subset_of_card_le (filter_subset p (incident G v)) heq.ge
  exact (mem_filter.mp (hy ▸ hf)).2

lemma chain_constant (p : G.edgeSet → Prop) [DecidablePred p]
    (hp : ∀ v, G.degree v = 2 → Even ((incident G v).filter p).card)
    {e f : G.edgeSet} (h : chainOf G e = chainOf G f) : p e ↔ p f := by
  have hr : (chains G).Reachable e f := ConnectedComponent.exact h
  clear h
  obtain ⟨w⟩ := hr
  induction w with
  | nil => rfl
  | cons hab _ ih =>
      rcases hab with ⟨_hn, v, hv, ha, hb⟩
      have ha' : _ ∈ incident G v := mem_filter.mpr ⟨mem_univ _, ha⟩
      have hb' : _ ∈ incident G v := mem_filter.mpr ⟨mem_univ _, hb⟩
      exact Iff.trans ⟨incident_filter_two G v p (hp v hv) hv ha' hb',
        incident_filter_two G v p (hp v hv) hv hb' ha'⟩ ih

lemma even_selected_two (v : V) (hv : G.degree v = 2) (p : Class G → Prop) [DecidablePred p] :
    Even ((incident G v).filter (fun e => p (chainOf G e))).card := by
  by_cases h : ∃ e ∈ incident G v, p (chainOf G e)
  · obtain ⟨e, he, hep⟩ := h
    have heq : (incident G v).filter (fun f => p (chainOf G f)) = incident G v := by
      apply filter_true_of_mem
      intro f hf
      by_cases hef : e = f
      · exact hef ▸ hep
      · have hcf := ConnectedComponent.connectedComponentMk_eq_of_adj (G := chains G)
          (show (chains G).Adj e f from ⟨hef, v, hv, (mem_filter.mp he).2, (mem_filter.mp hf).2⟩)
        exact (congrArg p hcf).mp hep
    rw [heq, card_incident, hv]
    decide
  · have heq : (incident G v).filter (fun e => p (chainOf G e)) = ∅ := by
      apply filter_eq_empty_iff.mpr
      exact fun e he hep => h ⟨e, he, hep⟩
    simp [heq]

lemma card_incident_filter (v : V) (p : Sym2 V → Prop) [DecidablePred p] :
    ((incident G v).filter (fun e => p e.val)).card =
      (((G.edgeFinset.filter p).filter (fun e => v ∈ e))).card := by
  refine Finset.card_bij (fun e _ => e.val) ?_ ?_ ?_
  · intro e he
    obtain ⟨he, hep⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨G.mem_edgeFinset.mpr e.property, hep⟩,
      (mem_filter.mp he).2⟩
  · intro e _ f _ hef
    exact Subtype.ext hef
  · intro e he
    obtain ⟨⟨he, hep⟩, hev⟩ := mem_filter.mp he |>.imp_left mem_filter.mp
    exact ⟨⟨e, G.mem_edgeFinset.mp he⟩, by simp [incident, hep, hev], rfl⟩

lemma even_cycle_incident {u : V} {w : G.Walk u u} (hw : w.IsCycle) (v : V) :
    Even ((incident G v).filter (fun e => e.val ∈ w.edges)).card := by
  have hfilter := card_incident_filter G v (fun e => e ∈ w.edges)
  apply Eq.mpr (congrArg Even hfilter)
  have heq : G.edgeFinset.filter (fun e => e ∈ w.edges) = hw.isTrail.edgesFinset := by
    ext e
    simp only [mem_filter, Walk.IsTrail.edgesFinset]
    exact and_iff_right_of_imp fun he => G.mem_edgeFinset.mpr (w.edges_subset_edgeSet he)
  rw [heq]
  have hcount : ((hw.isTrail.edgesFinset).filter (fun e => v ∈ e)).card =
      w.edges.countP (fun e => v ∈ e) := by
    rw [← Multiset.coe_countP, Multiset.countP_eq_card_filter]
    rfl
  rw [hcount]
  exact (hw.isTrail.even_countP_edges_iff v).mpr (fun h => (h rfl).elim)

lemma even_class_cover (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) (c : Class G) :
    ∃ S : Finset (Class G), c ∈ S ∧ ∀ v, Even (∑ d ∈ S, incidence G v d) := by
  let e := c.out
  have he : chainOf G e = c := c.out_eq
  have hn := hbr e.val e.property
  rw [isBridge_iff_forall_cycle_notMem e.property] at hn
  push Not at hn
  obtain ⟨u, w, hw, hew⟩ := hn
  let p : Class G → Prop := fun d => ∃ f : G.edgeSet, chainOf G f = d ∧ f.val ∈ w.edges
  refine ⟨univ.filter p, mem_filter.mpr ⟨mem_univ _, e, he, hew⟩, fun v => ?_⟩
  apply Eq.mpr (congrArg Even (incidence_sum G v p))
  have hiff (f : G.edgeSet) : p (chainOf G f) ↔ f.val ∈ w.edges := by
    constructor
    · rintro ⟨a, ha, haw⟩
      exact (chain_constant G (fun g => g.val ∈ w.edges)
        (fun v _ => by simpa only [Finset.filter_congr_decidable] using even_cycle_incident G hw v) ha).mp haw
    · intro hf
      exact ⟨f, rfl, hf⟩
  simpa only [hiff] using even_cycle_incident G hw v


abbrev Branch := {v : V // G.degree v = 3}

lemma incidence_at_most_two (c : Class G)
    (hmin : ∀ v, 2 ≤ G.degree v) (hmax : ∀ v, G.degree v ≤ 3) :
    (∑ v : Branch G, incidence G v c) = 0 ∨
      (∑ v : Branch G, incidence G v c) = 2 := by
  let K := c.toSimpleGraph
  let D := univ.filter (fun v : V => G.degree v = 2 ∧ 0 < incidence G v c)
  have ht (v : V) (hv : G.degree v = 2) :
      incidence G v c = if v ∈ D then 2 else 0 := by
    have heven : Even (incidence G v c) := even_selected_two G v hv (· = c)
    have hle : incidence G v c ≤ 2 := by
      unfold incidence
      exact (card_le_card (filter_subset _ _)).trans (le_of_eq ((card_incident G v).trans hv))
    by_cases hm : 0 < incidence G v c
    · have hm' : v ∈ D := by simp [D, hv, hm]
      rw [if_pos hm']
      obtain ⟨j, hj⟩ := heven
      omega
    · have hm' : v ∉ D := by simp [D, hm]
      rw [if_neg hm']
      omega
  have htotal : (∑ v : V, incidence G v c) = 2 * Fintype.card c.supp := by
    calc
      (∑ v : V, incidence G v c) =
          ∑ v : V, ∑ e : G.edgeSet,
            if chainOf G e = c then (if v ∈ e.val then 1 else 0) else 0 := by
        apply sum_congr rfl
        intro v _
        simp only [incidence, incident, filter_filter, card_eq_sum_ones, sum_filter]
        apply sum_congr rfl
        intro e _
        split_ifs <;> simp_all
      _ = ∑ e : G.edgeSet, ∑ v : V,
            if chainOf G e = c then (if v ∈ e.val then 1 else 0) else 0 := sum_comm
      _ = ∑ e : G.edgeSet, if e ∈ c.supp then 2 else 0 := by
        apply sum_congr rfl
        intro e _
        by_cases he : chainOf G e = c
        · simp only [if_pos he, if_pos ((ConnectedComponent.mem_supp_iff c e).mpr he)]
          have hcard : (e.val.toFinset).card = 2 :=
            Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet e.property)
          have heq : univ.filter (fun v : V => v ∈ e.val) = e.val.toFinset := by
            ext v
            simp
          simpa [← sum_filter, ← card_eq_sum_ones, heq] using hcard
        · simp [he, ConnectedComponent.mem_supp_iff]
      _ = 2 * Fintype.card c.supp := by
        rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
        congr 1
        rw [Fintype.card_subtype]
  have hDsum : (∑ v ∈ univ.filter (fun v : V => G.degree v ≠ 3), incidence G v c) =
      2 * D.card := by
    calc
      _ = ∑ v ∈ univ.filter (fun v : V => G.degree v ≠ 3), if v ∈ D then 2 else 0 := by
        apply sum_congr rfl
        intro v hv
        have hne := (mem_filter.mp hv).2
        exact ht v (by have := hmin v; have := hmax v; omega)
      _ = ∑ _v ∈ D, 2 := by
        rw [← sum_filter, filter_filter]
        congr 1
        ext v
        have hm : v ∈ D → G.degree v ≠ 3 := by
          intro hv
          have hd : G.degree v = 2 := (mem_filter.mp hv).2.1
          omega
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨And.right, fun hv => ⟨hm hv, hv⟩⟩
      _ = 2 * D.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsplit : (∑ v : Branch G, incidence G v.val c) + 2 * D.card = 2 * Fintype.card c.supp := by
    rw [← hDsum, ← htotal]
    have hbranch := Finset.sum_subtype (p := fun v : V => G.degree v = 3)
      (F := inferInstanceAs (Fintype (Branch G)))
      (univ.filter (fun v : V => G.degree v = 3)) (by simp) (fun v => incidence G v c)
    rw [← hbranch]
    exact Finset.sum_filter_add_sum_filter_not univ (fun v : V => G.degree v = 3) _
  have hw (e : K.edgeFinset) : ∃ v ∈ D, incident G v =
      (e.val.map (fun a : c.supp => a.val)).toFinset := by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : K.Adj a b := mem_edgeFinset.mp he
      obtain ⟨hne, v, hv, hva, hvb⟩ := hab
      have ha : a.val ∈ incident G v := mem_filter.mpr ⟨mem_univ _, hva⟩
      have hb : b.val ∈ incident G v := mem_filter.mpr ⟨mem_univ _, hvb⟩
      have hca : chainOf G a.val = c := (ConnectedComponent.mem_supp_iff _ _).mp a.property
      have hp : 0 < incidence G v c := card_pos.mpr ⟨a.val, mem_filter.mpr ⟨ha, hca⟩⟩
      refine ⟨v, by simp [D, hv, hp], ?_⟩
      change incident G v = s(a.val, b.val).toFinset
      rw [Sym2.toFinset_mk_eq]
      symm
      apply eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
      rw [card_incident, hv]
      exact (card_pair_eq_two_iff.mpr (show a.val ≠ b.val from hne)).ge
  choose f hf heq using hw
  have hcard : K.edgeFinset.card ≤ D.card := by
    rw [← Fintype.card_coe K.edgeFinset, ← Fintype.card_coe D]
    apply Fintype.card_le_of_injective (fun e : K.edgeFinset => (⟨f e, hf e⟩ : D))
    intro e e' hh
    have hh' : f e = f e' := congrArg Subtype.val hh
    have HS := (heq e).symm.trans (hh' ▸ heq e')
    apply Subtype.ext
    apply Sym2.map.injective Subtype.val_injective
    apply Sym2.ext
    intro a
    simp only [← Sym2.mem_toFinset]
    exact (congrArg (fun S : Finset G.edgeSet => a ∈ S) HS).to_iff
  have hc := c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  change Nat.card c.supp ≤ Nat.card K.edgeSet + 1 at hc
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, K.card_edgeSet] at hc
  omega

end
end ChainCompression

open ChainCompression in
theorem OMA.solution :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro V _ _ G _ hbr hmin hmax
  refine ⟨Class G, inferInstance, chainOf G, ?_, ?_, ?_⟩
  · intro v hv e f he hf
    by_cases h : e = f
    · exact congrArg (chainOf G) h
    · exact ConnectedComponent.connectedComponentMk_eq_of_adj
        (show (chains G).Adj e f from ⟨h, v, hv, he, hf⟩)
  · intro c
    simpa only [incidence, incident, filter_filter] using incidence_at_most_two G c hmin hmax
  · intro c
    obtain ⟨S, hc, hS⟩ := even_class_cover G hbr c
    exact ⟨S, hc, fun v => by simpa only [incidence, incident, filter_filter] using hS v⟩
