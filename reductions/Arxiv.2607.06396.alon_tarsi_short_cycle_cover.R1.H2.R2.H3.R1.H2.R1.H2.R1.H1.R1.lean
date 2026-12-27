import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Suppress degree-two vertices by grouping edges into chains. Each chain has
zero or two endpoints at degree-three vertices. Parallel chains give distinct
columns of a cubic multigraph incidence matrix.
-/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1

noncomputable section

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless → (∀ v, 2 ≤ G.degree v) → (∀ v, G.degree v ≤ 3) →
    ∃ (E : Type) (inst : Fintype E),
      letI := inst
      ∃ q : G.edgeSet → E,
        let m (v : V) (c : E) := (univ.filter (fun e : G.edgeSet => v ∈ e.val ∧ q e = c)).card
        (∀ v, G.degree v = 2 → ∀ e f : G.edgeSet, v ∈ e.val → v ∈ f.val → q e = q f) ∧
        (∀ c, (∑ v : {v : V // G.degree v = 3}, m v.val c) = 0 ∨
          (∑ v : {v : V // G.degree v = 3}, m v.val c) = 2) ∧
        (∀ c, ∃ S : Finset E, c ∈ S ∧ ∀ v, Even (∑ d ∈ S, m v d))

def H2 : Prop :=
  ∀ (W E : Type) [Fintype W] [Fintype E] (m : W → E → ℕ),
    Fintype.card W ≤ 12 →
    (∀ v, (∑ e, m v e) = 3) →
    (∀ e, (∑ v, m v e) = 0 ∨ (∑ v, m v e) = 2) →
    (∀ e, ∃ S : Finset E, e ∈ S ∧ ∀ v, Even (∑ f ∈ S, m v f)) →
    ∃ φ : E → Fin 15, ∀ b : List (Fin 15),
      b ∈ ([[10,11,12,13,14],[5,6,8,10,11],[7,8,9,10,11,14],[1,2,9,10,14],[0,2,3,6,10],[0,2,4,10,13,14]] : List (List (Fin 15))) →
      ∀ v, Even (∑ e ∈ univ.filter (fun e => φ e ∈ b), m v e)

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma incident_count (v : V) (p : Sym2 V → Prop) [DecidablePred p] :
    (univ.filter (fun e : G.edgeSet => v ∈ e.val ∧ p e.val)).card =
      (((G.edgeFinset.filter p).filter (fun e => v ∈ e))).card := by
  refine Finset.card_bij (fun e _ => e.val) ?_ ?_ ?_
  · intro e he
    obtain ⟨hev, hep⟩ := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨G.mem_edgeFinset.mpr e.property, hep⟩, hev⟩
  · intro e _ f _ hef
    exact Subtype.ext hef
  · intro e he
    obtain ⟨⟨he, hep⟩, hev⟩ := mem_filter.mp he |>.imp_left mem_filter.mp
    exact ⟨⟨e, G.mem_edgeFinset.mp he⟩, by simp [hep, hev], rfl⟩

lemma degree_count (v : V) :
    (univ.filter (fun e : G.edgeSet => v ∈ e.val)).card = G.degree v := by
  have hc := incident_count G v (fun _ => True)
  simpa [← incidenceFinset_eq_filter, card_incidenceFinset_eq_degree] using hc

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 V _ _ G _ hbr _ hmin hmax _ hodd
  obtain ⟨E, inst, q, hq, hcol, hcov⟩ := h1 V G hbr hmin hmax
  letI := inst
  let W := {v : V // G.degree v = 3}
  let I (v : V) : Finset G.edgeSet := univ.filter (fun e => v ∈ e.val)
  let m (v : V) (c : E) : ℕ := ((I v).filter (fun e => q e = c)).card
  have hAgg (v : V) (p : E → Prop) [DecidablePred p] :
      (∑ c ∈ univ.filter p, m v c) = ((I v).filter (fun e => p (q e))).card := by
    simpa only [m, mem_filter, mem_univ, true_and] using
      (sum_card_fiberwise_eq_card_filter (I v) (univ.filter p) q)
  have hcard : Fintype.card W ≤ 12 := by
    rw [Fintype.card_subtype]
    refine (card_le_card ?_).trans hodd
    intro v hv
    have hv' : G.degree v = 3 := (mem_filter.mp hv).2
    simp [hv']
    decide
  have hrow (v : W) : (∑ e, m v.val e) = 3 := by
    have hs := hAgg v.val (fun _ => True)
    simpa [I, degree_count, v.property] using hs
  have hm (v : V) (c : E) :
      m v c = (univ.filter (fun e : G.edgeSet => v ∈ e.val ∧ q e = c)).card := by
    simp [m, I, filter_filter]
  obtain ⟨φ, hφ⟩ := h2 W E (fun v c => m v.val c) hcard hrow
    (by simpa only [hm] using hcol)
    (fun c => by
      obtain ⟨S, hc, hS⟩ := hcov c
      exact ⟨S, hc, fun v => by simpa only [hm] using hS v.val⟩)
  let ψ : Sym2 V → Fin 15 := fun e =>
    if he : e ∈ G.edgeSet then φ (q ⟨e, he⟩) else 0
  refine ⟨ψ, fun b hb v => ?_⟩
  rw [← incident_count G v (fun e => ψ e ∈ b), ← filter_filter]
  have hψ (e : G.edgeSet) : ψ e.val = φ (q e) := by simp [ψ, e.property]
  simp only [hψ]
  change Even ((I v).filter (fun e => φ (q e) ∈ b)).card
  by_cases hv : G.degree v = 3
  · have hw := hφ b hb (show W from ⟨v,hv⟩)
    exact Eq.mp (congrArg Even (hAgg v (fun c => φ c ∈ b))) hw
  · have hv2 : G.degree v = 2 := by have := hmin v; have := hmax v; omega
    by_cases hex : ∃ e ∈ I v, φ (q e) ∈ b
    · obtain ⟨e, he, hle⟩ := hex
      have hf : (I v).filter (fun f => φ (q f) ∈ b) = I v := by
        apply filter_true_of_mem
        intro f hf
        have hqf := hq v hv2 e f (mem_filter.mp he).2 (mem_filter.mp hf).2
        rwa [← hqf]
      rw [hf]
      change Even (univ.filter (fun e : G.edgeSet => v ∈ e.val)).card
      rw [degree_count, hv2]
      decide
    · have hf : (I v).filter (fun f => φ (q f) ∈ b) = ∅ := by
        exact filter_eq_empty_iff.mpr (fun e he hl => hex ⟨e, he, hl⟩)
      simp [hf]

end
end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1
