import OMAReductions.R_opg_arc_disjoint_out_branching_and_in_branching_R2

-- Reduction opg-arc-disjoint-out-branching-and-in-branching.R2.H1.R1
-- Credit: @qixingyiguan

namespace OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R2_H1_R1

open OMA.S_opg_arc_disjoint_out_branching_and_in_branching Relation

/-- A cut coloring problem only on arcs not incident with the root.
Cuts with a direct root witness impose no constraint in that direction. -/
def H1 : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ ∀ (V : Type) [Fintype V] (D : Digraph V),
    k + 1 ≤ Fintype.card V →
    (∀ S : Set V, S.Nonempty → (∃ z, z ∉ S) →
      k ≤ {p : V × V | p.1 ∈ S ∧ p.2 ∉ S ∧ D.Adj p.1 p.2}.ncard) →
    ∀ u : V, ∃ red : Set (V × V), ∀ S : Set V, S.Nonempty → u ∉ S →
      ((∀ y ∈ S, ¬ D.Adj u y) →
        ∃ x ∉ S, ∃ y ∈ S, D.Adj x y ∧ (x,y) ∈ red) ∧
      ((∀ y ∈ S, ¬ D.Adj y u) →
        ∃ x ∉ S, ∃ y ∈ S, D.Adj y x ∧ (y,x) ∉ red)

/-- Thin a single reachable relation. One can choose a predecessor on
a shortest walk for each nonroot vertex, then induct on the distance. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (R : V → V → Prop) (u : V),
    (∀ w, ReflTransGen R u w) →
    ∃ T : V → V → Prop, (∀ x y, T x y → R x y) ∧ (∀ x, ¬ T x u) ∧
      (∀ w, w ≠ u → ∃! x, T x w) ∧ ∀ w, ReflTransGen T u w

private lemma cut_size {V : Type} [Fintype V] {D : Digraph V} {k : ℕ}
    (hs : IsArcStrong D k) (S : Set V) (hn : S.Nonempty) (hp : ∃ z, z ∉ S) :
    k ≤ {p : V × V | p.1 ∈ S ∧ p.2 ∉ S ∧ D.Adj p.1 p.2}.ncard := by
  classical
  let E := {p : V × V | p.1 ∈ S ∧ p.2 ∉ S ∧ D.Adj p.1 p.2}
  obtain ⟨a, ha⟩ := hn
  obtain ⟨b, hb⟩ := hp
  change k ≤ E.ncard
  rw [Set.ncard_eq_toFinset_card']
  by_contra! h
  have trapped (w : V)
      (p : ReflTransGen (fun x y => D.Adj x y ∧ (x,y) ∉ (E.toFinset : Set (V × V))) a w) :
      w ∈ S := by
    induction p with
    | refl => exact ha
    | tail _ step ih =>
      by_contra out
      exact step.2 (Finset.mem_coe.mpr (Set.mem_toFinset.mpr ⟨ih, out, step.1⟩))
  exact hb (trapped b (hs E.toFinset h a b))

private lemma hit {V : Type} (R : V → V → Prop) (u : V)
    (h : ∀ S : Set V, S.Nonempty → u ∉ S → ∃ x ∉ S, ∃ y ∈ S, R x y) :
    ∀ w, ReflTransGen R u w := by
  intro w
  by_contra hw
  let S := {z | ¬ ReflTransGen R u z}
  have hu : u ∉ S := fun bad => bad .refl
  obtain ⟨x,hx,y,hy,edge⟩ := h S ⟨w, hw⟩ hu
  have rx : ReflTransGen R u x := Classical.byContradiction hx
  exact hy (rx.tail edge)

theorem main : H1 → H2 →
    OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R2.H1 := by
  rintro ⟨k, hk, color⟩ thin
  refine ⟨k, hk, ?_⟩
  intro V _ D hcard hs u
  obtain ⟨red, hred⟩ := color V D hcard (cut_size hs) u
  let R (x y : V) := D.Adj x y ∧ y ≠ u ∧ (x = u ∨ (x,y) ∈ red)
  let B (x y : V) := D.Adj y x ∧ y ≠ u ∧ (x = u ∨ (y,x) ∉ red)
  have reachR : ∀ w, ReflTransGen R u w := by
    apply hit
    intro S hn hu
    by_cases h : ∃ y ∈ S, D.Adj u y
    · obtain ⟨y,hy,e⟩ := h
      exact ⟨u,hu,y,hy,e,fun eq => hu (eq ▸ hy),Or.inl rfl⟩
    push Not at h
    obtain ⟨x,hx,y,hy,e,c⟩ := (hred S hn hu).1 h
    exact ⟨x,hx,y,hy,e,fun eq => hu (eq ▸ hy),Or.inr c⟩
  have reachB : ∀ w, ReflTransGen B u w := by
    apply hit
    intro S hn hu
    by_cases h : ∃ y ∈ S, D.Adj y u
    · obtain ⟨y,hy,e⟩ := h
      exact ⟨u,hu,y,hy,e,fun eq => hu (eq ▸ hy),Or.inl rfl⟩
    push Not at h
    obtain ⟨x,hx,y,hy,e,c⟩ := (hred S hn hu).2 h
    exact ⟨x,hx,y,hy,e,fun eq => hu (eq ▸ hy),Or.inr c⟩
  obtain ⟨P,subP,noP,uniqueP,pathP⟩ := thin V R u reachR
  obtain ⟨Q,subQ,noQ,uniqueQ,pathQ⟩ := thin V B u reachB
  refine ⟨{p | P p.1 p.2}, {p | Q p.2 p.1}, ?_, ?_, ?_⟩
  · exact ⟨fun _ h => (subP _ _ h).1, noP, uniqueP, pathP⟩
  · exact ⟨fun _ h => (subQ _ _ h).1, noQ, uniqueQ,
      fun w => (reflTransGen_swap (r := Q)).mpr (pathQ w)⟩
  · apply Set.disjoint_left.mpr
    rintro ⟨x,y⟩ hp hq
    obtain ⟨_, hy, cr⟩ := subP x y hp
    obtain ⟨_, hx, cb⟩ := subQ y x hq
    exact (cb.resolve_left hy) (cr.resolve_left hx)

end OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R2_H1_R1
