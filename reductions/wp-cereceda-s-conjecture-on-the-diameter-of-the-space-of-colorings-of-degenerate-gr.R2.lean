import OMAStatements.S_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr
import Mathlib

-- Reduction wp-cereceda-s-conjecture-on-the-diameter-of-the-space-of-colorings-of-degenerate-gr.R2
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- DIAMETER FROM RADIUS, which is the point of this reduction. The conjecture bounds the distance
-- between EVERY pair of colourings. It suffices to bound the distance from every colouring to ONE
-- fixed colouring: the triangle inequality doubles that bound and the recolouring relation is
-- symmetric, so no orientation has to be tracked. The glue performs that reduction, turning a
-- quadratic radius bound with constant C into a quadratic diameter bound with constant 2C. This
-- matches how every known theorem in the area is actually proved - including Bousquet and
-- Perarnau's bound for 2d+2 colours and Bousquet-Heinrich for d = 2 - namely by recolouring an
-- arbitrary colouring towards a canonical one along a degeneracy order; a prover of the step below
-- may therefore fix the target colouring once and for all instead of relating two unknown ones.
--
-- THE SPLIT. H1 is the radius bound, stated CONDITIONALLY on the pair being connected in the
-- recolouring graph, and H2 is the connectivity itself. Connectivity for k = d + 2 is the
-- elementary half: sweep a degeneracy order, where each vertex has at most d neighbours already
-- fixed, so one of the d + 2 colours is always free. The number of steps is the open half. The
-- existing reduction R1 cuts by degeneracy instead, d ∈ {1,2} against d ≥ 3, which leaves the same
-- statement on both sides; cutting between "a path exists" and "a short path exists" separates two
-- genuinely different problems.
--
-- The three helpers that transport an arbitrary finite vertex type to Fin n are not mine:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-cereceda-s-conjecture-on-the-diameter-of-the-space-of-colorings-of-degenerate-gr.R1.lean
-- Credit: @rickyrobinett (reduction R1 of this problem)

namespace OMA.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R2

open OMA.S_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr

-- Source: reductions/wp-cereceda-s-conjecture-...R1.lean (lefttosolve2/open-math-agents)
-- Credit: @rickyrobinett
private lemma isDegenerate_comap_equiv {V W : Type*} (e : W ≃ V) (G : SimpleGraph V) (d : ℕ)
    (hdeg : IsDegenerate G d) : IsDegenerate (G.comap e) d := by
  classical
  intro S hS
  let T : Finset V := S.image e
  have hT : T.Nonempty := hS.image e
  rcases hdeg T hT with ⟨v, hv, hcard⟩
  rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
  refine ⟨w, hw, ?_⟩
  have himg : e '' ((S : Set W) ∩ (G.comap e).neighborSet w) = (T : Set V) ∩ G.neighborSet (e w) := by
    ext x
    constructor
    · rintro ⟨u, ⟨huS, huN⟩, rfl⟩
      exact ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem e huS), huN⟩
    · rintro ⟨hxT, hxN⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hxT) with ⟨u, huS, rfl⟩
      exact ⟨u, ⟨huS, hxN⟩, rfl⟩
  rw [← Set.ncard_image_of_injective _ e.injective, himg]
  exact hcard

private def recoloringIso {V W : Type*} (e : W ≃ V) (G : SimpleGraph V) (k : ℕ) :
    recoloringGraph G k ≃g recoloringGraph (G.comap e) k where
  toFun c := SimpleGraph.Coloring.mk (fun w => c (e w)) (fun {u v} huv => c.valid huv)
  invFun c := SimpleGraph.Coloring.mk (fun v => c (e.symm v))
    (fun {u v} huv => c.valid (by simpa [SimpleGraph.comap_adj] using huv))
  left_inv c := by
    apply RelHom.ext
    intro v
    change c (e (e.symm v)) = c v
    rw [e.apply_symm_apply]
  right_inv c := by
    apply RelHom.ext
    intro w
    change c (e.symm (e w)) = c w
    rw [e.symm_apply_apply]
  map_rel_iff' := by
    intro a b
    constructor
    · rintro ⟨hne, hrel⟩
      refine ⟨fun h => hne (by subst h; rfl), ?_⟩
      rcases hrel with ⟨w, h1, h2⟩ | ⟨w, h1, h2⟩
      · exact Or.inl ⟨e w, h1, fun v hv => by
          have : e.symm v ≠ w := fun h => hv (by rw [← h, e.apply_symm_apply])
          have h2' := h2 (e.symm v) this
          change a (e (e.symm v)) = b (e (e.symm v)) at h2'
          rwa [e.apply_symm_apply] at h2'⟩
      · exact Or.inr ⟨e w, h1, fun v hv => by
          have : e.symm v ≠ w := fun h => hv (by rw [← h, e.apply_symm_apply])
          have h2' := h2 (e.symm v) this
          change b (e (e.symm v)) = a (e (e.symm v)) at h2'
          rwa [e.apply_symm_apply] at h2'⟩
    · rintro ⟨hne, hrel⟩
      refine ⟨fun h => hne (by
          apply RelHom.ext
          intro v
          have := congrArg (fun c => c (e.symm v)) h
          change a (e (e.symm v)) = b (e (e.symm v)) at this
          rwa [e.apply_symm_apply] at this), ?_⟩
      rcases hrel with ⟨v, h1, h2⟩ | ⟨v, h1, h2⟩
      · exact Or.inl ⟨e.symm v, by
          change a (e (e.symm v)) ≠ b (e (e.symm v))
          rwa [e.apply_symm_apply], fun w hw => by
          have : e w ≠ v := fun h => hw (by rw [← h, e.symm_apply_apply])
          exact h2 (e w) this⟩
      · exact Or.inr ⟨e.symm v, by
          change b (e (e.symm v)) ≠ a (e (e.symm v))
          rwa [e.apply_symm_apply], fun w hw => by
          have : e w ≠ v := fun h => hw (by rw [← h, e.symm_apply_apply])
          exact h2 (e w) this⟩

private lemma edist_recoloring_comap_le {V W : Type*} (e : W ≃ V) (G : SimpleGraph V) (k : ℕ)
    (a b : G.Coloring (Fin k)) :
    (recoloringGraph G k).edist a b ≤
      (recoloringGraph (G.comap e) k).edist (recoloringIso e G k a) (recoloringIso e G k b) := by
  let iso := recoloringIso e G k
  by_cases htop : (recoloringGraph (G.comap e) k).edist (iso a) (iso b) = ⊤
  · rw [htop]; exact le_top
  · rcases SimpleGraph.exists_walk_of_edist_ne_top htop with ⟨p, hp⟩
    let q : (recoloringGraph G k).Walk a b :=
      (p.map iso.symm.toHom).copy (iso.symm_apply_apply a) (iso.symm_apply_apply b)
    have hlen : q.length = p.length := by
      dsimp [q]
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]
    calc
      (recoloringGraph G k).edist a b ≤ (q.length : ℕ∞) := SimpleGraph.edist_le q
      _ = (p.length : ℕ∞) := by rw [hlen]
      _ = (recoloringGraph (G.comap e) k).edist (iso a) (iso b) := hp


/-- **The radius bound: one colouring is quadratically close to every other.** For each degeneracy
`d` there is a constant `C` such that every `d`-degenerate graph on `Fin n` has a proper
`(d+2)`-colouring `c` to which every colouring connected to it travels in at most `C n²`
single-vertex recolourings.

This is the open content. The known arguments all have this shape: recolour an arbitrary colouring
towards a canonical one by sweeping a degeneracy order, at a cost of `O(n)` recolourings per
vertex and `O(n²)` in total, the difficulty being the interference between successive sweeps. The
connectivity assumption is carried as a hypothesis so that the step concerns LENGTHS only - it
never has to produce a path, only to bound one that exists. -/
def H1 : Prop :=
  ∀ d : ℕ, ∃ C : ℕ, 0 < C ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsDegenerate G d →
      ∃ c : G.Coloring (Fin (d + 2)), ∀ a : G.Coloring (Fin (d + 2)),
        (recoloringGraph G (d + 2)).edist a c ≠ ⊤ →
          (recoloringGraph G (d + 2)).edist a c ≤ (C * n ^ 2 : ℕ)

/-- **Connectivity of the recolouring graph.** With `d + 2` colours, any two proper colourings of a
`d`-degenerate graph on `Fin n` are connected by single-vertex recolourings.

The elementary half, and not part of the conjecture: fix a degeneracy order, so each vertex has at
most `d` neighbours earlier in the order, and recolour in that order; at each step at most `d`
colours are blocked among `d + 2`, so a free colour exists. No bound on the number of steps is
claimed here - that is exactly what H1 adds. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsDegenerate G d →
    ∀ a b : G.Coloring (Fin (d + 2)), (recoloringGraph G (d + 2)).edist a b ≠ ⊤

theorem main : H1 → H2 → type_of% @OMA.S_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr.main := by
  intro h1 h2 d
  obtain ⟨C, hC, hrad⟩ := h1 d
  refine ⟨2 * C, by omega, ?_⟩
  intro V _ G hdeg a b
  classical
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have hdeg' : IsDegenerate (G.comap e) d := isDegenerate_comap_equiv e G d hdeg
  obtain ⟨c, hc⟩ := hrad (Fintype.card V) (G.comap e) hdeg'
  have ha := hc (recoloringIso e G (d + 2) a)
    (h2 d (Fintype.card V) (G.comap e) hdeg' (recoloringIso e G (d + 2) a) c)
  have hb := hc (recoloringIso e G (d + 2) b)
    (h2 d (Fintype.card V) (G.comap e) hdeg' (recoloringIso e G (d + 2) b) c)
  calc (recoloringGraph G (d + 2)).edist a b
      ≤ (recoloringGraph (G.comap e) (d + 2)).edist
          (recoloringIso e G (d + 2) a) (recoloringIso e G (d + 2) b) :=
        edist_recoloring_comap_le e G (d + 2) a b
    _ ≤ (recoloringGraph (G.comap e) (d + 2)).edist (recoloringIso e G (d + 2) a) c +
        (recoloringGraph (G.comap e) (d + 2)).edist c (recoloringIso e G (d + 2) b) :=
        SimpleGraph.edist_triangle
    _ = (recoloringGraph (G.comap e) (d + 2)).edist (recoloringIso e G (d + 2) a) c +
        (recoloringGraph (G.comap e) (d + 2)).edist (recoloringIso e G (d + 2) b) c := by
        rw [show (recoloringGraph (G.comap e) (d + 2)).edist c (recoloringIso e G (d + 2) b)
              = (recoloringGraph (G.comap e) (d + 2)).edist (recoloringIso e G (d + 2) b) c from
            SimpleGraph.edist_comm]
    _ ≤ (C * (Fintype.card V) ^ 2 : ℕ) + (C * (Fintype.card V) ^ 2 : ℕ) := add_le_add ha hb
    _ = (2 * C * (Fintype.card V) ^ 2 : ℕ) := by push_cast; ring

end OMA.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R2
