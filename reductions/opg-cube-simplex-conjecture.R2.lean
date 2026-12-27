import OMAStatements.S_opg_cube_simplex_conjecture

-- Reduction opg-cube-simplex-conjecture.R2 of Cube-Simplex conjecture
-- Credit: @TheBeems
-- Simple case: De Loera, Fang, Guo, Lu and Zheng, arXiv:2609.00397.
-- The general extraction of a large simple face remains conjectural.

open OMA.S_opg_cube_simplex_conjecture

namespace OMA.R_opg_cube_simplex_conjecture_R2

-- Bound a weighted sum on the generators. Adding the outer functional
-- once more then forces strictness off the outer face on the entire hull.
theorem lift_exposed {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n)))
    {F G : Set (EuclideanSpace ℝ (Fin n))}
    (hf : IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) F)
    (hg : IsExposed ℝ F G) :
    IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) G := by
  classical
  intro hne
  obtain ⟨x, hx⟩ := hne
  let P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))
  have hxf : x ∈ F := hg.subset hx
  have hxp : x ∈ P := hf.subset hxf
  obtain ⟨f, ef⟩ := hf ⟨x, hxf⟩
  obtain ⟨g, eg⟩ := hg ⟨x, hx⟩
  have fm : ∀ y ∈ P, f y ≤ f x := by
    rw [ef] at hxf
    exact hxf.2
  have gm : ∀ y ∈ F, g y ≤ g x := by
    rw [eg] at hx
    exact hx.2
  have face (y) (hy : y ∈ P) (h : f x ≤ f y) : y ∈ F := by
    rw [ef]
    exact ⟨hy, fun z hz => (fm z hz).trans h⟩
  obtain ⟨c, hc⟩ := (S.finite_toSet.image (fun y => (g y - g x) / (f x - f y))).bddAbove
  let l : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := c • f + g
  have leval (y) : l y = c * f y + g y := rfl
  have upper : ∀ y ∈ P, l y ≤ l x := by
    have cv : Convex ℝ {y | l y ≤ l x} :=
      convex_halfSpace_le l.toLinearMap.isLinear (l x)
    have sub : (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ {y | l y ≤ l x} := by
      intro y hy
      have hyp : y ∈ P := subset_convexHull ℝ _ hy
      change l y ≤ l x
      rw [leval, leval]
      rcases (fm y hyp).lt_or_eq with h | h
      · have bound : (g y - g x) / (f x - f y) ≤ c := hc ⟨y, hy, rfl⟩
        have hh := (div_le_iff₀ (sub_pos.mpr h)).mp bound
        linarith only [hh]
      · rw [h]
        linarith only [gm y (face y hyp h.ge)]
    exact fun _ hy => convexHull_min sub cv hy
  refine ⟨l + f, ?_⟩
  ext y
  change y ∈ G ↔ y ∈ P ∧ ∀ z ∈ P, l z + f z ≤ l y + f y
  constructor
  · intro hy
    have hyf := hg.subset hy
    have hyp : y ∈ P := hf.subset hyf
    have fe : f y = f x := by
      rw [ef] at hyf
      exact le_antisymm (fm y hyp) (hyf.2 x hxp)
    have ge : g y = g x := by
      rw [eg] at hy
      exact le_antisymm (gm y hyf) (hy.2 x hxf)
    refine ⟨hyp, fun z hz => ?_⟩
    have eq : l y = l x := by rw [leval, leval, fe, ge]
    rw [eq, fe]
    exact add_le_add (upper z hz) (fm z hz)
  · rintro ⟨hy, high⟩
    have atx := high x hxp
    have fe : f y = f x := le_antisymm (fm y hy) (by linarith only [atx, upper y hy])
    have ge : g x ≤ g y := by
      rw [leval, leval, fe] at atx
      linarith only [atx]
    rw [eg]
    exact ⟨face y hy fe.ge, fun z hz => (gm z hz).trans ge⟩

-- Find a simple face of large dimension, with no prescribed face lattice.
-- Edges are counted inside Q, including Q itself when it is a segment.
def H1 : Prop :=
  ∀ r : ℕ, 0 < r → ∃ d : ℕ, ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n))),
    let P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))
    d ≤ dim P →
      ∃ T : Finset (EuclideanSpace ℝ (Fin n)),
      let Q := convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n)))
      IsExposed ℝ P Q ∧ r ≤ dim Q ∧
      (∀ x ∈ Set.extremePoints ℝ Q,
        {E : Set (EuclideanSpace ℝ (Fin n)) |
          E.Nonempty ∧ IsExposed ℝ Q E ∧ dim E = 1 ∧ x ∈ E}.ncard = dim Q)

-- Simple polytopes only, in arbitrary ambient dimension.
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ r : ℕ, 0 < r ∧ ∀ (n : ℕ) (T : Finset (EuclideanSpace ℝ (Fin n))),
    let Q := convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n)))
    r ≤ dim Q →
      (∀ x ∈ Set.extremePoints ℝ Q,
        {E : Set (EuclideanSpace ℝ (Fin n)) |
          E.Nonempty ∧ IsExposed ℝ Q E ∧ dim E = 1 ∧ x ∈ E}.ncard = dim Q) →
      ∃ F : Set (EuclideanSpace ℝ (Fin n)),
        F.Nonempty ∧ IsExposed ℝ Q F ∧ dim F = k ∧
        ((Set.extremePoints ℝ F).ncard = k + 1 ∨ Nonempty (Faces F ≃o Faces (cube k)))

theorem main : H1 → H2 → type_of% @OMA.S_opg_cube_simplex_conjecture.main := by
  intro extractSimple simpleCase k hk
  obtain ⟨r, hr, hs⟩ := simpleCase k hk
  obtain ⟨d, hd⟩ := extractSimple r hr
  refine ⟨d, ?_⟩
  intro n S hS
  obtain ⟨T, hface, hdim, hsimple⟩ := hd n S hS
  obtain ⟨F, hne, hF, hsize, hshape⟩ := hs n T hdim hsimple
  exact ⟨F, hne, lift_exposed S hface hF, hsize, hshape⟩

end OMA.R_opg_cube_simplex_conjecture_R2
