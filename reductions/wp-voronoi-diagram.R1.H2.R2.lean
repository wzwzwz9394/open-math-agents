import OMAReductions.R_wp_voronoi_diagram_R1

/-!
# Standard Integer-Lattice (`ℤᵈ`) Normalization and `2 ≤ d ≤ 5` vs. `d ≥ 6` Frontier Split for Voronoi's Conjecture (`wp-voronoi-diagram.R1.H2`)

Unconditionally proves that for any convex polytope `convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))`
with nonempty interior tiling `ℝᵈ` by translates of a lattice `Submodule.span ℤ (Set.range b₀)`,
applying the linear isomorphism `L = b₀.equiv e (Equiv.refl)` to the standard orthonormal basis
`e = (EuclideanSpace.basisFun (Fin d) ℝ).toBasis` maps `F` to `F' = F.image L` whose convex hull
tiles `ℝᵈ` by translates of the standard integer lattice `Submodule.span ℤ (Set.range e)`, and
any affine equivalence mapping `convexHull ℝ F'` to a Dirichlet–Voronoi cell composes with `L`
to solve the original polytope.

Splits `wp-voronoi-diagram.R1.H2` cleanly along the classical known/open dimension boundary into:
- `H1`: known low dimensions `2 ≤ d ≤ 5` normalized to standard `ℤᵈ` lattice tilings;
- `H2`: the open frontier `6 ≤ d` normalized to standard `ℤᵈ` lattice tilings.
-/

namespace OMA.R_wp_voronoi_diagram_R1_H2_R2

open Set

private lemma convexHull_image_linearEquiv {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    convexHull ℝ ((L : EuclideanSpace ℝ (Fin d) → _) '' S) =
      (L : EuclideanSpace ℝ (Fin d) → _) '' convexHull ℝ S :=
  (L.toLinearMap.image_convexHull S).symm

private lemma interior_image_linearEquiv {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    interior ((L : EuclideanSpace ℝ (Fin d) → _) '' S) =
      (L : EuclideanSpace ℝ (Fin d) → _) '' interior S :=
  (L.toContinuousLinearEquiv.toHomeomorph.image_interior S).symm

private lemma map_span_basis {d : ℕ}
    (b₀ : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    let e := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    let L := b₀.equiv e (Equiv.refl (Fin d))
    (L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ''
      (Submodule.span ℤ (range b₀) : Set (EuclideanSpace ℝ (Fin d))) =
      (Submodule.span ℤ (range e) : Set (EuclideanSpace ℝ (Fin d))) := by
  intro e L
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hmem : (L.toLinearMap.restrictScalars ℤ) x ∈
        Submodule.map (L.toLinearMap.restrictScalars ℤ) (Submodule.span ℤ (range b₀)) :=
      Submodule.mem_map_of_mem hx
    rw [Submodule.map_span] at hmem
    have hrange : (L.toLinearMap.restrictScalars ℤ) '' range b₀ = range e := by
      ext z
      simp only [mem_image, mem_range]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, by simp [L]⟩
      · rintro ⟨i, rfl⟩
        exact ⟨b₀ i, ⟨i, rfl⟩, by simp [L]⟩
    rwa [hrange] at hmem
  · intro hy
    refine ⟨L.symm y, ?_, L.apply_symm_apply y⟩
    have hmem : (L.symm.toLinearMap.restrictScalars ℤ) y ∈
        Submodule.map (L.symm.toLinearMap.restrictScalars ℤ) (Submodule.span ℤ (range e)) :=
      Submodule.mem_map_of_mem hy
    rw [Submodule.map_span] at hmem
    have hrange : (L.symm.toLinearMap.restrictScalars ℤ) '' range e = range b₀ := by
      ext z
      simp only [mem_image, mem_range]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, by simp [L]⟩
      · rintro ⟨i, rfl⟩
        exact ⟨e i, ⟨i, rfl⟩, by simp [L]⟩
    rwa [hrange] at hmem

/-- Known dimensions `2 ≤ d ≤ 5` normalized to standard `ℤᵈ` lattice tilings. -/
def H1 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → d ≤ 5 → ∀ (F : Finset (EuclideanSpace ℝ (Fin d))),
    (interior (convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))))).Nonempty →
    let e := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (⋃ t ∈ (Submodule.span ℤ (range e) : Set (EuclideanSpace ℝ (Fin d))),
        (fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) = univ →
    (∀ t ∈ Submodule.span ℤ (range e),
      ∀ t' ∈ Submodule.span ℤ (range e), t ≠ t' →
        Disjoint (interior ((fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))))
          (interior ((fun x => t' + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))))) →
    ∃ (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
      (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
      A '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) =
        {x | ∀ l ∈ Submodule.span ℤ (range b), ‖x‖ ≤ ‖x - l‖}

/-- Open frontier `6 ≤ d` normalized to standard `ℤᵈ` lattice tilings. -/
def H2 : Prop :=
  ∀ (d : ℕ), 6 ≤ d → ∀ (F : Finset (EuclideanSpace ℝ (Fin d))),
    (interior (convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))))).Nonempty →
    let e := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (⋃ t ∈ (Submodule.span ℤ (range e) : Set (EuclideanSpace ℝ (Fin d))),
        (fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) = univ →
    (∀ t ∈ Submodule.span ℤ (range e),
      ∀ t' ∈ Submodule.span ℤ (range e), t ≠ t' →
        Disjoint (interior ((fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))))
          (interior ((fun x => t' + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))))) →
    ∃ (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
      (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
      A '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) =
        {x | ∀ l ∈ Submodule.span ℤ (range b), ‖x‖ ≤ ‖x - l‖}

theorem main : H1 → H2 → OMA.R_wp_voronoi_diagram_R1.H2 := by
  classical
  intro hlow hhigh d hd F hint ⟨b₀, hcov, hdisj⟩
  let e := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    b₀.equiv e (Equiv.refl (Fin d))
  let F' : Finset (EuclideanSpace ℝ (Fin d)) := F.image (L : EuclideanSpace ℝ (Fin d) → _)
  have hlat : (L : EuclideanSpace ℝ (Fin d) → _) ''
      (Submodule.span ℤ (range b₀) : Set (EuclideanSpace ℝ (Fin d))) =
      (Submodule.span ℤ (range e) : Set (EuclideanSpace ℝ (Fin d))) :=
    map_span_basis b₀
  have hconv_eq : convexHull ℝ (F' : Set (EuclideanSpace ℝ (Fin d))) =
      (L : EuclideanSpace ℝ (Fin d) → _) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) := by
    dsimp only [F']
    rw [Finset.coe_image]
    exact convexHull_image_linearEquiv L (F : Set _)
  have hint' : (interior (convexHull ℝ (F' : Set (EuclideanSpace ℝ (Fin d))))).Nonempty := by
    rw [hconv_eq, interior_image_linearEquiv L]
    exact hint.image _
  have hcov' : (⋃ t ∈ (Submodule.span ℤ (range e) : Set (EuclideanSpace ℝ (Fin d))),
      (fun x => t + x) '' convexHull ℝ (F' : Set (EuclideanSpace ℝ (Fin d)))) = univ := by
    ext y
    simp only [mem_iUnion, mem_image, mem_univ, iff_true, exists_prop]
    have hy : L.symm y ∈ ⋃ t ∈ (Submodule.span ℤ (range b₀) : Set (EuclideanSpace ℝ (Fin d))),
        (fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [hcov]; exact mem_univ _
    simp only [mem_iUnion, mem_image, exists_prop] at hy
    obtain ⟨t, ht, p, hp, htp⟩ := hy
    refine ⟨L t, ?_, L p, ?_, ?_⟩
    · rw [← hlat]; exact ⟨t, ht, rfl⟩
    · rw [hconv_eq]; exact ⟨p, hp, rfl⟩
    · rw [← map_add, htp, L.apply_symm_apply]
  have hdisj' : ∀ t ∈ Submodule.span ℤ (range e),
      ∀ t' ∈ Submodule.span ℤ (range e), t ≠ t' →
        Disjoint (interior ((fun x => t + x) '' convexHull ℝ (F' : Set (EuclideanSpace ℝ (Fin d)))))
          (interior ((fun x => t' + x) '' convexHull ℝ (F' : Set (EuclideanSpace ℝ (Fin d))))) := by
    intro s hs s' hs' hne
    have hs_mem : s ∈ (L : EuclideanSpace ℝ (Fin d) → _) ''
        (Submodule.span ℤ (range b₀) : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [hlat]; exact hs
    have hs'_mem : s' ∈ (L : EuclideanSpace ℝ (Fin d) → _) ''
        (Submodule.span ℤ (range b₀) : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [hlat]; exact hs'
    obtain ⟨t, ht, rfl⟩ := hs_mem
    obtain ⟨t', ht', rfl⟩ := hs'_mem
    have htt' : t ≠ t' := fun h => hne (congrArg L h)
    have himg : ∀ u : EuclideanSpace ℝ (Fin d),
        (fun x => L u + x) '' convexHull ℝ (F' : Set (EuclideanSpace ℝ (Fin d))) =
        (L : EuclideanSpace ℝ (Fin d) → _) '' ((fun x => u + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) := by
      intro u
      rw [hconv_eq]
      ext z
      simp only [mem_image]
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨u + p, ⟨p, hp, rfl⟩, map_add L u p⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨L p, ⟨p, hp, rfl⟩, (map_add L u p).symm⟩
    rw [himg t, himg t', interior_image_linearEquiv L, interior_image_linearEquiv L]
    exact disjoint_image_of_injective L.injective (hdisj t ht t' ht' htt')
  have hres : ∃ (A' : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
      (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
      A' '' convexHull ℝ (F' : Set (EuclideanSpace ℝ (Fin d))) =
        {x | ∀ l ∈ Submodule.span ℤ (range b), ‖x‖ ≤ ‖x - l‖} := by
    by_cases hd5 : d ≤ 5
    · exact hlow d hd hd5 F' hint' hcov' hdisj'
    · exact hhigh d (by omega) F' hint' hcov' hdisj'
  obtain ⟨A', b, hA'⟩ := hres
  refine ⟨L.toAffineEquiv.trans A', b, ?_⟩
  rw [← hA', hconv_eq]
  ext z
  simp

end OMA.R_wp_voronoi_diagram_R1_H2_R2
