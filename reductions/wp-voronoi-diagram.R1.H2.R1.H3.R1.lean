import OMAReductions.R_wp_voronoi_diagram_R1_H2_R1

/-!
# From paired facets to a nearest lattice point test

The two systems of weights have different roles. The first reconstructs
a vector from its normal coordinates. The second symmetrizes the finite
matrix of normal evaluations on the translations across facets.

Weighting each normal coordinate by the square root of the product of
the two weights gives an injective Euclidean realization. Its image
has the original dimension. In these coordinates the supporting planes
are bisectors. To pass from these finitely many comparisons to all
lattice vectors, take a nearest lattice point and use disjointness of
the tile interiors, then pass to the closure.
-/

namespace OMA.R_wp_voronoi_diagram_R1_H2_R1_H3_R1

open Set
open scoped RealInnerProductSpace

variable {d m : ℕ}

private theorem realize (v n : Fin m → EuclideanSpace ℝ (Fin d)) (w a : Fin m → ℝ)
    (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i)
    (recov : ∀ x : EuclideanSpace ℝ (Fin d), ∑ i, (w i * ⟪n i, x⟫) • v i = x)
    (symm : ∀ i j, a i * ⟪n i, v j⟫ = a j * ⟪n j, v i⟫) :
    ∃ L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d),
      ∀ i x, ⟪L (v i), L x⟫ = a i * ⟪n i, x⟫ := by
  let T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) := {
    toFun := fun x => WithLp.toLp 2 fun j => Real.sqrt (a j * w j) * ⟪n j, x⟫
    map_add' := by
      intro x y
      ext j
      simp [inner_add_right, mul_add]
    map_smul' := by
      intro r x
      ext j
      simp [real_inner_smul_right, mul_left_comm] }
  have inj : Function.Injective T := by
    intro x y h
    have eq (j : Fin m) : ⟪n j, x⟫ = ⟪n j, y⟫ :=
      mul_left_cancel₀ (Real.sqrt_pos.2 (mul_pos (ha j) (hw j))).ne'
        (congrArg (fun z : EuclideanSpace ℝ (Fin m) => z j) h)
    calc
      x = ∑ j, (w j * ⟪n j, x⟫) • v j := (recov x).symm
      _ = y := by simp_rw [eq]; exact recov y
  let e := LinearEquiv.ofInjective T inj
  let U := ((stdOrthonormalBasis ℝ T.range).reindex (finCongr e.finrank_eq.symm)).repr.trans
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))).repr.symm
  refine ⟨e.trans U.toLinearEquiv, ?_⟩
  intro i x
  change ⟪U (e (v i)), U (e x)⟫ = _
  rw [U.inner_map_map, Submodule.coe_inner]
  change ⟪T (v i), T x⟫ = _
  rw [PiLp.inner_apply]
  conv_rhs => rw [← recov x, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.inner_apply, real_inner_smul_right]
  let s := Real.sqrt (a j * w j)
  change s * ⟪n j, v i⟫ * (s * ⟪n j, x⟫) = _
  calc
    _ = s^2 * ⟪n j, v i⟫ * ⟪n j, x⟫ := by ring
    _ = (a j * ⟪n j, v i⟫) * (w j * ⟪n j, x⟫) := by
      rw [show s^2 = a j * w j from Real.sq_sqrt (mul_pos (ha j) (hw j)).le]
      ring
    _ = _ := by rw [symm j i]; ring

private theorem lattice_map (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    y ∈ Submodule.span ℤ (range (b.map L)) ↔
      ∃ t ∈ Submodule.span ℤ (range b), L t = y := by
  let f := L.toLinearMap.restrictScalars ℤ
  have h : range (b.map L) = f '' range b := by
    rw [← Set.range_comp]
    congr 1
  rw [h, ← Submodule.map_span, Submodule.mem_map]
  rfl

private theorem nearest (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ y ∈ Submodule.span ℤ (range b), ∀ z ∈ Submodule.span ℤ (range b),
      ‖x - y‖ ≤ ‖x - z‖ := by
  let Λ := Submodule.span ℤ (range b)
  have hc : IsClosed (Λ : Set (EuclideanSpace ℝ (Fin d))) :=
    AddSubgroup.isClosed_of_discrete (H := Λ.toAddSubgroup)
  obtain ⟨y, hy, eq⟩ := hc.exists_infDist_eq_dist ⟨0, Λ.zero_mem⟩ x
  refine ⟨y, hy, fun z hz => ?_⟩
  rw [← dist_eq_norm, ← dist_eq_norm, ← eq]
  exact Metric.infDist_le_dist_of_mem hz

/-- An interior point cannot lie even on the boundary of a different tile. -/
private theorem unique_tile {P : Set (EuclideanSpace ℝ (Fin d))}
    {b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))} (cv : Convex ℝ P)
    (tiles : ∀ t ∈ Submodule.span ℤ (range b), ∀ u ∈ Submodule.span ℤ (range b), t ≠ u →
      Disjoint (interior ((fun x => t + x) '' P)) (interior ((fun x => u + x) '' P)))
    {x t : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior P)
    (ht : t ∈ Submodule.span ℤ (range b)) (hxt : x - t ∈ P) : t = 0 := by
  by_contra ne
  have ds := tiles t ht 0 (Submodule.zero_mem _) ne
  have tr : (fun y => t + y) '' interior P = interior ((fun y => t + y) '' P) := by
    simpa only [Homeomorph.coe_addLeft] using (Homeomorph.addLeft t).image_interior P
  rw [← tr] at ds
  simp only [zero_add, image_id'] at ds
  have hcl : x - t ∈ closure (interior P) := by
    rw [cv.closure_interior_eq_closure_of_nonempty_interior ⟨x, hx⟩]
    exact subset_closure hxt
  have ho : IsOpen ((fun y => t + y) ⁻¹' interior P) :=
    isOpen_interior.preimage (continuous_const.add continuous_id)
  have hmem : x - t ∈ (fun y => t + y) ⁻¹' interior P := by
    simpa only [mem_preimage, add_sub_cancel] using hx
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.mp hcl _ ho hmem
  exact Set.disjoint_left.mp ds ⟨y, hy', rfl⟩ hy

/-- For a packing of translates, containment of the nearest point
region in the tile already forces the reverse containment. -/
private theorem reverse_test {P : Set (EuclideanSpace ℝ (Fin d))}
    {b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin d)}
    (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (cv : Convex ℝ P) (hi : (interior P).Nonempty)
    (tiles : ∀ t ∈ Submodule.span ℤ (range b), ∀ u ∈ Submodule.span ℤ (range b), t ≠ u →
      Disjoint (interior ((fun x => t + x) '' P)) (interior ((fun x => u + x) '' P)))
    (test : ∀ x, (∀ z ∈ Submodule.span ℤ (range (b.map L)),
      ‖L (x - c)‖ ≤ ‖L (x - c) - z‖) → x ∈ P)
    (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ P) (z : EuclideanSpace ℝ (Fin d))
    (hz : z ∈ Submodule.span ℤ (range (b.map L))) :
    ‖L (x - c)‖ ≤ ‖L (x - c) - z‖ := by
  have cont : Continuous (fun y => L (y - c)) :=
    L.toContinuousLinearEquiv.continuous.comp (continuous_id.sub continuous_const)
  have closed : IsClosed {y : EuclideanSpace ℝ (Fin d) | ‖L (y - c)‖ ≤ ‖L (y - c) - z‖} :=
    isClosed_le cont.norm (cont.sub continuous_const).norm
  have hcl : x ∈ closure (interior P) := by
    rw [cv.closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure hx
  refine closure_minimal ?_ closed hcl
  intro y hy
  obtain ⟨u, hu, hmin⟩ := nearest (b.map L) (L (y - c))
  obtain ⟨t, ht, rfl⟩ := (lattice_map b L u).mp hu
  have hyt : y - t ∈ P := by
    apply test
    intro q hq
    rw [show y - t - c = y - c - t by abel, map_sub, sub_sub]
    exact hmin _ (add_mem hu hq)
  have bound := hmin z hz
  rw [unique_tile cv tiles hy ht hyt, map_zero, sub_zero] at bound
  exact bound

/-- A lattice tiling can be replaced by one with paired facets. Each listed
plane must contain a relative disk about the midpoint of the two tile centers. -/
def H1 : Prop :=
  ∀ d : ℕ, 6 ≤ d → ∀ F : Finset (EuclideanSpace ℝ (Fin d)),
    let P := convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior P →
    (∃ b₀ : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      (⋃ t ∈ Submodule.span ℤ (range b₀), (fun x => t + x) '' P) = univ ∧
      ∀ t ∈ Submodule.span ℤ (range b₀), ∀ u ∈ Submodule.span ℤ (range b₀), t ≠ u →
        Disjoint (interior ((fun x => t + x) '' P)) (interior ((fun x => u + x) '' P))) →
    ¬ (∃ A₀ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
      P = A₀ '' {x : EuclideanSpace ℝ (Fin d) | ∀ i, |x i| ≤ 1}) →
    ∃ (m : ℕ) (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
      (c : EuclideanSpace ℝ (Fin d)) (v n : Fin m → EuclideanSpace ℝ (Fin d)),
    ((⋃ t ∈ Submodule.span ℤ (range b), (fun x => t + x) '' P) = univ ∧
     ∀ t ∈ Submodule.span ℤ (range b), ∀ u ∈ Submodule.span ℤ (range b), t ≠ u →
       Disjoint (interior ((fun x => t + x) '' P)) (interior ((fun x => u + x) '' P))) ∧
    (∀ x, x ∈ P ↔ ∀ i, 2 * ⟪n i, x - c⟫ ≤ ⟪n i, v i⟫) ∧
    (∀ x : EuclideanSpace ℝ (Fin d), c + x ∈ P ↔ c - x ∈ P) ∧
    ∀ i, v i ∈ Submodule.span ℤ (range b) ∧ 0 < ⟪n i, v i⟫ ∧
      (∃ r : ℝ, 0 < r ∧ ∀ y : EuclideanSpace ℝ (Fin d), ⟪n i, y⟫ = 0 → ‖y‖ < r →
        c + (1 / 2 : ℝ) • v i + y ∈ P) ∧
      ∀ x ∈ P, 2 * ⟪n i, x - c⟫ = ⟪n i, v i⟫ → x - v i ∈ P

/-- Positive decomposition of the identity by the paired facets. -/
def H2 : Prop :=
  ∀ d m : ℕ, 6 ≤ d → ∀ (F : Finset (EuclideanSpace ℝ (Fin d)))
      (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
      (c : EuclideanSpace ℝ (Fin d)) (v n : Fin m → EuclideanSpace ℝ (Fin d)),
    let P := convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))
    (
      ((⋃ t ∈ Submodule.span ℤ (range b), (fun x => t + x) '' P) = univ ∧
       ∀ t ∈ Submodule.span ℤ (range b), ∀ u ∈ Submodule.span ℤ (range b), t ≠ u →
         Disjoint (interior ((fun x => t + x) '' P)) (interior ((fun x => u + x) '' P))) ∧
      (∀ x, x ∈ P ↔ ∀ i, 2 * ⟪n i, x - c⟫ ≤ ⟪n i, v i⟫) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), c + x ∈ P ↔ c - x ∈ P) ∧
      ∀ i, v i ∈ Submodule.span ℤ (range b) ∧ 0 < ⟪n i, v i⟫ ∧
        (∃ r : ℝ, 0 < r ∧ ∀ y : EuclideanSpace ℝ (Fin d), ⟪n i, y⟫ = 0 → ‖y‖ < r →
          c + (1 / 2 : ℝ) • v i + y ∈ P) ∧
        ∀ x ∈ P, 2 * ⟪n i, x - c⟫ = ⟪n i, v i⟫ → x - v i ∈ P) →
    ∃ w : Fin m → ℝ, (∀ i, 0 < w i) ∧
      ∀ x : EuclideanSpace ℝ (Fin d), ∑ i, (w i * ⟪n i, x⟫) • v i = x

/-- Positive row scaling of the normal evaluation matrix to symmetry. -/
def H3 : Prop :=
  ∀ d m : ℕ, 6 ≤ d → ∀ (F : Finset (EuclideanSpace ℝ (Fin d)))
      (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
      (c : EuclideanSpace ℝ (Fin d)) (v n : Fin m → EuclideanSpace ℝ (Fin d)),
    let P := convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))
    (
      ((⋃ t ∈ Submodule.span ℤ (range b), (fun x => t + x) '' P) = univ ∧
       ∀ t ∈ Submodule.span ℤ (range b), ∀ u ∈ Submodule.span ℤ (range b), t ≠ u →
         Disjoint (interior ((fun x => t + x) '' P)) (interior ((fun x => u + x) '' P))) ∧
      (∀ x, x ∈ P ↔ ∀ i, 2 * ⟪n i, x - c⟫ ≤ ⟪n i, v i⟫) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), c + x ∈ P ↔ c - x ∈ P) ∧
      ∀ i, v i ∈ Submodule.span ℤ (range b) ∧ 0 < ⟪n i, v i⟫ ∧
        (∃ r : ℝ, 0 < r ∧ ∀ y : EuclideanSpace ℝ (Fin d), ⟪n i, y⟫ = 0 → ‖y‖ < r →
          c + (1 / 2 : ℝ) • v i + y ∈ P) ∧
        ∀ x ∈ P, 2 * ⟪n i, x - c⟫ = ⟪n i, v i⟫ → x - v i ∈ P) →
    ∃ a : Fin m → ℝ, (∀ i, 0 < a i) ∧ ∀ i j, a i * ⟪n i, v j⟫ = a j * ⟪n j, v i⟫

theorem main : H1 → H2 → H3 → OMA.R_wp_voronoi_diagram_R1_H2_R1.H3 := by
  intro facets weights balance d hd F hi tiles np
  let P := convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))
  obtain ⟨m, b, c, v, n, data⟩ := facets d hd F hi tiles np
  obtain ⟨w, hw, recov⟩ := weights d m hd F b c v n data
  obtain ⟨a, ha, symm⟩ := balance d m hd F b c v n data
  obtain ⟨L, hL⟩ := realize v n w a hw ha recov symm
  have test : ∀ x, (∀ z ∈ Submodule.span ℤ (range (b.map L)),
      ‖L (x - c)‖ ≤ ‖L (x - c) - z‖) → x ∈ P := by
    intro x h
    apply (data.2.1 x).mpr
    intro i
    have mem := (lattice_map b L (L (v i))).mpr ⟨v i, (data.2.2.2 i).1, rfl⟩
    have sq := pow_le_pow_left₀ (norm_nonneg _) (h _ mem) 2
    rw [norm_sub_sq_real, real_inner_comm (L (v i)), ← real_inner_self_eq_norm_sq (L (v i)),
      hL, hL] at sq
    apply le_of_mul_le_mul_left _ (ha i)
    linarith
  let A := (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) (-c)).trans L.toAffineEquiv
  have eval (x : EuclideanSpace ℝ (Fin d)) : A x = L (x - c) := by
    change L (-c + x) = _
    rw [add_comm, sub_eq_add_neg]
  refine ⟨A, b.map L, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [eval]
    exact reverse_test L (convex_convexHull ℝ _) ⟨0, hi⟩ data.1.2 test x hx
  · intro y hy
    obtain ⟨x, rfl⟩ := A.surjective y
    rw [eval] at hy
    exact ⟨x, test x hy, rfl⟩

end OMA.R_wp_voronoi_diagram_R1_H2_R1_H3_R1
