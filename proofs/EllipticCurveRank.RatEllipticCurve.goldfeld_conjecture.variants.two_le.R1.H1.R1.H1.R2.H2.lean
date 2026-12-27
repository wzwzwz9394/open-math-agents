import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Rational 2-torsion is invariant under nonzero quadratic twists.
On a short Weierstrass curve `y² = x³ + A x + B` over `ℚ`, the 2-torsion points are `0`
and the affine points `(x, 0)` with `x³ + A x + B = 0` and `3 x² + A ≠ 0`.
For `c ≠ 0`, scaling `(x, y) ↦ (c * x, y)` maps the 2-torsion of `y² = x³ + A x + B`
additively to the 2-torsion of `y² = x³ + c² A x + c³ B`: a sum of two distinct affine
2-torsion points is `(-(x₁ + x₂), 0)` on both curves. Scaling by `c⁻¹` is the inverse, so
`E^a(ℚ)[2] ≃+ E(ℚ)[2]` for every nonzero integer `a`.
-/

section

open WeierstrassCurve WeierstrassCurve.Affine

/-- The short Weierstrass curve `y² = x³ + A x + B`. -/
abbrev twoTorsSw (A B : ℚ) : Affine ℚ := ⟨0, 0, 0, A, B⟩

/-- An affine point is 2-torsion exactly when its `y`-coordinate is zero. -/
lemma twoTorsMem {A B x y : ℚ} {h : (twoTorsSw A B).Nonsingular x y} :
    Point.some x y h ∈ (nsmulAddMonoidHom 2 : (twoTorsSw A B).Point →+ _).ker ↔ y = 0 := by
  simp [two_nsmul, add_eq_zero_iff_eq_neg, self_eq_neg]

/-- Scaling `(x, y) ↦ (c x, y)` of 2-torsion points, from `y² = x³ + A x + B`
to `y² = x³ + A' x + B'` where `A' = c² A` and `B' = c³ B`. -/
def twoTorsScale {A B A' B' : ℚ} (c : ℚ) (hc : c ≠ 0 ∧ A' = c ^ 2 * A ∧ B' = c ^ 3 * B) :
    (nsmulAddMonoidHom 2 : (twoTorsSw A B).Point →+ _).ker →+
      (nsmulAddMonoidHom 2 : (twoTorsSw A' B').Point →+ _).ker where
  toFun
    | ⟨.some x y h, hP⟩ => ⟨.some (c * x) y (by
        simp [nonsingular_iff', equation_iff', hc, twoTorsMem.1 hP] at h ⊢
        exact ⟨by linear_combination c ^ 3 * h.1,
          fun h' ↦ h.2 (mul_left_cancel₀ (pow_ne_zero 2 hc.1) (by linear_combination h'))⟩),
      twoTorsMem.2 (twoTorsMem.1 hP)⟩
    | _ => 0
  map_zero' := rfl
  map_add' := by
    rintro ⟨_ | ⟨x, _, h⟩, hP⟩ ⟨_ | ⟨x', _, h'⟩, hQ⟩ <;> try rfl
    by_cases hx : x = x' <;> ext1 <;> simp [hx, hc.1, addY, twoTorsMem.1 hP, twoTorsMem.1 hQ]
    ring

end

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2.H2 := by
  intro E a ha
  refine ⟨{ twoTorsScale a⁻¹ (by simp [ha]) with
    invFun := twoTorsScale a (by simp [ha])
    left_inv := ?_
    right_inv := ?_ }⟩ <;> rintro ⟨_ | _, _⟩ <;> simp [twoTorsScale, ha] <;> rfl
