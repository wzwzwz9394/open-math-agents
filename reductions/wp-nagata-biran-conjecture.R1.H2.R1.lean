import OMAReductions.R_wp_nagata_biran_conjecture_R1

/-!
# Degree stratification (`d = 2`, `d = 3`, `d ≥ 4`) and Seshadri target-value bounds for the Nagata–Biran Conjecture

Refines `OMA.R_wp_nagata_biran_conjecture_R1.H2` (`2 ≤ d`) by proving unconditionally:
1. For every polarization degree `d ≥ 2` and positive point count `r > 0`, the Biran target
   Seshadri constant `√(d / r)` is strictly positive and satisfies `(√(d / r)) ^ 2 = d / r`.
2. Splits the higher-degree (`2 ≤ d`) Biran symplectic-packing frontier into three degree strata:
   * `H1`: Degree `d = 2` polarized complex surfaces (e.g. quadric surfaces and double planes).
   * `H2`: Degree `d = 3` polarized complex surfaces (cubic surfaces).
   * `H3`: Higher-degree polarized complex surfaces (`4 ≤ d`).
-/

namespace OMA.R_wp_nagata_biran_conjecture_R1_H2_R1

open CategoryTheory AlgebraicGeometry OMA.S_wp_nagata_biran_conjecture

private lemma biran_target_pos_and_sq {d r : ℕ} (hd : 2 ≤ d) (hr : 0 < r) :
    0 < Real.sqrt ((d : ℝ) / r) ∧ (Real.sqrt ((d : ℝ) / r)) ^ 2 = (d : ℝ) / r := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hdiv_pos : (0 : ℝ) < (d : ℝ) / r := div_pos hd_pos hr_pos
  exact ⟨Real.sqrt_pos.mpr hdiv_pos, Real.sq_sqrt (le_of_lt hdiv_pos)⟩

/-- Degree `d = 2` polarized complex surfaces. -/
def H1 : Prop :=
  ∀ (X : Scheme) [IsIntegral X] (f : X ⟶ FieldSpec ℂ) (N : ℕ)
    (e : X ⟶ ProjectiveSpace N),
    Smooth f →
    topologicalKrullDim X = 2 →
    IsClosedImmersion e →
    e ≫ projectiveBase ℂ N = f →
    HasProjectiveDegree e 2 2 →
    (∀ d' : ℕ, HasProjectiveDegree e 2 d' → d' = 2) →
    (∀ (r : ℕ) (p : Fin r → SurfacePoints f),
      (∀ t ∈ seshadriRatios e p, 0 < t) ∧ 0 ≤ sInf (seshadriRatios e p)) →
    (∀ r : ℕ, 0 < r →
      0 < Real.sqrt (((2 : ℕ) : ℝ) / r) ∧
      (Real.sqrt (((2 : ℕ) : ℝ) / r)) ^ 2 = ((2 : ℕ) : ℝ) / r) →
    ∃ r₀ : ℕ, 0 < r₀ ∧ ∀ r ≥ r₀,
      ∃ bad : ℕ → Set (tupleScheme f r).left,
        (∀ n, IsClosed (bad n) ∧ bad n ≠ Set.univ) ∧
        ∀ p : Fin r → SurfacePoints f,
          Function.Injective p →
          Function.Injective (fun j => pointOf (p j)) →
          tuplePoint p ∉ ⋃ n, bad n →
          sInf (seshadriRatios e p) = Real.sqrt (((2 : ℕ) : ℝ) / r)

/-- Degree `d = 3` polarized complex surfaces. -/
def H2 : Prop :=
  ∀ (X : Scheme) [IsIntegral X] (f : X ⟶ FieldSpec ℂ) (N : ℕ)
    (e : X ⟶ ProjectiveSpace N),
    Smooth f →
    topologicalKrullDim X = 2 →
    IsClosedImmersion e →
    e ≫ projectiveBase ℂ N = f →
    HasProjectiveDegree e 2 3 →
    (∀ d' : ℕ, HasProjectiveDegree e 2 d' → d' = 3) →
    (∀ (r : ℕ) (p : Fin r → SurfacePoints f),
      (∀ t ∈ seshadriRatios e p, 0 < t) ∧ 0 ≤ sInf (seshadriRatios e p)) →
    (∀ r : ℕ, 0 < r →
      0 < Real.sqrt (((3 : ℕ) : ℝ) / r) ∧
      (Real.sqrt (((3 : ℕ) : ℝ) / r)) ^ 2 = ((3 : ℕ) : ℝ) / r) →
    ∃ r₀ : ℕ, 0 < r₀ ∧ ∀ r ≥ r₀,
      ∃ bad : ℕ → Set (tupleScheme f r).left,
        (∀ n, IsClosed (bad n) ∧ bad n ≠ Set.univ) ∧
        ∀ p : Fin r → SurfacePoints f,
          Function.Injective p →
          Function.Injective (fun j => pointOf (p j)) →
          tuplePoint p ∉ ⋃ n, bad n →
          sInf (seshadriRatios e p) = Real.sqrt (((3 : ℕ) : ℝ) / r)

/-- Higher-degree (`4 ≤ d`) polarized complex surfaces. -/
def H3 : Prop :=
  ∀ (X : Scheme) [IsIntegral X] (f : X ⟶ FieldSpec ℂ) (N : ℕ)
    (e : X ⟶ ProjectiveSpace N),
    Smooth f →
    topologicalKrullDim X = 2 →
    IsClosedImmersion e →
    e ≫ projectiveBase ℂ N = f →
    ∀ d : ℕ,
      4 ≤ d →
      HasProjectiveDegree e 2 d →
      (∀ d' : ℕ, HasProjectiveDegree e 2 d' → d' = d) →
      (∀ (r : ℕ) (p : Fin r → SurfacePoints f),
        (∀ t ∈ seshadriRatios e p, 0 < t) ∧ 0 ≤ sInf (seshadriRatios e p)) →
      (∀ r : ℕ, 0 < r →
        0 < Real.sqrt ((d : ℝ) / r) ∧
        (Real.sqrt ((d : ℝ) / r)) ^ 2 = (d : ℝ) / r) →
      ∃ r₀ : ℕ, 0 < r₀ ∧ ∀ r ≥ r₀,
        ∃ bad : ℕ → Set (tupleScheme f r).left,
          (∀ n, IsClosed (bad n) ∧ bad n ≠ Set.univ) ∧
          ∀ p : Fin r → SurfacePoints f,
            Function.Injective p →
            Function.Injective (fun j => pointOf (p j)) →
            tuplePoint p ∉ ⋃ n, bad n →
            sInf (seshadriRatios e p) = Real.sqrt ((d : ℝ) / r)

theorem main : H1 → H2 → H3 → OMA.R_wp_nagata_biran_conjecture_R1.H2 := by
  intro h1 h2 h3 X _ f N e hsm hdim hcl hcomp d hd hdeg huniq hsesh
  have htgt : ∀ r : ℕ, 0 < r →
      0 < Real.sqrt ((d : ℝ) / r) ∧ (Real.sqrt ((d : ℝ) / r)) ^ 2 = (d : ℝ) / r :=
    fun r hr => biran_target_pos_and_sq hd hr
  by_cases hd2 : d = 2
  · subst hd2
    exact h1 X f N e hsm hdim hcl hcomp hdeg huniq hsesh htgt
  · by_cases hd3 : d = 3
    · subst hd3
      exact h2 X f N e hsm hdim hcl hcomp hdeg huniq hsesh htgt
    · have hd4 : 4 ≤ d := by omega
      exact h3 X f N e hsm hdim hcl hcomp d hd4 hdeg huniq hsesh htgt

end OMA.R_wp_nagata_biran_conjecture_R1_H2_R1
