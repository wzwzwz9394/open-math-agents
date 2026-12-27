import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H4`
(open core of Goodearl-Warfield Problem 2) into three classical theorem families and a further
sharpened open core:
1. `H1` (McConnell-Robson Theorem 7.9.18 / 7.5.6(iii), strongly `ℤ`-graded ring global dimension
   bound): if `Rᵐᵒᵖ` admits a strong `ℤ`-grading `A` (`1 ∈ A 1 · A (-1)` and `1 ∈ A (-1) · A 1`)
   whose degree-0 subring `A 0` has finite left global dimension, then every cyclic right
   `R`-module has finite projective dimension. This covers skew Laurent rings `S[x, x⁻¹; σ]`,
   crossed products `S * ℤ`, and strongly `ℤ`-graded rings with non-free invertible degree-1
   bimodule.
2. `H2` (Central faithfully flat base change descent): if `Rᵐᵒᵖ` admits a proper faithfully flat
   commutative algebra `C'` over its center `Subring.center Rᵐᵒᵖ` such that the base-changed ring
   `C' ⊗[Subring.center Rᵐᵒᵖ] Rᵐᵒᵖ` has finite left global dimension, then every cyclic right
   `R`-module has finite projective dimension. This covers scalar field extensions, faithfully flat
   étale covers, and faithfully flat central completions.
3. `H3` (Central local-to-global principle at maximal ideals of the center): if
   `Subring.center Rᵐᵒᵖ` has at least two distinct maximal ideals and the central localizations
   `Localization.AtPrime 𝔪 ⊗[Subring.center Rᵐᵒᵖ] Rᵐᵒᵖ` have uniformly bounded left global
   dimension over all maximal ideals `𝔪`, then every cyclic right `R`-module has finite projective
   dimension.
4. `H4` (Further sharpened open core): non-semilocal, non-left-FBN, Krull-dimension-greater-than-1,
   non-`ℕ`-graded left and right Noetherian rings outside `H1`, `H2`, and `H3`.
-/

namespace OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1

open CategoryTheory Function Set Ring ModuleCat OMA.S_mo_289562
open scoped TensorProduct

/-- Strongly `ℤ`-graded ring case (McConnell-Robson Theorem 7.9.18 / 7.5.6(iii)): if `Rᵐᵒᵖ`
admits a strong `ℤ`-grading `A` (`1 ∈ A 1 · A (-1)` and `1 ∈ A (-1) · A 1`) whose degree-0
subring `A 0` has finite left global dimension, then every cyclic right `R`-module has finite
projective dimension. -/
def H1 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ],
    (∃ (A : ℤ → AddSubgroup Rᵐᵒᵖ) (_ : GradedRing A),
      (∃ (m : ℕ) (u v : Fin m → Rᵐᵒᵖ),
        (∀ i, u i ∈ A 1) ∧ (∀ i, v i ∈ A (-1)) ∧ ∑ i, u i * v i = 1) ∧
      (∃ (m : ℕ) (w z : Fin m → Rᵐᵒᵖ),
        (∀ i, w i ∈ A (-1)) ∧ (∀ i, z i ∈ A 1) ∧ ∑ i, w i * z i = 1) ∧
      leftGlobalDim (A 0) < ⊤) →
    ∀ J : Ideal Rᵐᵒᵖ, projDim Rᵐᵒᵖ (of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) < ⊤

/-- Central faithfully flat base change descent: if `Rᵐᵒᵖ` admits a proper faithfully flat
commutative algebra `C'` over `Subring.center Rᵐᵒᵖ` whose scalar extension
`C' ⊗[Subring.center Rᵐᵒᵖ] Rᵐᵒᵖ` has finite left global dimension, then every cyclic right
`R`-module has finite projective dimension. -/
def H2 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ],
    (∃ (C' : Type) (_ : CommRing C') (_ : Algebra (Subring.center Rᵐᵒᵖ) C')
        (_ : Module.FaithfullyFlat (Subring.center Rᵐᵒᵖ) C'),
      ¬ Surjective (algebraMap (Subring.center Rᵐᵒᵖ) C') ∧
      leftGlobalDim (C' ⊗[Subring.center Rᵐᵒᵖ] Rᵐᵒᵖ) < ⊤) →
    ∀ J : Ideal Rᵐᵒᵖ, projDim Rᵐᵒᵖ (of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) < ⊤

/-- Central local-to-global principle at maximal ideals of the center: if `Subring.center Rᵐᵒᵖ`
has at least two distinct maximal ideals and all central localizations
`Localization.AtPrime 𝔪 ⊗[Subring.center Rᵐᵒᵖ] Rᵐᵒᵖ` have left global dimension bounded by a
uniform `d : ℕ`, then every cyclic right `R`-module has finite projective dimension. -/
def H3 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ],
    (∃ d : ℕ,
      (∃ 𝔪₁ 𝔪₂ : Ideal (Subring.center Rᵐᵒᵖ),
        𝔪₁.IsMaximal ∧ 𝔪₂.IsMaximal ∧ 𝔪₁ ≠ 𝔪₂) ∧
      ∀ (𝔪 : Ideal (Subring.center Rᵐᵒᵖ)) [𝔪.IsMaximal],
        leftGlobalDim (Localization.AtPrime 𝔪 ⊗[Subring.center Rᵐᵒᵖ] Rᵐᵒᵖ) ≤ (d : ℕ∞)) →
    ∀ J : Ideal Rᵐᵒᵖ, projDim Rᵐᵒᵖ (of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) < ⊤

/-- Further sharpened open core: non-semilocal, non-left-FBN, Krull-dimension-greater-than-1,
non-`ℕ`-graded left and right Noetherian rings outside the strongly `ℤ`-graded, central faithfully
flat base change, and central local-to-global families. -/
def H4 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ), 1 ≤ n →
  let T := Rᵐᵒᵖ
  let gld := @leftGlobalDim
  ¬ IsSemisimpleRing (R ⧸ jacobson R) →
  ¬ (∀ (P : Ideal R) [P.IsTwoSided], P ≠ ⊤ → (∀ a b, (∀ x, a * x * b ∈ P) → a ∈ P ∨ b ∈ P) →
    ∀ E : Ideal (R ⧸ P), (∀ L, L ≠ ⊥ → E ⊓ L ≠ ⊥) → ∃ (Q : Ideal (R ⧸ P)) (_ : Q.IsTwoSided), Q ≠ ⊥ ∧ Q ≤ E) →
  ¬ HasKrullDevLe 1 (univ : Set (Ideal R)) →
  ¬ (∃ (A : ℕ → AddSubgroup R) (_ : GradedRing A), IsSemisimpleRing (A 0 ⧸ jacobson (A 0))) →
  ¬ (∃ (A : ℤ → AddSubgroup T) (_ : GradedRing A),
    (∃ (m : ℕ) (u v : Fin m → T), (∀ i, u i ∈ A 1) ∧ (∀ i, v i ∈ A (-1)) ∧ ∑ i, u i * v i = 1) ∧
    (∃ (m : ℕ) (w z : Fin m → T), (∀ i, w i ∈ A (-1)) ∧ (∀ i, z i ∈ A 1) ∧ ∑ i, w i * z i = 1) ∧
    gld (A 0) < ⊤) →
  ¬ (∃ (C' : Type) (_ : CommRing C') (_ : Algebra (Subring.center T) C')
      (_ : Module.FaithfullyFlat (Subring.center T) C'),
    ¬ Surjective (algebraMap (Subring.center T) C') ∧ gld (C' ⊗[Subring.center T] T) < ⊤) →
  ¬ (∃ d : ℕ, (∃ 𝔪₁ 𝔪₂ : Ideal (Subring.center T), 𝔪₁.IsMaximal ∧ 𝔪₂.IsMaximal ∧ 𝔪₁ ≠ 𝔪₂) ∧
    ∀ (𝔪 : Ideal (Subring.center T)) [𝔪.IsMaximal],
      gld (Localization.AtPrime 𝔪 ⊗[Subring.center T] T) ≤ (d : ℕ∞)) →
  (∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S], projDim R (of R S) ≤ (n : ℕ∞)) →
  ∀ J : Ideal T, projDim T (of T (T ⧸ J)) < ⊤

theorem main :
    H1 → H2 → H3 → H4 →
      OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 R _ _ _ n hn
  dsimp only
  intro hsemi hfbn hkrull hgr _ _ _ _ _ _ hsimp
  by_cases hzgr :
      ∃ (A : ℤ → AddSubgroup Rᵐᵒᵖ) (_ : GradedRing A),
        (∃ (m : ℕ) (u v : Fin m → Rᵐᵒᵖ),
          (∀ i, u i ∈ A 1) ∧ (∀ i, v i ∈ A (-1)) ∧ ∑ i, u i * v i = 1) ∧
        (∃ (m : ℕ) (w z : Fin m → Rᵐᵒᵖ),
          (∀ i, w i ∈ A (-1)) ∧ (∀ i, z i ∈ A 1) ∧ ∑ i, w i * z i = 1) ∧
        leftGlobalDim (A 0) < ⊤
  · exact h1 R hzgr
  · by_cases hff :
        ∃ (C' : Type) (_ : CommRing C') (_ : Algebra (Subring.center Rᵐᵒᵖ) C')
            (_ : Module.FaithfullyFlat (Subring.center Rᵐᵒᵖ) C'),
          ¬ Surjective (algebraMap (Subring.center Rᵐᵒᵖ) C') ∧
          leftGlobalDim (C' ⊗[Subring.center Rᵐᵒᵖ] Rᵐᵒᵖ) < ⊤
    · exact h2 R hff
    · by_cases hloc :
          ∃ d : ℕ,
            (∃ 𝔪₁ 𝔪₂ : Ideal (Subring.center Rᵐᵒᵖ),
              𝔪₁.IsMaximal ∧ 𝔪₂.IsMaximal ∧ 𝔪₁ ≠ 𝔪₂) ∧
            ∀ (𝔪 : Ideal (Subring.center Rᵐᵒᵖ)) [𝔪.IsMaximal],
              leftGlobalDim (Localization.AtPrime 𝔪 ⊗[Subring.center Rᵐᵒᵖ] Rᵐᵒᵖ) ≤ (d : ℕ∞)
      · exact h3 R hloc
      · exact h4 R n hn hsemi hfbn hkrull hgr hzgr hff hloc hsimp

end OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1
