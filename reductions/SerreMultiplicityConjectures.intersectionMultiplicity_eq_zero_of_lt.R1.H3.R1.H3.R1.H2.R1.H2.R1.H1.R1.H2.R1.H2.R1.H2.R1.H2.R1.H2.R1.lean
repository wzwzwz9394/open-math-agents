import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Ramified Serre vanishing in dimension five, no finite regular cover:
split by finite complete intersection covers of the prime quotients

The step `H2` of
`SerreMultiplicityConjectures.intersectionMultiplicity_eq_zero_of_lt.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1`
has no finite regular cover of `S ⧸ P` or of `S ⧸ Q`. This file splits it by a weaker property.
A finite complete intersection cover of `S ⧸ P` relative to `Q` is:

- a Noetherian local ring `A` that is flat over `S` with a local structure map,
- a list `zs` in the maximal ideal of `A` that is a weakly regular sequence on `A`,
  with `dim (A ⊗ S ⧸ Q) < length zs`,
- the structure of a finite `S ⧸ P`-algebra on `B = A ⧸ (zs)`, compatible with `S`, with an
  injective structure map.

1. `H1`: one of the two quotients has a finite complete intersection cover. There is an
   elementary route. Flat change of rings for Tor (kit lemma `SerreDVR.chi_change`) moves
   `χ (B, S ⧸ Q)` to `A`, where the Koszul complex gives zero (kit lemma `SerreCI.ci_case`).
   Then `B` contains a free `S ⧸ P`-module of rank `r ≥ 1` with a cokernel of dimension at
   most one. The cokernel gives zero by the curve case, so `r χ (S ⧸ P, S ⧸ Q) = 0`. This is
   the same rank argument as the closed regular cover subtree
   `...R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1`, whose leaves `H2`, `H3`, `H4` do not use regularity.
   This case contains every finite regular cover, and also covers that are only complete
   intersections, for example a cone over an elliptic curve of degree six inside the cubic
   cone.
2. `H2`: neither quotient has a finite complete intersection cover. This is the open core of
   the theorem of Roberts and of Gillet and Soule in this dimension.
-/

namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open IsLocalRing Ideal RingTheory.Sequence
open scoped TensorProduct

/-- The case where one of the two prime quotients has a finite complete intersection cover. -/
def H1 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
    (ringChar (ResidueField S) : S) ≠ 0 ∧ (ringChar (ResidueField S) : S) ∈ maximalIdeal S ^ 2 →
    ∀ (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
      IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
      ringKrullDim S = 5 → ringKrullDim (S ⧸ P) = 2 → ringKrullDim (S ⧸ Q) = 2 →
      ((∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (_ : IsNoetherianRing A) (_ : Algebra S A)
            (_ : Module.Flat S A) (_ : IsLocalHom (algebraMap S A)) (zs : List A)
            (_ : Algebra (S ⧸ P) (A ⧸ ofList zs)),
            (∀ z ∈ zs, z ∈ maximalIdeal A) ∧ IsWeaklyRegular A zs ∧
            Module.supportDim A (A ⊗[S] (S ⧸ Q)) < (zs.length : WithBot ℕ∞) ∧
            IsScalarTower S (S ⧸ P) (A ⧸ ofList zs) ∧
            Module.Finite (S ⧸ P) (A ⧸ ofList zs) ∧
            Function.Injective (algebraMap (S ⧸ P) (A ⧸ ofList zs))) ∨
        (∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (_ : IsNoetherianRing A) (_ : Algebra S A)
            (_ : Module.Flat S A) (_ : IsLocalHom (algebraMap S A)) (zs : List A)
            (_ : Algebra (S ⧸ Q) (A ⧸ ofList zs)),
            (∀ z ∈ zs, z ∈ maximalIdeal A) ∧ IsWeaklyRegular A zs ∧
            Module.supportDim A (A ⊗[S] (S ⧸ P)) < (zs.length : WithBot ℕ∞) ∧
            IsScalarTower S (S ⧸ Q) (A ⧸ ofList zs) ∧
            Module.Finite (S ⧸ Q) (A ⧸ ofList zs) ∧
            Function.Injective (algebraMap (S ⧸ Q) (A ⧸ ofList zs)))) →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

/-- The case where neither prime quotient has a finite complete intersection cover. -/
def H2 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
    (ringChar (ResidueField S) : S) ≠ 0 ∧ (ringChar (ResidueField S) : S) ∈ maximalIdeal S ^ 2 →
    ∀ (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
      IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
      ringKrullDim S = 5 → ringKrullDim (S ⧸ P) = 2 → ringKrullDim (S ⧸ Q) = 2 →
      ¬ (P ≤ Q ∨ Q ≤ P) →
      P ≤ maximalIdeal S ^ 2 → Q ≤ maximalIdeal S ^ 2 →
      ¬ (∃ (B : Type) (_ : CommRing B) (_ : IsRegularLocalRing B) (_ : Algebra (S ⧸ P) B),
          Module.Finite (S ⧸ P) B ∧ Function.Injective (algebraMap (S ⧸ P) B)) →
      ¬ (∃ (B : Type) (_ : CommRing B) (_ : IsRegularLocalRing B) (_ : Algebra (S ⧸ Q) B),
          Module.Finite (S ⧸ Q) B ∧ Function.Injective (algebraMap (S ⧸ Q) B)) →
      ¬ (∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (_ : IsNoetherianRing A) (_ : Algebra S A)
            (_ : Module.Flat S A) (_ : IsLocalHom (algebraMap S A)) (zs : List A)
            (_ : Algebra (S ⧸ P) (A ⧸ ofList zs)),
            (∀ z ∈ zs, z ∈ maximalIdeal A) ∧ IsWeaklyRegular A zs ∧
            Module.supportDim A (A ⊗[S] (S ⧸ Q)) < (zs.length : WithBot ℕ∞) ∧
            IsScalarTower S (S ⧸ P) (A ⧸ ofList zs) ∧
            Module.Finite (S ⧸ P) (A ⧸ ofList zs) ∧
            Function.Injective (algebraMap (S ⧸ P) (A ⧸ ofList zs))) →
      ¬ (∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (_ : IsNoetherianRing A) (_ : Algebra S A)
            (_ : Module.Flat S A) (_ : IsLocalHom (algebraMap S A)) (zs : List A)
            (_ : Algebra (S ⧸ Q) (A ⧸ ofList zs)),
            (∀ z ∈ zs, z ∈ maximalIdeal A) ∧ IsWeaklyRegular A zs ∧
            Module.supportDim A (A ⊗[S] (S ⧸ P)) < (zs.length : WithBot ℕ∞) ∧
            IsScalarTower S (S ⧸ Q) (A ⧸ ofList zs) ∧
            Module.Finite (S ⧸ Q) (A ⧸ ofList zs) ∧
            Function.Injective (algebraMap (S ⧸ Q) (A ⧸ ofList zs))) →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

theorem main : H1 → H2 →
    OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 S _ _ _ hchar P Q _ _ hfin hd ha hb hrP hrQ hcP hcQ hc hPm hQm hBP hBQ
  by_cases hCP : (∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (_ : IsNoetherianRing A) (_ : Algebra S A)
          (_ : Module.Flat S A) (_ : IsLocalHom (algebraMap S A)) (zs : List A)
          (_ : Algebra (S ⧸ P) (A ⧸ ofList zs)),
          (∀ z ∈ zs, z ∈ maximalIdeal A) ∧ IsWeaklyRegular A zs ∧
          Module.supportDim A (A ⊗[S] (S ⧸ Q)) < (zs.length : WithBot ℕ∞) ∧
          IsScalarTower S (S ⧸ P) (A ⧸ ofList zs) ∧
          Module.Finite (S ⧸ P) (A ⧸ ofList zs) ∧
          Function.Injective (algebraMap (S ⧸ P) (A ⧸ ofList zs)))
  · exact h1 S hchar P Q hfin hd ha hb (Or.inl hCP)
  · by_cases hCQ : (∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (_ : IsNoetherianRing A) (_ : Algebra S A)
            (_ : Module.Flat S A) (_ : IsLocalHom (algebraMap S A)) (zs : List A)
            (_ : Algebra (S ⧸ Q) (A ⧸ ofList zs)),
            (∀ z ∈ zs, z ∈ maximalIdeal A) ∧ IsWeaklyRegular A zs ∧
            Module.supportDim A (A ⊗[S] (S ⧸ P)) < (zs.length : WithBot ℕ∞) ∧
            IsScalarTower S (S ⧸ Q) (A ⧸ ofList zs) ∧
            Module.Finite (S ⧸ Q) (A ⧸ ofList zs) ∧
            Function.Injective (algebraMap (S ⧸ Q) (A ⧸ ofList zs)))
    · exact h1 S hchar P Q hfin hd ha hb (Or.inr hCQ)
    · exact h2 S hchar P Q hfin hd ha hb hc hPm hQm hBP hBQ hCP hCQ

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
