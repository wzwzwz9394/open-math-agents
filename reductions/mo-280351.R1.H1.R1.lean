import OMAReductions.R_mo_280351_R1

open CategoryTheory CategoryTheory.Limits

namespace OMA.R_mo_280351_R1_H1_R1

/-
The four steps. `H2`, `H3` and `H4` are proved. `H1` asks for one example: complexes `T`, `Y` over a
small additive `𝔽₂`-linear category such that `Y` represents the dual of `Hom(-, T)` on `thick T`,
`T` has no positive self-extensions, and `thick Y` is strictly smaller than `thick T`.

CAUTION: on paper `H1` follows from Proposition 2.6 (with Theorem 3.3 and Sections 4-7) of
H. Enomoto, "A counterexample to the Gorenstein symmetry conjecture", preprint, 12 December 2026,
https://hexagonmath.org/pdf/2612.01488v1. Take `T = u₀` and `Y = Λ(u₀)`. This is a recent preprint
that we have not verified independently, and nothing of it is formalized here.
-/

def H1 : Prop :=
  let P := fun n : ℕ ↦
    ∃ (C : Type) (_ : SmallCategory C) (_ : Preadditive C) (_ : Linear (ZMod 2) C)
      (_ : HasZeroObject C) (_ : HasBinaryBiproducts C)
      (T Y : HomotopyCategory C (ComplexShape.up ℤ)),
    Finite (End T) ∧ (∀ i : ℤ, Finite (T ⟶ T⟦i⟧)) ∧
     (ObjectProperty.singleton T).triangEnvelope Y ∧
    ¬ (ObjectProperty.singleton Y).triangEnvelope T ∧
    (∀ i : ℤ, (0 < i ∨ i < -(n : ℤ)) → Subsingleton (T ⟶ T⟦i⟧)) ∧
    ∃ t : (Y ⟶ T) →ₗ[ZMod 2] ZMod 2, ∀ i : ℤ,
      (∀ f : Y ⟶ T⟦i⟧, f ≠ 0 → ∃ g : T⟦i⟧ ⟶ T, t (f ≫ g) ≠ 0) ∧
      (∀ g : T⟦i⟧ ⟶ T, g ≠ 0 → ∃ f : Y ⟶ T⟦i⟧, t (f ≫ g) ≠ 0)
  ∃ n, P n

def H2 : Prop :=
  let P := fun n : ℕ ↦
    ∃ (C : Type) (_ : SmallCategory C) (_ : Preadditive C) (_ : Linear (ZMod 2) C)
      (_ : HasZeroObject C) (_ : HasBinaryBiproducts C)
      (T Y : HomotopyCategory C (ComplexShape.up ℤ)),
    Finite (End T) ∧ (∀ i : ℤ, Finite (T ⟶ T⟦i⟧)) ∧
     (ObjectProperty.singleton T).triangEnvelope Y ∧
    ¬ (ObjectProperty.singleton Y).triangEnvelope T ∧
    (∀ i : ℤ, (0 < i ∨ i < -(n : ℤ)) → Subsingleton (T ⟶ T⟦i⟧)) ∧
    ∃ t : (Y ⟶ T) →ₗ[ZMod 2] ZMod 2, ∀ i : ℤ,
      (∀ f : Y ⟶ T⟦i⟧, f ≠ 0 → ∃ g : T⟦i⟧ ⟶ T, t (f ≫ g) ≠ 0) ∧
      (∀ g : T⟦i⟧ ⟶ T, g ≠ 0 → ∃ f : Y ⟶ T⟦i⟧, t (f ≫ g) ≠ 0)
  ∀ n, P (n+1) → P n

def H3 : Prop :=
  let P := fun n : ℕ ↦
    ∃ (C : Type) (_ : SmallCategory C) (_ : Preadditive C) (_ : Linear (ZMod 2) C)
      (_ : HasZeroObject C) (_ : HasBinaryBiproducts C)
      (T Y : HomotopyCategory C (ComplexShape.up ℤ)),
    Finite (End T) ∧ (∀ i : ℤ, Finite (T ⟶ T⟦i⟧)) ∧
     (ObjectProperty.singleton T).triangEnvelope Y ∧
    ¬ (ObjectProperty.singleton Y).triangEnvelope T ∧
    (∀ i : ℤ, (0 < i ∨ i < -(n : ℤ)) → Subsingleton (T ⟶ T⟦i⟧)) ∧
    ∃ t : (Y ⟶ T) →ₗ[ZMod 2] ZMod 2, ∀ i : ℤ,
      (∀ f : Y ⟶ T⟦i⟧, f ≠ 0 → ∃ g : T⟦i⟧ ⟶ T, t (f ≫ g) ≠ 0) ∧
      (∀ g : T⟦i⟧ ⟶ T, g ≠ 0 → ∃ f : Y ⟶ T⟦i⟧, t (f ≫ g) ≠ 0)
  P 0 →
  ∃ (R : Type) (_ : Ring R) (_ : Algebra (ZMod 2) R) (_ : Finite R) (d : ℕ),
    HasProjectiveDimensionLE ((ModuleCat.coextendScalars (algebraMap (ZMod 2) R)).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))) d ∧
    ¬ HasInjectiveDimensionLT (ModuleCat.of R R) (d+1)

def H4 : Prop :=
  (∃ (R : Type) (_ : Ring R) (_ : Algebra (ZMod 2) R) (_ : Finite R) (d : ℕ),
    HasProjectiveDimensionLE ((ModuleCat.coextendScalars (algebraMap (ZMod 2) R)).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))) d ∧
    ¬ HasInjectiveDimensionLT (ModuleCat.of R R) (d+1)) →
  ∃ (R : Type) (_ : Ring R) (_ : Algebra (ZMod 2) R) (_ : Finite R) (d : ℕ)
    (S T : ℕ → ShortComplex (ModuleCat.{0} R)),
    (S 0).X₃ = (ModuleCat.coextendScalars (algebraMap (ZMod 2) R)).obj
      (ModuleCat.of (ZMod 2) (ZMod 2)) ∧
    (∀ j < d, (S j).ShortExact ∧ Projective (S j).X₂ ∧ Finite (S j).X₂ ∧
      (S j).X₁ = (S (j+1)).X₃) ∧
    Projective (S d).X₃ ∧
    (∀ j < d+1, (T j).ShortExact ∧ Projective (T j).X₂ ∧ Finite (T j).X₂ ∧
      (T j).X₁ = (T (j+1)).X₃) ∧
    Projective (T (d+1)).X₃ ∧
    ∀ f : (T d).X₃ ⟶ (T d).X₂, f ≫ (T d).g ≠ 𝟙 _

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_280351_R1.H1 := by
  intro h₁ h₂ h₃ h₄
  apply h₄
  obtain ⟨n, h⟩ := h₁
  apply h₃
  induction n with
  | zero => exact h
  | succ n ih => exact ih (h₂ n h)

end OMA.R_mo_280351_R1_H1_R1
