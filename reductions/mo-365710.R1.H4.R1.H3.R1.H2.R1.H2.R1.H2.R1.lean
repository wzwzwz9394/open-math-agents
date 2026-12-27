import OMAReductions.R_mo_365710_R1_H4_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Matrix OMA.S_mo_365710 OMA.R_mo_365710_R1_H4_R1_H3_R1
open OMA.R_mo_365710_R1_H4_R1_H3_R1_H2_R1_H2_R1
open private U Sp image posCoordinate diffCoordinate contactPosition contactDerivative
  WeylSystem PairCentralizer SystemCentralizer from OMAReductions.R_mo_365710_R1_H4_R1_H3_R1

namespace OMA.R_mo_365710_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1

private abbrev pivot (m : ℕ) : Fin (m + 1 + 1) := (0 : Fin (m + 1)).succ

private def position {K D : Type} [Field K] [DivisionRing D] [Algebra K D] {m : ℕ}
    (f : U K (m + 1 + 1) →ₐ[K] D) (i : Fin m) : D :=
  let z : Sp K (m + 1 + 1) := ⟨_, scaledRootMem i⟩
  (posCoordinate f 0)⁻¹ * image f z - contactPosition f i.succ * contactPosition f 0

private def derivative {K D : Type} [Field K] [DivisionRing D] [Algebra K D] {m : ℕ}
    (f : U K (m + 1 + 1) →ₐ[K] D) (i : Fin m) : D :=
  let k : Sp K (m + 1 + 1) := ⟨_, diagonalMem i⟩
  (position f i)⁻¹ * (image f k - contactPosition f i.succ * contactDerivative f i.succ)

private def complement {K D : Type} [Field K] [DivisionRing D] [Algebra K D] {m : ℕ}
    (f : U K (m + 1 + 1) →ₐ[K] D) : Subring D :=
  PairCentralizer (posCoordinate f 0) (diffCoordinate f 0) ⊓
    SystemCentralizer (contactPosition f) (contactDerivative f)

private def residual {K D : Type} [Field K] [DivisionRing D] [Algebra K D] {m : ℕ}
    (f : U K (m + 1 + 1) →ₐ[K] D) : Subring D :=
  complement f ⊓ SystemCentralizer (position f) (derivative f)

private def weight {K : Type} [Ring K] {m : ℕ} (i : Fin (m + 1)) : K :=
  if i = 0 then 1 else -1

private def diagonalWeight {K : Type} [Ring K] {m : ℕ} (i : Fin (m + 1 + 1)) : K :=
  Fin.cases 0 weight i

private def diagonalElement (K : Type) [Field K] (m : ℕ) : Sp K (m + 1 + 1) :=
  let M := Matrix.diagonal (diagonalWeight (K := K) (m := m))
  ⟨fromBlocks M 0 0 (-M), by rw [blockMem]; simp [M]⟩

private def extraPosition {K D : Type} [Field K] [DivisionRing D] [Algebra K D] {m : ℕ}
    (f : U K (m + 1 + 1) →ₐ[K] D) : D :=
  (posCoordinate f 0)⁻¹ * posCoordinate f (pivot m) -
    algebraMap K D ((4 : K)⁻¹) * (contactPosition f 0 * contactPosition f 0)

private def extraEuler {K D : Type} [Field K] [DivisionRing D] [Algebra K D] {m : ℕ}
    (f : U K (m + 1 + 1) →ₐ[K] D) : D :=
  image f (diagonalElement K m) -
    ∑ i : Fin (m + 1), algebraMap K D (weight i) *
      (contactPosition f i * contactDerivative f i)

private def extraDerivative {K D : Type} [Field K] [DivisionRing D] [Algebra K D] {m : ℕ}
    (f : U K (m + 1 + 1) →ₐ[K] D) : D :=
  (extraPosition f)⁻¹ * (algebraMap K D ((2 : K)⁻¹) * extraEuler f)

/-- The next diagonal Schur entry gives one more Weyl pair. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m : ℕ)
    (D : Type) [DivisionRing D] [Algebra K D]
    (f : U K (m + 1 + 1) →ₐ[K] D), Function.Injective f →
    extraPosition f ∈ residual f ∧ extraDerivative f ∈ residual f ∧
      extraDerivative f * extraPosition f = extraPosition f * extraDerivative f + 1

/-- The joint centralizer of the extracted pairs supplies the remaining system. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (m : ℕ), 3 ≤ m + 1 + 1 →
    ∀ (D : Type) [DivisionRing D] [Algebra K D]
      (f : U K (m + 1 + 1) →ₐ[K] D), IsFractionEmbedding f.toRingHom →
      let a := extraPosition f
      let b := extraDerivative f
      let C := residual f ⊓ PairCentralizer a b
      ∃ p q : Fin ((m + 1) * (m + 1)) → D, WeylSystem p q ∧
        (∀ i, p i ∈ C) ∧ (∀ i, q i ∈ C) ∧
        ∀ S : Subring D, Subring.center D ≤ S →
          (∀ i, position f i ∈ S) → (∀ i, derivative f i ∈ S) →
          a ∈ S → b ∈ S → (∀ i, p i ∈ S) → (∀ i, q i ∈ S) →
          (∀ x ∈ S, x⁻¹ ∈ S) → complement f ≤ S

theorem main : H1 → H2 → OMA.R_mo_365710_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ K _ _ _ m hm D _ _ f hf
  obtain ⟨ha, hb, hab⟩ := h₁ K m D f hf.1
  obtain ⟨p, q, hpq, hp, hq, hgen⟩ := h₂ K m hm D f hf
  let u : Fin ((m + 1) * (m + 1) + 1) → D := Fin.cases (extraPosition f) p
  let v : Fin ((m + 1) * (m + 1) + 1) → D := Fin.cases (extraDerivative f) q
  refine ⟨u, v, prependWeylRelations hab hpq (fun i => (hp i).2) (fun i => (hq i).2),
    ?_, ?_, ?_⟩
  · intro i
    exact Fin.cases ha (fun j => (hp j).1) i
  · intro i
    exact Fin.cases hb (fun j => (hq j).1) i
  · intro S hZ hpos hder hu hv hi
    exact hgen S hZ hpos hder (hu 0) (hv 0) (fun i => hu i.succ) (fun i => hv i.succ) hi

end OMA.R_mo_365710_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
