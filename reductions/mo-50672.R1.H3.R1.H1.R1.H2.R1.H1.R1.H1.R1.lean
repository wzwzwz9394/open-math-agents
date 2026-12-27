import OMAReductions.R_mo_50672_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_50672_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1

-- Curve case: the base domain `A` has Krull dimension at most one
-- (with `A` infinite, exactly one). Integral affine curve correspondences
-- with two dominant projections, the second one quasi-finite.
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B : Type) [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra (ZMod p) A] [Algebra (ZMod p) B]
    [Algebra.FiniteType (ZMod p) A] [Algebra.FiniteType (ZMod p) B]
    (left right : A →ₐ[ZMod p] B), Function.Injective left → Function.Injective right →
    right.toRingHom.QuasiFinite → Infinite A → ringKrullDim A ≤ 1 →
    ∃ start : ℕ,
      (∀ n ≥ start, {u : B →+* AlgebraicClosure (ZMod p) |
        ∀ a, u (right a) = (u (left a)) ^ (p ^ n)}.Finite) ∧
      ∃ num den : Polynomial ℚ, den.coeff 0 ≠ 0 ∧
        den.toPowerSeries * PowerSeries.mk (fun n =>
          (({u : B →+* AlgebraicClosure (ZMod p) |
            ∀ a, u (right a) = (u (left a)) ^ (p ^ (start + n))}).ncard : ℚ)) =
          num.toPowerSeries

-- Higher-dimensional case: the base domain `A` has Krull dimension at least two.
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B : Type) [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra (ZMod p) A] [Algebra (ZMod p) B]
    [Algebra.FiniteType (ZMod p) A] [Algebra.FiniteType (ZMod p) B]
    (left right : A →ₐ[ZMod p] B), Function.Injective left → Function.Injective right →
    right.toRingHom.QuasiFinite → Infinite A → 1 < ringKrullDim A →
    ∃ start : ℕ,
      (∀ n ≥ start, {u : B →+* AlgebraicClosure (ZMod p) |
        ∀ a, u (right a) = (u (left a)) ^ (p ^ n)}.Finite) ∧
      ∃ num den : Polynomial ℚ, den.coeff 0 ≠ 0 ∧
        den.toPowerSeries * PowerSeries.mk (fun n =>
          (({u : B →+* AlgebraicClosure (ZMod p) |
            ∀ a, u (right a) = (u (left a)) ^ (p ^ (start + n))}).ncard : ℚ)) =
          num.toPowerSeries

theorem main : H1 → H2 → OMA.R_mo_50672_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro curve higher p hp A B hA hB hdA hdB algA algB ftA ftB left right hl hr hq hinf
  have key : ∃ start : ℕ,
      (∀ n ≥ start, {u : B →+* AlgebraicClosure (ZMod p) |
        ∀ a, u (right a) = (u (left a)) ^ (p ^ n)}.Finite) ∧
      ∃ num den : Polynomial ℚ, den.coeff 0 ≠ 0 ∧
        den.toPowerSeries * PowerSeries.mk (fun n =>
          (({u : B →+* AlgebraicClosure (ZMod p) |
            ∀ a, u (right a) = (u (left a)) ^ (p ^ (start + n))}).ncard : ℚ)) =
          num.toPowerSeries := by
    by_cases hd : ringKrullDim A ≤ 1
    · exact curve p A B left right hl hr hq hinf hd
    · exact higher p A B left right hl hr hq hinf (lt_of_not_ge hd)
  obtain ⟨start, hf, num, den, hd, he⟩ := key
  have hP (n : ℕ) : {u : B →+* AlgebraicClosure (ZMod p) |
        ∀ a, u (right a) = (u (left a)) ^ (p ^ n)} =
      {u : B →+* AlgebraicClosure (ZMod p) | ⊥ ≤ RingHom.ker u ∧
        ∀ a, u (right.toRingHom a) = (u (left.toRingHom a)) ^ (p ^ n)} := by
    ext u
    exact ⟨fun h => ⟨bot_le, h⟩, fun h => h.2⟩
  show ∃ start : ℕ,
    (∀ n ≥ start, ({u : B →+* AlgebraicClosure (ZMod p) | ⊥ ≤ RingHom.ker u ∧
        ∀ a, u (right.toRingHom a) = (u (left.toRingHom a)) ^ (p ^ n)}).Finite) ∧
    ∃ num den : Polynomial ℚ, den.coeff 0 ≠ 0 ∧
      den.toPowerSeries * PowerSeries.mk (fun n =>
        (({u : B →+* AlgebraicClosure (ZMod p) | ⊥ ≤ RingHom.ker u ∧
          ∀ a, u (right.toRingHom a) = (u (left.toRingHom a)) ^ (p ^ (start + n))}).ncard : ℚ)) =
        num.toPowerSeries
  refine ⟨start, fun n hn => ?_, num, den, hd, ?_⟩
  · rw [← hP]
    exact hf n hn
  · simpa only [← hP] using he

end OMA.R_mo_50672_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
