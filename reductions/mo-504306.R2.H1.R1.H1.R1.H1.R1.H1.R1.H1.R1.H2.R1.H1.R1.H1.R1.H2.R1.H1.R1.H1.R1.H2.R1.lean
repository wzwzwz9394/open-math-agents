import OMAReductions.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Polynomial UniqueFactorizationMonoid

/-! Split the extremal Mason-Stothers degree bound into a Gauss descent to the
rationals, the field statement itself, and a comparison of the two radicals.

Over a field of characteristic zero the count is exact: if every prime factor
of the derivative of f already divides f * (f - C e), then the derivative is a
unit times the product of the prime factors of f * (f - C e), each with its
multiplicity lowered by one, so the radical has degree
2 * n - (n - 1) = n + 1.

Over the integers the prime factors of the derivative also include constant
primes, and the radical of an integer polynomial can only lose degree when the
polynomial is mapped to the rationals, so the integral bound follows. -/

namespace OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Gauss descent of the cleanliness condition.
-- A prime of the rational polynomial ring has a primitive integral associate,
-- which stays prime over the integers and divides the integral derivative.
def H1 : Prop :=
  ∀ (F : ℤ[X]) (d : ℤ), d ≠ 0 → F.natDegree ≠ 0 →
    (∀ w : ℤ[X], Prime w → w ∣ derivative F → w ∣ F * (F - Polynomial.C d)) →
    ∀ v : ℚ[X], Prime v → v ∣ derivative (F.map (Int.castRingHom ℚ)) →
      v ∣ (F.map (Int.castRingHom ℚ)) *
        ((F.map (Int.castRingHom ℚ)) - Polynomial.C ((d : ℚ)))

-- The extremal Mason-Stothers count over a field of characteristic zero.
def H2 : Prop :=
  ∀ (f : ℚ[X]) (e : ℚ), e ≠ 0 → f.natDegree ≠ 0 →
    (∀ v : ℚ[X], Prime v → v ∣ derivative f → v ∣ f * (f - Polynomial.C e)) →
    (radical (f * (f - Polynomial.C e))).natDegree ≤ f.natDegree + 1

-- The integral radical cannot have larger degree than the rational radical.
-- Distinct nonconstant prime factors over the integers stay nonassociate
-- irreducibles over the rationals.
def H3 : Prop :=
  ∀ A : ℤ[X], A ≠ 0 →
    (radical A).natDegree ≤ (radical (A.map (Int.castRingHom ℚ))).natDegree

theorem main : H1 → H2 → H3 →
    OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 F d hd hdeg hclean
  have hinj : Function.Injective (Int.castRingHom ℚ) := fun a b h => by simpa using h
  have hF : F ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hdeg; exact hdeg rfl
  have hFd : F - Polynomial.C d ≠ 0 := by
    intro h
    have hFC : F = Polynomial.C d := sub_eq_zero.mp h
    rw [hFC, natDegree_C] at hdeg
    exact hdeg rfl
  have hA : F * (F - Polynomial.C d) ≠ 0 := mul_ne_zero hF hFd
  have hdm : (F.map (Int.castRingHom ℚ)).natDegree = F.natDegree :=
    natDegree_map_eq_of_injective hinj F
  have he : ((d : ℚ)) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hfdeg : (F.map (Int.castRingHom ℚ)).natDegree ≠ 0 := by rw [hdm]; exact hdeg
  have hmap : (F * (F - Polynomial.C d)).map (Int.castRingHom ℚ) =
      (F.map (Int.castRingHom ℚ)) * ((F.map (Int.castRingHom ℚ)) - Polynomial.C ((d : ℚ))) := by
    simp [Polynomial.map_mul, Polynomial.map_sub]
  calc (radical (F * (F - Polynomial.C d))).natDegree
      ≤ (radical ((F * (F - Polynomial.C d)).map (Int.castRingHom ℚ))).natDegree := h3 _ hA
    _ = (radical ((F.map (Int.castRingHom ℚ)) *
          ((F.map (Int.castRingHom ℚ)) - Polynomial.C ((d : ℚ))))).natDegree := by rw [hmap]
    _ ≤ (F.map (Int.castRingHom ℚ)).natDegree + 1 :=
        h2 _ _ he hfdeg (h1 F d hd hdeg hclean)
    _ = F.natDegree + 1 := by rw [hdm]

end OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
