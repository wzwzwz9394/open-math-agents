import OMAReductions.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Polynomial NumberField
open scoped BigOperators Polynomial NumberField

namespace OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Algebraic part: a monic integer polynomial that is irreducible over the
-- rationals has an integral root that generates a number field of the same degree.
-- The quotient of the rational polynomial ring by the polynomial gives it.
def H1 : Prop :=
  ∀ f : ℤ[X], f.Monic → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (θ : 𝓞 K),
      aeval θ f = 0 ∧ minpoly ℚ (θ : K) = f.map (Int.castRingHom ℚ) ∧
      Module.finrank ℚ K = f.natDegree

-- Core arithmetic part: the truncated height inequality for every integral
-- generator of degree at most three, in any number field that contains it.
-- This is the bounded-degree truncated Vojta inequality on the projective line
-- with 49 marks, as in Pasten, equation (8).
def H2 : Prop :=
  ∀ z : Fin 49 → ℤ, Function.Injective z →
    ∃ C : ℕ, ∀ (K : Type) [Field K] [NumberField K] (θ : 𝓞 K) (f : ℤ[X]),
      f.Monic → minpoly ℚ (θ : K) = f.map (Int.castRingHom ℚ) →
      f.natDegree ≤ 3 → (∀ i, f.eval (z i) ≠ 0) →
      (max 1 (max (f.coeff 2).natAbs (max (f.coeff 1).natAbs (f.coeff 0).natAbs))) ^ 37 ≤
        C * ∏ i, Ideal.absNorm (Ideal.span {θ - (z i : 𝓞 K)}).radical

theorem main : H1 → H2 → OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro hroot hcore z hz
  obtain ⟨C, hC⟩ := hcore z hz
  refine ⟨C, fun f hf hirr hdeg heval => ?_⟩
  obtain ⟨K, hK, hN, θ, hθ, hmin, hdim⟩ := hroot f hf hirr
  exact ⟨K, hK, hN, θ, hθ, hmin, hdim, @hC K hK hN θ f hf hmin hdeg heval⟩

end OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
