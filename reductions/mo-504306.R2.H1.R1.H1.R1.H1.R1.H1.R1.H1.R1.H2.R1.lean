import OMAReductions.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Polynomial NumberField
open scoped BigOperators Polynomial NumberField

namespace OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

-- Split the truncated height inequality by the degree of the generator.
-- Degree at most one: the generator is a rational integer a, and the
-- inequality is a radical lower bound for the 49 shifts a - z i (abc strength).
def H1 : Prop :=
  ∀ z : Fin 49 → ℤ, Function.Injective z →
    ∃ C : ℕ, ∀ (K : Type) [Field K] [NumberField K] (θ : 𝓞 K) (f : ℤ[X]),
      f.Monic → minpoly ℚ (θ : K) = f.map (Int.castRingHom ℚ) →
      f.natDegree ≤ 1 → (∀ i, f.eval (z i) ≠ 0) →
      (max 1 (max (f.coeff 2).natAbs (max (f.coeff 1).natAbs (f.coeff 0).natAbs))) ^ 37 ≤
        C * ∏ i, Ideal.absNorm (Ideal.span {θ - (z i : 𝓞 K)}).radical

-- Quadratic generators: truncated Vojta inequality for quadratic points.
def H2 : Prop :=
  ∀ z : Fin 49 → ℤ, Function.Injective z →
    ∃ C : ℕ, ∀ (K : Type) [Field K] [NumberField K] (θ : 𝓞 K) (f : ℤ[X]),
      f.Monic → minpoly ℚ (θ : K) = f.map (Int.castRingHom ℚ) →
      f.natDegree = 2 → (∀ i, f.eval (z i) ≠ 0) →
      (max 1 (max (f.coeff 2).natAbs (max (f.coeff 1).natAbs (f.coeff 0).natAbs))) ^ 37 ≤
        C * ∏ i, Ideal.absNorm (Ideal.span {θ - (z i : 𝓞 K)}).radical

-- Cubic generators: truncated Vojta inequality for cubic points.
def H3 : Prop :=
  ∀ z : Fin 49 → ℤ, Function.Injective z →
    ∃ C : ℕ, ∀ (K : Type) [Field K] [NumberField K] (θ : 𝓞 K) (f : ℤ[X]),
      f.Monic → minpoly ℚ (θ : K) = f.map (Int.castRingHom ℚ) →
      f.natDegree = 3 → (∀ i, f.eval (z i) ≠ 0) →
      (max 1 (max (f.coeff 2).natAbs (max (f.coeff 1).natAbs (f.coeff 0).natAbs))) ^ 37 ≤
        C * ∏ i, Ideal.absNorm (Ideal.span {θ - (z i : 𝓞 K)}).radical

private theorem widen {x y C C' : ℕ} (h : x ≤ C * y) (hC : C ≤ C') : x ≤ C' * y :=
  h.trans (Nat.mul_le_mul_right y hC)

theorem main : H1 → H2 → H3 → OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 z hz
  obtain ⟨C1, hC1⟩ := h1 z hz
  obtain ⟨C2, hC2⟩ := h2 z hz
  obtain ⟨C3, hC3⟩ := h3 z hz
  refine ⟨C1 + C2 + C3, ?_⟩
  intro K _ _ θ f hf hmin hdeg hev
  rcases (show f.natDegree ≤ 1 ∨ f.natDegree = 2 ∨ f.natDegree = 3 by omega) with hd | hd | hd
  · exact widen (hC1 K θ f hf hmin hd hev) (by omega)
  · exact widen (hC2 K θ f hf hmin hd hev) (by omega)
  · exact widen (hC3 K θ f hf hmin hd hev) (by omega)

end OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
