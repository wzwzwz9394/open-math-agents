import OMAReductions.R_mo_504306_R2_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Polynomial NumberField
open scoped BigOperators Polynomial NumberField

namespace OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1

-- Apply Theorems.vojta_truncated in lsernau/abc-lean to the projective line
-- with 49 finite marks and epsilon 1. This is the setup of Pasten, equation (8).
-- Multiplying by the field degree gives 46 times the log Mahler measure on
-- the left. The radical ideals count the primes in the truncated term.
-- The field discriminant divides the polynomial discriminant, of degree at
-- most four in the nonleading coefficients. Compare Mahler measure with
-- coefficient height and absorb the finite exceptional set into the constant.
def H1 : Prop :=
  ∀ z : Fin 49 → ℤ, Function.Injective z →
    ∃ C : ℕ, ∀ f : ℤ[X], f.Monic → Irreducible (f.map (Int.castRingHom ℚ)) →
      f.natDegree ≤ 3 → (∀ i, f.eval (z i) ≠ 0) →
      ∃ (K : Type) (_ : Field K) (_ : NumberField K) (θ : 𝓞 K),
        aeval θ f = 0 ∧ minpoly ℚ (θ : K) = f.map (Int.castRingHom ℚ) ∧
        Module.finrank ℚ K = f.natDegree ∧
        (max 1 (max (f.coeff 2).natAbs (max (f.coeff 1).natAbs (f.coeff 0).natAbs))) ^ 37 ≤
          C * ∏ i, Ideal.absNorm (Ideal.span {θ - (z i : 𝓞 K)}).radical

-- The quotient by p and the shifted root is the cokernel of multiplication
-- by the shifted root on the ring of integers modulo p.
def H2 : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (f : ℤ[X]) (θ : 𝓞 K),
    f.Monic → minpoly ℚ (θ : K) = f.map (Int.castRingHom ℚ) →
    Module.finrank ℚ K = f.natDegree →
    ∀ (p : ℕ) [Fact p.Prime] (x : ℤ),
      Ideal.absNorm (Ideal.span {(p : 𝓞 K), θ - (x : 𝓞 K)}) ≤
        p ^ ((f.map (Int.castRingHom (ZMod p))).roots).count (x : ZMod p)

def H3 : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (f : ℤ[X]) (θ : 𝓞 K),
    aeval θ f = 0 →
    ∀ x : ℤ, f.eval x ≠ 0 →
      Ideal.absNorm (Ideal.span {θ - (x : 𝓞 K)}).radical ≤
        ∏ p ∈ (f.eval x).natAbs.primeFactors,
          Ideal.absNorm (Ideal.span {(p : 𝓞 K), θ - (x : 𝓞 K)})

def H4 : Prop := by
  classical
  exact ∀ z : Fin 49 → ℤ, Function.Injective z →
    ∃ B : ℕ, ∀ f : ℤ[X], f.natDegree ≤ 3 →
      let weight (p : ℕ) (x : ℤ) :=
        p ^ (if hp : p.Prime then
          letI : Fact p.Prime := ⟨hp⟩
          ((f.map (Int.castRingHom (ZMod p))).roots).count (x : ZMod p)
        else 0)
      (∏ i, ∏ p ∈ (f.eval (z i)).natAbs.primeFactors, weight p (z i)) ≤
        B * ∏ i, ∏ p ∈ (f.eval (z i)).natAbs.primeFactors,
          if Function.Injective (fun j => (z j : ZMod p)) then weight p (z i) else 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  intro lower localBound normBound collisionBound z hz
  obtain ⟨C, hC⟩ := lower z hz
  obtain ⟨B, hB⟩ := collisionBound z hz
  refine ⟨C * B, ?_⟩
  intro f hf hirr hdeg heval
  let weight (p : ℕ) (x : ℤ) :=
    p ^ (if hp : p.Prime then
      letI : Fact p.Prime := ⟨hp⟩
      ((f.map (Int.castRingHom (ZMod p))).roots).count (x : ZMod p)
    else 0)
  let whole := ∏ i, ∏ p ∈ (f.eval (z i)).natAbs.primeFactors, weight p (z i)
  let kept := ∏ i, ∏ p ∈ (f.eval (z i)).natAbs.primeFactors,
    if Function.Injective (fun j => (z j : ZMod p)) then weight p (z i) else 1
  change _ ≤ C * B * kept
  obtain ⟨K, hfield, hnumber, θ, hroot, hmin, hdim, hheight⟩ := hC f hf hirr hdeg heval
  have hfull :
      (∏ i, Ideal.absNorm (Ideal.span {θ - (z i : 𝓞 K)}).radical) ≤ whole := by
    unfold whole
    apply Finset.prod_le_prod'
    intro i _
    refine (normBound f θ hroot (z i) (heval i)).trans ?_
    apply Finset.prod_le_prod'
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    letI : Fact p.Prime := ⟨hprime⟩
    simpa only [weight, dif_pos hprime] using localBound f θ hf hmin hdim p (z i)
  have hcompare : whole ≤ B * kept := hB f hdeg
  exact (hheight.trans (Nat.mul_le_mul_left C (hfull.trans hcompare))).trans_eq
    (Nat.mul_assoc C B kept).symm

end OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1
