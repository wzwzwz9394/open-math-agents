import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @drdedge

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ae9eb5cf829464dd101c0f8d718c61ac6f7240da/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2.R1.lean

/-!
# Residual level lowering at five

Detect the non-Eisenstein case away from every finite set of primes.
The arithmetic step produces an integral Fourier expansion at the
lower level with residual Hecke relations. Lifting its character
gives a normalised complex eigenform and a common reduction map.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped Classical ModularForm MatrixGroups

def H1 : Prop :=
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (∃ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x = 0) →
    let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    let a := fun p : ℕ => (p : ℤ)+1-Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point
    (∀ T : ℕ, 0 < T → ∃ q : ℕ, q.Prime ∧ ¬ q ∣ T ∧ ¬ (q : ℤ) ∣ W.Δ ∧
      (Nat.card (W.map (Int.castRingHom (ZMod q))).toAffine.Point : ZMod 5) ≠ 0) →
    ∀ D S : ℕ, 0 < D → 0 < S →
    ∀ g : CuspForm ((Gamma0 D).map (mapGL ℝ)) 2, g ≠ 0 →
    ∀ c : ℕ → ℂ, (∀ q : ℕ, q.Prime → ¬ q ∣ D → ∀ z : ℍ,
      (q : ℂ) * g (ofComplex ((q : ℂ) * (z : ℂ))) +
      (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, g (ofComplex (((z : ℂ) + (j : ℂ)) / (q : ℂ))) =
      c q * g z) →
    (∀ p : ℕ, p.Prime → ¬ p ∣ S → ∃ z : ℤ, c p = (a p : ℂ) + 5*(z : ℂ)) →
    ∃ M : ℕ, 0 < M ∧ M ∣ N ∧ ∃ u : ℕ → ℤ,
      (∃ g : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2,
        ∀ n : ℕ, (qExpansion 1 g).coeff n = (u n : ℂ)) ∧ (u 1 : ZMod 5) ≠ 0 ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ 5*N → ∀ n : ℕ,
        (u (p*n) : ZMod 5) + (if p ∣ n then (p : ZMod 5)*(u (n/p) : ZMod 5) else 0) =
          (a p : ZMod 5)*(u n : ZMod 5)

def H2 : Prop :=
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  ∀ M N : ℕ, 0 < M → M ∣ N → ∀ a u : ℕ → ℤ,
    (∃ g : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2,
        ∀ n : ℕ, (qExpansion 1 g).coeff n = (u n : ℂ)) → (u 1 : ZMod 5) ≠ 0 →
    (∀ p : ℕ, p.Prime → ¬ p ∣ 5*N → ∀ n : ℕ,
        (u (p*n) : ZMod 5) + (if p ∣ n then (p : ZMod 5)*(u (n/p) : ZMod 5) else 0) =
          (a p : ZMod 5)*(u n : ZMod 5)) →
    ∃ f : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2,
          let b := fun n => (qExpansion 1 f).coeff n
          b 1 = 1 ∧ (∀ p n : ℕ, p.Prime → ¬ p ∣ M →
            b (p*n) + (if p ∣ n then (p : ℂ)*b (n/p) else 0) = b p*b n) ∧
          ∃ (R : Subring ℂ) (φ : R →+* AlgebraicClosure (ZMod 5)),
            ∀ p : ℕ, p.Prime → ¬ p ∣ 5*N →
              ∃ h : b p ∈ R, φ ⟨b p,h⟩ = (a p : AlgebraicClosure (ZMod 5))

def H3 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (∃ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x = 0) →
    ∀ T : ℕ, 0 < T → ∃ q : ℕ, q.Prime ∧ ¬ q ∣ T ∧ ¬ (q : ℤ) ∣ W.Δ ∧
      (Nat.card (W.map (Int.castRingHom (ZMod q))).toAffine.Point : ZMod 5) ≠ 0

def H4 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ f : CuspForm ((Gamma0 m).map (mapGL ℝ)) 2,
    let b := fun n : ℕ => (qExpansion 1 f).coeff n
    b 1 = 1 →
    (∀ q n : ℕ, q.Prime → ¬ q ∣ m →
      b (q*n) + (if q ∣ n then (q : ℂ) * b (n/q) else 0) = b q * b n) →
    f ≠ 0 ∧ ∀ q : ℕ, q.Prime → ¬ q ∣ m → ∀ z : ℍ,
      (q : ℂ) * f (ofComplex ((q : ℂ) * (z : ℂ))) +
      (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, f (ofComplex (((z : ℂ) + (j : ℂ)) / (q : ℂ))) =
      b q * f z

theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro lower lift test hecke W hΔ hc hr
  intro N a D S hd hs g c h1 hrec hcong
  obtain ⟨hg,he⟩ := hecke D hd g h1 hrec
  obtain ⟨M,hm,hdiv,u,hu,hfirst,hres⟩ := lower W hΔ hc hr (test W hΔ hc hr)
    D S hd hs g hg c he hcong
  exact ⟨M, hm, hdiv, lift M N hm hdiv a u hu hfirst hres⟩

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
