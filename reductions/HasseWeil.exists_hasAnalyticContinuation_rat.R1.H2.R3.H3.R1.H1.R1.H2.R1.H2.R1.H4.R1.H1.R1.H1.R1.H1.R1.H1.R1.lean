import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# Recovering the diamond module from degeneracy and norm

Use local units at the auxiliary primes. A lift for every individual
diamond operator gives lifts for the product. A section of the degeneracy
map and the norm relation give the lower bound. Its kernel controls the
closed fibre and the Hecke specialisation.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Complex Real UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open IsLocalRing
open scoped Classical Padic

def H1 : Prop :=
  ∀ W:WeierstrassCurve ℤ, W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
  (∀ x:ℚ, ((W.baseChange ℚ).Ψ₃).eval x ≠ 0) →
  let N := ∏ p ∈ W.Δ.natAbs.primeFactors, p
  let a := fun p:ℕ => (p:ℤ)+1-(Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point:ℤ)
  let T := fun (p:ℕ) (f:ℍ → ℂ) (z:ℂ) => ∀ τ:ℍ,
    (p:ℂ)*f (ofComplex (p*(τ:ℂ))) + (p:ℂ)⁻¹*
    ∑ j ∈ Finset.range p, f (ofComplex (((τ:ℂ)+j)/p)) = z*f τ
  (∃ M S:ℕ, 0 < M ∧ 0 < S ∧ 3*M*N ∣ S ∧
    ∃ (g:CuspForm ((Gamma0 M).map (mapGL ℝ)) 2) (c:ℕ → ℂ) (R:Subring ℂ) (I:Ideal R),
    g ≠ 0 ∧ (∀ p, Nat.Prime p → ¬ p ∣ M → T p g (c p)) ∧ I.IsMaximal ∧ (3:R) ∈ I ∧
    ∀ p, Nat.Prime p → ¬ p ∣ S → ∃ h:c p ∈ R, (⟨c p,h⟩ - (a p:R)) ∈ I) →
  ∃ g : ℕ, let p : ℕ := 3
  letI : Fact p.Prime := ⟨Nat.prime_three⟩
  let B := MvPowerSeries (Fin g) ℤ_[p]
  ∃ (d r : ℕ) (t : ℕ → B) (ω : B →+* ℂ) (q : B →+* (Fin r → ℂ)), 0 < d ∧
    (∀ n : ℕ, 0 < n →
    let m := p ^ n
    let A := ZMod m
    ∃ Q : Fin g → ℕ, Function.Injective Q ∧
      (∀ i, (Q i).Prime ∧ ¬ Q i ∣ p*N ∧ m ∣ Q i - 1) ∧
    let U := (i : Fin g) → (ZMod (Q i))ˣ
    let K := (powMonoidHom m : U →* U).range
    let D := U ⧸ K
    ∃ (_ : Fintype D) (L : Type) (_ : AddCommGroup L) (_ : Module A L)
      (_ : Finite L) (δ : D →* Module.End A L) (ρ : B →+* Module.End A L)
      (f : L →ₗ[A] (Fin d → A)),
      Function.Surjective f ∧
      LinearMap.ker f ≤ Submodule.span A {y | ∃ u x, y = δ u x - x} ∧
      (∀ x, (∑ u : D, δ u x) = 0 → f x = 0) ∧
      (∀ i (z : (ZMod (Q i))ˣ), ∃ b : B, ω b = 1 ∧
        ρ b = δ (QuotientGroup.mk' K (Pi.mulSingle i z))) ∧
      ∀ b ∈ RingHom.ker q, ∀ x, f (ρ b x) = 0) ∧
    (∀ p, Nat.Prime p → ¬ p ∣ N → ω (t p) = (a p:ℂ)) ∧
    ∀ i, ∃ f:CuspForm ((Gamma0 N).map (mapGL ℝ)) 2, f ≠ 0 ∧
      ∀ p, Nat.Prime p → ¬ p ∣ N → IsIntegral ℤ (q (t p) i) ∧ T p f (q (t p) i)

def H2 : Prop :=
  ∀ (g m : ℕ) (Q : Fin g → ℕ), 0 < m →
    (∀ i, (Q i).Prime ∧ m ∣ Q i - 1) →
    let U := (i : Fin g) → (ZMod (Q i))ˣ
    let D := U ⧸ (powMonoidHom m : U →* U).range
    Nonempty (D ≃* (Fin g → Multiplicative (ZMod m)))

def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n g d : ℕ),
    let A := ZMod (p ^ n)
    let G := Fin g → Multiplicative A
    ∀ (L : Type) [AddCommGroup L] [Module A L] [Finite L]
      (δ : G →* Module.End A L) (f : L →ₗ[A] (Fin d → A)),
      Function.Surjective f →
      (∀ x, (∑ u : G, δ u x) = 0 → f x = 0) →
      Nat.card (MonoidAlgebra A G) ^ d ≤ Nat.card L

def H4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n g d : ℕ), 0 < n →
    let A := ZMod (p ^ n)
    let G := Fin g → Multiplicative A
    let S := MonoidAlgebra A G
    let Y := Set.range (fun u : G => MonoidAlgebra.of A G u - 1)
    ∀ (B L : Type) [CommRing B] [AddCommGroup L] [Module A L] [Finite L]
      (J K : Ideal B) (δ : G →* Module.End A L) (ρ : B →+* Module.End A L)
      (f : L →ₗ[A] (Fin d → A)),
      Function.Surjective f →
      LinearMap.ker f ≤ Submodule.span A {y | ∃ u x, y = δ u x - x} →
      (∀ u, ∃ b ∈ J, ρ b = δ u - 1) →
      (∀ b ∈ K, ∀ x, f (ρ b x) = 0) →
      ∃ (_ : Module S L) (τ : B →+* Module.End S L),
        Nat.card (L ⧸ (Ideal.span (insert (p : S) Y) • ⊤ : Submodule S L)) ≤ p ^ d ∧
        (∀ a ∈ Y, ∃ b ∈ J, τ b = a • 1) ∧
        ∀ b ∈ K, ∀ x, τ b x ∈ Ideal.span Y • (⊤ : Submodule S L)

set_option maxHeartbeats 1900000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro arithmetic cyclic bound extend W hΔ hcop hroot N a T hres
  obtain ⟨g,hg⟩ := arithmetic W hΔ hcop hroot hres
  let p : ℕ := 3
  haveI : Fact p.Prime := ⟨Nat.prime_three⟩
  let B := MvPowerSeries (Fin g) ℤ_[p]
  obtain ⟨d,r,t,ω,q,hd,levels,hw,forms⟩ := hg
  refine ⟨g,d,r,t,ω,q,hd,?_,hw,forms⟩
  intro n hn
  let m := p^n
  let A := ZMod m
  let G := Fin g → Multiplicative A
  obtain ⟨Q,_,hQ,fd,L,lA,lM,lF,δ,ρ,f,hf,hk,htr,hδ,hq⟩ := levels n hn
  let U := (i : Fin g) → (ZMod (Q i))ˣ
  let K := (powMonoidHom m : U →* U).range
  let D := U ⧸ K
  obtain ⟨e⟩ := cyclic g m Q (pow_pos (Fact.out : p.Prime).pos n)
    (fun i => ⟨(hQ i).1,(hQ i).2.2⟩)
  let μ := δ.comp e.symm.toMonoidHom
  have hnorm (x : L) (h : (∑ u : G, μ u x) = 0) : f x = 0 := by
    apply htr
    exact (Equiv.sum_comp e.symm.toEquiv (fun u => δ u x)).symm.trans h
  have hlo := bound p n g d L μ f hf hnorm
  have hker : LinearMap.ker f ≤ Submodule.span A {y | ∃ u x, y = μ u x - x} := by
    refine hk.trans (Submodule.span_mono ?_)
    rintro _ ⟨v,x,rfl⟩
    refine ⟨e v,x,?_⟩
    change _ = δ (e.symm (e v)) x - x
    rw [e.symm_apply_apply]
  have hlift (u : G) : ∃ b ∈ RingHom.ker ω, ρ b = μ u - 1 := by
    obtain ⟨v,hv⟩ := QuotientGroup.mk'_surjective K (e.symm u)
    let P (v : U) := ∃ b, ω b = 1 ∧ ρ b = δ (QuotientGroup.mk' K v)
    have hall : P v := by
      refine Pi.mulSingle_induction P v ?_ ?_ hδ
      · exact ⟨1,map_one ω,by rw [map_one,map_one,map_one]⟩
      · rintro x y ⟨b,hb,hb'⟩ ⟨c,hc,hc'⟩
        exact ⟨b*c, by rw [map_mul,hb,hc,one_mul], by rw [map_mul,hb',hc',map_mul,map_mul]⟩
    obtain ⟨b,hb,hb'⟩ := hall
    refine ⟨b-1,?_,?_⟩
    · rw [RingHom.mem_ker, map_sub, hb, map_one, sub_self]
    · rw [map_sub, hb', hv, map_one]
      rfl
  obtain ⟨act,τ,hu,hj,hk'⟩ := extend p n g d hn B L (RingHom.ker ω) (RingHom.ker q)
    μ ρ f hf hker hlift hq
  exact ⟨L,lA,act,lF,τ,hlo,hu,hj,hk'⟩

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
