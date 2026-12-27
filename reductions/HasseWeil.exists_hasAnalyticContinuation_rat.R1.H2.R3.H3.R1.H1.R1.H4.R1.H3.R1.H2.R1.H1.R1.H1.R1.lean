import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# Integral inertia on the new part at a square divisor of the level

The two averages force both degeneracy traces to vanish. On the
corresponding characteristic-zero plane there is no inertia invariant.
For a quasi-unipotent integral plane of determinant one, the absence
of invariant vectors persists on reduction at five or seven.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1

open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane NumberField Ideal
open scoped MatrixGroups Classical

def H1 : Prop :=
  ∀ N : ℕ, 0 < N → ∀ a : ℕ → ℤ,
  ∀ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2, f ≠ 0 →
  (∀ q : ℕ, q.Prime → ¬ q ∣ N → ∀ z : ℍ,
    (q : ℂ) * f (ofComplex (q * (z : ℂ))) +
      (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, f (ofComplex (((z : ℂ) + j) / q)) = (a q : ℂ) * f z) →
  ∀ p : ℕ, p.Prime → p^2 ∣ N →
  let T := fun (g : ℍ → ℂ) (z : ℍ) => ∑ j ∈ Finset.range p,
    let d := 1 - (j : ℂ) * ((N / p : ℕ) : ℂ) * (z : ℂ)
    g (ofComplex ((z : ℂ) / d)) / d^2
  T f = 0 → T (fun z => f (ofComplex (-1 / ((N : ℂ) * (z : ℂ)))) * N / (N * (z : ℂ))^2) = 0 →
  ∀ (l : ℕ) [Fact l.Prime], l = 5 ∨ l = 7 → p ≠ l →
  ∀ (D : Type) [Field D] [NumberField D],
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (_ : Algebra D L)
    (τ : (L ≃ₐ[ℚ] L) →* Matrix (Fin 2) (Fin 2) (ZMod l)),
    (∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(p : ℤ)})),
      let H := Q.inertia (L ≃ₐ[ℚ] L)
      ∃ (I : Type) (_ : Group I) (σ : I →* Matrix (Fin 2) (Fin 2) ℤ_[l]),
      ∃ (W : Subgroup I) (F : MulAut I),
      (∀ i, (σ i).det = 1) ∧
      (∀ w ∈ W, ∀ n, ∃ k : ℕ, (σ w ^ (p^k)).map (PadicInt.toZModPow n) = 1) ∧
      (∀ i, (σ (F i)).trace = (σ i).trace ∧ F i * (i^p)⁻¹ ∈ W) ∧
      (∀ w, F w ∈ W → w ∈ W) ∧
      ((∀ w ∈ W, σ w = 1) → ¬∃ x : Fin 2 → ℤ_[l], x ≠ 0 ∧ ∀ i, (σ i).mulVec x = x) ∧
      τ '' (H : Set _) = Set.range (fun i => (σ i).map PadicInt.toZMod)) ∧
    ∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q →
      ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
        (_ : Finite (𝓞 L ⧸ Q)), let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
      (τ g).trace = (a q : ZMod l) ∧ (τ g).det = (q : ZMod l)

def H2 : Prop :=
  ∀ N p : ℕ, 0 < N → p.Prime → p^2 ∣ N → ∀ f : ℍ → ℂ,
  let W := fun (g : ℍ → ℂ) (z : ℍ) =>
    g (ofComplex (-1 / ((N : ℂ) * (z : ℂ)))) * N / (N * (z : ℂ))^2
  let U := fun (g : ℍ → ℂ) (z : ℍ) =>
    (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, g (ofComplex (((z : ℂ) + j) / p))
  let T := fun (g : ℍ → ℂ) (z : ℍ) => ∑ j ∈ Finset.range p,
    let d := 1 - (j : ℂ) * ((N / p : ℕ) : ℂ) * (z : ℂ)
    g (ofComplex ((z : ℂ) / d)) / d^2
  (∀ z, U f z = 0) → (∀ z, U (W f) z = 0) → T f = 0 ∧ T (W f) = 0

def H3 : Prop :=
  ∀ (p l : ℕ) [Fact l.Prime], p.Prime → p ≠ l →
  ∀ (I : Type) [Group I] (σ : I →* Matrix (Fin 2) (Fin 2) ℤ_[l]) (W : Subgroup I) (F : MulAut I),
    (∀ i, (σ i).det = 1) →
    (∀ w ∈ W, ∀ n, ∃ k : ℕ, (σ w ^ (p^k)).map (PadicInt.toZModPow n) = 1) →
    (∀ i, (σ (F i)).trace = (σ i).trace ∧ F i * (i^p)⁻¹ ∈ W) →
    (∀ w, F w ∈ W → w ∈ W) →
    ((∀ w ∈ W, σ w = 1) → ¬∃ x : Fin 2 → ℤ_[l], x ≠ 0 ∧ ∀ i, (σ i).mulVec x = x) →
    ∃ i, (σ i).trace ≠ 2 ∧ ∃ n : ℕ, 0 < n ∧ (σ i ^ n).trace = 2

def H4 : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l = 5 ∨ l = 7 →
  ∀ A : Matrix (Fin 2) (Fin 2) ℤ_[l], A.det = 1 →
    (∃ n : ℕ, 0 < n ∧ (A ^ n).trace = 2) → A.trace ≠ 2 → PadicInt.toZMod A.trace ≠ 2

set_option maxHeartbeats 850000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro arithmetic tests detect reduce N hN a f hf he p hp hNp hU F hF
  obtain ⟨hT, hTF⟩ := tests N p hN hp hNp f hU hF
  have pick : ∃ l : ℕ, l.Prime ∧ (l = 5 ∨ l = 7) ∧ p ≠ l := by
    by_cases h : p = 5
    · exact ⟨7, by decide, Or.inr rfl, by omega⟩
    · exact ⟨5, by decide, Or.inl rfl, h⟩
  obtain ⟨l, hl, h57, hpl⟩ := pick
  letI : Fact l.Prime := ⟨hl⟩
  refine ⟨l, inferInstance, h57, hpl, ?_⟩
  intro D _ _
  obtain ⟨L, fL, nL, gL, dL, τ, hlocal, good⟩ :=
    arithmetic N hN a f hf he p hp hNp hT hTF l h57 hpl D
  refine ⟨L, fL, nL, gL, dL, τ, ?_, good⟩
  intro Q hQ hov H
  obtain ⟨I, gI, σ, W, Φ, hd, hw, hfrob, hstable, htame, hset⟩ := hlocal Q hQ hov
  let φ : ℤ_[l] →+* ZMod l := PadicInt.toZMod
  change τ '' (H : Set _) = Set.range (fun i => (σ i).map φ) at hset
  constructor
  · intro i hI
    have hm : τ i ∈ τ '' (H : Set _) := ⟨i, hI, rfl⟩
    rw [hset] at hm
    obtain ⟨j, hj⟩ := hm
    rw [← hj]
    simpa [Matrix.det_fin_two] using congrArg φ (hd j)
  · obtain ⟨j, hj, hn⟩ := detect p l hp hpl I σ W Φ hd hw hfrob hstable htame
    have ht : φ (σ j).trace ≠ 2 := reduce l h57 (σ j) (hd j) hn hj
    have hm : (σ j).map φ ∈ τ '' (H : Set _) := by
      rw [hset]
      exact ⟨j, rfl⟩
    obtain ⟨i, hI, heq⟩ := hm
    refine ⟨i, hI, ?_⟩
    rw [heq]
    simpa [Matrix.trace_fin_two] using ht

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
