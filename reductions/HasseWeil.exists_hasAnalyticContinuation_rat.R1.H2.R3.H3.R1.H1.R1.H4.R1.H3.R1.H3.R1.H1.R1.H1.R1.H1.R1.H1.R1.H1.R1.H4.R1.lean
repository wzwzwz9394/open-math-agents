import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# Inertia at a fixed good place

Move to a single coefficient field for the arithmetic charts. A change
of analytic character would give a quotient whose horizontal orders
are divisible by the residual prime, but without a root after extending
constants. A regular model and the vertical congruence rule this out.
The two auxiliary maps factor through degrees dividing 12. Tracking
these factors keeps the comparison available at 5 and 7. Both the
coefficient lift and the horizontal divisor calculation apply to
every such prime different from the residue characteristic.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open IsDedekindDomain NumberField Ideal ModularForm EisensteinSeries
open scoped MatrixGroups PowerSeries Classical ModularForm Polynomial WithZero

def H1 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (m : ℕ), m ≠ 0 →
    ¬ Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ∣ m →
    ∀ (l : ℕ), l.Prime → Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ≠ l →
    let K := AlgebraicClosure ℚ
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
      (j : L →+* K) (_ : K →+* ℂ) (S : Set K), S.Finite →
    ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal],
    ∃ (E : IntermediateField ℚ K) (_ : NumberField E) (_ : IsGalois ℚ E)
      (_ : Algebra L E) (P : Ideal (𝓞 E)),
      S ⊆ E ∧ (∀ a : L, E.val (algebraMap L E a) = j a) ∧
      (∃ ζ : E, IsPrimitiveRoot ζ m) ∧ (∃ ξ : E, IsPrimitiveRoot ξ 3) ∧
      P.IsPrime ∧ P ≠ ⊥ ∧ (m : 𝓞 E ⧸ P) ≠ 0 ∧ (l : 𝓞 E ⧸ P) ≠ 0 ∧
      ∀ σ ∈ Q.inertia (L ≃ₐ[ℚ] L), ∃ τ ∈ P.inertia (E ≃ₐ[ℚ] E),
        ∃ g : K ≃+* K, (∀ b : E, g (E.val b) = E.val (τ b)) ∧
          ∀ a : L, g (j a) = j (σ a)

def H2 : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], 3 < l → ∀ (m : ℕ) (hm : 0 < m)
  (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ)
  (P : Ideal (𝓞 K)) [P.IsPrime], P ≠ ⊥ → (m : 𝓞 K ⧸ P) ≠ 0 →
  (∃ ζ : K, IsPrimitiveRoot ζ m) → ∀ σ ∈ P.inertia (K ≃ₐ[ℚ] K),
  let R := fun (x : Gamma0 m → ZMod l) (F : K⟦X⟧) => ∃ u : ℍ → ℂ,
    AnalyticOnNhd ℂ (fun z => u (ofComplex z)) {z : ℂ | 0 < z.im} ∧
    (∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im → u z ≠ 0) ∧
    (∀ g : GL (Fin 2) ℚ, ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      ‖u (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤ Real.exp (c * z.im)) ∧
    (∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      HasSum (fun n => PowerSeries.coeff n (PowerSeries.map ι F) *
        Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ n) (u z ^ l)) ∧
    ∀ (a : Gamma0 m) z, u ((a : SL(2, ℤ)) • z) =
      Complex.exp (2 * Real.pi * Complex.I / l) ^ (x a).val * u z
  ∀ x y (F : K⟦X⟧), let G := PowerSeries.map σ.toRingHom F
    R x F → R y G → x ≠ y → ∃ U D : ℤ⟦X⟧,
    let δ := qExpansion 1 discriminant
    PowerSeries.map (Int.castRingHom ℂ) U * qExpansion 1 E₄ ^ 3 = δ ∧
    PowerSeries.map (Int.castRingHom ℂ) D * δ = PowerSeries.expand m (Nat.ne_of_gt hm) δ ∧
    let a := algebraMap K⟦X⟧ (FractionRing K⟦X⟧)
    let h := a.comp (PowerSeries.map (Int.castRingHom K))
    let A := IntermediateField.adjoin K ({(h U)⁻¹,h D} : Set _)
    ∃ (f g : A), f.val = a F ∧ g.val = a G ∧ g / f ≠ 0 ∧
    (∀ v : Valuation A ℤᵐ⁰, (∀ c : K, c ≠ 0 → v (algebraMap K A c) = 1) →
      ∃ r : ℤ, v (g / f) = WithZero.exp (r * (l : ℤ))) ∧
    ∃ (V : Type) (_ : Field V) (_ : Algebra A V) (_ : Algebra K V)
    (_ : IsScalarTower K A V) (C : IntermediateField K V), IsAlgClosed C ∧
      ∀ z : V, z ^ l ≠ algebraMap A V (g / f)

def H3 : Prop :=
  ∀ (m : ℕ) (hm : 0 < m), ∃ S : Set (AlgebraicClosure ℚ), S.Finite ∧
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [IsGalois ℚ K],
  S ⊆ K → (∃ ζ : K, IsPrimitiveRoot ζ m) → (∃ ξ : K, IsPrimitiveRoot ξ 3) →
  ∀ (P : Ideal (𝓞 K)) [P.IsPrime], P ≠ ⊥ → (m : 𝓞 K ⧸ P) ≠ 0 →
  ∀ σ ∈ P.inertia (K ≃ₐ[ℚ] K), ∀ U D : ℤ⟦X⟧,
  let δ := qExpansion 1 discriminant
  PowerSeries.map (Int.castRingHom ℂ) U * qExpansion 1 E₄ ^ 3 = δ →
  PowerSeries.map (Int.castRingHom ℂ) D * δ = PowerSeries.expand m (Nat.ne_of_gt hm) δ →
  let a := algebraMap K⟦X⟧ (FractionRing K⟦X⟧)
  let h := a.comp (PowerSeries.map (Int.castRingHom K))
  let A := IntermediateField.adjoin K ({(h U)⁻¹,h D} : Set _)
  ∀ (F : K⟦X⟧) (f g : A), f.val = a F → g.val = a (PowerSeries.map σ.toRingHom F) → g / f ≠ 0 →
  let R := Localization.AtPrime P
  ∃ (B : Type) (_ : Field B) (_ : Algebra A B) (_ : Module.Finite A B) (t : R),
    IsLocalRing.maximalIdeal R = Ideal.span {t} ∧ Module.finrank A B ∣ 144 ∧
    let i := (algebraMap A B).comp (algebraMap K A)
    let good := fun (L : Type) [CommRing L] [Algebra R[X] L] [Algebra L B] =>
      let j := algebraMap R[X] L
      IsDomain L ∧ IsIntegrallyClosed L ∧ IsFractionRing L B ∧ Module.Finite R[X] L ∧
      Function.Injective j ∧ IsDedekindDomain (L ⧸ Ideal.span {j (Polynomial.C t)}) ∧
      ∀ a : 𝓞 K, algebraMap L B (j (Polynomial.C (algebraMap (𝓞 K) R a))) = i a
    ∃ (L M : Type) (_ : CommRing L) (_ : CommRing M) (_ : Algebra R[X] L) (_ : Algebra R[X] M)
      (_ : Algebra L B) (_ : Algebra M B), good L ∧ good M ∧
      algebraMap L B (algebraMap R[X] L Polynomial.X) * algebraMap M B (algebraMap R[X] M Polynomial.X) = 1 ∧
      ∃ (c : K) (b d : L), c ≠ 0 ∧
        ¬ (algebraMap R[X] L (Polynomial.C t) ∣ b) ∧
        algebraMap L B b * (i c * algebraMap A B (g / f) - 1) =
          algebraMap L B (algebraMap R[X] L (Polynomial.C t) * d)

def H4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (P : Ideal (𝓞 K)) [P.IsPrime],
  P ≠ ⊥ → ∀ (l : ℕ) [Fact l.Prime], 3 < l → (l : 𝓞 K ⧸ P) ≠ 0 →
  ∀ (A : Type) [Field A] [Algebra K A] (f : A), f ≠ 0 →
  (∀ v : Valuation A ℤᵐ⁰, (∀ c : K, c ≠ 0 → v (algebraMap K A c) = 1) →
    ∃ r : ℤ, v f = WithZero.exp (r * (l : ℤ))) →
  let R := Localization.AtPrime P
  ∀ (B : Type) [Field B] [Algebra A B] [Module.Finite A B] (t : R),
  IsLocalRing.maximalIdeal R = Ideal.span {t} → Module.finrank A B ∣ 144 →
  let i := (algebraMap A B).comp (algebraMap K A)
  let good := fun (L : Type) [CommRing L] [Algebra R[X] L] [Algebra L B] =>
    let j := algebraMap R[X] L
    IsDomain L ∧ IsIntegrallyClosed L ∧ IsFractionRing L B ∧ Module.Finite R[X] L ∧
    Function.Injective j ∧ IsDedekindDomain (L ⧸ Ideal.span {j (Polynomial.C t)}) ∧
    ∀ a : 𝓞 K, algebraMap L B (j (Polynomial.C (algebraMap (𝓞 K) R a))) = i a
  ∀ (L M : Type) [CommRing L] [CommRing M] [Algebra R[X] L] [Algebra R[X] M]
    [Algebra L B] [Algebra M B], good L → good M →
    algebraMap L B (algebraMap R[X] L Polynomial.X) * algebraMap M B (algebraMap R[X] M Polynomial.X) = 1 →
    ∀ (c : K) (b d : L), c ≠ 0 →
      ¬ (algebraMap R[X] L (Polynomial.C t) ∣ b) →
      algebraMap L B b * (i c * algebraMap A B f - 1) =
        algebraMap L B (algebraMap R[X] L (Polynomial.C t) * d) →
  ∀ (V : Type) [Field V] [Algebra A V] [Algebra K V] [IsScalarTower K A V]
    (C : IntermediateField K V), IsAlgClosed C → ∃ z : V, z ^ l = algebraMap A V f

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro fields orders model comparison m hm v hv
  obtain ⟨S,hS,charts⟩ := model m hm
  let p := Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  refine ⟨max 3 p,?_⟩
  intro l hl h K L _ _ _ X _ r j ι R _ _ rep _ action Q hQ hQv i hi
  have hp : p ≠ l := ((le_max_right 3 p).trans_lt h).ne
  have h3 : 3 < l := (le_max_left 3 p).trans_lt h
  obtain ⟨E,hE,gE,alg,P,hsub,hj,hζ,hξ,hP,hP₀,hPm,hPl,lift⟩ :=
    fields v m (Nat.ne_of_gt hm) hv l hl.out hp L j ι S hS Q
  obtain ⟨τ,hτ,σ,hσ,hiσ⟩ := lift i hi
  let e := E.val.toRingHom
  apply DFunLike.ext
  intro x
  change r i x = x
  symm
  apply Subtype.ext
  by_contra ne
  obtain ⟨F,hF⟩ := rep x
  have hG := action i σ hiσ x _ hF
  let F' := PowerSeries.map (algebraMap L E) F
  have ef : PowerSeries.map e F' = PowerSeries.map j F := by
    apply PowerSeries.ext
    intro t
    simpa only [F',PowerSeries.coeff_map] using! hj (PowerSeries.coeff t F)
  have eg : PowerSeries.map e (PowerSeries.map τ.toRingHom F') =
      PowerSeries.map σ.toRingHom (PowerSeries.map j F) := by
    rw [← ef]
    apply PowerSeries.ext
    intro t
    simpa only [PowerSeries.coeff_map] using! (hσ (PowerSeries.coeff t F')).symm
  rw [← ef] at hF
  rw [← eg] at hG
  obtain ⟨U,D,hU,hD,f,g,hf,hg,hfg,divis,V,fV,vA,vK,tower,C,hC,missing⟩ :=
    orders l h3 m hm E (ι.comp e) P hP₀ hPm hζ τ hτ x.val (r i x).val F'
      (by simpa only [R,PowerSeries.map_comp,RingHom.comp_apply] using! hF)
      (by simpa only [R,PowerSeries.map_comp,RingHom.comp_apply] using! hG) ne
  obtain ⟨B,fB,bA,fb,t,ht,deg,U₁,U₂,ru,rv,au,av,bu,bv,gu,gv,inv,c,b,d,hc,hb,hd⟩ :=
    charts E hsub hζ hξ P hP₀ hPm τ hτ U D hU hD F' f g hf hg hfg
  obtain ⟨z,hz⟩ := comparison E P hP₀ l h3 hPl _ (g / f) hfg divis B t ht deg
    U₁ U₂ gu gv inv c b d hc hb hd V C hC
  exact missing z hz

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
