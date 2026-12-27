import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open IsDedekindDomain NumberField Ideal
open scoped MatrixGroups PowerSeries Classical

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (l : ℕ) [Fact l.Prime] (x : Gamma0 m → ZMod l),
  (∃ a : Gamma0 m → ℤ, (∀ g h, a (g*h) = a g + a h) ∧ ∀ g, x g = (a g : ZMod l)) →
  ∃ F : ℂ⟦X⟧, ∃ u : ℍ → ℂ,
    AnalyticOnNhd ℂ (fun z => u (ofComplex z)) {z : ℂ | 0 < z.im} ∧
    (∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im → u z ≠ 0) ∧
    (∀ g : GL (Fin 2) ℚ, ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      ‖u (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤ Real.exp (c * z.im)) ∧
    (∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      HasSum (fun n => PowerSeries.coeff n F *
        Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ n) (u z ^ l)) ∧
    ∀ (a : Gamma0 m) z, u ((a : SL(2, ℤ)) • z) =
      Complex.exp (2 * Real.pi * Complex.I / l) ^ (x a).val * u z

def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ c : ℕ, ∀ (l : ℕ) [Fact l.Prime], c < l →
  ∃ (X : AddSubgroup (Gamma0 m → ZMod l)) (_ : Finite X),
  let R := fun (x : X) (F : ℂ⟦X⟧) => ∃ u : ℍ → ℂ,
    AnalyticOnNhd ℂ (fun z => u (ofComplex z)) {z : ℂ | 0 < z.im} ∧
    (∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im → u z ≠ 0) ∧
    (∀ g : GL (Fin 2) ℚ, ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      ‖u (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤ Real.exp (c * z.im)) ∧
    (∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      HasSum (fun n => PowerSeries.coeff n F *
        Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ n) (u z ^ l)) ∧
    ∀ (a : Gamma0 m) z, u ((a : SL(2, ℤ)) • z) =
      Complex.exp (2 * Real.pi * Complex.I / l) ^ (x.val a).val * u z
  (∀ x, x ∈ X ↔ ∃ a : Gamma0 m → ℤ, (∀ g h, a (g*h) = a g + a h) ∧
    ∀ g, x g = (a g : ZMod l)) ∧
  ((∀ x, ∃ F, R x F) → ∃ V : X → Submodule ℂ (ℕ → ℂ),
  (∀ x, V x ≠ ⊥ ∧ FiniteDimensional ℂ (V x)) ∧
  (∀ x y f, f ∈ V x → f ∈ V y → f ≠ 0 → x = y) ∧
  (∀ x f, f ∈ V x → f ≠ 0 → ∃ F, R x F ∧
    PowerSeries.expand l (Fact.out : Nat.Prime l).ne_zero F = PowerSeries.mk f ^ l) ∧
  (∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ e : X →+ X, (∀ x f, f ∈ V x ↔ σ ∘ f ∈ V (e x)) ∧
    ∀ x F, R x F → R (e x) (PowerSeries.map σ.toRingHom F)))

def H3 : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (X : Type) [AddCommGroup X] [Finite X]
    (R : X → ℂ⟦X⟧ → Prop) (V : X → Submodule ℂ (ℕ → ℂ)),
  ((∀ x, V x ≠ ⊥ ∧ FiniteDimensional ℂ (V x)) ∧
  (∀ x y f, f ∈ V x → f ∈ V y → f ≠ 0 → x = y) ∧
  (∀ x f, f ∈ V x → f ≠ 0 → ∃ F, R x F ∧
    PowerSeries.expand l (Fact.out : Nat.Prime l).ne_zero F = PowerSeries.mk f ^ l) ∧
  (∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ e : X →+ X, (∀ x f, f ∈ V x ↔ σ ∘ f ∈ V (e x)) ∧
    ∀ x F, R x F → R (e x) (PowerSeries.map σ.toRingHom F))) →
  ∀ (D : Type) [Field D] [NumberField D],
  let K := AlgebraicClosure ℚ
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (_ : Algebra D L)
    (r : (L ≃ₐ[ℚ] L) →* AddMonoid.End X) (j : L →+* K) (ι : K →+* ℂ),
  let T := fun x F => R x (PowerSeries.map ι F)
  (∃ ζ : L, IsPrimitiveRoot ζ l) ∧
  (∀ x, ∃ F, T x (PowerSeries.map j F)) ∧
  (∀ q : ℕ, q.Prime → ∃ t : K, IsPrimitiveRoot t q) ∧
  (∀ i : L ≃ₐ[ℚ] L, ∃ g : K ≃+* K, ∀ a : L, g (j a) = j (i a)) ∧
  (∀ (i : L ≃ₐ[ℚ] L) (g : K ≃+* K), (∀ a : L, g (j a) = j (i a)) →
    ∀ x F, T x F → T (r i x) (PowerSeries.map g.toRingHom F))

def H4 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ v : HeightOneSpectrum (𝓞 ℚ),
  ¬ Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ∣ m →
  ∃ c : ℕ, ∀ (l : ℕ) [Fact l.Prime], c < l →
  let K := AlgebraicClosure ℚ
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (X : AddSubgroup (Gamma0 m → ZMod l)) [Finite X]
    (r : (L ≃ₐ[ℚ] L) →* AddMonoid.End X) (j : L →+* K) (ι : K →+* ℂ),
  let R := fun (x : X) (F : K⟦X⟧) => ∃ u : ℍ → ℂ,
    AnalyticOnNhd ℂ (fun z => u (ofComplex z)) {z : ℂ | 0 < z.im} ∧
    (∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im → u z ≠ 0) ∧
    (∀ g : GL (Fin 2) ℚ, ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      ‖u (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤ Real.exp (c * z.im)) ∧
    (∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      HasSum (fun n => PowerSeries.coeff n (PowerSeries.map ι F) *
        Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ n) (u z ^ l)) ∧
    ∀ (a : Gamma0 m) z, u ((a : SL(2, ℤ)) • z) =
      Complex.exp (2 * Real.pi * Complex.I / l) ^ (x.val a).val * u z
  (∃ ζ : L, IsPrimitiveRoot ζ l) →
  (∀ x, x ∈ X ↔ ∃ a : Gamma0 m → ℤ, (∀ g h, a (g*h) = a g + a h) ∧
    ∀ g, x g = (a g : ZMod l)) →
  (∀ x, ∃ F, R x (PowerSeries.map j F)) →
  (∀ i : L ≃ₐ[ℚ] L, ∃ g : K ≃+* K, ∀ a : L, g (j a) = j (i a)) →
  (∀ (i : L ≃ₐ[ℚ] L) (g : K ≃+* K), (∀ a : L, g (j a) = j (i a)) →
    ∀ x F, R x F → R (r i x) (PowerSeries.map g.toRingHom F)) →
  ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver v.asIdeal),
    ∀ i ∈ Q.inertia (L ≃ₐ[ℚ] L), r i = 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro analytic bounded descent unramified m hm v hv
  obtain ⟨b, hb⟩ := bounded m hm
  obtain ⟨d, hd⟩ := unramified m hm v hv
  refine ⟨max b d, ?_⟩
  intro l hl h D fD nD
  obtain ⟨X, fin, hx, hV⟩ := hb l ((le_max_left _ _).trans_lt h)
  obtain ⟨V, hV⟩ := hV fun x => analytic m hm l x.val ((hx x.val).mp x.property)
  obtain ⟨L, fL, nL, gal, alg, r, j, ι, hu, hw, ht, hg, hr⟩ :=
    descent l X _ V hV D
  refine ⟨L, fL, nL, gal, alg, X, fin, r, j, ι, hu, hx, ?_, ?_, ht, hg, hr⟩
  · exact hd l ((le_max_right _ _).trans_lt h) L X r j ι hu hx hw hg hr
  · intro x
    obtain ⟨F, hF⟩ := hw x
    exact ⟨PowerSeries.map j F, hF⟩

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
